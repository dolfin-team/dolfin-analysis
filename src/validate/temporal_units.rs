//! S005 temporal literals, S007 quantity literals, S053 `unitdef`s, S008 fact
//! dimensions, S056 fact value arithmetic (with its S006 / S007).

use dolfin_diagnostic::{
    did_you_mean, edit_distance, fuzzy_max_distance, Diagnostic, DiagnosticBuilder, DiagnosticCode,
};
use dolfin_units::UnitRegistry;
use rowl::{Declaration, FactAssertion, FactValue, FoldError, Literal, OntologyFile};

use crate::index::SymbolIndex;
use super::Ctx;

/// **S008** — a `quantity(...)` value assigned to a dimension-typed property
/// (e.g. `has weight: mass`, legacy `unit.Mass`; `duration` is T¹) must have a
/// compatible dimension (`duration(...)` counts as T¹); a bare
/// number on such a property is also an error. Properties with no known
/// dimension (an ordinary `float`, or a `TypeRef::Named` that isn't a
/// recognised dimension) are not checked here. A fact value expression
/// (`total 2 * 21`) is folded once here: S008 checks the result, and a value
/// that does not fold is reported (S056 / S006 / S007, `fold_diag`).
pub(super) fn check_dimensions(f: &rowl::ast::FactDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    check_dimension_assertions(&f.assertions, cx.index, cx.units, diags);
}

fn check_dimension_assertions(
    assertions: &[FactAssertion],
    index: &SymbolIndex,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    for assertion in assertions {
        match assertion {
            FactAssertion::Property { property, values, .. } => {
                let expected = index.property_or_symbol(property).and_then(|s| s.dimension.as_ref());
                for v in values.iter().flat_map(FactValue::members) {
                    check_dimension_value(v, &property.last(), expected, units, diags);
                    check_dimension_assertions(v.nested_assertions(), index, units, diags);
                }
            }
            FactAssertion::Inverse { property, value, .. } => {
                let expected = index.property_or_symbol(property).and_then(|s| s.dimension.as_ref());
                check_dimension_value(value, &property.last(), expected, units, diags);
                check_dimension_assertions(value.nested_assertions(), index, units, diags);
            }
            FactAssertion::TypeHint { .. } => {}
        }
    }
}

/// S008 on a literal or a folded expression when `expected` is a dimension;
/// an expression that does not fold is S056 / S006 / S007 (`fold_diag`).
fn check_dimension_value(
    value: &FactValue,
    property_name: &str,
    expected: Option<&dolfin_units::Dimensions>,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    let (lit, span) = match value {
        FactValue::Literal { value: lit, span } => (std::borrow::Cow::Borrowed(lit), *span),
        FactValue::Expr { value: e, span } => match e.fold_constant(units) {
            Ok(lit) => (std::borrow::Cow::Owned(lit), *span),
            Err(err) => {
                diags.push(fold_diag(&err, *span));
                return;
            }
        },
        _ => return,
    };
    if let Some(expected) = expected {
        diags.extend(dimension_mismatch(&lit, span, property_name, expected, units));
    }
}

/// The diagnostic of a fact value expression that does not fold: a variable
/// is S006, a unit error S007, anything else (division by zero, overflow, a
/// string or date operand) S056.
fn fold_diag(err: &FoldError, span: Option<rowl::error::Span>) -> Diagnostic {
    match err {
        FoldError::Variable { span: vs, .. } => super::rule_vars::unbound_diag(err.to_string(), vs.or(span)),
        FoldError::Units(m) => DiagnosticBuilder::error(DiagnosticCode::INVALID_QUANTITY, format!("invalid quantity: {m}"))
            .span_opt(span)
            .build(),
        _ => DiagnosticBuilder::error(DiagnosticCode::INVALID_FACT_EXPR, format!("cannot compute this fact value: {err}"))
            .span_opt(span)
            .build(),
    }
}

/// The dimensions of quantity `lit` when they do not fit `expected`; `None`
/// when they do, for a malformed quantity (already S007, INVALID_QUANTITY:
/// no second diagnostic on the same literal) and for a non-quantity.
pub(super) fn quantity_mismatch(
    lit: &Literal,
    expected: &dolfin_units::Dimensions,
    units: &UnitRegistry,
) -> Option<dolfin_units::Dimensions> {
    let Some(Ok(q)) = lit.resolve_quantity_with(units) else { return None };
    (!q.dimensions.is_compatible_with(expected)).then_some(q.dimensions)
}

/// **S008** (error): literal `lit`, given for `property_name` whose values are
/// `expected` quantities, is a quantity of another dimension, a bare number
/// or a duration where time is not expected.
pub(crate) fn dimension_mismatch(
    lit: &Literal,
    span: Option<rowl::error::Span>,
    property_name: &str,
    expected: &dolfin_units::Dimensions,
    units: &UnitRegistry,
) -> Option<Diagnostic> {
    let found = match lit {
        Literal::Quantity { .. } => dimension_label(&quantity_mismatch(lit, expected, units)?),
        Literal::Int { .. } | Literal::Float { .. } => "a bare number".to_string(),
        // `duration(...)` is a T¹ quantity: fine wherever time is expected.
        Literal::Temporal { kind: rowl::TemporalKind::Duration, .. } => {
            if dolfin_units::builtin_dimension_type("duration").as_ref() == Some(expected) {
                return None;
            }
            "a duration".to_string()
        }
        _ => return None,
    };
    Some(
        DiagnosticBuilder::error(
            DiagnosticCode::DIMENSION_MISMATCH,
            format!(
                "dimension mismatch: `{property_name}` expects a {} quantity, found {found}",
                dimension_label(expected)
            ),
        )
        .span_opt(span)
        .build(),
    )
}

/// `Mass` for a well-known dimension, else the canonical string (`L1.M1.T-2`).
pub(super) fn dimension_label(dim: &dolfin_units::Dimensions) -> String {
    dolfin_units::dimension_label(dim)
        .map(str::to_string)
        .unwrap_or_else(|| dim.canonical_string())
}

/// **S005** — validate temporal smart literals (`date(...)`, `time(...)`,
/// `date_time(...)`, `duration(...)`) in fact values against the file-level
/// `@locale` / `@timezone` context.
///
/// Catches malformed values, ambiguous numeric dates with no mask or locale,
/// unknown timezones, and kind mismatches (e.g. `date(7d)`). Only fact values
/// are walked today; temporal literals embedded in query/rule expressions are
/// not yet validated here (they still resolve at render time). Quantity
/// literals (S007) are checked everywhere by [`quantity_diags_for`].
pub(super) fn check_temporals(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    // Build the context from @locale / @timezone; a malformed directive is
    // itself a diagnostic (on its own line) and is left unset, without
    // disabling the other directive.
    let (ctx, errors) = file.temporal_context_lenient();
    for (msg, span) in errors {
        diags.push(
            DiagnosticBuilder::error(
                DiagnosticCode::INVALID_TEMPORAL,
                format!("invalid temporal directive: {msg}"),
            )
            .span_opt(span)
            .build(),
        );
    }

    for lit in fact_literals(file) {
        if let Some(Err(msg)) = lit.resolve_temporal(&ctx) {
            let span = match lit {
                Literal::Temporal { span, .. } => *span,
                _ => None,
            };
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::INVALID_TEMPORAL,
                    format!("invalid temporal literal: {msg}"),
                )
                .span_opt(span)
                .build(),
            );
        }
    }
}

/// Every literal in fact values, descending into anonymous blocks and
/// annotations.
fn fact_literals(file: &OntologyFile) -> Vec<&Literal> {
    let mut out = Vec::new();
    let mut stack: Vec<&FactValue> = Vec::new();
    for decl in &file.declarations {
        match decl {
            Declaration::Fact(f) => push_assertions(&f.assertions, &mut stack),
            Declaration::Concept(c) => push_assertions(&c.assertions, &mut stack),
            _ => {}
        }
    }
    while let Some(value) = stack.pop() {
        match value {
            FactValue::Literal { value: lit, .. } => out.push(lit),
            FactValue::Block { assertions, .. } => push_assertions(assertions, &mut stack),
            FactValue::Annotated { target, annotations, .. } => {
                stack.push(target);
                push_assertions(annotations, &mut stack);
            }
            _ => {}
        }
    }
    out
}

/// **S007** for every malformed `quantity(...)` literal in `file`: fact values,
/// query bodies and rule bodies. `index` supplies the project `unitdef`s.
pub fn invalid_quantities(file: &OntologyFile, index: &SymbolIndex) -> Vec<Diagnostic> {
    // S007 only: unitdef errors are S053, reported by `validate`.
    let (units, _) = crate::units::build_registry_from_units(index.units());
    quantity_diags_for(file, &units)
}

pub(super) fn quantity_diags_for(file: &OntologyFile, units: &UnitRegistry) -> Vec<Diagnostic> {
    let mut lits = fact_literals(file);
    for decl in &file.declarations {
        match decl {
            Declaration::Query(q) => lits.extend(q.body.literals()),
            Declaration::Rule(r) => lits.extend(r.literals()),
            _ => {}
        }
    }
    lits.into_iter().filter_map(|l| invalid_quantity(l, units)).collect()
}

/// **S053**: a `unitdef` that never resolves. `unit_errors` are package-wide
/// (`index.units()`); only those declared in `file` are reported, so a
/// multi-file package shows each once.
// ponytail: ownership is matched by (name, span) because the index stores
// clones. Two files declaring the same name at the same line/column, one broken
// and one fine, would both show the error. Upgrade path: pass the file path to
// `validate` and add `SymbolIndex::units_of(path)`.
pub(super) fn check_unitdefs(
    file: &OntologyFile,
    unit_errors: &[crate::units::UnitDefError],
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    let own: Vec<_> = crate::units::unit_defs(file).map(|u| (u.name.get().as_str(), u.span.or(u.name.span))).collect();
    for e in unit_errors.iter().filter(|e| own.contains(&(e.name.as_str(), e.span))) {
        let mut b = DiagnosticBuilder::error(DiagnosticCode::INVALID_UNITDEF, e.to_string())
            .span_opt(e.span.map(Into::into));
        if let crate::units::UnitDefErrorKind::Unit(dolfin_units::UnitError::UnknownUnit(r)) = &e.kind {
            if let Some(s) = suggest_unit(r, units) {
                b = b.help(did_you_mean(&s));
            }
        }
        diags.push(b.build());
    }
}

/// The one S007 builder: facts, queries and rules share it.
fn invalid_quantity(lit: &Literal, units: &UnitRegistry) -> Option<Diagnostic> {
    let Literal::Quantity { content, span, .. } = lit else { return None };
    let err = dolfin_units::parse_quantity_with(content, units).err()?;
    let hint = match &err {
        dolfin_units::UnitError::UnknownUnit(tok) => suggest_unit(tok, units),
        _ => None,
    };
    let mut b = DiagnosticBuilder::error(
        DiagnosticCode::INVALID_QUANTITY,
        format!("invalid quantity literal: {err}"),
    )
    .span_opt(span.map(Into::into));
    if let Some(s) = hint {
        b = b.help(did_you_mean(&s));
    }
    Some(b.build())
}

/// Closest known unit for an unknown token: first a split into two known
/// units joined by `.` (`kWh` → `kW.h`), else the nearest registered token by
/// edit distance (ties broken alphabetically).
// ponytail: first split wins (`kmh` -> `km.h`); rank against `/` forms if that proves wrong.
// Not `fuzzy_ranked`: nucleo ignores case (`mW` vs `MW`)
// and subsequence-matches most prefixed units on short tokens.
fn suggest_unit(tok: &str, units: &UnitRegistry) -> Option<String> {
    let split = tok.char_indices().skip(1).map(|(i, _)| tok.split_at(i)).find(|(a, b)| {
        units.resolve(a).is_ok() && units.resolve(b).is_ok()
    });
    if let Some((a, b)) = split {
        return Some(format!("{a}.{b}"));
    }
    let max = fuzzy_max_distance(tok.chars().count());
    let builtins = dolfin_units::unit_names();
    builtins
        .iter()
        .map(String::as_str)
        .chain(units.user_tokens())
        .map(|n| (edit_distance(tok, n), n))
        .filter(|(d, _)| *d <= max)
        .min()
        .map(|(_, n)| n.to_string())
}

fn push_assertions<'a>(assertions: &'a [FactAssertion], stack: &mut Vec<&'a FactValue>) {
    for a in assertions {
        match a {
            FactAssertion::Property { values, .. } => stack.extend(values.iter().flat_map(FactValue::members)),
            FactAssertion::Inverse { value, .. } => stack.push(value),
            FactAssertion::TypeHint { .. } => {}
        }
    }
}
