//! Semantic validation.
//!
//! Produces [`dolfin_diagnostic::Diagnostic`]s for structural problems:
//!
//! - **S001** Unresolved type reference
//! - **S002** Duplicate declaration name within the same file
//! - **S003** Circular inheritance (a concept that is its own ancestor through `sub`)
//! - **S004** Unknown property reference in a query, rule, or fact
//! - **S006** Unbound variable in a rule `then` block (not bound by `match`)
//! - **S008** Dimension mismatch: error on a fact value, warning on a query
//!   comparison (which can only match nothing)
//! - **S009** Bare fact value that is not a fact, enum member or concept (of
//!   the package, or one enum member of a direct import; several: ambiguous)
//! - **S010** Fact missing a required field (`one`, `some`, `exactly n`, `at least n`, or no
//!   keyword: bare `has`)
//! - **S030** `symmetric` / `transitive` axiom while the `reasoning` line leaves OWL off
//! - **S031** Rule that only restates a `symmetric` / `transitive` / `inverse of`
//!   axiom (warning + delete fix; hint to enable OWL when OWL is off)
//! - **S033** `inverse of` pair where both properties have `has` annotation lines
//! - **S034** `transitive` on a reified property (`has` lines / `via`): error if a
//!   required annotation (own or inherited), else warning
//! - **S035** `reflexive` on a reified property with a required annotation
//! - **S036** `symmetric` property whose domain and range cardinalities differ (warning)
//! - **S037** `p sub q` where p's domain or range is not q's or narrower (classes: equal or
//!   subclass; datatypes: equal)
//! - **S038** Annotated fact edge `p x [q v]`, or pattern bracket `?s p ?o [q ?v]` in a
//!   query / rule `match:`, that does not fit reified property `p`
//! - **S039** `symmetric` reified property whose domain and range differ (warning)
//! - **S041** (Agrafe, splash-web `validation::EQUIV_DIAG_CODE`) asserted `C` fails a part of its `equivalent to`
//! - **S042** `equivalent to` that gets no generated rule or validation (warning)
//! - **S043** (info, in `types.rs`) `with p: OP v` left out of the OWL output: a quantity value or `!=`
//! - **S044** (info) property `equivalent to <path>` other than `q` / `^q`: only path ⇒ p is
//!   inferred (plus a no-self-loop note for a top-level `q*` without a self-loop domain)
//! - **S049** Fact typed with a concept that can have no instance (concept side in `types.rs`)
//! - **S053** `unitdef` whose reference never resolves (unknown / calendar unit, broken reference, cycle)

use std::collections::{HashMap, HashSet};


use dolfin_units::UnitRegistry;
use dolfin_diagnostic::{did_you_mean, edit_distance, fuzzy_max_distance, fuzzy_ranked, Diagnostic, DiagnosticBuilder, DiagnosticCode, FixSuggestion};
use rowl::{
    Constraint, ConstraintBlock, Declaration, Expr, FactAssertion, FactValue,
    Literal, Object, OntologyFile, Pattern, PropertyPattern, QualifiedName, QueryArg, QueryClause,
    Subject, ThenItem,
};

use crate::{declare_fix::{self, Asserted}, index::{SymbolIndex, SymbolKind}, resolve::ResolvedFile};

// ── Validation entry point ────────────────────────────────────────────────────

/// Run all structural validation checks and return every diagnostic found.
pub fn validate(
    file: &OntologyFile,
    index: &SymbolIndex,
    resolved: &ResolvedFile,
) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    check_unresolved(file, resolved, &mut diags);
    check_duplicates(file, &mut diags);
    check_circular(file, &mut diags);
    check_equivalence(file, &mut diags);
    check_property_equivalence(file, &mut diags);
    // Quantities resolve against every `unitdef` in the indexed package.
    let (units, unit_errors) = crate::units::build_registry_from_units(index.units());
    check_unitdefs(file, &unit_errors, &units, &mut diags);
    validate_facts(file, index, &mut diags);
    check_owl_off(file, index, &mut diags);
    check_rule_restates_axiom(file, index, &mut diags);
    check_reified_properties(file, index, &mut diags);
    validate_mappings(file, index, &mut diags);
    validate_exports(file, index, &mut diags);
    validate_queries(file, index, &units, &mut diags);
    validate_rules(file, index, &units, &mut diags);
    check_temporals(file, &mut diags);
    diags.extend(quantity_diags_for(file, &units));
    check_dimensions(file, index, &units, &mut diags);
    diags
}

/// **S008** — a `quantity(...)` value assigned to a dimension-typed property
/// (e.g. `has weight: mass`, legacy `unit.Mass`; `duration` is T¹) must have a
/// compatible dimension (`duration(...)` counts as T¹); a bare
/// number on such a property is also an error. Properties with no known
/// dimension (an ordinary `float`, or a `TypeRef::Named` that isn't a
/// recognised dimension) are not checked here.
fn check_dimensions(
    file: &OntologyFile,
    index: &SymbolIndex,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    for decl in &file.declarations {
        if let Declaration::Fact(f) = decl {
            check_dimension_assertions(&f.assertions, index, units, diags);
        }
    }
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
                let expected = index.get(&property.last()).and_then(|s| s.dimension.as_ref());
                for v in values.iter().flat_map(FactValue::members) {
                    if let Some(expected) = expected {
                        check_dimension_value(v, &property.last(), expected, units, diags);
                    }
                    check_dimension_assertions(v.nested_assertions(), index, units, diags);
                }
            }
            FactAssertion::Inverse { property, value, .. } => {
                let expected = index.get(&property.last()).and_then(|s| s.dimension.as_ref());
                if let Some(expected) = expected {
                    check_dimension_value(value, &property.last(), expected, units, diags);
                }
                check_dimension_assertions(value.nested_assertions(), index, units, diags);
            }
            FactAssertion::TypeHint { .. } => {}
        }
    }
}

fn check_dimension_value(
    value: &FactValue,
    property_name: &str,
    expected: &dolfin_units::Dimensions,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    if let FactValue::Literal { value: lit, span } = value {
        diags.extend(dimension_mismatch(lit, *span, property_name, expected, units));
    }
}

/// The dimensions of quantity `lit` when they do not fit `expected`; `None`
/// when they do, for a malformed quantity (already S007, INVALID_QUANTITY:
/// no second diagnostic on the same literal) and for a non-quantity.
pub(crate) fn quantity_mismatch(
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
        .span_opt(span.map(Into::into))
        .build(),
    )
}

/// `Mass` for a well-known dimension, else the canonical string (`L1.M1.T-2`).
fn dimension_label(dim: &dolfin_units::Dimensions) -> String {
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
fn check_temporals(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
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
            .span_opt(span.map(Into::into))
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
                .span_opt(span.map(Into::into))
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
        if let Declaration::Fact(f) = decl {
            push_assertions(&f.assertions, &mut stack);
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

fn quantity_diags_for(file: &OntologyFile, units: &UnitRegistry) -> Vec<Diagnostic> {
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
fn check_unitdefs(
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

// ── Checks ────────────────────────────────────────────────────────────────────

fn check_unresolved(file: &OntologyFile, resolved: &ResolvedFile, diags: &mut Vec<Diagnostic>) {
    for r in resolved.unresolved() {
        // A bad alias target is reported once, on the alias line (dolfin-lsp-core
        // `alias_diagnostics`), not again at each use of the alias.
        let first = r.name.split(['.', ':']).next().unwrap_or_default();
        if file.declarations.iter().any(|d| matches!(d, Declaration::Alias(a) if a.name == first)) {
            continue;
        }
        if let Some(import) = &r.not_in_import {
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::NOT_DEFINED_BY_IMPORT,
                    format!("`{}` is not defined by import `{import}`", r.name),
                )
                .span_opt(r.source_span.map(Into::into))
                .build(),
            );
            continue;
        }
        // The "Declare concept" quick-fix is produced by the lint rule
        // `semantic/unresolved-type` (dolfin-lint), which has the package-wide
        // knowledge needed to choose the right file for a prefixed reference
        // (see `rowl::resolve_concept_file`). This pass only flags the error.
        diags.push(
            DiagnosticBuilder::error(
                DiagnosticCode::UNRESOLVED_TYPE,
                format!("type `{}` is not declared", r.name),
            )
            .span_opt(r.source_span.map(Into::into))
            .build(),
        );
    }
}

fn check_duplicates(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    let mut seen: HashMap<&str, Option<rowl::error::Span>> = HashMap::new();
    for decl in &file.declarations {
        // A mapping declares no name — `decl_name_span` yields its `package://`
        // source, and two mappings reading the same CSV under different `to:`
        // templates are perfectly legal (spec §2 allows several templates; two
        // blocks are just the multi-file spelling of that).
        // Alias clashes are checked by alias resolution (imports P1), not here.
        if !decl.defines_symbol() {
            continue;
        }
        let (name, span) = decl_name_span(decl);
        if let Some(prev_span) = seen.get(name) {
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::DUPLICATE_DECLARATION,
                    format!("duplicate declaration `{name}`"),
                )
                .span_opt(prev_span.map(Into::into))
                .build(),
            );
        } else {
            seen.insert(name, span);
        }
    }
}

/// **S042**: an `equivalent to` the rule / S041 shape generation refuses
/// ([`rowl::ConceptDef::equivalence_refusal`]), on the refused construct.
fn check_equivalence(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    use rowl::ast::Refusal;
    for c in file.concepts_as_ref() {
        let Some((refusal, span)) = c.equivalence_refusal() else { continue };
        let message = if refusal == Refusal::Several {
            "only a single `equivalent to` is turned into a rule: this one gets no rule or validation (the OWL is unchanged)".to_string()
        } else {
            format!("{refusal} in `equivalent to`: no rule or validation is generated (the OWL is unchanged)")
        };
        diags.push(
            DiagnosticBuilder::warning(DiagnosticCode::EQUIVALENT_NOT_OPERATIONAL, message)
                .span_opt(Some(span.into()))
                .build(),
        );
    }
}

/// **S044**: a property's `equivalent to <path>` other than `q` / `^q` is
/// one-way in the live store (retox): only path ⇒ p.
fn check_property_equivalence(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    use rowl::ast::{PropertyAxiom, PropertyPath};
    for p in file.properties_as_ref() {
        for a in &p.axioms {
            let PropertyAxiom::EquivalentTo { path, span } = a else { continue };
            match path {
                PropertyPath::Name { .. } => continue,
                PropertyPath::Inverse { inner, .. } if matches!(**inner, PropertyPath::Name { .. }) => continue,
                _ => {}
            }
            let name = p.name.get();
            let shown = path.render(&QualifiedName::render);
            let mut b = DiagnosticBuilder::info(
                DiagnosticCode::EQUIVALENT_PATH_ONE_WAY,
                format!("a `{name}` fact does not imply `{shown}`; only `{shown}` implies `{name}`"),
            )
            .span_opt(span.map(Into::into));
            let nullable = matches!(path, PropertyPath::ZeroOrMore { .. } | PropertyPath::ZeroOrOne { .. });
            if nullable && p.self_loop_domains().0.is_empty() {
                b = b.help(format!("no self-loop is inferred: `{name}` has no domain to loop on"));
            }
            diags.push(b.build());
        }
    }
}

fn check_circular(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    let concepts = file.concepts_as_ref();
    let full: Vec<(&str, Vec<String>)> = concepts
        .iter()
        .map(|c| {
            let ps = c
                .parents
                .iter()
                .filter_map(|p| match p {
                    rowl::TypeRef::Named { name, .. } => Some(name.full()),
                    _ => None,
                })
                .collect();
            (c.name.get().as_str(), ps)
        })
        .collect();
    let parents: HashMap<&str, Vec<&str>> = full
        .iter()
        .map(|(n, ps)| (*n, ps.iter().map(String::as_str).collect()))
        .collect();
    // ponytail: one walk per concept, O(V·(V+E)); one Tarjan SCC pass if packages get huge.
    let mut seen = HashSet::new();
    for c in concepts {
        let start = c.name.get().as_str();
        if !seen.insert(start) {
            continue; // duplicate name: S002 already
        }
        let on_cycle =
            crate::infer::reachable(start, |n| parents.get(n).map(Vec::as_slice).unwrap_or(&[]))
                .contains(start);
        if on_cycle {
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::CIRCULAR_INHERITANCE,
                    format!("concept `{start}` has circular inheritance"),
                )
                .span_opt(c.span.map(Into::into))
                .build(),
            );
        }
    }
}

// ── Fact validation ───────────────────────────────────────────────────────────

fn validate_facts(file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    // Collect all fact IDs defined in this file for forward-reference checking.
    let fact_ids: HashSet<&str> = file
        .declarations
        .iter()
        .filter_map(|d| {
            if let Declaration::Fact(f) = d {
                Some(f.id.as_str())
            } else {
                None
            }
        })
        .collect();
    let types = index.type_index();
    let entailed = Entailed::new(index);
    let empty = if fact_ids.is_empty() { Default::default() } else { types.empty_classes() };

    for decl in &file.declarations {
        let Declaration::Fact(f) = decl else { continue };
        check_required_fields(f, file, index, &types, &entailed, diags);
        check_fact_satisfiable(f, file, &types, &empty, diags);
        check_edge_annotations(f, file, &types, diags);

        // Fact types: S001 / S012 come from check_unresolved (resolve::resolve_fact).
        // TODO: the declare-concept quick fix still lives in lint
        // `semantic/unresolved-type` (+ `lint_covers`); move it into S001 later.

        // §8 — forward/unknown fact references (`:name` with no qualifier)
        // and unknown property names (S004).
        let ctx = format!("fact `{}`", f.id);
        check_fact_assertions(&f.assertions, f, &fact_ids, index, &types, file, &ctx, true, diags);
    }
}

/// **S049** — a fact typed with a concept that can have no instance (the
/// concept side is `types::check_unsatisfiable`). The type resolves as S010
/// does (default namespace): an ambiguous name is skipped.
fn check_fact_satisfiable(
    f: &rowl::ast::FactDef,
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    empty: &HashMap<crate::infer::ClassId, crate::infer::empty::Emptiness>,
    diags: &mut Vec<Diagnostic>,
) {
    for type_qn in &f.types {
        let [class] = types.classes_for(&QualifiedName::default(), file, type_qn)[..] else { continue };
        if !empty.contains_key(&class) {
            continue;
        }
        diags.push(
            DiagnosticBuilder::error(
                DiagnosticCode::UNSATISFIABLE_CONCEPT,
                format!("fact `{}` has type `{}`: {}", f.id, type_qn.full(), types.explain_empty(class, empty)),
            )
            .span_opt(type_qn.span.or(f.id_span).map(Into::into))
            .build(),
        );
    }
}

/// What the package's other lines entail about facts, for S010: every
/// fact-to-fact triple of the package, by subject and by object (property
/// last segment), and the properties a rule asserts.
struct Entailed<'a> {
    /// Fact id → properties some line asserts with that fact as subject.
    out: HashMap<&'a str, HashSet<&'a str>>,
    /// Fact id → properties some line asserts with that fact as object.
    into: HashMap<&'a str, HashSet<&'a str>>,
    rule_heads: HashSet<&'a str>,
    /// OWL rules run: an explicit `reasoning` line with `owl`, or no line.
    /// Without a line, `effective_reasoning` turns OWL on as soon as a
    /// property of the package is symmetric, so a symmetric `p` (from the
    /// package-wide type index) always runs under OWL then.
    owl: bool,
}

impl<'a> Entailed<'a> {
    fn new(index: &'a SymbolIndex) -> Self {
        let (mut out, mut into) = (HashMap::<_, HashSet<_>>::new(), HashMap::<_, HashSet<_>>::new());
        for l in index.fact_links() {
            out.entry(l.subject.as_str()).or_default().insert(l.property.as_str());
            into.entry(l.object.as_str()).or_default().insert(l.property.as_str());
        }
        Entailed {
            out,
            into,
            rule_heads: index.rule_head_props().collect(),
            owl: index.reasoning().is_none_or(|r| r.owl),
        }
    }
}

/// Last name segment of a property, as S010 compares them.
fn prop_last(types: &crate::infer::TypeIndex, p: crate::infer::PropId) -> &str {
    types.prop_last_name(p)
}

/// **S010** — every field whose merged cardinality (own + inherited, see
/// [`crate::infer::TypeIndex`]) has a minimum above zero (`one`, `some`,
/// `exactly n`, `at least n≥1`, or a bare `has`: no keyword is `1..*`;
/// `optional` / `any` / `set of` are `0..*`) must be set on the fact. A type that does not resolve to exactly one concept is skipped (S001
/// reports unknown ones). A field `p` is set on fact `F` by:
/// - `F`'s own `p value` line;
/// - an `is p of F` line in another fact;
/// - `q F` in any fact, or `is q of x` in `F`, where `q` is `inverse of` `p`
///   (or `p` of `q`): inverses are always inferred;
/// - `p F` in another fact when `p` is `symmetric` and OWL reasoning runs;
/// - a `with p: = X` of `F`'s concept or of an ancestor (inferred, OWL hasValue).
///
/// A field some rule asserts in its `then:` (itself or an inverse) is never
/// reported: whether the rule fires is not known statically.
///
/// A field declared bare (no keyword) in a project file gets the fix
/// "Add `any` (field may be absent)" ([`declare_fix::add_any_fix`]).
fn check_required_fields(
    f: &rowl::ast::FactDef,
    file: &OntologyFile,
    index: &SymbolIndex,
    types: &crate::infer::TypeIndex,
    entailed: &Entailed,
    diags: &mut Vec<Diagnostic>,
) {
    let mut set: HashSet<&str> = HashSet::new();
    let own: Vec<String> = f
        .assertions
        .iter()
        .filter_map(|a| match a {
            FactAssertion::Property { property, .. } => Some(property.last()),
            _ => None,
        })
        .collect();
    set.extend(own.iter().map(String::as_str));
    // `is p of F` elsewhere: `F p x`.
    set.extend(entailed.out.get(f.id.as_str()).into_iter().flatten().copied());
    let into = entailed.into.get(f.id.as_str());
    let points_at_f = |p: &str| into.is_some_and(|ps| ps.contains(p));
    // Field name → first fact type requiring it, sorted for stable output.
    let mut missing: std::collections::BTreeMap<String, (String, crate::infer::ClassId)> = Default::default();
    let ns = QualifiedName::default();
    for type_qn in &f.types {
        let [class] = types.classes_for(&ns, file, type_qn)[..] else { continue };
        for &p in types.applicable_props(class) {
            if types.constraint(class, p).is_none_or(|k| k.min == 0) {
                continue;
            }
            let name = prop_last(types, p);
            let mut inverses = types.inverses(p).map(|q| prop_last(types, q));
            let is_set = set.contains(name)
                || types.implied_value(class, name)
                || entailed.rule_heads.contains(name)
                || inverses.any(|q| points_at_f(q) || entailed.rule_heads.contains(q))
                || (entailed.owl && types.is_symmetric(p) && points_at_f(name));
            if !is_set {
                missing.entry(name.to_owned()).or_insert_with(|| (type_qn.full(), class));
            }
        }
    }
    for (field, (ty, class)) in missing {
        let mut b = DiagnosticBuilder::error(
            DiagnosticCode::MISSING_REQUIRED_VALUE,
            format!("missing required field `{field}` in fact `{}` (type `{ty}`)", f.id),
        )
        .span_opt(f.id_span.or(f.span).map(Into::into));
        if let Some(fix) = declare_fix::add_any_fix(&field, class, types, file, index) {
            b = b.fix(fix);
        }
        diags.push(b.build());
    }
}

/// **S030** — a `symmetric` / `transitive` axiom while the package's
/// `reasoning` line leaves `owl` off: its links are never inferred. An absent
/// line is automatic (OWL turns on by itself), so it never warns.
fn check_owl_off(file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    if index.reasoning().is_none_or(|r| r.owl) {
        return;
    }
    let mut axioms: Vec<(&str, &[rowl::PropertyAxiom])> = Vec::new();
    for decl in &file.declarations {
        match decl {
            Declaration::Concept(c) => {
                axioms.extend(c.has_declarations.iter().map(|h| (h.name.as_str(), &h.axioms[..])));
            }
            Declaration::Property(p) => axioms.push((p.name.get().as_str(), &p.axioms[..])),
            _ => {}
        }
    }
    for (name, axs) in axioms {
        for a in axs {
            let (kind, what) = match a {
                rowl::PropertyAxiom::Symmetric { .. } => ("symmetric", "inverse links"),
                rowl::PropertyAxiom::Transitive { .. } => ("transitive", "chained links"),
                _ => continue,
            };
            diags.push(
                DiagnosticBuilder::warning(
                    DiagnosticCode::OWL_REASONING_OFF,
                    format!("`{name}` is {kind} but OWL reasoning is off: {what} won't be inferred"),
                )
                .help("add `owl` to the `reasoning` line of package.dlf")
                .span_opt(a.span().map(Into::into))
                .build(),
            );
        }
    }
}

/// **S033–S036, S039** — static checks on reified properties (`has` lines / `via`);
/// S036 applies to every symmetric property. **S037** — `p sub q` where p's
/// domain or range is not q's or narrower, on every property and concept field.
fn check_reified_properties(file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    use rowl::PropertyAxiom;
    let props: Vec<&rowl::PropertyDef> =
        file.declarations.iter().filter_map(|d| if let Declaration::Property(p) = d { Some(p) } else { None }).collect();
    let has_sub = |axs: &[PropertyAxiom]| axs.iter().any(|a| matches!(a, PropertyAxiom::Sub { .. }));
    let sites = sub_sites(file);
    if props.iter().all(|p| p.axioms.is_empty()) && !sites.iter().any(|s| has_sub(s.axioms)) {
        return;
    }
    let types = index.type_index();
    let ns = QualifiedName::default(); // as check_rule_restates_axiom
    // (full name, reified info) of every property `q` may name.
    let reified = |q: &QualifiedName| -> Vec<(String, crate::infer::Reified)> {
        types
            .props_for(&ns, file, q)
            .into_iter()
            .filter_map(|id| types.reified(id).map(|r| (types.prop_name(id).to_owned(), r.clone())))
            .collect()
    };
    // The link owner (see `TypeIndex::link_owner`) of property `name` declared here.
    let link_owner = |name: &str| {
        types.props_for(&ns, file, &QualifiedName::from_single(name.to_owned())).into_iter().find_map(|id| types.link_owner(id))
    };
    let error = |code, msg: String, help: &str, a: &PropertyAxiom| {
        DiagnosticBuilder::error(code, msg).help(help).span_opt(a.span().map(Into::into)).build()
    };
    // Why `p` (link owner `owner`) needs annotation `q` from `origin`; shared by S034 / S035.
    let required_what = |p: &rowl::PropertyDef, owner: crate::infer::PropId, origin: crate::infer::PropId, q: &str| {
        if origin == owner && p.is_reified() {
            format!("its annotation `{q}` is required")
        } else {
            format!("it inherits required annotation `{q}` from `{}`", types.prop_name(origin))
        }
    };

    for site in sites {
        check_sub_sides(&site, file, &types, &ns, &error, diags);
    }

    for p in props {
        let name = p.name.get();
        for a in &p.axioms {
            match a {
                PropertyAxiom::InverseOf { property, .. } if !p.has.is_empty() => {
                    if let Some((q, _)) = reified(property).into_iter().find(|(_, r)| r.has_lines) {
                        diags.push(error(
                            DiagnosticCode::INVERSE_BOTH_ANNOTATED,
                            format!("`{name}` and `{q}` both declare `has` annotations: an `inverse of` pair shares one link"),
                            "declare the annotations on one side only",
                            a,
                        ));
                    }
                }
                // Both gated on the link `p`'s edges have: its own, or the
                // reified property it is `inverse of` (`link_owner`). A plain
                // `p sub r` has no own link here, so S034/S035 stay silent for
                // it; inherited required annotations on implied edges are an
                // open follow-up (see clarification.md).
                PropertyAxiom::Transitive { .. } => {
                    let Some(owner) = link_owner(name) else { continue };
                    let why = if p.is_reified() {
                        "reified (`has` lines / `via`)".to_owned()
                    } else {
                        format!("the inverse of reified `{}` (they share one link)", types.prop_name(owner))
                    };
                    // A required annotation (own, `sub`, `inverse of`) makes chained
                    // links invalid: error. All optional: chained links are merely bare.
                    let d = if let Some((origin, h)) = types.effective_required(owner) {
                        let q = &h.name;
                        let what = required_what(p, owner, origin, q);
                        error(
                            DiagnosticCode::REIFIED_TRANSITIVE,
                            format!("`{name}` is {why} and `transitive`, and {what}: chaining would invent links without `{q}`"),
                            "drop `transitive`, make the annotation `optional`, or write a rule that builds the chained links with their annotations",
                            a,
                        )
                    } else {
                        let via_note = match &p.via {
                            Some(l) if p.has.is_empty() => {
                                format!(" (`via {l}` carries no annotations, but chained links still get no `{l}` link record)")
                            }
                            _ => String::new(),
                        };
                        DiagnosticBuilder::warning(DiagnosticCode::REIFIED_TRANSITIVE, format!("`{name}` is {why} and `transitive`{via_note}"))
                            .help("chained links get no annotations; fine here since all are optional. Drop `transitive` if annotations matter, or write a rule that fills them")
                            .span_opt(a.span().map(Into::into))
                            .build()
                    };
                    diags.push(d);
                }
                PropertyAxiom::Reflexive { .. } => {
                    let Some(owner) = link_owner(name) else { continue };
                    let Some((origin, h)) = types.effective_required(owner) else { continue };
                    let q = &h.name;
                    let what = required_what(p, owner, origin, q);
                    diags.push(error(
                        DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED,
                        format!("`{name}` is reflexive but {what}: the implied `x {name} x` links would have no `{q}`"),
                        "make the annotation `optional` or `any`, or drop `reflexive`",
                        a,
                    ));
                }
                PropertyAxiom::Symmetric { .. } => {
                    let (d, r) = (p.domains().next().map(ToString::to_string), p.ranges().next().map(ToString::to_string));
                    if p.is_reified() && d != r {
                        let show = |t: Option<String>| t.unwrap_or_else(|| "none".to_owned());
                        diags.push(
                            DiagnosticBuilder::warning(
                                DiagnosticCode::SYMMETRIC_SIDES_MISMATCH,
                                format!("`{name}` is symmetric and reified but its domain (`{}`) differs from its range (`{}`)", show(d), show(r)),
                            )
                            .help("a symmetric link's source / target order means nothing: give both sides the same type")
                            .span_opt(a.span().map(Into::into))
                            .build(),
                        );
                    }
                    let (dc, rc) = (p.domain_cardinality.as_ref(), p.range_cardinality.as_ref());
                    if crate::infer::side_bounds(dc) != crate::infer::side_bounds(rc) {
                        let show = |c: Option<&rowl::Cardinality>| c.map_or_else(|| "none".to_owned(), |c| c.to_string());
                        diags.push(
                            DiagnosticBuilder::warning(
                                DiagnosticCode::SYMMETRIC_CARDINALITY_MISMATCH,
                                format!(
                                    "`{name}` is symmetric but its domain cardinality (`{}`) differs from its range cardinality (`{}`)",
                                    show(dc),
                                    show(rc)
                                ),
                            )
                            .help("a symmetric link counts the same both ways: give both sides the same cardinality")
                            .span_opt(a.span().map(Into::into))
                            .build(),
                        );
                    }
                }
                _ => {}
            }
        }
    }
}

/// One site that can carry `sub`, with the sides S037 compares.
struct SubSite<'a> {
    name: &'a str,
    axioms: &'a [rowl::PropertyAxiom],
    /// Property sites: written domain. Concept-field sites: `None`.
    domain: Option<&'a rowl::TypeRef>,
    /// Concept-field sites: the owning concept (the domain). Property sites: `None`.
    owner_concept: Option<&'a str>,
    range: Option<&'a rowl::TypeRef>,
}

/// Every [`SubSite`]: standalone properties and concept fields. Annotation
/// bodies carry no `sub` site: an annotation's subject is the link node,
/// which has no class, and infer never records an annotation body's `sub`:
/// nothing to compare.
fn sub_sites(file: &OntologyFile) -> Vec<SubSite<'_>> {
    let mut out = Vec::new();
    for decl in &file.declarations {
        match decl {
            // Same `.next()` as infer's pass 2.
            Declaration::Property(p) => out.push(SubSite {
                name: p.name.get().as_str(),
                axioms: &p.axioms,
                domain: p.domains().next(),
                owner_concept: None,
                range: p.ranges().next(),
            }),
            Declaration::Concept(c) => out.extend(c.has_declarations.iter().map(|h| SubSite {
                name: h.name.as_str(),
                axioms: &h.axioms,
                domain: None,
                owner_concept: Some(c.name.get().as_str()),
                range: Some(&h.type_ref),
            })),
            _ => {}
        }
    }
    out
}

/// **S037** on the `sub q` axioms of one site: `p`'s written domain and range
/// against `q`'s declared ones (see [`side_within`]). One error per axiom.
fn check_sub_sides(
    site: &SubSite,
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    ns: &QualifiedName,
    error: &dyn Fn(DiagnosticCode, String, &str, &rowl::PropertyAxiom) -> Diagnostic,
    diags: &mut Vec<Diagnostic>,
) {
    use crate::infer::ValueType;
    // A written side as value types. `None`: cannot judge (unresolved, or an
    // intersection / `not` / restriction infer only approximates), skip it.
    // `Some(vec![])`: no side written, unconstrained.
    let written = |t: Option<&rowl::TypeRef>| -> Option<Vec<ValueType>> {
        let Some(t) = t else { return Some(Vec::new()) };
        let vs = if exact_type(t) { types.values_for(ns, file, t) } else { Vec::new() };
        (!vs.is_empty()).then_some(vs)
    };
    let domain = match site.owner_concept {
        Some(c) => {
            let ids = types.classes_for(ns, file, &QualifiedName::from_single(c.to_owned()));
            (!ids.is_empty()).then(|| ids.into_iter().map(ValueType::Class).collect())
        }
        None => written(site.domain),
    };
    let range = written(site.range);
    let show = |vs: &[ValueType]| -> String {
        if vs.is_empty() {
            return "none".to_owned();
        }
        vs.iter()
            .map(|v| match v {
                ValueType::Class(c) => types.display_name(*c),
                ValueType::Primitive(k) => k.to_string(),
                ValueType::Quantity(q) => (*q).to_owned(),
            })
            .collect::<Vec<_>>()
            .join(" or ")
    };
    for a in site.axioms {
        let rowl::PropertyAxiom::Sub { property, .. } = a else { continue };
        // Unresolved: S004's job, no false positive.
        let qs = types.props_for(ns, file, property);
        // The failing sides of `p` against candidate `q`: (side, p's types, q's types).
        let failing = |q: crate::infer::PropId| {
            let q_domain: Vec<ValueType> = types.domain(q).iter().copied().map(ValueType::Class).collect();
            let q_range = types.range(q).to_vec();
            [("domain", &domain, q_domain), ("range", &range, q_range)]
                .into_iter()
                .filter_map(|(side, p, q)| p.as_ref().filter(|p| !side_within(types, p, &q)).map(|p| (side, p.clone(), q)))
                .collect::<Vec<_>>()
        };
        // Ambiguous parent: benefit of the doubt (any candidate that fits
        // clears it); the ambiguity itself is reported elsewhere.
        let mut checked: Vec<_> = qs.iter().map(|&q| (q, failing(q))).collect();
        if checked.is_empty() || checked.iter().any(|(_, f)| f.is_empty()) {
            continue;
        }
        checked.sort_by_key(|(q, _)| types.prop_name(*q));
        let (q, fails) = &checked[0];
        let parts: Vec<String> = fails
            .iter()
            .map(|(side, pt, qt)| format!("its {side} `{}` is not `{}` or narrower", show(pt), show(qt)))
            .collect();
        diags.push(error(
            DiagnosticCode::SUB_DOMAIN_RANGE,
            format!("`{}` is a sub-property of `{}`, but {}", site.name, types.prop_name(*q), parts.join(", and ")),
            "a sub-property narrows both sides: use the parent's type or a subclass of it (datatypes must be equal), or drop the `sub`",
            a,
        ));
    }
}

/// Whether infer resolves `t` exactly: a name, a datatype, or a union of
/// those. Intersections, `not` and restrictions are only approximated.
fn exact_type(t: &rowl::TypeRef) -> bool {
    use rowl::TypeRef;
    match t {
        TypeRef::Named { .. } | TypeRef::Primitive { .. } => true,
        TypeRef::Union { members, .. } => members.iter().all(exact_type),
        TypeRef::Intersection { .. } | TypeRef::Complement { .. } | TypeRef::Restriction { .. } => false,
    }
}

/// S037 rule for one side: `p` (the sub-property's types) is `q`'s or narrower.
/// - `q` empty (absent, unresolved, or a top class like `owl:Thing`, which
///   is never registered as a class): always satisfied.
/// - `p` empty but `q` not: `p` is wider.
/// - else every `p` member equals, or is a subclass of, some `q` member.
///   Quantities compare case-insensitively; datatypes are equal only (no
///   hierarchy); a class never fits a datatype.
fn side_within(types: &crate::infer::TypeIndex, p: &[crate::infer::ValueType], q: &[crate::infer::ValueType]) -> bool {
    use crate::infer::ValueType;
    q.is_empty()
        || (!p.is_empty()
            && p.iter().all(|t| {
                q.iter().any(|u| match (t, u) {
                    (ValueType::Class(a), ValueType::Class(b)) => a == b || types.superclasses(*a).contains(b),
                    (ValueType::Quantity(a), ValueType::Quantity(b)) => a.eq_ignore_ascii_case(b),
                    (a, b) => a == b,
                })
            }))
}

/// **S031** — a rule whose whole body is one of
/// - `?a p ?b` ⇒ `?b p ?a` with `p` symmetric,
/// - `?a p ?b`, `?b p ?c` ⇒ `?a p ?c` with `p` transitive,
/// - `?a p ?b` ⇒ `?b q ?a` with `q` `inverse of` `p` (either side),
///
/// variables renamed freely, nothing else in `match` or `then`. The reasoning
/// already entails it: a warning with a fix deleting the rule. With OWL off
/// (explicit `reasoning` line without `owl`) the first two are not entailed:
/// a hint to enable OWL instead, no fix. Inverses are always inferred.
fn check_rule_restates_axiom(file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    let rules: Vec<_> = file
        .declarations
        .iter()
        .filter_map(|d| if let Declaration::Rule(r) = d { Some(r) } else { None })
        .collect();
    if rules.is_empty() {
        return;
    }
    let types = index.type_index();
    let owl = index.reasoning().is_none_or(|r| r.owl);
    let ns = QualifiedName::default();
    // A variable-to-variable triple whose property resolves to one property.
    let triple = |s, p, o| var_triple(&types, &ns, file, s, p, o);
    for r in rules {
        let [ThenItem::AssertionTriple { assertion: h, .. }] = &r.then_block.items[..] else { continue };
        let Some((hs, hp, ho)) = triple(&h.subject, &h.property, &h.object) else { continue };
        let body: Option<Vec<_>> = r
            .match_block
            .patterns
            .iter()
            .map(|p| match p {
                Pattern::Triple { subject, property, object, .. } => triple(subject, property, object),
                _ => None,
            })
            .collect();
        let name = |p| prop_last(&types, p);
        let found = match body.as_deref() {
            Some(&[(a, p, b)]) if a != b && (hs, ho) == (b, a) => {
                if hp == p && types.is_symmetric(p) {
                    Some((format!("`{}` is declared symmetric", name(p)), false))
                } else if types.inverses(p).any(|q| q == hp) {
                    Some((format!("`{}` is declared inverse of `{}`", name(hp), name(p)), true))
                } else {
                    None
                }
            }
            Some(&[m1, m2]) if m1.1 == hp && m2.1 == hp && types.is_transitive(hp) => {
                let chain = |(a, _, b): (&str, _, &str), (b2, _, c): (&str, _, &str)| {
                    b == b2 && a != b && b != c && a != c && (hs, ho) == (a, c)
                };
                (chain(m1, m2) || chain(m2, m1))
                    .then(|| (format!("`{}` is declared transitive", name(hp)), false))
            }
            _ => None,
        };
        let Some((why, always)) = found else { continue };
        // The rule span runs to the next declaration: its trailing newline
        // and blank lines go with it.
        let span = r.span.map(dolfin_diagnostic::Span::from);
        if !always && !owl {
            diags.push(
                DiagnosticBuilder::hint(
                    DiagnosticCode::RULE_RESTATES_AXIOM,
                    format!("enable OWL reasoning instead of rule `{}`: {why}", r.name),
                )
                .help("add `owl` to the `reasoning` line of package.dlf")
                .span_opt(span)
                .build(),
            );
            continue;
        }
        let mut b = DiagnosticBuilder::warning(
            DiagnosticCode::RULE_RESTATES_AXIOM,
            format!("rule `{}` is redundant: {why}", r.name),
        )
        .span_opt(span);
        if let Some(span) = span {
            b = b.fix(FixSuggestion::single(format!("Delete rule `{}`", r.name), span, ""));
        }
        diags.push(b.build());
    }
}

fn var_triple<'a>(
    types: &crate::infer::TypeIndex,
    ns: &QualifiedName,
    file: &OntologyFile,
    s: &'a Subject,
    p: &QualifiedName,
    o: &'a Object,
) -> Option<(&'a str, crate::infer::PropId, &'a str)> {
    let (Subject::Variable { name: s, .. }, Object::Variable { name: o, .. }) = (s, o) else { return None };
    match types.props_for(ns, file, p)[..] {
        [p] => Some((s.as_str(), p, o.as_str())),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_fact_assertions(
    assertions: &[FactAssertion],
    fact: &rowl::ast::FactDef,
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    types: &crate::infer::TypeIndex,
    file: &OntologyFile,
    ctx: &str,
    top_level: bool,
    diags: &mut Vec<Diagnostic>,
) {
    for assertion in assertions {
        match assertion {
            FactAssertion::Property { property, values, span } => {
                let unknown = check_property_qname(property, index, file, ctx, diags);
                if top_level && unknown.is_some() {
                    // Every value the fact gives this property: one field type fits all.
                    let all: Vec<&FactValue> = assertions
                        .iter()
                        .filter_map(|a| match a {
                            FactAssertion::Property { property: p, values, .. } if p.parts == property.parts => Some(values),
                            _ => None,
                        })
                        .flatten()
                        .collect();
                    let fix = declare_fix::declare_property_fix(property, fact, Asserted::Values(&all), file, index);
                    attach_declare_fix(diags, unknown, fix);
                }
                check_list_shape(property, values, *span, file, types, diags);
                // The range of a direct import's property picks the enum of a bare member.
                let range = crate::resolve::imported_property_iri(property, file, index)
                    .map_or(&[][..], |iri| rowl::package::imported_range(&iri, index.imported_ontologies()));
                for v in values {
                    if !top_level {
                        nested_edge_error(v, diags);
                    }
                    check_fact_value_ref(v, range, fact, known_ids, index, types, file, ctx, diags);
                }
            }
            FactAssertion::Inverse { property, value, .. } => {
                let unknown = check_property_qname(property, index, file, ctx, diags);
                if top_level && unknown.is_some() {
                    let fix = declare_fix::declare_property_fix(property, fact, Asserted::InverseOf(value), file, index);
                    attach_declare_fix(diags, unknown, fix);
                }
                if let FactValue::List { span, .. } = value {
                    let p = property.last();
                    diags.push(list_value_error(format!("`is {p} of` takes one fact, not a `list(...)`"), *span));
                }
                nested_edge_error(value, diags);
                check_fact_value_ref(value, &[], fact, known_ids, index, types, file, ctx, diags);
            }
            FactAssertion::TypeHint { .. } => {}
        }
    }
}

/// Put the "Declare property" fix on the S004 at `unknown`. `Diagnostic.fix`
/// holds one fix: when the S004 already carries "Replace with …", the declare
/// fix rides a companion hint on the same span. New pattern (no other check
/// emits such a hint); it shows as a second S004 row in `radeau check` and
/// MCP `get_problems`.
/// Batch application: Agrafe's Problems-panel "Fix all" skips this companion
/// hint (it is an alternative to the S004's own fix; see `fixes_of` in
/// splash-web problems_panel.rs) and applies it only from its own row button.
/// `radeau check --fix` never applies dolfin-analysis fixes. Two facts with the
/// same unknown property get byte-identical declare edits; the panel's
/// `non_overlapping_edits` keeps one copy.
fn attach_declare_fix(diags: &mut Vec<Diagnostic>, unknown: Option<usize>, fix: Option<FixSuggestion>) {
    let (Some(i), Some(fix)) = (unknown, fix) else { return };
    if diags[i].fix.is_none() {
        diags[i].fix = Some(fix);
        return;
    }
    let hint = DiagnosticBuilder::hint(DiagnosticCode::UNKNOWN_PROPERTY, fix.description.clone())
        .span_opt(diags[i].span)
        .fix(fix)
        .build();
    diags.push(hint);
}

#[allow(clippy::too_many_arguments)]
fn check_fact_value_ref(
    value: &FactValue,
    range: &[String],
    fact: &rowl::ast::FactDef,
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    types: &crate::infer::TypeIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match value {
        // `:Name` is the package-default prefix, as in Turtle. `package.dlf`
        // only holds the manifest, so no fact is declared there: `:Name` is
        // unresolved, and most likely a slip for the bare `Name`.
        FactValue::Reference { qualifier: None, name, span } => {
            let help = if known_ids.contains(name.as_str()) {
                format!("write `{name}` for the fact `{name}` of this file")
            } else {
                format!("write `{name}` for a fact of this package")
            };
            diags.push(
                DiagnosticBuilder::warning(
                    DiagnosticCode::UNRESOLVED_REFERENCE,
                    format!(
                        "`:{name}` in fact `{}` points at the package namespace, where `{name}` is not declared",
                        fact.id
                    ),
                )
                .help(help)
                .span_opt(span.map(Into::into))
                .build(),
            );
        }
        FactValue::Block { assertions, .. } => {
            // Nested block: its owning concept is not the fact's, no declare fix.
            check_fact_assertions(assertions, fact, known_ids, index, types, file, ctx, false, diags);
        }
        FactValue::List { items, .. } => {
            for i in items {
                nested_edge_error(i, diags);
                check_fact_value_ref(i, range, fact, known_ids, index, types, file, ctx, diags);
            }
        }
        // Annotation names are checked by `check_edge_annotations` (no S004
        // on top of its error); their values like any value.
        FactValue::Annotated { target, annotations, .. } => {
            check_fact_value_ref(target, range, fact, known_ids, index, types, file, ctx, diags);
            for v in annotations.iter().flat_map(|a| match a {
                FactAssertion::Property { values, .. } => values.as_slice(),
                FactAssertion::Inverse { value, .. } => std::slice::from_ref(value),
                FactAssertion::TypeHint { .. } => &[],
            }) {
                nested_edge_error(v, diags);
                check_fact_value_ref(v, &[], fact, known_ids, index, types, file, ctx, diags);
            }
        }
        // A bare name is a fact, an enum member or a concept, from any file of
        // the package, else the one enum member of that name of the direct
        // imports (`range` picks the enum first; clarification.md, "Enum
        // members of direct imports"). ponytail: qualified names (`a.b.x`)
        // are not checked yet.
        FactValue::Named { name, span } if name.parts.len() == 1 => {
            let known = index.get(&name.last()).is_some_and(|s| {
                matches!(
                    s.kind,
                    SymbolKind::FactInstance | SymbolKind::Individual { .. } | SymbolKind::Concept
                )
            });
            if known {
                return;
            }
            let short = name.last();
            let message = match rowl::package::imported_variants(&short, range, index.imported_ontologies())[..] {
                [_] => return,
                [] => format!("`{short}` in {ctx} is not a fact, enum member or concept of this package"),
                ref several => format!(
                    "ambiguous enum member `{short}` in {ctx}: declared by several imports; write it qualified, \
                     through the prefix of one import: {}",
                    import_choices(several)
                ),
            };
            diags.push(
                DiagnosticBuilder::error(DiagnosticCode::UNRESOLVED_REFERENCE, message)
                    .span_opt(span.map(Into::into))
                    .build(),
            );
        }
        _ => {}
    }
}

/// The candidates of an ambiguous imported name, for a diagnostic: each
/// "`{iri}` ({import iri})", sorted, joined with ", ".
fn import_choices(several: &[(&rowl::ImportedOntology, &str)]) -> String {
    let mut from: Vec<String> = several.iter().map(|(imp, iri)| format!("`{iri}` ({})", imp.iri)).collect();
    from.sort();
    from.join(", ")
}

/// S032: one assertion's values against its field's collection (spec:
/// clarification.md, "Fact values for list of T fields"). Inspects only this
/// assertion; `check_fact_value_ref` does the walk.
fn check_list_shape(
    property: &QualifiedName,
    values: &[FactValue],
    span: Option<rowl::error::Span>,
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    let props = types.props_for(&QualifiedName::default(), file, property);
    // Unknown property: S004 reports it. Ambiguous collections: say nothing.
    let Some(&first) = props.first() else { return };
    let coll = types.collection(first);
    if props.iter().any(|&p| types.collection(p) != coll) {
        return;
    }
    let p = property.last();
    let check_literal = |v: &FactValue, diags: &mut Vec<Diagnostic>| {
        if let FactValue::Literal { value, span } = v {
            if props.iter().any(|&q| !types.literal_fits(q, value)) {
                diags.push(list_value_error(format!("a member of `{p}` does not fit its element type"), *span));
            }
        }
    };
    match coll {
        Some(rowl::Collection::List) => match values {
            [FactValue::List { items, .. }] => {
                for i in items {
                    if let FactValue::List { span, .. } = i {
                        diags.push(list_value_error(format!("a member of `{p}` cannot be a `list(...)`"), *span));
                    }
                    check_literal(i, diags);
                }
            }
            _ => diags.push(list_value_error(
                format!("`{p}` is a `list of` field: it expects one `list(...)` value"),
                span,
            )),
        },
        _ => {
            for v in values {
                if let FactValue::List { span, .. } = v {
                    diags.push(list_value_error(
                        format!("`{p}` is not a `list of` field: write its values as `{p} a, b`"),
                        *span,
                    ));
                } else if coll == Some(rowl::Collection::Set) {
                    check_literal(v, diags);
                }
            }
        }
    }
}

/// **S038** — the annotated edges `p x [q v]` on a fact's direct lines,
/// against the own and inherited (`sub` parents) annotations of `p` (see
/// `TypeIndex::edge_link` / `edge_annotations`). A plain edge `p x` needs
/// every annotation optional.
fn check_edge_annotations(
    f: &rowl::ast::FactDef,
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    let ns = QualifiedName::default(); // as check_list_shape
    for a in &f.assertions {
        let FactAssertion::Property { property, values, .. } = a else { continue };
        let props = types.props_for(&ns, file, property);
        let links: Vec<_> = props.iter().copied().filter(|&p| types.edge_link(p).is_some()).collect();
        let p = property.last();
        match links[..] {
            // Unknown property: S004 reports it.
            [] if props.is_empty() => {}
            [] => {
                for v in values {
                    if let FactValue::Annotated { span, .. } = v {
                        let msg = dolfin_query::not_reified_msg(&p);
                        diags.push(edge_annotation_error(msg, *span));
                    }
                }
            }
            [pid] => {
                let anns = types.edge_annotations(pid);
                for v in values {
                    check_edge(&p, &anns, v, types, diags);
                }
            }
            // ponytail: several reified properties under one name; checked
            // once namespaces reach the validator.
            _ => {}
        }
    }
}

/// One value of property `p` with link annotations `anns` (see [`check_edge_annotations`]).
fn check_edge(
    p: &str,
    anns: &[(crate::infer::PropId, &crate::infer::EdgeAnnotation)],
    v: &FactValue,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    let FactValue::Annotated { target, annotations, span } = v else {
        if let Some((_, q)) = anns.iter().find(|(_, a)| a.min > 0) {
            let x = edge_target_text(v);
            let msg = format!("`{p}` has required annotations: write `{p} {x} [{} …]`", q.name);
            diags.push(edge_annotation_error(msg, v.span()));
        }
        return;
    };
    let declared = || anns.iter().map(|(_, a)| a.name.as_str()).collect::<Vec<_>>().join(", ");
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for a in annotations {
        let FactAssertion::Property { property, values, span: line } = a else {
            let (FactAssertion::Inverse { span, .. } | FactAssertion::TypeHint { span, .. } | FactAssertion::Property { span, .. }) = a;
            let msg = format!("an annotation of `{p}` is `name value`: no `a X` or `is … of` in `[ … ]`");
            diags.push(edge_annotation_error(msg, *span));
            continue;
        };
        let name = property.last();
        let Some((_, ann)) = anns.iter().find(|(_, x)| x.name == name) else {
            let msg = dolfin_query::unknown_annotation_msg(&name, p, &declared());
            diags.push(edge_annotation_error(msg, property.span.or(*line)));
            continue;
        };
        *counts.entry(ann.name.as_str()).or_default() += values.len();
        for val in values {
            if let FactValue::Literal { value, span } = val {
                if !types.literal_fits(ann.prop, value) {
                    diags.push(edge_annotation_error(dolfin_query::literal_misfit_msg(&name), *span));
                }
            }
        }
    }
    for (_, ann) in anns {
        let n = counts.get(ann.name.as_str()).copied().unwrap_or(0);
        if n < ann.min {
            let x = edge_target_text(target);
            let msg = format!("missing required annotation `{}` of `{p}` on `{x}`", ann.name);
            diags.push(edge_annotation_error(msg, *span));
        }
        if let Some(max) = ann.max.filter(|&m| n > m) {
            diags.push(edge_annotation_error(format!("at most {max} `{}` on one `{p}` edge", ann.name), *span));
        }
    }
}

/// How an edge target reads in a message: its name, else `…`.
fn edge_target_text(v: &FactValue) -> String {
    match v {
        FactValue::Named { name, .. } => name.full(),
        FactValue::Reference { qualifier: Some(q), name, .. } => format!("{q}:{name}"),
        FactValue::Reference { qualifier: None, name, .. } => format!(":{name}"),
        _ => "…".to_owned(),
    }
}

/// S038 on an annotated edge nested in a block, list, annotation or `is … of`.
fn nested_edge_error(v: &FactValue, diags: &mut Vec<Diagnostic>) {
    if let FactValue::Annotated { span, .. } = v {
        diags.push(edge_annotation_error("an annotated edge must be a direct line of a fact".to_owned(), *span));
    }
}

/// **S038** on `p o [ … ]` in a query or rule `match:`: `p` must own links
/// (reified, or the `inverse of` partner of one), and each item be
/// `name value` / `name [ … ]` with `name` one of the links' annotations
/// (own, `sub` parents', partners') and a literal value fitting its range.
/// `min` / `max` are not checked: a pattern reads, it does not assert.
fn check_pattern_annotations(
    property: &QualifiedName,
    block: &ConstraintBlock,
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    // ponytail: one TypeIndex per bracket; share one per file if brackets get common.
    let types = index.type_index();
    let props = types.props_for(&QualifiedName::default(), file, property);
    // `link_owner` (follows `inverse of`), not `edge_link` (follows `sub`):
    // a plain `p sub r` bracket stays "not reified". Known gap, see clarification.md.
    let owners: Vec<_> = props.iter().filter(|&&p| types.link_owner(p).is_some()).copied().collect();
    let p = property.full();
    let pid = match owners[..] {
        // Unknown property: S004 reports it.
        [] if props.is_empty() => return,
        [] => return diags.push(edge_annotation_error(dolfin_query::not_reified_msg(&p), block.span)),
        [pid] => pid,
        _ => return diags.push(edge_annotation_error(dolfin_query::ambiguous_reified_msg(&p), property.span.or(block.span))),
    };
    let anns = types.effective_annotations(pid);
    let declared = || anns.iter().map(|(_, a)| a.name.as_str()).collect::<Vec<_>>().join(", ");
    for c in &block.constraints {
        let (name, value, inner, span) = match c {
            Constraint::PropertyValue { property, value, span } => (property, Some(value), None, span),
            Constraint::PropertyConstraint { property, block, span } => (property, None, Some(block), span),
            _ => {
                diags.push(edge_annotation_error(dolfin_query::bracket_item_msg(&p), block.span));
                continue;
            }
        };
        let n = name.last();
        let Some((_, ann)) = anns.iter().find(|(_, a)| a.name == n) else {
            diags.push(edge_annotation_error(dolfin_query::unknown_annotation_msg(&n, &p, &declared()), name.span.or(*span)));
            continue;
        };
        let literals = value.into_iter().filter_map(|v| match v {
            Object::Literal { value: Expr::Literal { value, span }, .. } => Some((value, span)),
            _ => None,
        });
        let compared = inner.into_iter().flat_map(|b| &b.constraints).filter_map(|c| match c {
            Constraint::Comparison { value: Expr::Literal { value, span }, .. } => Some((value, span)),
            _ => None,
        });
        for (lit, at) in literals.chain(compared) {
            if !types.literal_fits(ann.prop, lit) {
                diags.push(edge_annotation_error(dolfin_query::literal_misfit_msg(&n), at.or(*span)));
            }
        }
        if let Some(b) = inner {
            check_comparison_dimensions(Some(name), b, index, units, diags);
        }
    }
}

fn edge_annotation_error(msg: String, span: Option<rowl::error::Span>) -> Diagnostic {
    DiagnosticBuilder::error(DiagnosticCode::EDGE_ANNOTATION, msg).span_opt(span.map(Into::into)).build()
}

fn list_value_error(msg: String, span: Option<rowl::error::Span>) -> Diagnostic {
    DiagnosticBuilder::error(DiagnosticCode::LIST_VALUE, msg).span_opt(span.map(Into::into)).build()
}

// ── Mapping validation (spec §5) ──────────────────────────────────────────────

/// A mapping's `to:` templates are fact bodies with holes in them, so they get
/// the same treatment hand-written facts get: every type must name a known
/// concept, every property must name a known property (spec benefit #2 — "property
/// names in the `to:` block are validated against `has` declarations exactly
/// like a hand-written fact, catching typos in mapping authoring").
///
/// The `?var` holes are not validated here: the grammar already rejects a
/// reference to an unbound variable at parse time (spec §4), and an unused
/// *binding* is a warning, which is `dolfin-lint`'s `unused/variable` rule, not
/// an error for this pass.
fn validate_mappings(file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    // A `:name` value inside a mapping may reference any fact in the file, the
    // same set hand-written facts resolve against.
    let fact_ids: HashSet<&str> = file
        .declarations
        .iter()
        .filter_map(|d| match d {
            Declaration::Fact(f) => Some(f.id.as_str()),
            _ => None,
        })
        .collect();

    for decl in &file.declarations {
        let Declaration::Mapping(m) = decl else { continue };

        for template in &m.templates {
            let subject = template.subject.to_string();
            let ctx = format!("mapping template `{}`", subject);

            // Template types: S001 / S012 come from check_unresolved
            // (resolve::resolve_mapping).
            check_mapping_assertions(&template.assertions, &fact_ids, index, file, &ctx, diags);
        }
    }
}

// ── Export validation (Export-Plan §2) ───────────────────────────────────────

/// The `export` checks the grammar cannot make (`header row` and `from:`
/// without `map:` are parse errors). Duplicate targets are compared within
/// the file: the validator sees one file at a time.
fn validate_exports(file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    use rowl::ast::ExportSource;
    let mut targets: HashMap<(String, Option<String>), ()> = HashMap::new();
    for decl in &file.declarations {
        let Declaration::Export(e) = decl else { continue };
        let err = |code: DiagnosticCode, msg: String, span: Option<rowl::error::Span>| {
            DiagnosticBuilder::error(code, msg).span_opt(span.or(e.span).map(Into::into)).build()
        };
        let fmt = e.format.to_ascii_lowercase();
        let is_sheet = fmt == "xlsx" || fmt == "ods";

        // S021 / S022 / S023: the source and the columns it feeds
        let returned: Option<Vec<String>> = match &e.source {
            ExportSource::Named(q) => {
                if let Some(c) = e.columns.iter().find(|c| c.order.is_some() || c.distinct) {
                    diags.push(err(
                        DiagnosticCode::EXPORT_MODIFIER_ON_NAMED,
                        format!("`order` / `distinct` on `{}` belong to the `return` of query `{}`", c.header, q.full()),
                        c.span,
                    ));
                }
                if e.limit.is_some() {
                    diags.push(err(
                        DiagnosticCode::EXPORT_MODIFIER_ON_NAMED,
                        format!("`limit` belongs to the `return` of query `{}`", q.full()),
                        e.map_span,
                    ));
                }
                if q.is_prefixed || crate::resolve::decided_by_alias_or_import(q, file, index) {
                    None // an imported query: its return columns are not known here
                } else {
                    match index.get(&q.full()).or_else(|| index.get(&q.last())) {
                        Some(sym) if sym.kind == SymbolKind::Query => index.query_def(sym).and_then(|def| match &def.body.return_block {
                            // the returned variables, not their labels
                            Some(ret) => Some(ret.columns.iter().map(|c| c.var.clone()).collect()),
                            None => dolfin_query::result_columns(def, &index.query_defs().collect::<Vec<_>>()).ok(),
                        }),
                        _ => {
                            let b = DiagnosticBuilder::error(
                                DiagnosticCode::EXPORT_UNKNOWN_QUERY,
                                format!("`{}` is not a query of this package or its imports", q.full()),
                            )
                            .span_opt(q.span.or(e.source_span).or(e.span).map(Into::into));
                            // fix on the name only: `source_span` covers the whole `from …` line
                            diags.push(with_name_suggestion(b, q.span, suggest_query(&q.last(), index)).build());
                            None
                        }
                    }
                }
            }
            ExportSource::Inline { clauses, group_by } => {
                let def = rowl::ast::QueryDef {
                    name: String::new(),
                    body: rowl::ast::QueryBody { clauses: clauses.clone(), group_by: group_by.clone(), return_block: None, span: None },
                    span: None,
                    name_span: None,
                };
                dolfin_query::result_columns(&def, &index.query_defs().collect::<Vec<_>>()).ok()
            }
        };
        if let Some(returned) = returned {
            for c in &e.columns {
                if !returned.iter().any(|v| v.strip_prefix('?') == Some(c.var.as_str())) {
                    let what = match &e.source {
                        ExportSource::Named(q) => format!("not returned by query `{}`", q.full()),
                        ExportSource::Inline { .. } => "not bound in `from:`".to_string(),
                    };
                    diags.push(err(DiagnosticCode::EXPORT_UNBOUND_COLUMN, format!("?{} is {what}", c.var), c.span));
                }
            }
        }

        // S024: header lines the format does not take
        if !is_sheet && e.sheet.is_some() {
            diags.push(err(DiagnosticCode::EXPORT_HEADER_LINE, format!("`sheet` does not apply to {} exports", e.format), e.sheet_span));
        }
        if (is_sheet || fmt == "csv") && e.iterator.is_some() {
            diags.push(err(DiagnosticCode::EXPORT_HEADER_LINE, format!("`for each` does not apply to {} exports", e.format), e.iterator_span));
        }

        // S027: JSON keys must be plain `$.a.b`, the iterator `$.a.b[*]`
        if fmt == "jsonpath" {
            for c in &e.columns {
                if !rowl::mapping::writable_json_path(&c.header, false) {
                    diags.push(err(
                        DiagnosticCode::EXPORT_PATH_NOT_WRITABLE,
                        format!("\"{}\" is not writable: a JSON export key is a dotted path like \"$.a.b\"", c.header),
                        c.span,
                    ));
                }
            }
            if let Some(it) = &e.iterator {
                if !rowl::mapping::writable_json_path(it, true) {
                    diags.push(err(
                        DiagnosticCode::EXPORT_PATH_NOT_WRITABLE,
                        format!("\"{it}\" is not writable: `for each` takes a dotted path ending in [*], like \"$.a[*]\""),
                        e.iterator_span,
                    ));
                }
            }
        }

        // S025 / S026 / S028: the target file
        let Some(path) = e.target.strip_prefix("export://") else {
            diags.push(err(
                DiagnosticCode::EXPORT_BAD_TARGET,
                format!("an export writes to an `export://` file, not <{}>", e.target),
                e.target_span,
            ));
            continue;
        };
        if path.is_empty()
            || path.starts_with(['/', '\\'])
            || path.as_bytes().get(1) == Some(&b':')
            || path.split(['/', '\\']).any(|seg| seg == "..")
        {
            diags.push(err(
                DiagnosticCode::EXPORT_BAD_TARGET,
                format!("export path `{path}` must be relative and stay inside the export folder (no `..`, no absolute path)"),
                e.target_span,
            ));
            continue;
        }
        let key = (path.to_string(), if is_sheet { Some(e.sheet.clone().unwrap_or_default()) } else { None });
        if targets.insert(key, ()).is_some() {
            let msg = match &e.sheet {
                Some(sheet) if is_sheet => format!("another export already writes sheet \"{sheet}\" of `{path}`"),
                _ if is_sheet => format!("another export already writes the default sheet of `{path}`: give each a `sheet`"),
                _ => format!("another export already writes `{path}`"),
            };
            diags.push(err(DiagnosticCode::EXPORT_DUPLICATE_TARGET, msg, e.target_span));
        }
        let want = match fmt.as_str() {
            "csv" => Some("csv"),
            "xlsx" => Some("xlsx"),
            "ods" => Some("ods"),
            "jsonpath" => Some("json"),
            _ => None,
        };
        let ext = path.rsplit_once('.').map(|(_, x)| x.to_ascii_lowercase());
        if let Some(want) = want.filter(|w| ext.as_deref() != Some(*w)) {
            diags.push(
                DiagnosticBuilder::warning(
                    DiagnosticCode::EXPORT_EXTENSION_MISMATCH,
                    format!("`{path}` is written as {}: its extension should be `.{want}`", e.format),
                )
                .span_opt(e.target_span.or(e.span).map(Into::into))
                .build(),
            );
        }
    }
}

fn check_mapping_assertions(
    assertions: &[rowl::ast::MappingAssertion],
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    use rowl::ast::MappingAssertion;
    for assertion in assertions {
        match assertion {
            MappingAssertion::Property { property, values, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                for v in values {
                    check_mapping_value(v, known_ids, index, file, ctx, diags);
                }
            }
            MappingAssertion::Inverse { property, value, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_mapping_value(value, known_ids, index, file, ctx, diags);
            }
            MappingAssertion::TypeHint { .. } => {}
        }
    }
}

fn check_mapping_value(
    value: &rowl::ast::MappingValue,
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    use rowl::ast::MappingValue;
    match value {
        // An unqualified `:name` names a fact in this file, exactly as in a
        // hand-written fact body.
        MappingValue::Static {
            value: FactValue::Reference { qualifier: None, name, span },
            ..
        } => {
            if !known_ids.contains(name.as_str()) {
                diags.push(
                    DiagnosticBuilder::error(
                        DiagnosticCode::UNRESOLVED_TYPE,
                        format!("unresolved fact reference `:{}` in {}", name, ctx),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
        }
        MappingValue::Block { assertions, .. } => {
            check_mapping_assertions(assertions, known_ids, index, file, ctx, diags)
        }
        // A `{?var}` hole is filled from the CSV at translation time; there is
        // no name here to resolve.
        _ => {}
    }
}

fn decl_name_span(decl: &Declaration) -> (&str, Option<rowl::error::Span>) {
    match decl {
        Declaration::Concept(c) => (c.name.get().as_str(), c.span),
        Declaration::Property(p) => (p.name.get(), p.span),
        Declaration::Rule(r) => (&r.name, r.span),
        Declaration::Fact(f) => (&f.id, f.span),
        Declaration::Query(q) => (&q.name, q.span),
        Declaration::Unit(u) => (u.name.get().as_str(), u.span),
        Declaration::Alias(a) => (a.name.as_str(), a.span),
        // A mapping has no declared name; its source reference is the closest
        // thing to an identity. Two mappings reading the same CSV are legal
        // (different `to:` templates over one file), so `check_duplicates` must
        // not flag them — see the `Mapping` guard there.
        Declaration::Export(e) => (e.target.as_str(), e.span),
        Declaration::Mapping(m) => (m.source.as_str(), m.span),
    }
}

// ── Query property validation (S004, S008) ──────────────────────────────────

fn validate_queries(
    file: &OntologyFile,
    index: &SymbolIndex,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    for decl in &file.declarations {
        let Declaration::Query(q) = decl else { continue };
        let ctx = format!("query `{}`", q.name);
        check_query_clauses(&q.body.clauses, index, file, units, &ctx, diags);
    }
}

fn check_query_clauses(
    clauses: &[QueryClause],
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for clause in clauses {
        match clause {
            QueryClause::SubjectPattern(sp) => {
                check_property_patterns(&sp.properties, index, file, units, ctx, diags);
            }
            QueryClause::InverseTriple(it) => {
                check_property_qname(&it.property, index, file, ctx, diags);
            }
            QueryClause::ExistenceBlock(eb) => {
                check_query_clauses(&eb.clauses, index, file, units, ctx, diags);
            }
            QueryClause::AggregationQuery(aq) => {
                check_query_clauses(&aq.sub_clauses, index, file, units, ctx, diags);
            }
            QueryClause::Composition(_) | QueryClause::BooleanFilter(_) => {}
        }
    }
}

fn check_property_patterns(
    patterns: &[PropertyPattern],
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for pattern in patterns {
        match pattern {
            PropertyPattern::Value { property, .. }
            | PropertyPattern::Optional { property, .. }
            | PropertyPattern::Inverse { property, .. } => {
                check_property_qname(property, index, file, ctx, diags);
            }
            PropertyPattern::AnnotatedValue { property, annotations, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_pattern_annotations(property, annotations, index, file, units, diags);
            }
            PropertyPattern::Constrained { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_comparison_dimensions(Some(property), block, index, units, diags);
            }
            PropertyPattern::InverseNested { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_comparison_dimensions(None, block, index, units, diags);
            }
            PropertyPattern::Nested { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_property_patterns(&block.properties, index, file, units, ctx, diags);
            }
            PropertyPattern::Disjunction { either_branch, or_branches, .. } => {
                for branch in std::iter::once(either_branch).chain(or_branches) {
                    check_property_qname(&branch.property, index, file, ctx, diags);
                    check_comparison_dimensions(
                        Some(&branch.property),
                        &branch.block,
                        index,
                        units,
                        diags,
                    );
                }
            }
        }
    }
}

/// **S008** (warning) — in a query, `weight [ > quantity(40 m) ]` on a
/// dimension-typed property (`has weight: unit.Mass`) can never match: the
/// generated SPARQL guards on `dq:dimension`. `property` is the property whose
/// values `block` constrains (`None` for an inverse block, whose node is the
/// subject). Properties with no known dimension (a plain `float`) are silent.
fn check_comparison_dimensions(
    property: Option<&QualifiedName>,
    block: &ConstraintBlock,
    index: &SymbolIndex,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    let expected = property
        .and_then(|p| index.get(&p.last()))
        .and_then(|s| s.dimension.as_ref());
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { value: Expr::Literal { value: lit, .. }, span, .. } => {
                let (Some(expected), Some(property)) = (expected, property) else { continue };
                let Some(found) = quantity_mismatch(lit, expected, units) else { continue };
                diags.push(
                    DiagnosticBuilder::warning(
                        DiagnosticCode::DIMENSION_MISMATCH,
                        format!(
                            "dimension mismatch: `{}` is a {} but is compared with a {} quantity, this query matches nothing",
                            property.last(),
                            dimension_label(expected),
                            dimension_label(&found),
                        ),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
            Constraint::PropertyConstraint { property, block, .. } => {
                check_comparison_dimensions(Some(property), block, index, units, diags);
            }
            Constraint::InverseNested { block, .. } => {
                check_comparison_dimensions(None, block, index, units, diags);
            }
            Constraint::Comparison { .. }
            | Constraint::TypeIs { .. }
            | Constraint::PropertyValue { .. }
            | Constraint::Inverse { .. } => {}
        }
    }
}

// ── Rule property validation (S004) ──────────────────────────────────────────

fn validate_rules(file: &OntologyFile, index: &SymbolIndex, units: &UnitRegistry, diags: &mut Vec<Diagnostic>) {
    for decl in &file.declarations {
        let Declaration::Rule(r) = decl else { continue };
        let ctx = format!("rule `{}`", r.name);
        check_rule(r, index, file, units, &ctx, &HashSet::new(), diags);
    }
}

fn check_rule(
    r: &rowl::ast::RuleDef,
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    outer_bound: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    // Variables a `then` assertion may reference are those introduced by this
    // rule's `match` block plus any inherited from an enclosing rule. We
    // over-collect every variable appearing anywhere in `match` (subjects,
    // objects, expression operands, constraint bindings, quantified variables,
    // query-call args) rather than distinguishing binding from reference
    // positions — a conservative set that avoids false positives on valid rules.
    let mut bound = outer_bound.clone();
    for pattern in &r.match_block.patterns {
        collect_pattern_vars(pattern, &mut bound);
    }

    for pattern in &r.match_block.patterns {
        check_rule_pattern(pattern, index, file, units, ctx, diags);
    }
    check_rule_aggregates(&r.match_block.patterns, outer_bound, ctx, diags);
    for item in &r.then_block.items {
        match item {
            ThenItem::AssertionTriple { assertion, .. } => {
                check_property_qname(&assertion.property, index, file, ctx, diags);
                check_then_subject(&assertion.subject, &bound, ctx, diags);
                check_then_object(&assertion.object, &bound, ctx, diags);
            }
            ThenItem::AssertionTyping { subject, .. } => {
                check_then_subject(subject, &bound, ctx, diags);
            }
            ThenItem::NestedRule { rule } => {
                check_rule(rule, index, file, units, ctx, &bound, diags);
            }
        }
    }
}

// ── Rule variable binding: collect every variable a `match` block introduces ───

fn collect_pattern_vars(pattern: &Pattern, out: &mut HashSet<String>) {
    match pattern {
        Pattern::Triple { subject, object, .. }
        | Pattern::Inverse { subject, object, .. }
        | Pattern::PathTriple { subject, object, .. } => {
            collect_subject_vars(subject, out);
            collect_object_vars(object, out);
        }
        Pattern::AnnotatedTriple { subject, object, annotations, .. } => {
            collect_subject_vars(subject, out);
            collect_object_vars(object, out);
            collect_block_vars(annotations, out);
        }
        Pattern::Type { subject, .. } => collect_subject_vars(subject, out),
        Pattern::Quantified { variable, constraint, patterns, .. } => {
            out.insert(variable.clone());
            if let Some(block) = constraint {
                collect_block_vars(block, out);
            }
            for nested in patterns {
                collect_pattern_vars(nested, out);
            }
        }
        Pattern::QueryCall { args, .. } => {
            for arg in args {
                collect_query_arg_vars(arg, out);
            }
        }
        // Only the computed value leaves the block: an inner-only variable
        // has no single value per row (shared ones are bound above it).
        Pattern::Aggregate { result_var, .. } => {
            out.insert(result_var.clone());
        }
        Pattern::Filter { variable, block, .. } => {
            out.insert(variable.clone());
            collect_block_vars(block, out);
        }
    }
}

// ── Rule aggregates: the aggregated variable and the result's binding order ───

/// Per aggregate in `patterns` (top level, where the grammar allows them):
/// its aggregated variable is bound inside its block, and its result is
/// not used by an earlier line, inside its own block, or by an enclosing
/// rule (`outer`).
fn check_rule_aggregates(
    patterns: &[Pattern],
    outer: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    let mut before = outer.clone();
    // What the N3 output binds outside every aggregate (irukame's
    // `rule_outer_vars`): a `count` there is retox's distinct count only when
    // its variable is the block's one local variable.
    let mut top = outer.clone();
    for p in patterns.iter().filter(|p| !matches!(p, Pattern::Aggregate { .. } | Pattern::Quantified { .. } | Pattern::Filter { .. })) {
        collect_pattern_vars(p, &mut top);
    }
    for pattern in patterns {
        if let Pattern::Aggregate { kind, input_var, result_var, patterns: inner, span, .. } = pattern {
            let mut inside = HashSet::new();
            for p in inner {
                collect_pattern_vars(p, &mut inside);
            }
            let err = |msg: String| {
                DiagnosticBuilder::error(DiagnosticCode::UNBOUND_VARIABLE, msg).span_opt(span.map(Into::into)).build()
            };
            if !inside.contains(input_var) {
                diags.push(err(format!(
                    "aggregated variable `{input_var}` in {ctx} is not bound inside its aggregate block"
                )));
            }
            if before.contains(result_var) || inside.contains(result_var) {
                diags.push(err(format!(
                    "aggregate result `{result_var}` in {ctx} is used before the aggregate line binds it; use it only on later lines and in `then:`"
                )));
            }
            // ponytail: a `[ … ]` inside the block is a local node too (the N3
            // output refuses it); only plain triple/type lines are read here.
            let local = inside.iter().any(|v| v != input_var && !top.contains(v))
                || inner.iter().any(|p| match p {
                    Pattern::Triple { subject, object, .. } => {
                        matches!(subject, Subject::Constraint { .. }) || matches!(object, Object::Constraint { .. })
                    }
                    Pattern::Type { subject, .. } => matches!(subject, Subject::Constraint { .. }),
                    // Anything else, the link node of a `?s p ?o [ … ]` included, is local.
                    _ => true,
                });
            if kind.n3_reader(local).is_none() {
                diags.push(
                    DiagnosticBuilder::warning(
                        DiagnosticCode::N3_NOT_EMITTED,
                        format!(
                            "`{} {input_var}` in {ctx} has no N3 encoding: the rule runs as SHACL-AF only (validation), not in N3/retox reasoning or Agrafe SPARQL queries",
                            kind.keyword()
                        ),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
        }
        collect_pattern_vars(pattern, &mut before);
    }
}

fn collect_subject_vars(subject: &Subject, out: &mut HashSet<String>) {
    match subject {
        Subject::Variable { name, .. } => {
            out.insert(name.clone());
        }
        Subject::Constraint { block, .. } => collect_block_vars(block, out),
        Subject::Constant { .. } => {}
    }
}

fn collect_object_vars(object: &Object, out: &mut HashSet<String>) {
    match object {
        Object::Variable { name, .. } => {
            out.insert(name.clone());
        }
        Object::Literal { value, .. } => collect_expr_vars(value, out),
        Object::Constraint { block } => collect_block_vars(block, out),
        Object::Constant { .. } => {}
    }
}

fn collect_expr_vars(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Variable { name, .. } => {
            out.insert(name.clone());
        }
        Expr::BinaryOp { left, right, .. } => {
            collect_expr_vars(left, out);
            collect_expr_vars(right, out);
        }
        Expr::UnaryOp { operand, .. } => collect_expr_vars(operand, out),
        Expr::Literal { .. } | Expr::Now { .. } | Expr::Focus { .. } => {}
    }
}

fn collect_block_vars(block: &ConstraintBlock, out: &mut HashSet<String>) {
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { binding, value, .. } => {
                if let Some(b) = binding {
                    out.insert(b.clone());
                }
                collect_expr_vars(value, out);
            }
            Constraint::PropertyValue { value, .. } | Constraint::Inverse { value, .. } => {
                collect_object_vars(value, out);
            }
            Constraint::PropertyConstraint { block, .. }
            | Constraint::InverseNested { block, .. } => collect_block_vars(block, out),
            Constraint::TypeIs { .. } => {}
        }
    }
}

fn collect_query_arg_vars(arg: &QueryArg, out: &mut HashSet<String>) {
    match arg {
        // `?var` shorthand binds `?var` into the rule scope.
        QueryArg::Var { name, .. } => {
            out.insert(name.clone());
        }
        // `?param = <value>`: `param` names the query's own parameter, not a
        // rule variable; only the value expression carries rule-scope bindings.
        QueryArg::Binding { value, .. } => collect_object_vars(value, out),
    }
}

// ── Rule variable binding: flag `then`-side variables not bound by `match` ─────

fn check_then_subject(
    subject: &Subject,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match subject {
        Subject::Variable { name, span } => report_if_unbound(name, *span, bound, ctx, diags),
        Subject::Constraint { block, .. } => check_then_block(block, bound, ctx, diags),
        Subject::Constant { .. } => {}
    }
}

fn check_then_object(
    object: &Object,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match object {
        Object::Variable { name, span } => report_if_unbound(name, *span, bound, ctx, diags),
        Object::Literal { value, .. } => check_then_expr(value, bound, ctx, diags),
        Object::Constraint { block } => check_then_block(block, bound, ctx, diags),
        Object::Constant { .. } => {}
    }
}

fn check_then_expr(expr: &Expr, bound: &HashSet<String>, ctx: &str, diags: &mut Vec<Diagnostic>) {
    match expr {
        Expr::Variable { name, span } => report_if_unbound(name, *span, bound, ctx, diags),
        Expr::BinaryOp { left, right, .. } => {
            check_then_expr(left, bound, ctx, diags);
            check_then_expr(right, bound, ctx, diags);
        }
        Expr::UnaryOp { operand, .. } => check_then_expr(operand, bound, ctx, diags),
        Expr::Literal { .. } | Expr::Now { .. } | Expr::Focus { .. } => {}
    }
}

fn check_then_block(
    block: &ConstraintBlock,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { binding, value, span, .. } => {
                if let Some(b) = binding {
                    report_if_unbound(b, *span, bound, ctx, diags);
                }
                check_then_expr(value, bound, ctx, diags);
            }
            Constraint::PropertyValue { value, .. } | Constraint::Inverse { value, .. } => {
                check_then_object(value, bound, ctx, diags);
            }
            Constraint::PropertyConstraint { block, .. }
            | Constraint::InverseNested { block, .. } => check_then_block(block, bound, ctx, diags),
            Constraint::TypeIs { .. } => {}
        }
    }
}

fn report_if_unbound(
    name: &str,
    span: Option<rowl::error::Span>,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    if bound.contains(name) {
        return;
    }
    diags.push(
        DiagnosticBuilder::error(
            DiagnosticCode::UNBOUND_VARIABLE,
            format!(
                "unbound variable `{}` in the `then` block of {} — it is not bound by the `match` block",
                name, ctx
            ),
        )
        .span_opt(span.map(Into::into))
        .build(),
    );
}

fn check_rule_pattern(
    pattern: &Pattern,
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match pattern {
        Pattern::Triple { property, .. } => {
            check_property_qname(property, index, file, ctx, diags);
        }
        Pattern::AnnotatedTriple { property, annotations, .. } => {
            check_property_qname(property, index, file, ctx, diags);
            check_pattern_annotations(property, annotations, index, file, units, diags);
        }
        Pattern::Quantified { constraint, patterns, .. } => {
            if let Some(block) = constraint {
                check_constraint_block(block, index, file, ctx, diags);
            }
            for p in patterns {
                check_rule_pattern(p, index, file, units, ctx, diags);
            }
        }
        Pattern::Inverse { property, object, .. } => {
            check_property_qname(property, index, file, ctx, diags);
            if let Object::Constraint { block } = object {
                check_constraint_block(block, index, file, ctx, diags);
            }
        }
        Pattern::PathTriple { path, .. } => {
            for property in path.names() {
                check_property_qname(property, index, file, ctx, diags);
            }
        }
        Pattern::Aggregate { patterns, .. } => {
            for p in patterns {
                check_rule_pattern(p, index, file, units, ctx, diags);
            }
        }
        Pattern::Filter { block, .. } => check_constraint_block(block, index, file, ctx, diags),
        Pattern::Type { .. } | Pattern::QueryCall { .. } => {}
    }
}

fn check_constraint_block(
    block: &ConstraintBlock,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for constraint in &block.constraints {
        match constraint {
            Constraint::PropertyValue { property, .. } => {
                check_property_qname(property, index, file, ctx, diags);
            }
            Constraint::PropertyConstraint { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_constraint_block(block, index, file, ctx, diags);
            }
            Constraint::Inverse { property, .. } => {
                check_property_qname(property, index, file, ctx, diags);
            }
            Constraint::InverseNested { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_constraint_block(block, index, file, ctx, diags);
            }
            Constraint::TypeIs { .. } | Constraint::Comparison { .. } => {}
        }
    }
}

// ── Shared property-reference check ───────────────────────────────────────────

pub(crate) fn check_property_qname(
    property: &QualifiedName,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) -> Option<usize> {
    let is_property = |name: &str| {
        matches!(index.get(name).map(|s| &s.kind), Some(SymbolKind::Property))
    };
    if is_property(&property.last()) || is_property(&property.full()) {
        return None;
    }
    // A direct import's property: through its namespace, an alias, or a bare
    // name exactly one import defines.
    if crate::resolve::imported_property_iri(property, file, index).is_some() {
        return None;
    }
    // Skip prefixed names (e.g. `rdfs:label`) — may reference external vocabularies.
    if property.is_prefixed {
        return None;
    }
    // `rdfs.seeAlso` with no `rdfs` prefix of the file: irukame renders the
    // namespace `rdfs` as Turtle prefix `rdfs:`, which every output declares
    // as the standard vocabulary — the same term as `rdfs:seeAlso`.
    if let [ns, _] = property.parts.as_slice() {
        if rowl::package::is_standard_prefix(ns) && !file.prefixes.iter().any(|p| &p.alias == ns) {
            return None;
        }
    }
    let name = property.last();
    // A bare name defined by no project file and by several imports: never
    // guessed (exactly one is accepted above).
    if property.parts.len() == 1 && index.get(&name).is_none() {
        match index.imported_property_candidates(&name)[..] {
            [] | [_] => {}
            ref several => {
                diags.push(
                    DiagnosticBuilder::error(
                        DiagnosticCode::UNKNOWN_PROPERTY,
                        format!("ambiguous property `{name}` in {ctx}: defined by several imports"),
                    )
                    .help(format!("write it with the prefix of one import: {}", import_choices(several)))
                    .span_opt(property.span.map(Into::into))
                    .build(),
                );
                return None;
            }
        }
    }
    let builder = DiagnosticBuilder::error(
        DiagnosticCode::UNKNOWN_PROPERTY,
        format!("unknown property `{}` in {}", name, ctx),
    )
    .span_opt(property.span.map(Into::into));
    diags.push(with_name_suggestion(builder, property.span, suggest_property(&name, index)).build());
    Some(diags.len() - 1)
}

/// Closest candidate to `name` (shared nucleo + edit-distance matcher, see
/// [`fuzzy_ranked`]), never `name` itself; `None` when nothing is close.
fn closest_name<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<String> {
    fuzzy_ranked(name, candidates.into_iter().filter(|c| *c != name)).first().map(|s| (*s).to_owned())
}

/// Closest known property name to `name`, for S004's "did you mean …?".
fn suggest_property(name: &str, index: &SymbolIndex) -> Option<String> {
    closest_name(name, index.property_names())
}

/// Closest query name to `name`, for S021's "did you mean …?". Local queries
/// only: imports (`ImportedOntology`) carry no query names, and prefixed or
/// alias references never reach S021.
fn suggest_query(name: &str, index: &SymbolIndex) -> Option<String> {
    closest_name(name, index.query_defs().map(|d| d.name.as_str()))
}

/// Attach the "did you mean" help and its replace quick-fix (when the name
/// has a span) to `builder`. Shared by S004 and S021.
fn with_name_suggestion(mut builder: DiagnosticBuilder, span: Option<rowl::error::Span>, suggestion: Option<String>) -> DiagnosticBuilder {
    if let Some(s) = suggestion {
        builder = builder.help(did_you_mean(&s));
        if let Some(span) = span {
            builder = builder.fix(FixSuggestion::single(format!("Replace with `{s}`"), span.into(), s));
        }
    }
    builder
}

// ── Re-export for downstream crates that still import from here ───────────────
pub use dolfin_diagnostic::Severity;

// ── Tests ─────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use rowl::parser::parse_ontology;

    fn parse(src: &str) -> OntologyFile {
        parse_ontology(src).ontology.expect("parse failed")
    }

    fn make_index(file: &OntologyFile) -> SymbolIndex {
        SymbolIndex::from_file(file)
    }

    fn make_resolved(file: &OntologyFile, index: &SymbolIndex) -> crate::resolve::ResolvedFile {
        crate::resolve::resolve_file(file, index)
    }

    #[test]
    fn known_property_no_diagnostic() {
        let src = "\
concept Animal
property age: Animal -> int
query find_animals:
  ?x a Animal
    age ?y
";
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        let diags = validate(&file, &index, &resolved);
        let prop_diags: Vec<_> = diags
            .iter()
            .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
            .collect();
        assert!(prop_diags.is_empty(), "unexpected S004 diagnostics: {:?}", prop_diags);
    }

    #[test]
    fn unknown_property_emits_s004() {
        let src = "\
concept Animal
query find_animals:
  ?x a Animal
    ghost_prop ?y
";
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        let diags = validate(&file, &index, &resolved);
        let prop_diags: Vec<_> = diags
            .iter()
            .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
            .collect();
        assert_eq!(prop_diags.len(), 1, "expected exactly one S004, got: {:?}", prop_diags);
        assert!(prop_diags[0].message.contains("ghost_prop"));
    }

    fn s004(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
            .collect()
    }

    // ── S009 unresolved bare fact value ──────────────────────────────────────

    /// S009 for `src`, with `other` indexed as a second file of the package.
    fn s009(src: &str, other: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let mut index = SymbolIndex::default();
        index.add_file("a.dlf", &file);
        index.add_file("b.dlf", &parse(other));
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNRESOLVED_REFERENCE)
            .collect()
    }

    #[test]
    fn bare_fact_value_resolves_across_files() {
        let other = "concept Plan:\n  one of:\n    Monthly\n\nconcept Customer\n\nfact alice a Customer\n";
        let src = "concept Rental:\n  has customer: one Customer\n  has plan: one Plan\n\n\
                   fact r1 a Rental\n  customer alice\n  plan Monthly\n\n\
                   fact r2 a Rental\n  customer r1\n";
        assert!(s009(src, other).is_empty(), "unexpected S009: {:?}", s009(src, other));
    }

    #[test]
    fn unknown_bare_fact_value_emits_s009() {
        let src = "concept Rental:\n  has customer: one Rental\n\nfact r1 a Rental\n  customer nobody\n";
        let diags = s009(src, "concept Other\n");
        assert_eq!(diags.len(), 1, "expected one S009, got: {diags:?}");
        assert!(diags[0].message.contains("nobody"));
    }

    /// `:Name` is the package namespace, never the fact `Name` of this file.
    #[test]
    fn colon_fact_reference_warns_package_namespace() {
        let src = "concept Owner\n\nconcept Dog:\n  has owner: one Owner\n\n\
                   fact JohnSmith a Owner\n\nfact Biscuit a Dog\n  owner :JohnSmith\n";
        let diags = s009(src, "concept Other\n");
        assert_eq!(diags.len(), 1, "expected one S009, got: {diags:?}");
        assert_eq!(diags[0].severity, Severity::Warning);
        assert!(diags[0].message.contains("package namespace"), "{}", diags[0].message);
        assert!(diags[0].message.contains("`:JohnSmith`"), "{}", diags[0].message);

        let bare = src.replace("owner :JohnSmith", "owner JohnSmith");
        assert!(s009(&bare, "concept Other\n").is_empty());
    }

    #[test]
    fn unknown_property_in_rule_emits_s004() {
        let src = "\
concept Animal
rule tag_old:
  match:
    ?x a Animal
    ?x ghost_prop ?y
  then:
    ?x other_ghost ?y
";
        let diags = s004(src);
        assert_eq!(diags.len(), 2, "expected two S004, got: {:?}", diags);
        assert!(diags.iter().any(|d| d.message.contains("ghost_prop")));
        assert!(diags.iter().any(|d| d.message.contains("other_ghost")));
        assert!(diags.iter().all(|d| d.message.contains("rule `tag_old`")));
    }

    // ── S006 unbound variable in `then` ──────────────────────────────────────

    fn unbound(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNBOUND_VARIABLE)
            .collect()
    }

    #[test]
    fn unbound_bare_object_variable_in_then_emits_s006() {
        let src = "\
concept Animal
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
  then:
    ?x tag ?y
";
        let diags = unbound(src);
        assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
        assert!(diags[0].message.contains("?y"));
        assert!(diags[0].message.contains("rule `r`"));
    }

    #[test]
    fn unbound_variable_inside_math_expression_in_then_emits_s006() {
        // `?y` appears only inside the math expression `?y + 1`.
        let src = "\
concept Animal
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
  then:
    ?x tag ?y + 1
";
        let diags = unbound(src);
        assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
        assert!(diags[0].message.contains("?y"));
    }

    #[test]
    fn bound_variable_used_in_then_expression_is_clean() {
        // `?y` is bound by the match block, so `?y + 1` in `then` is fine.
        let src = "\
concept Animal
property value: Animal -> int
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
    ?x value ?y
  then:
    ?x tag ?y + 1
";
        let diags = unbound(src);
        assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
    }

    #[test]
    fn unbound_subject_variable_in_then_emits_s006() {
        let src = "\
concept Animal
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
  then:
    ?z tag ?x
";
        let diags = unbound(src);
        assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
        assert!(diags[0].message.contains("?z"));
    }

    #[test]
    fn variable_bound_by_match_constraint_comparison_is_clean() {
        // `?y` is introduced as a comparison binding in the match block.
        let src = "\
concept Animal
property value: Animal -> int
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
    ?x value [ ?y >= 0 ]
  then:
    ?x tag ?y
";
        let diags = unbound(src);
        assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
    }

    #[test]
    fn unknown_property_in_fact_emits_s004() {
        let src = "\
concept Animal
fact rex a Animal
  ghost_prop 3
";
        let diags = s004(src);
        assert_eq!(diags.len(), 1, "expected one S004, got: {:?}", diags);
        assert!(diags[0].message.contains("ghost_prop"));
        assert!(diags[0].message.contains("fact `rex`"));
    }

    #[test]
    fn standard_vocabulary_dotted_property_in_fact_no_s004() {
        // Compiles to `rdfs:seeAlso` (irukame), so not "unknown property".
        let src = "concept Animal\nfact doc1 a Animal\nfact rex a Animal\n  rdfs.seeAlso doc1\n";
        assert!(s004(src).is_empty(), "unexpected S004: {:?}", s004(src));
    }

    #[test]
    fn unknown_dotted_property_in_fact_emits_s004() {
        let src = "concept Animal\nfact rex a Animal\n  zoo.seeAlso 3\n";
        assert_eq!(s004(src).len(), 1, "{:?}", s004(src));
    }

    #[test]
    fn known_property_in_rule_and_fact_no_diagnostic() {
        let src = "\
concept Animal
property age: Animal -> int
rule r:
  match:
    ?x age ?y
  then:
    ?x age ?y
fact rex a Animal
  age 3
";
        assert!(s004(src).is_empty());
    }

    #[test]
    fn has_block_property_no_diagnostic() {
        // A property declared inline in a concept's `has` block must be
        // recognised everywhere a top-level `property` would be (no S004).
        let src = "\
concept Animal:
  has age: int
query find_animals:
  ?x a Animal
    age ?y
fact rex a Animal
  age 3
";
        assert!(s004(src).is_empty(), "unexpected S004: {:?}", s004(src));
    }

    #[test]
    fn unknown_property_suggests_close_match() {
        let src = "\
concept Animal
property weight: Animal -> int
query q:
  ?x a Animal
    wieght ?y
";
        let diags = s004(src);
        assert_eq!(diags.len(), 1, "got: {:?}", diags);
        let help = diags[0].help.as_deref().unwrap_or("");
        assert!(help.contains("weight"), "expected suggestion `weight`, got help: {:?}", help);

        // The suggestion must also be an applyable fix (Quick Fix / apply button),
        // not just a help string.
        let fix = diags[0].fix.as_ref().expect("expected a FixSuggestion on S004");
        assert_eq!(fix.edits.len(), 1, "expected single-edit fix, got: {:?}", fix);
        assert_eq!(fix.edits[0].replacement, "weight");
    }

    fn s001(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE)
            .collect()
    }

    /// Messages of every S003 (circular inheritance) diagnostic, in output order.
    fn s003(src: &str) -> Vec<String> {
        let file = parse(src);
        let mut diags = Vec::new();
        check_circular(&file, &mut diags);
        assert!(diags
            .iter()
            .all(|d| d.code == DiagnosticCode::CIRCULAR_INHERITANCE));
        diags.into_iter().map(|d| d.message).collect()
    }

    /// The old DFS stopped at the first revisited node (`B`, via `C -> D -> B`)
    /// and never got back to `A`.
    #[test]
    fn s003_acd_example_reports_a() {
        let m = s003(
            "concept B\nconcept A:\n  sub B, C\nconcept C:\n  sub A, D\nconcept D:\n  sub B\n",
        );
        assert_eq!(m.len(), 2, "{m:?}");
        assert!(m[0].contains("`A`") && m[1].contains("`C`"), "{m:?}");
    }

    #[test]
    fn s003_self_cycle() {
        assert_eq!(s003("concept A:\n  sub A\n").len(), 1);
    }

    #[test]
    fn s003_two_cycle() {
        assert_eq!(s003("concept A:\n  sub B\nconcept B:\n  sub A\n").len(), 2);
    }

    #[test]
    fn s003_diamond_dag_is_clean() {
        assert!(s003(
            "concept T\nconcept L:\n  sub T\nconcept R:\n  sub T\nconcept D:\n  sub L, R\n"
        )
        .is_empty());
        // 30 stacked diamonds: exponential for a backtracking search, instant here.
        let mut src = String::from("concept D0\n");
        for i in 1..=30 {
            let p = i - 1;
            src += &format!("concept L{i}:\n  sub D{p}\nconcept R{i}:\n  sub D{p}\nconcept D{i}:\n  sub L{i}, R{i}\n");
        }
        assert!(s003(&src).is_empty());
    }

    /// Only members of the cycle are flagged, not concepts that inherit from it.
    #[test]
    fn s003_inheriting_from_cycle_not_flagged() {
        let m = s003("concept A:\n  sub B\nconcept B:\n  sub A\nconcept E:\n  sub A\n");
        assert_eq!(m.len(), 2, "{m:?}");
        assert!(m.iter().all(|x| !x.contains("`E`")), "{m:?}");
    }

    #[test]
    fn fact_unknown_type_one_s001() {
        let v = s001("concept A\nfact x a Ghost\n");
        assert_eq!(v.len(), 1, "{v:?}");
        assert!(v[0].message.contains("Ghost"), "{v:?}");
    }

    #[test]
    fn fact_qualified_unknown_type_one_s001() {
        assert_eq!(s001("concept A\nfact x a org.Ghost\n").len(), 1);
    }

    #[test]
    fn two_facts_same_unknown_type_two_s001() {
        assert_eq!(s001("concept A\nfact x a Ghost\nfact y a Ghost\n").len(), 2);
    }

    /// Fact types now follow the rule of concept parents and mapping types:
    /// an external prefixed name and a built-in dimension are not S001.
    #[test]
    fn fact_dimension_or_external_prefix_no_s001() {
        assert_eq!(s001("concept A\nfact m a Mass\n").len(), 0);
        assert_eq!(
            s001("prefix <http://ex.org/#> as ex\nconcept A\nfact x a ex:Foo\n").len(),
            0
        );
    }

    #[test]
    fn undeclared_type_is_flagged_without_fix() {
        // `Owner` is referenced as a property domain but never declared. This
        // pass flags the error; the "Declare concept" quick-fix now lives in
        // the `semantic/unresolved-type` lint rule (which knows the package
        // layout and can target the right file for a prefixed reference).
        let src = "\
concept Animal
property owns: Owner -> Animal
";
        let diags = s001(src);
        assert_eq!(diags.len(), 1, "expected one S001, got: {:?}", diags);
        assert!(diags[0].message.contains("Owner"));
        assert!(
            diags[0].fix.is_none(),
            "S001 no longer carries a fix — lint owns it, got: {:?}",
            diags[0].fix
        );
    }

    #[test]
    fn well_known_dimension_name_is_not_flagged_without_units_dlf() {
        // `Mass` is a built-in physical dimension name (dolfin_units::named_dimension);
        // it must resolve even with no `concept Mass` declared anywhere in the
        // package (i.e. without dropping `units.dlf` into the project).
        let src = "\
concept Animal:
  has weight: Mass
";
        let diags = s001(src);
        assert!(diags.is_empty(), "expected no S001 for a well-known dimension name, got: {:?}", diags);
    }

    // ── temporal literal validation (S005) ─────────────────────────────────

    fn temporal_diags(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::INVALID_TEMPORAL)
            .collect()
    }

    #[test]
    fn valid_temporal_no_diagnostic() {
        let src = "\
concept Person
fact bob a Person
  birthDate date(June 1st 2026)
";
        assert!(temporal_diags(src).is_empty());
    }

    #[test]
    fn kind_mismatch_flagged() {
        // date(7d) parses as a duration → mismatch.
        let src = "\
concept Person
fact bob a Person
  birthDate date(7d)
";
        let diags = temporal_diags(src);
        assert_eq!(diags.len(), 1, "expected one S005, got: {diags:?}");
    }

    #[test]
    fn ambiguous_numeric_date_flagged_without_locale() {
        let src = "\
concept Person
fact bob a Person
  birthDate date(01/06/2026)
";
        assert_eq!(temporal_diags(src).len(), 1);
    }

    #[test]
    fn locale_directive_resolves_numeric_date() {
        let src = "\
@locale d/m/y
concept Person
fact bob a Person
  birthDate date(01/06/2026)
";
        assert!(temporal_diags(src).is_empty());
    }

    #[test]
    fn bad_locale_directive_flagged() {
        let src = "\
@locale nonsense
concept Person
fact bob a Person
  birthDate date(June 1st 2026)
";
        let diags = temporal_diags(src);
        assert!(!diags.is_empty(), "expected a directive diagnostic");
    }

    #[test]
    fn unknown_timezone_directive_flagged() {
        let src = "\
@timezone Mars/Base
concept Person
fact bob a Person
  seenAt time(14:30)
";
        assert!(!temporal_diags(src).is_empty());
    }

    #[test]
    fn iana_timezone_accepted_and_bad_timezone_keeps_locale() {
        // BUGS.md #5: IANA names resolve; a bad @timezone is reported on its
        // own line and does not switch @locale off.
        let ok = "\
@locale d/m/y
@timezone Europe/Paris
concept Person
fact bob a Person
  birthDate date(15/03/2025)
";
        assert!(temporal_diags(ok).is_empty(), "{:?}", temporal_diags(ok));
        let bad = ok.replace("Europe/Paris", "Mars/Base");
        let diags = temporal_diags(&bad);
        assert_eq!(diags.len(), 1, "only the directive is flagged: {diags:?}");
        assert_eq!(diags[0].span.as_ref().map(|s| s.start.line), Some(2));
    }

    // ── quantity literal validation (S007) ─────────────────────────────────

    fn quantity_diags(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::INVALID_QUANTITY)
            .collect()
    }

    #[test]
    fn valid_quantity_no_diagnostic() {
        let src = "\
concept Vehicle
fact car a Vehicle
  topSpeed quantity(42 km/h)
";
        assert!(quantity_diags(src).is_empty());
    }

    #[test]
    fn unknown_unit_flagged() {
        let src = "\
concept Vehicle
fact car a Vehicle
  topSpeed quantity(42 zonks)
";
        let diags = quantity_diags(src);
        assert_eq!(diags.len(), 1, "expected one S007, got: {diags:?}");
        assert!(diags[0].message.contains("quantity"));
    }

    #[test]
    fn package_unitdef_resolves_across_files() {
        // `USD` is declared in one file and used in another.
        let units = parse("unitdef USD: scale 0.92 EUR\n");
        let facts = parse(
            "concept Account\nfact acct a Account\n  total quantity(1200 USD)\n  other quantity(3 zonks)\n",
        );
        let mut index = SymbolIndex::default();
        index.add_file("units.dlf", &units);
        index.add_file("facts.dlf", &facts);
        let resolved = make_resolved(&facts, &index);
        let diags: Vec<_> = validate(&facts, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::INVALID_QUANTITY)
            .collect();
        assert_eq!(diags.len(), 1, "only `zonks` should be unknown, got: {diags:?}");
        assert!(diags[0].message.contains("zonks"));
    }

    #[test]
    fn incompatible_as_conversion_flagged() {
        // Converting a length to a time is dimensionally impossible.
        let src = "\
concept Vehicle
fact car a Vehicle
  odo quantity(5 km as s)
";
        assert_eq!(quantity_diags(src).len(), 1);
    }

    #[test]
    fn valid_as_conversion_no_diagnostic() {
        let src = "\
concept Vehicle
fact car a Vehicle
  topSpeed quantity(42 km/h as m/s)
";
        assert!(quantity_diags(src).is_empty());
    }

    #[test]
    fn query_unknown_unit_flagged_with_hint() {
        let src = "\
concept Reading:
  has imported: quantity

query q:
  ?r a Reading
    imported [ > quantity(10 kWh) ]
  return
    ?r
";
        let diags = quantity_diags(src);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert!(diags[0].span.is_some());
        assert!(diags[0].message.contains("kWh"), "{}", diags[0].message);
        let help = format!("{:?}", diags[0].help);
        assert!(help.contains("kW.h"), "{help}");
    }

    #[test]
    fn suggest_unit_fallback_is_case_exact() {
        // Edit distance is case-sensitive: `mhz` -> `mHz`, `Mhz` -> `MHz`
        // (nucleo ignores case and would rank both the same).
        for (tok, want) in [("mhz", "`mHz`"), ("Mhz", "`MHz`")] {
            let src = format!(
                "concept Reading:\n  has imported: quantity\n\nquery q:\n  ?r a Reading\n    imported [ > quantity(10 {tok}) ]\n  return\n    ?r\n"
            );
            let diags = quantity_diags(&src);
            assert_eq!(diags.len(), 1, "{diags:?}");
            let help = format!("{:?}", diags[0].help);
            assert!(help.contains(want), "{tok}: {help}");
        }
    }

    #[test]
    fn query_valid_unit_no_diagnostic() {
        let src = "\
concept Reading:
  has imported: quantity

query q:
  ?r a Reading
    imported [ > quantity(10 kW.h) ]
  return
    ?r
";
        assert!(quantity_diags(src).is_empty());
    }

    #[test]
    fn rule_unknown_unit_flagged() {
        let m = "\
concept Reading:
  has imported: quantity

concept Big

rule big:
  match:
    ?r a Reading
    ?r imported [ > quantity(10 kWh) ]
  then:
    ?r a Big
";
        assert_eq!(quantity_diags(m).len(), 1);
        let t = "\
concept Reading:
  has imported: quantity

rule r2:
  match:
    ?r a Reading
  then:
    ?r imported quantity(3 zonks)
";
        assert_eq!(quantity_diags(t).len(), 1);
    }

    #[test]
    fn invalid_unitdef_emits_s053_at_declaration() {
        let file = parse("unitdef XYZ: scale 2 NOSUCHUNIT\n");
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        let diags: Vec<_> = validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::INVALID_UNITDEF)
            .collect();
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert!(diags[0].message.contains("XYZ") && diags[0].message.contains("NOSUCHUNIT"));
        let u = file
            .declarations
            .iter()
            .find_map(|d| match d { Declaration::Unit(u) => Some(u), _ => None })
            .unwrap();
        let want: Option<_> = u.span.map(Into::into);
        assert!(want.is_some());
        assert_eq!(diags[0].span, want);
    }

    #[test]
    fn invalid_unitdef_reported_only_in_owning_file() {
        let units = parse("unitdef XYZ: scale 2 NOSUCHUNIT\n");
        let q = parse("concept Account\n");
        let mut index = SymbolIndex::default();
        index.add_file("units.dlf", &units);
        index.add_file("q.dlf", &q);
        let s053 = |f: &OntologyFile| {
            let resolved = make_resolved(f, &index);
            validate(f, &index, &resolved)
                .into_iter()
                .filter(|d| d.code == DiagnosticCode::INVALID_UNITDEF)
                .count()
        };
        assert_eq!(s053(&units), 1);
        assert_eq!(s053(&q), 0);
    }

    #[test]
    fn query_package_unitdef_resolves_across_files() {
        let units = parse("unitdef USD: scale 0.92 EUR\n");
        let q = parse(
            "concept Account:\n  has total: quantity\n  has other: quantity\n\nquery q:\n  ?a a Account\n    total [ > quantity(1200 USD) ]\n    other [ > quantity(3 zonks) ]\n  return\n    ?a\n",
        );
        let mut index = SymbolIndex::default();
        index.add_file("units.dlf", &units);
        index.add_file("q.dlf", &q);
        let resolved = make_resolved(&q, &index);
        let diags: Vec<_> = validate(&q, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::INVALID_QUANTITY)
            .collect();
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert!(diags[0].message.contains("zonks"));
    }

    #[test]
    fn as_conversion_in_query_ok() {
        let src = "\
concept Vehicle:
  has speed: quantity

query q:
  ?v a Vehicle
    speed [ > quantity(42 km/h as m/s) ]
  return
    ?v
";
        assert!(quantity_diags(src).is_empty());
    }

    #[test]
    fn unknown_unit_hint_only_on_unknown() {
        let src = "concept Vehicle\nfact car a Vehicle\n  odo quantity(5 km as s)\n";
        let d = quantity_diags(src);
        assert_eq!(d.len(), 1);
        assert!(d[0].help.is_none(), "{:?}", d[0].help);
    }

    fn dimension_diags(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::DIMENSION_MISMATCH)
            .collect()
    }

    #[test]
    fn matching_dimension_no_diagnostic() {
        let src = "\
concept Mass
concept Animal:
  has weight: unit.Mass
fact rex a Animal
  weight quantity(45 kg)
";
        assert!(dimension_diags(src).is_empty());
    }

    #[test]
    fn mismatched_dimension_flagged() {
        let src = "\
concept Mass
concept Animal:
  has weight: unit.Mass
fact rex a Animal
  weight quantity(3 m)
";
        let diags = dimension_diags(src);
        assert_eq!(diags.len(), 1, "expected exactly one S008, got: {:?}", diags);
        assert!(diags[0].message.contains("weight"));
    }

    #[test]
    fn bare_number_on_dimension_typed_property_flagged() {
        let src = "\
concept Mass
concept Animal:
  has weight: unit.Mass
fact rex a Animal
  weight 45
";
        assert_eq!(dimension_diags(src).len(), 1);
    }

    // ── quantity datatypes (`has weight: mass`) ─────────────────────────────

    fn dim(src: &str, prop: &str) -> Option<dolfin_units::Dimensions> {
        make_index(&parse(src)).get(prop).and_then(|s| s.dimension.clone())
    }

    #[test]
    fn quantity_type_and_legacy_name_give_same_dimension() {
        let mass = dolfin_units::builtin_dimension_type("mass");
        assert!(mass.is_some());
        assert_eq!(dim("concept A:\n  has weight: mass\n", "weight"), mass);
        assert_eq!(dim("concept A:\n  has weight: Mass\n", "weight"), mass);
        assert_eq!(dim("concept Mass\nconcept A:\n  has weight: unit.Mass\n", "weight"), mass);
        assert_eq!(dim("property weight: A -> mass\nconcept A\n", "weight"), mass);
        // A field named like its type.
        assert_eq!(dim("concept A:\n  has length: length\n", "length"), dolfin_units::builtin_dimension_type("length"));
    }

    #[test]
    fn duration_type_is_t1_in_unit_algebra() {
        // `length / duration` = `speed`: `duration` is the T¹ dimension.
        let src = "concept A:\n  has l: length\n  has d: duration\n";
        let (l, d) = (dim(src, "l").unwrap(), dim(src, "d").unwrap());
        assert_eq!(l.divide(&d).ok(), dolfin_units::builtin_dimension_type("speed"));
    }

    #[test]
    fn lowercase_quantity_types_resolve() {
        let src = "concept A:\n  has weight: mass\n  has length: length\n  has top: speed\n  has d: duration\n";
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        let diags = validate(&file, &index, &resolved);
        assert!(diags.is_empty(), "expected no diagnostic, got: {diags:?}");
        assert!(resolved.unresolved().next().is_none());
    }

    const MASS_FIELD: &str = "concept A:\n  has weight: mass\nfact x a A\n  weight ";

    #[test]
    fn quantity_type_field_checks_dimension() {
        assert!(dimension_diags(&format!("{MASS_FIELD}quantity(3 kg)\n")).is_empty());
        assert_eq!(dimension_diags(&format!("{MASS_FIELD}quantity(3 m)\n")).len(), 1);
        assert_eq!(dimension_diags(&format!("{MASS_FIELD}3\n")).len(), 1);
        assert_eq!(dimension_diags(&format!("{MASS_FIELD}duration(20 min)\n")).len(), 1);
    }

    #[test]
    fn duration_field_accepts_time_quantities() {
        let d = |v: &str| dimension_diags(&format!("concept A:\n  has d: duration\nfact x a A\n  d {v}\n"));
        assert!(d("duration(20 min)").is_empty());
        assert!(d("quantity(20 min)").is_empty());
        let diags = d("quantity(5 kg)");
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert!(diags[0].message.contains("`d` expects a duration quantity"), "{}", diags[0].message);
    }

    #[test]
    fn legacy_time_field_accepts_duration_literal() {
        let src = "concept A:\n  has d: Time\nfact x a A\n  d duration(20 min)\n";
        assert!(dimension_diags(src).is_empty());
    }

    #[test]
    fn untyped_float_property_not_checked() {
        let src = "\
concept Animal:
  has weight: optional float
fact rex a Animal
  weight quantity(3 m)
";
        assert!(dimension_diags(src).is_empty());
    }

    // ── S008 in queries (warning) ────────────────────────────────────────────

    const MASS_ANIMAL: &str = "\
concept Mass
concept Animal:
  has weight: unit.Mass
  has friend: Animal
";

    fn query_dimension_diags(query: &str) -> Vec<Diagnostic> {
        dimension_diags(&format!("{MASS_ANIMAL}{query}"))
    }

    #[test]
    fn query_mismatched_quantity_warns() {
        let src = format!("{MASS_ANIMAL}query heavy:\n  ?dog a Animal\n    weight [ > quantity(40 m) ]\n");
        let diags = dimension_diags(&src);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].severity, dolfin_diagnostic::Severity::Warning);
        assert_eq!(
            diags[0].message,
            "dimension mismatch: `weight` is a Mass but is compared with a Length quantity, this query matches nothing"
        );
        let span = diags[0].span.as_ref().expect("span");
        assert!(src[span.start.offset..span.end.offset].contains("quantity(40 m)"));
    }

    #[test]
    fn query_compatible_quantity_no_warning() {
        for unit in ["kg", "lb"] {
            let q = format!("query heavy:\n  ?dog a Animal\n    weight [ > quantity(40 {unit}) ]\n");
            assert!(query_dimension_diags(&q).is_empty(), "{unit}");
        }
    }

    #[test]
    fn query_bound_comparison_still_checked() {
        let q = "query heavy:\n  ?dog a Animal\n    weight [ ?w > quantity(40 m) ]\n";
        assert_eq!(query_dimension_diags(q).len(), 1);
    }

    #[test]
    fn query_untyped_float_property_not_checked() {
        let src = "\
concept Animal:
  has weight: optional float
query heavy:
  ?dog a Animal
    weight [ > quantity(40 m) ]
";
        assert!(dimension_diags(src).is_empty());
    }

    #[test]
    fn query_nested_and_existence_blocks_checked() {
        let nested = "query q:\n  ?dog a Animal\n    friend [ weight [ > quantity(40 m) ] ]\n";
        assert_eq!(query_dimension_diags(nested).len(), 1, "nested");
        let some = "query q:\n  ?dog a Animal\n  some:\n    ?dog weight [ > quantity(40 m) ]\n";
        assert_eq!(query_dimension_diags(some).len(), 1, "some:");
    }

    #[test]
    fn query_malformed_quantity_no_s008() {
        let q = "query q:\n  ?dog a Animal\n    weight [ > quantity(40 bogusunit) ]\n";
        assert!(query_dimension_diags(q).is_empty());
    }

    #[test]
    fn fact_dimension_mismatch_stays_error() {
        let diags = dimension_diags(&format!("{MASS_ANIMAL}fact rex a Animal\n  weight quantity(3 m)\n"));
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].severity, dolfin_diagnostic::Severity::Error);
    }

    // ── S010 missing required field ──────────────────────────────────────────

    const CLINIC: &str = "\
concept Clinic
concept Animal:
  has name: one string
  has nickname: optional string
  has toys: string
  has tags: any string
concept Dog:
  sub Animal
  has neutered: one boolean
concept Appointment:
  has clinic: one Clinic
  has notes: some string
  has vets: at least 2 string
concept Booking:
  has clinic: one Clinic
  has paid: one boolean
";

    /// S010 for `src`, with `other` indexed as a second file of the package.
    fn s010(src: &str, other: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let mut index = SymbolIndex::default();
        index.add_file("a.dlf", &file);
        index.add_file("b.dlf", &parse(other));
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::MISSING_REQUIRED_VALUE)
            .collect()
    }

    fn messages(diags: &[Diagnostic]) -> Vec<&str> {
        diags.iter().map(|d| d.message.as_str()).collect()
    }

    #[test]
    fn missing_one_field_emits_s010_on_fact_id() {
        let src = "fact c1 a Clinic\n\nfact visit a Appointment\n  notes \"x\"\n  vets \"a\", \"b\"\n";
        let diags = s010(src, CLINIC);
        assert_eq!(
            messages(&diags),
            ["missing required field `clinic` in fact `visit` (type `Appointment`)"]
        );
        let span = diags[0].span.as_ref().expect("span");
        assert_eq!(&src[span.start.offset..span.end.offset], "visit");
    }

    #[test]
    fn some_and_at_least_fields_are_required() {
        let src = "fact c1 a Clinic\n\nfact visit a Appointment\n  clinic c1\n";
        let diags = s010(src, CLINIC);
        assert_eq!(messages(&diags).len(), 2, "{diags:?}");
        assert!(diags[0].message.contains("`notes`") && diags[1].message.contains("`vets`"));
    }

    #[test]
    fn has_value_counts_as_set_s010() {
        let types = "concept Genre:\n  one of:\n    SciFi\n    Drama\n\
                     concept Movie:\n  has genre: one Genre\n\
                     concept SciFiMovie:\n  sub Movie with genre: = SciFi\n\
                     concept CultSciFi:\n  sub SciFiMovie\n\
                     concept Def:\n  equivalent to Movie with genre: = SciFi\n";
        let src = "fact sf a SciFiMovie\nfact cult a CultSciFi\nfact def a Def\nfact m a Movie\n";
        assert_eq!(messages(&s010(src, types)), ["missing required field `genre` in fact `m` (type `Movie`)"]);
    }

    #[test]
    fn satisfied_fields_no_s010() {
        let src = "fact c1 a Clinic\n\nfact visit a Appointment\n  clinic c1\n  notes \"x\"\n  vets \"a\", \"b\"\n";
        assert!(s010(src, CLINIC).is_empty(), "{:?}", s010(src, CLINIC));
    }

    #[test]
    fn dog_without_neutered_and_inherited_name() {
        let src = "fact rex a Dog\n  toys \"ball\"\n";
        assert_eq!(
            messages(&s010(src, CLINIC)),
            [
                "missing required field `name` in fact `rex` (type `Dog`)",
                "missing required field `neutered` in fact `rex` (type `Dog`)",
            ]
        );
        let ok = "fact rex a Dog\n  name \"Rex\"\n  neutered true\n  toys \"ball\"\n";
        assert!(s010(ok, CLINIC).is_empty(), "{:?}", s010(ok, CLINIC));
    }

    #[test]
    fn optional_and_any_fields_not_required() {
        // nickname (optional = 0..*) and tags (any) stay unset; toys is set.
        let src = "fact tom a Animal\n  name \"Tom\"\n  toys \"ball\"\n";
        assert!(s010(src, CLINIC).is_empty(), "{:?}", s010(src, CLINIC));
    }

    #[test]
    fn bare_field_is_required_s010() {
        // No cardinality keyword = required, 1..* (decision 2026-11-21).
        let src = "fact tom a Animal\n  name \"Tom\"\n";
        assert_eq!(
            messages(&s010(src, CLINIC)),
            ["missing required field `toys` in fact `tom` (type `Animal`)"]
        );
    }

    #[test]
    fn several_types_each_contribute_and_share_a_field() {
        let src = "fact c1 a Clinic\n\nfact v a Appointment, Booking\n  notes \"x\"\n  vets \"a\", \"b\"\n";
        assert_eq!(
            messages(&s010(src, CLINIC)),
            [
                "missing required field `clinic` in fact `v` (type `Appointment`)",
                "missing required field `paid` in fact `v` (type `Booking`)",
            ]
        );
    }

    #[test]
    fn nested_block_and_inverse_do_not_satisfy_the_fact() {
        let src = "\
fact c1 a Clinic
fact b a Booking
  paid true
  meta [
    clinic c1
  ]
fact b2 a Booking
  paid true
  is clinic of c1
";
        let diags = s010(src, CLINIC);
        assert_eq!(diags.len(), 2, "{diags:?}");
        assert!(diags.iter().all(|d| d.message.contains("`clinic`")));
    }

    #[test]
    fn qualified_property_satisfies_field() {
        let src = "fact c1 a Clinic\nfact b a Booking\n  b.paid true\n  b.clinic c1\n";
        assert!(s010(src, CLINIC).is_empty(), "{:?}", s010(src, CLINIC));
    }

    #[test]
    fn unresolved_type_gets_no_s010() {
        let src = "fact x a Ghost\n";
        assert!(s010(src, CLINIC).is_empty());
    }

    #[test]
    fn subtype_cannot_relax_inherited_one() {
        // Restrictions intersect down the hierarchy (clarification.md).
        let src = "concept Puppy:\n  sub Dog\n  has neutered: optional boolean\n\nfact p a Puppy\n  name \"P\"\n";
        assert_eq!(
            messages(&s010(src, CLINIC)),
            [
                "missing required field `neutered` in fact `p` (type `Puppy`)",
                "missing required field `toys` in fact `p` (type `Puppy`)",
            ]
        );
    }

    // ── S010 entailment (UX-9) ───────────────────────────────────────────────

    const TRUC: &str = "\
concept Truc:
  has link: one Truc
    symmetric

fact tete a Truc
  link pied

fact pied a Truc
";

    /// Every diagnostic of `src` under the manifest `reasoning` line given
    /// (`None`: no line).
    fn with_reasoning(src: &str, reasoning: Option<rowl::ReasoningSet>) -> Vec<Diagnostic> {
        let file = parse(src);
        let mut index = SymbolIndex::default();
        index.add_file("a.dlf", &file);
        index.set_reasoning(reasoning);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
    }

    fn codes(diags: &[Diagnostic], code: DiagnosticCode) -> Vec<&str> {
        diags.iter().filter(|d| d.code == code).map(|d| d.message.as_str()).collect()
    }

    const RDFS: Option<rowl::ReasoningSet> = Some(rowl::ReasoningSet { rdfs: true, owl: false });

    #[test]
    fn symmetric_link_from_other_fact_satisfies_field() {
        let d = with_reasoning(TRUC, None);
        assert!(codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty(), "{d:?}");
        assert!(codes(&d, DiagnosticCode::OWL_REASONING_OFF).is_empty(), "{d:?}");
        let owl = Some(rowl::ReasoningSet { rdfs: true, owl: true });
        assert!(codes(&with_reasoning(TRUC, owl), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
    }

    #[test]
    fn symmetric_link_with_owl_off_is_s010_and_s030() {
        let d = with_reasoning(TRUC, RDFS);
        assert_eq!(
            codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE),
            ["missing required field `link` in fact `pied` (type `Truc`)"]
        );
        assert_eq!(
            codes(&d, DiagnosticCode::OWL_REASONING_OFF),
            ["`link` is symmetric but OWL reasoning is off: inverse links won't be inferred"]
        );
        let w = d.iter().find(|d| d.code == DiagnosticCode::OWL_REASONING_OFF).unwrap();
        let span = w.span.as_ref().expect("span");
        assert_eq!(&TRUC[span.start.offset..span.end.offset], "symmetric");
        // `reasoning none` counts as a line too.
        let none = Some(rowl::ReasoningSet { rdfs: false, owl: false });
        assert_eq!(codes(&with_reasoning(TRUC, none), DiagnosticCode::OWL_REASONING_OFF).len(), 1);
    }

    #[test]
    fn transitive_with_owl_off_warns() {
        let src = "concept P:\n  has ancestor: P\n    transitive\n";
        assert_eq!(
            codes(&with_reasoning(src, RDFS), DiagnosticCode::OWL_REASONING_OFF),
            ["`ancestor` is transitive but OWL reasoning is off: chained links won't be inferred"]
        );
        assert!(codes(&with_reasoning(src, None), DiagnosticCode::OWL_REASONING_OFF).is_empty());
    }

    #[test]
    fn rule_head_field_never_s010() {
        let src = "\
concept Clinic
concept Booking:
  has clinic: one Clinic
rule assign:
  match:
    ?b a Booking
    ?c a Clinic
  then:
    ?b clinic ?c
fact c1 a Clinic
fact b a Booking
";
        let d = with_reasoning(src, RDFS);
        assert!(codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty(), "{d:?}");
    }

    // ── S031 rule restating an axiom (UX-10) ─────────────────────────────────

    const LINKSYM: &str = "rule linksym:\n  match:\n    ?a link ?b\n  then:\n    ?b link ?a\n";

    fn s031(src: &str, reasoning: Option<rowl::ReasoningSet>) -> Vec<Diagnostic> {
        with_reasoning(src, reasoning).into_iter().filter(|d| d.code == DiagnosticCode::RULE_RESTATES_AXIOM).collect()
    }

    /// `src` with the fix of `d` applied.
    fn apply_fix(src: &str, d: &Diagnostic) -> String {
        let fix = d.fix.as_ref().expect("fix");
        let [e] = &fix.edits[..] else { panic!("one edit") };
        format!("{}{}{}", &src[..e.span.start.offset], e.replacement, &src[e.span.end.offset..])
    }

    #[test]
    fn symmetric_rule_is_redundant_and_fix_deletes_it() {
        let src = format!("{TRUC}\n{LINKSYM}\nfact x a Truc\n  link tete\n");
        let d = s031(&src, None);
        let [w] = &d[..] else { panic!("{d:?}") };
        assert_eq!(w.severity, dolfin_diagnostic::Severity::Warning);
        assert_eq!(w.message, "rule `linksym` is redundant: `link` is declared symmetric");
        assert_eq!(apply_fix(&src, w), format!("{TRUC}\nfact x a Truc\n  link tete\n"));
        // Explicit `owl` too; renamed variables still match.
        let owl = Some(rowl::ReasoningSet { rdfs: true, owl: true });
        let renamed = format!("{TRUC}rule r:\n  match:\n    ?x link ?y\n  then:\n    ?y link ?x\n");
        assert_eq!(s031(&renamed, owl).len(), 1);
        // At end of file without a trailing newline, the fix stays in bounds.
        let eof = format!("{TRUC}{}", LINKSYM.trim_end());
        assert_eq!(apply_fix(&eof, &s031(&eof, None)[0]), TRUC);
    }

    #[test]
    fn rule_with_extra_condition_or_head_is_not_redundant() {
        let extra_match = format!("{TRUC}rule r:\n  match:\n    ?a link ?b\n    ?b a Truc\n  then:\n    ?b link ?a\n");
        assert!(s031(&extra_match, None).is_empty());
        let extra_head = format!("{TRUC}rule r:\n  match:\n    ?a link ?b\n  then:\n    ?b link ?a\n    ?a link ?a\n");
        assert!(s031(&extra_head, None).is_empty());
        let same_dir = format!("{TRUC}rule r:\n  match:\n    ?a link ?b\n  then:\n    ?a link ?b\n");
        assert!(s031(&same_dir, None).is_empty());
        let constant = format!("{TRUC}rule r:\n  match:\n    ?a link tete\n  then:\n    tete link ?a\n");
        assert!(s031(&constant, None).is_empty());
        // Not symmetric: nothing to restate.
        let plain = "concept T:\n  has link: T\nrule r:\n  match:\n    ?a link ?b\n  then:\n    ?b link ?a\n";
        assert!(s031(plain, None).is_empty());
    }

    #[test]
    fn transitive_rule_is_redundant_in_either_order() {
        let decl = "concept P:\n  has ancestor: P\n    transitive\n";
        for body in ["?a ancestor ?b\n    ?b ancestor ?c", "?y ancestor ?z\n    ?x ancestor ?y"] {
            let head = if body.starts_with("?a") { "?a ancestor ?c" } else { "?x ancestor ?z" };
            let src = format!("{decl}rule anc:\n  match:\n    {body}\n  then:\n    {head}\n");
            assert_eq!(
                s031(&src, None).iter().map(|d| d.message.as_str()).collect::<Vec<_>>(),
                ["rule `anc` is redundant: `ancestor` is declared transitive"],
                "{src}"
            );
        }
        // Head vars not lined up, or a degenerate chain.
        for (body, head) in [("?a ancestor ?b\n    ?b ancestor ?c", "?c ancestor ?a"), ("?a ancestor ?a\n    ?a ancestor ?c", "?a ancestor ?c")] {
            let src = format!("{decl}rule anc:\n  match:\n    {body}\n  then:\n    {head}\n");
            assert!(s031(&src, None).is_empty(), "{src}");
        }
    }

    #[test]
    fn inverse_rule_is_redundant_either_side() {
        for (m, h) in [("parent", "child"), ("child", "parent")] {
            let src = format!("{PARENTS}rule inv:\n  match:\n    ?a {m} ?b\n  then:\n    ?b {h} ?a\n");
            let d = s031(&src, RDFS);
            assert_eq!(
                d.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(),
                [format!("rule `inv` is redundant: `{h}` is declared inverse of `{m}`")],
            );
            assert_eq!(d[0].severity, dolfin_diagnostic::Severity::Warning);
            assert!(d[0].fix.is_some());
        }
    }

    #[test]
    fn owl_off_symmetric_rule_is_a_hint_without_fix() {
        let src = format!("{TRUC}{LINKSYM}");
        let d = s031(&src, RDFS);
        let [h] = &d[..] else { panic!("{d:?}") };
        assert_eq!(h.severity, dolfin_diagnostic::Severity::Hint);
        assert_eq!(h.message, "enable OWL reasoning instead of rule `linksym`: `link` is declared symmetric");
        assert!(h.fix.is_none());
        let none = Some(rowl::ReasoningSet { rdfs: false, owl: false });
        assert_eq!(s031(&src, none)[0].severity, dolfin_diagnostic::Severity::Hint);
    }

    const PARENTS: &str = "\
concept Human:
  has parent: one Human
  has child: any Human
    inverse of parent
";

    #[test]
    fn inverse_line_from_other_fact_satisfies_field() {
        // `is parent of kid` in `mum`: `kid parent mum`.
        let src = format!("{PARENTS}fact kid a Human\nfact mum a Human\n  parent mum\n  is parent of kid\n");
        let d = with_reasoning(&src, RDFS);
        assert!(codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty(), "{d:?}");
    }

    #[test]
    fn declared_inverse_satisfies_field_both_ways() {
        // `child kid` in `mum` entails `kid parent mum`, owl off or not.
        let src = format!("{PARENTS}fact kid a Human\nfact mum a Human\n  parent mum\n  child kid\n");
        assert!(codes(&with_reasoning(&src, RDFS), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
        // `is child of mum` in `kid`: `mum child kid`, so `kid parent mum`.
        let src = format!("{PARENTS}fact mum a Human\n  parent mum\nfact kid a Human\n  is child of mum\n");
        let none = Some(rowl::ReasoningSet { rdfs: false, owl: false });
        assert!(codes(&with_reasoning(&src, none), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
        // Declared on the other side (`parent` names `child`) works the same.
        let flipped = "concept Human:\n  has child: any Human\n  has parent: one Human\n    inverse of child\n";
        let src = format!("{flipped}fact kid a Human\nfact mum a Human\n  parent mum\n  child kid\n");
        assert!(codes(&with_reasoning(&src, RDFS), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
    }

    #[test]
    fn inverse_from_other_file_satisfies_field() {
        let src = "fact kid a Human\n";
        let other = format!("{PARENTS}fact mum a Human\n  parent mum\n  child kid\n");
        assert!(s010(src, &other).is_empty(), "{:?}", s010(src, &other));
    }

    #[test]
    fn symmetric_link_on_another_fact_does_not_count() {
        // `tete link pied` only gives `pied link tete`, nothing on `x`.
        let src = format!("{TRUC}\nfact x a Truc\n");
        assert_eq!(
            codes(&with_reasoning(&src, None), DiagnosticCode::MISSING_REQUIRED_VALUE),
            ["missing required field `link` in fact `x` (type `Truc`)"]
        );
    }

    // ── Mapping `to:` templates (spec §5, benefit #2) ────────────────────────

    fn all_diags(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let index = make_index(&file);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
    }

    const MAPPING_SCHEMA: &str = "\
concept Stop:
  has name: one string
  has route: optional int
";

    /// The whole point of Phase 6: a typo'd property inside `to:` is an error,
    /// with the same S004 shape a hand-written fact would get.
    #[test]
    fn typo_property_in_mapping_template_emits_s004() {
        let src = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
    fact ap:{{?id}} a Stop
      nmae ?label
"
        );
        let diags: Vec<_> = all_diags(&src)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
            .collect();
        assert_eq!(diags.len(), 1, "expected exactly one S004, got: {:?}", diags);
        assert!(diags[0].message.contains("nmae"), "{}", diags[0].message);
        assert!(
            diags[0].message.contains("mapping template `ap:{?id}`"),
            "the diagnostic must name the template it came from: {}",
            diags[0].message
        );
        // …and the same diagnostic a hand-written fact with the same typo gets,
        // down to the code and the "did you mean …?" affordance.
        let hand_written = format!(
            "{MAPPING_SCHEMA}
fact zaventem a Stop
  nmae \"Zaventem\"
"
        );
        // Errors only: the fact also gets the "Declare property" companion hint.
        let fact_diags: Vec<_> = all_diags(&hand_written)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY && d.severity == Severity::Error)
            .collect();
        assert_eq!(fact_diags.len(), 1);
        assert_eq!(diags[0].severity, fact_diags[0].severity);
        assert_eq!(diags[0].help, fact_diags[0].help);
        assert_eq!(
            diags[0].message.replace("mapping template `ap:{?id}`", "fact `zaventem`"),
            fact_diags[0].message,
        );
    }

    /// The correctly-spelled version of the same mapping is clean.
    #[test]
    fn known_property_in_mapping_template_is_clean() {
        let src = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
    fact ap:{{?id}} a Stop
      name ?label
"
        );
        let diags = all_diags(&src);
        assert!(diags.is_empty(), "expected no diagnostics, got: {:?}", diags);
    }

    /// An unknown concept after `a` is an error too, exactly as in a fact.
    #[test]
    fn unknown_type_in_mapping_template_emits_s001() {
        let src = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
  to:
    fact ap:{{?id}} a Stpo
"
        );
        let diags: Vec<_> = all_diags(&src)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE)
            .collect();
        assert_eq!(
            diags.len(),
            1,
            "expected one unresolved-type diagnostic for `Stpo`, got: {diags:?}"
        );
        assert!(diags[0].message.contains("Stpo"), "{diags:?}");
    }

    /// The spec §10 example is written entirely against external vocabularies
    /// (`transit:`, `wgs84_pos:`), which the package cannot declare. It must
    /// analyse clean — an error on it would light up the canonical example in
    /// every editor.
    #[test]
    fn spec_example_mapping_has_no_diagnostics() {
        let src = "\
prefix <http://airport.example.com/> as ap
prefix <http://vocab.org/transit/terms/> as transit
prefix <http://www.w3.org/2003/01/geo/wgs84_pos#> as wgs84_pos

mapping from <package://Airport.csv> as CSV
  map:
    id as ?id
    stop as ?stop
    latitude as ?lat
    longitude as ?long
  to:
    fact ap:{?id} a transit:Stop
      transit:route {?stop} as int
      wgs84_pos:lat {?lat}
      wgs84_pos:long {?long}
";
        let diags = all_diags(src);
        assert!(diags.is_empty(), "expected no diagnostics, got: {:?}", diags);
    }

    /// Two mappings reading the same CSV are not a duplicate declaration — a
    /// mapping declares no name at all.
    #[test]
    fn two_mappings_are_not_duplicate_declarations() {
        let src = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
  to:
    fact ap:{{?id}} a Stop

mapping from <package://stops.csv> as CSV
  map:
    id as ?id
  to:
    fact bp:{{?id}} a Stop
"
        );
        let diags: Vec<_> = all_diags(&src)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::DUPLICATE_DECLARATION)
            .collect();
        assert!(diags.is_empty(), "unexpected duplicate diagnostics: {:?}", diags);
    }

    /// The `to:` walk is format-blind: a JSON or XPath mapping (`for each`,
    /// path bindings) gets exactly the diagnostics of the same CSV mapping.
    #[allow(clippy::type_complexity)]
    fn csv_vs_json(
        to: &str,
    ) -> (Vec<(DiagnosticCode, String)>, Vec<(DiagnosticCode, String)>, Vec<(DiagnosticCode, String)>) {
        let csv = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
{to}"
        );
        let json = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.json> as JSONPath
  for each \"$.stops[?(@.id)]\"
  map:
    \"$.id\" as ?id
    \"$['label?']\" as ?label
  to:
{to}"
        );
        let xpath = format!(
            "{MAPPING_SCHEMA}
mapping from <package://stops.xml> as XPath
  for each \"//stop[@kind='a?b']\"
  map:
    \"@id\" as ?id
    \"label[2]/text()\" as ?label
  to:
{to}"
        );
        let codes = |src: &str| all_diags(src).into_iter().map(|d| (d.code, d.message)).collect();
        (codes(&csv), codes(&json), codes(&xpath))
    }

    /// `resolve_mapping`: an unknown type after `a` resolves the same way
    /// for CSV, JSON and XPath.
    #[test]
    fn json_mapping_resolves_types_like_csv() {
        let (csv, json, xpath) = csv_vs_json("    fact ap:{?id} a Stpo\n      name ?label\n");
        assert!(csv.iter().any(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Stpo")), "{csv:?}");
        assert_eq!(csv, json);
        assert_eq!(csv, xpath);
    }

    /// `validate_mappings`: a typo'd property is the same S004 for CSV, JSON
    /// and XPath.
    #[test]
    fn json_mapping_validates_like_csv() {
        let (csv, json, xpath) = csv_vs_json("    fact ap:{?id} a Stop\n      nmae ?label\n");
        assert!(csv.iter().any(|(c, _)| *c == DiagnosticCode::UNKNOWN_PROPERTY), "{csv:?}");
        assert_eq!(csv, json);
        assert_eq!(csv, xpath);
        let (csv, json, xpath) = csv_vs_json("    fact ap:{?id} a Stop\n      name ?label\n");
        assert!(csv.is_empty() && json.is_empty() && xpath.is_empty(), "{csv:?} / {json:?} / {xpath:?}");
    }

    /// Spreadsheet mappings (S5) resolve and validate exactly like the same CSV
    /// mapping: `sheet` / `header row` change nothing in the `to:` walk.
    #[test]
    fn sheet_mapping_validates_like_csv() {
        for to in [
            "    fact ap:{?id} a Stpo\n      name ?label\n",
            "    fact ap:{?id} a Stop\n      nmae ?label\n",
            "    fact ap:{?id} a Stop\n      name ?label\n",
        ] {
            let (csv, _, _) = csv_vs_json(to);
            for format in ["XLSX", "ODS"] {
                let sheet = format!(
                    "{MAPPING_SCHEMA}
mapping from <package://stops.xlsx> as {format}
  sheet \"Stops ?id\"
  header row 3
  map:
    id as ?id
    label as ?label
  to:
{to}"
                );
                let got: Vec<_> = all_diags(&sheet).into_iter().map(|d| (d.code, d.message)).collect();
                assert_eq!(got, csv, "{format}: {to}");
            }
        }
    }

    /// Diagnostics with import `http://ex.org/hr` (namespace `org.hr`,
    /// stem `http://ex.org/hr#`) defining only `Employee`.
    fn with_hr_import(src: &str) -> Vec<Diagnostic> {
        with_import(src, &["Employee"], &[]).0
    }

    /// Diagnostics and resolution with import `http://ex.org/hr` (namespace
    /// `org.hr`, stem `http://ex.org/hr#`) defining `defined`, of which
    /// `properties` are properties.
    fn with_import(
        src: &str,
        defined: &[&str],
        properties: &[&str],
    ) -> (Vec<Diagnostic>, crate::resolve::ResolvedFile) {
        let file = parse(src);
        let mut index = make_index(&file);
        let iris = |names: &[&str]| names.iter().map(|n| format!("http://ex.org/hr#{n}")).collect();
        index.set_imports(&[rowl::ImportedOntology {
            iri: "http://ex.org/hr".to_string(),
            version: None,
            namespaces: vec![(
                rowl::QualifiedName::new(vec!["org".into(), "hr".into()], None),
                "http://ex.org/hr#".to_string(),
            )],
            defined: iris(defined),
            properties: iris(properties),
            ..Default::default()
        }]);
        let resolved = make_resolved(&file, &index);
        (validate(&file, &index, &resolved), resolved)
    }

    #[test]
    fn fact_with_imported_properties_and_nested_hints_adds_no_diagnostic() {
        let src = "prefix org.hr as hr\n\
fact alice a hr:Employee\n  hr:worksFor alice\n  is hr:worksFor of alice\n  aCreation [\n    a Creation\n    hr:aCreation [\n      a Nowhere\n      rdfs:label \"x\"\n    ]\n  ]\n";
        let (diags, resolved) =
            with_import(src, &["Employee", "Creation", "worksFor", "aCreation"], &["worksFor", "aCreation"]);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(resolved.unresolved().count(), 0);
        let iris: Vec<_> = resolved.refs.iter().filter_map(|r| r.resolved.as_deref()).collect();
        for iri in ["http://ex.org/hr#worksFor", "http://ex.org/hr#aCreation", "http://ex.org/hr#Creation"] {
            assert!(iris.contains(&iri), "{iri} not in {iris:?}");
        }
    }

    #[test]
    fn fact_bare_property_defined_by_one_import_is_not_unknown() {
        let src = "prefix org.hr as hr\nfact a1 a hr:Employee\n  worksFor a1\n";
        let (diags, _) = with_import(src, &["Employee", "worksFor"], &["worksFor"]);
        assert!(diags.iter().all(|d| d.code != DiagnosticCode::UNKNOWN_PROPERTY), "{diags:?}");
    }

    #[test]
    fn symbol_not_exported_by_import_is_flagged() {
        for src in [
            "prefix <http://ex.org/hr#> as hr\nconcept Boss:\n  sub hr:Ghost\n",
            "prefix org.hr as hr\nconcept Boss:\n  sub hr:Ghost\n",
            "concept Boss:\n  sub org.hr.Ghost\n",
        ] {
            let diags = with_hr_import(src);
            assert_eq!(diags.len(), 1, "{src}: {diags:?}");
            assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
            assert!(diags[0].message.contains("`http://ex.org/hr`"), "{}", diags[0].message);
        }
    }

    /// Diagnostics with FOAF imported (namespace `com.xmlns.foaf`) defining
    /// only `Agent` and `name`.
    fn with_foaf_import(src: &str) -> Vec<Diagnostic> {
        let file = parse(src);
        let mut index = make_index(&file);
        index.set_imports(&[rowl::ImportedOntology {
            iri: "http://xmlns.com/foaf/0.1/".to_string(),
            version: None,
            namespaces: vec![(
                rowl::QualifiedName::new(vec!["com".into(), "xmlns".into(), "foaf".into()], None),
                "http://xmlns.com/foaf/0.1/".to_string(),
            )],
            defined: ["http://xmlns.com/foaf/0.1/Agent", "http://xmlns.com/foaf/0.1/name"]
                .map(String::from)
                .into(),
            ..Default::default()
        }]);
        let resolved = make_resolved(&file, &index);
        validate(&file, &index, &resolved)
    }

    #[test]
    fn standard_prefix_into_import_is_checked() {
        for src in ["concept Gadget:\n  sub foaf:Agentx\n", "concept Gadget:\n  sub foaf.Agentx\n"] {
            let diags = with_foaf_import(src);
            assert_eq!(diags.len(), 1, "{src}: {diags:?}");
            assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
            assert!(diags[0].message.contains("is not defined by import `http://xmlns.com/foaf/0.1/`"), "{}", diags[0].message);
        }
        for src in [
            "concept Gadget:\n  sub foaf:Agent\n",
            "concept Gadget:\n  sub owl:Thing\n",
            // The file's own `foaf` prefix wins: not FOAF, unchecked.
            "prefix <http://ex.org/f#> as foaf\nconcept Gadget:\n  sub foaf:Agentx\n",
        ] {
            let diags = with_foaf_import(src);
            assert!(diags.is_empty(), "{src}: {diags:?}");
        }
    }

    #[test]
    fn symbol_exported_by_import_is_clean() {
        for src in [
            "prefix <http://ex.org/hr#> as hr\nconcept Boss:\n  sub hr:Employee\n",
            "prefix org.hr as hr\nconcept Boss:\n  sub hr:Employee\n",
            "concept Boss:\n  sub org.hr.Employee\n",
        ] {
            assert!(with_hr_import(src).is_empty(), "{src}");
        }
    }

    /// `with p: = hr:x` checks the value against the import like a type name;
    /// a bare value is a local fact and stays clean.
    #[test]
    fn restriction_value_into_import_is_checked() {
        // any: doc1 sets no knows; this test is about import resolution, not S010.
        let base = "prefix <http://ex.org/hr#> as hr\nconcept Person:\n  has knows: any Person\nfact doc1 a Person\nconcept Boss:\n";
        let diags = with_hr_import(&format!("{base}  sub Person with knows: = hr:Ghost\n"));
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
        assert!(diags[0].message.contains("`hr:Ghost` is not defined by import"), "{}", diags[0].message);
        assert!(diags[0].span.is_some(), "{diags:?}");
        for v in ["hr:Employee", "doc1"] {
            let diags = with_hr_import(&format!("{base}  sub Person with knows: = {v}\n"));
            assert!(diags.is_empty(), "{v}: {diags:?}");
        }
    }

    #[test]
    fn alias_resolves_through_import() {
        let ok = "prefix org.hr as hr\nalias hr:Employee as Emp\nconcept X:\n  sub Emp\n";
        assert!(with_hr_import(ok).is_empty());
        // A bad target is reported on the alias line (dolfin-lsp-core), not at `sub G`.
        let bad = "prefix org.hr as hr\nalias hr:Ghost as G\nconcept X:\n  sub G\n";
        assert!(with_hr_import(bad).is_empty());
    }

    /// Fact and mapping types resolve through prefixes and aliases into the
    /// import like `sub` does: clean when defined, S012 (once) when not.
    #[test]
    fn fact_and_mapping_types_resolve_through_import() {
        for ty in ["hr:Employee", "org.hr.Employee", "Emp"] {
            let src = format!("prefix org.hr as hr\nalias hr:Employee as Emp\nfact bob a {ty}\n");
            assert!(with_hr_import(&src).is_empty(), "{src}: {:?}", with_hr_import(&src));
        }
        let diags = with_hr_import("prefix org.hr as hr\nfact bob a hr:Ghost\n");
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
        // Quoted as written: colon for a prefixed name, dots for a dotted one.
        assert!(diags[0].message.contains("`hr:Ghost` is not defined by import"), "{}", diags[0].message);
        assert!(!diags[0].message.contains("hr.Ghost"), "{}", diags[0].message);
        let diags = with_hr_import("fact bob a org.hr.Ghost\n");
        assert!(diags[0].message.contains("`org.hr.Ghost` is not defined by import"), "{}", diags[0].message);
        let diags = with_hr_import("fact bob a Nope\n");
        let s001: Vec<_> = diags.iter().filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE).collect();
        assert_eq!(s001.len(), 1, "{diags:?}");
        assert!(s001[0].message.contains("Nope"), "{diags:?}");
        // Mapping `to:` types: an unprefixed alias of an import type.
        let mapping = "prefix org.hr as hr\nalias hr:Employee as Emp\n\
            mapping from <package://e.csv> as CSV\n  map:\n    id as ?id\n  to:\n    fact e:{?id} a Emp\n";
        assert!(with_hr_import(mapping).is_empty(), "{:?}", with_hr_import(mapping));
    }

    #[test]
    fn prefix_outside_imports_stays_opaque() {
        let src = "prefix <http://other.org/x#> as x\nconcept Boss:\n  sub x:Anything\n";
        assert!(with_hr_import(src).is_empty());
    }

    // ── S004 "Declare property" fix on a fact ───────────────────────────────

    /// The declare fix of `src`'s first unknown property: on the S004 itself
    /// or on its companion hint.
    fn declare_fix(src: &str) -> Option<FixSuggestion> {
        s004(src)
            .into_iter()
            .filter_map(|d| d.fix)
            .find(|f| f.description.starts_with("Declare property"))
    }

    /// `src` with the fix's same-file edits applied, by byte offset.
    fn apply(src: &str, fix: &FixSuggestion) -> String {
        let mut out = src.to_owned();
        let mut edits: Vec<_> = fix.edits.iter().collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.span.start.offset));
        for e in edits {
            assert!(e.file.is_empty(), "same-file edit expected: {e:?}");
            out.replace_range(e.span.start.offset..e.span.end.offset, &e.replacement);
        }
        out
    }

    /// Every diagnostic of a full analysis of `src` (validate + types).
    fn analyzed(src: &str) -> Vec<Diagnostic> {
        crate::analyze(parse(src)).diagnostics
    }

    /// Fixtures it runs on write `any` on fields the facts leave unset: the
    /// tests are about the declare fix, not S010 (no keyword is `1..*`).
    fn assert_clean_after(src: &str) -> String {
        let fix = declare_fix(src).expect("declare fix");
        let out = apply(src, &fix);
        let left = analyzed(&out);
        assert!(left.is_empty(), "{out}\n{left:?}");
        out
    }

    #[test]
    fn s004_fact_unknown_property_offers_declare_has() {
        let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\n";
        let fix = declare_fix(src).expect("declare fix");
        assert_eq!(fix.description, "Declare property `weight: int` in `Animal`");
        assert_eq!(fix.edits.len(), 1);
        assert_eq!(fix.edits[0].replacement, "\n  has weight: any int");
        let out = assert_clean_after(src);
        assert!(out.starts_with("concept Animal:\n  has name: any string\n  has weight: any int\n"), "{out}");
    }

    #[test]
    fn declare_fix_field_is_not_required() {
        // `tom` sets no weight: the declared field must not raise S010 on it.
        // any: the test is about the declare fix, not S010.
        let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\nfact tom a Animal\n";
        let out = assert_clean_after(src);
        assert!(out.contains("  has weight: any int\n"), "{out}");
    }

    #[test]
    fn declare_bodyless_concept() {
        let src = "concept Animal\nfact rex a Animal\n  weight 12\n";
        let out = assert_clean_after(src);
        assert!(out.starts_with("concept Animal:\n  has weight: any int\nfact"), "{out}");
        // `concept Animal:` with no body is not valid input.
        assert!(parse_ontology("concept Animal:\n").ontology.is_none());
    }

    #[test]
    fn typo_keeps_replace_and_adds_declare_hint() {
        let src = "concept Animal:\n  has weight: int\nfact rex a Animal\n  wieght 12\n";
        let d = s004(src);
        assert_eq!(d.len(), 2, "{d:?}");
        assert_eq!(d[0].fix.as_ref().unwrap().description, "Replace with `weight`");
        assert_eq!(d[1].severity, Severity::Hint);
        assert_eq!(d[1].span, d[0].span);
        assert_eq!(d[1].fix.as_ref().unwrap().edits[0].replacement, "\n  has wieght: any int");
    }

    #[test]
    fn untyped_or_unknown_type_fact_no_declare_fix() {
        // A fact always has a type (`fact f a T`): an untyped fact does not parse.
        assert!(parse_ontology("fact f\n  weight 12\n").ontology.is_none());
        for src in ["fact f a Nope\n  weight 12\n"] {
            let d = s004(src);
            assert_eq!(d.len(), 1, "{src}: {d:?}");
            assert!(d[0].fix.is_none(), "{src}");
        }
    }

    #[test]
    fn insert_after_axioms_and_before_iri_name() {
        let axiom = "concept Animal:\n  has parent: any Animal\n    transitive\nfact rex a Animal\n  weight 12\n";
        let out = assert_clean_after(axiom);
        assert!(out.contains("    transitive\n  has weight: any int\nfact"), "{out}");

        let iri = "concept Animal:\n  has name: any string\n    @iri_name <http://ex.org/name>\nfact rex a Animal\n  weight 12\n";
        let out = assert_clean_after(iri);
        assert!(out.starts_with("concept Animal:\n  has weight: any int\n  has name: any string\n"), "{out}");
    }

    #[test]
    fn literal_type_mapping_uses_primitive_names() {
        use rowl::PrimitiveKind as P;
        let cases = [
            ("\"x\"", P::String.name().to_owned()),
            ("1.5", P::Float.name().to_owned()),
            ("true", P::Boolean.name().to_owned()),
            ("date(March 15th 2025)", P::Date.name().to_owned()),
            ("list(1, 2)", format!("list of {}", P::Int.name())),
            ("other", "Animal".to_owned()),
        ];
        for (value, ty) in cases {
            let src = format!("concept Animal:\n  has name: any string\nfact other a Animal\nfact rex a Animal\n  weight {value}\n");
            let fix = declare_fix(&src).unwrap_or_else(|| panic!("{value}: no fix"));
            let decl = if ty.starts_with("list of") { ty } else { format!("any {ty}") };
            assert_eq!(fix.edits[0].replacement, format!("\n  has weight: {decl}"), "{value}");
            assert_clean_after(&src);
        }
        for value in ["<http://ex.org/x>", "quantity(12 kg)"] {
            let src = format!("concept Animal:\n  has name: any string\nfact rex a Animal\n  weight {value}\n");
            assert!(declare_fix(&src).is_none(), "{value}");
        }
    }

    #[test]
    fn mixed_literals_fall_back_to_string_and_reanalyse_clean() {
        let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\n  weight \"x\"\n";
        // Both lines are S004; each sees every value of the fact.
        let one_line = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12, \"x\"\n";
        assert_clean_after(one_line);
        let fix = declare_fix(src).expect("declare fix");
        assert_eq!(fix.edits[0].replacement, format!("\n  has weight: any {}", rowl::PrimitiveKind::String.name()));
        assert_clean_after(src);
    }

    #[test]
    fn indent_follows_file_or_default() {
        let four = "concept Animal:\n    has name: string\nfact rex a Animal\n  weight 12\n";
        assert_eq!(declare_fix(four).unwrap().edits[0].replacement, "\n    has weight: any int");
        let four_bodyless = "concept Animal\nconcept Plant:\n    has name: string\nfact rex a Animal\n  weight 12\n";
        assert_eq!(declare_fix(four_bodyless).unwrap().edits[0].replacement, ":\n    has weight: any int");
        let none = "concept Animal\nfact rex a Animal\n  weight 12\n";
        let pad = " ".repeat(rowl::DEFAULT_INDENT);
        assert_eq!(declare_fix(none).unwrap().edits[0].replacement, format!(":\n{pad}has weight: any int"));
    }

    #[test]
    fn name_clash_with_concept_gets_no_fix() {
        let src = "concept Animal:\n  has name: string\nconcept Size\nfact rex a Animal\n  Size 12\n";
        assert!(declare_fix(src).is_none());
    }

    #[test]
    fn two_facts_same_unknown_property_identical_edits() {
        let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\nfact tom a Animal\n  weight 3\n";
        let fixes: Vec<_> = s004(src).into_iter().filter_map(|d| d.fix).collect();
        assert_eq!(fixes.len(), 2);
        let (a, b) = (&fixes[0].edits[0], &fixes[1].edits[0]);
        assert_eq!((a.span, &a.replacement), (b.span, &b.replacement));
        // One applied fix clears both (batch application is out of scope).
        let out = assert_clean_after(src);
        assert_eq!(out.matches("has weight").count(), 1);
    }

    #[test]
    fn nested_block_gets_no_declare_fix() {
        let src = "concept Animal:\n  has owner: Animal\nfact rex a Animal\n  owner [\n    weight 12\n  ]\n";
        let d = s004(src);
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(d[0].fix.is_none());
    }

    #[test]
    fn query_unknown_property_gets_no_declare_fix() {
        let src = "concept Animal:\n  has name: string\nquery q:\n  ?x a Animal\n    weight ?y\n";
        assert!(declare_fix(src).is_none());
    }

    #[test]
    fn inverse_gets_fix_only_when_range_resolves() {
        // `is owns of alice`: `owns` is a field of alice's concept, holding a Pet.
        let src = "concept Person:\n  has name: any string\nconcept Pet\nfact alice a Person\nfact rex a Pet\n  is owns of alice\n";
        let fix = declare_fix(src).expect("declare fix");
        assert_eq!(fix.description, "Declare property `owns: Pet` in `Person`");
        let out = assert_clean_after(src);
        assert!(out.contains("  has name: any string\n  has owns: any Pet\n"), "{out}");
        // Untyped current fact: no range, no fix.
        let src = "concept Person:\n  has name: string\nfact alice a Person\nfact rex a Nope\n  is owns of alice\n";
        assert!(declare_fix(src).is_none());
        // `alice` not a fact of this file: no owner, no fix.
        let src = "concept Person:\n  has name: string\nconcept Pet\nfact rex a Pet\n  is owns of bob\n";
        assert!(declare_fix(src).is_none());
        // ponytail: the parser yields `Named` for `is p of x`; `:x` (a
        // `Reference`) points at the package namespace and gets no fix.
    }

}

#[cfg(test)]
mod export_tests {
    use super::*;
    use rowl::parser::parse_ontology;

    const QUERY: &str = "\
concept Etudiant:
  has numero: string
  has nom: string
query bulletin:
  ?e a Etudiant
    numero ?num
    nom ?nom
  return
    Numero ?num
    ?nom
";

    fn diags(src: &str) -> Vec<Diagnostic> {
        let parsed = parse_ontology(src);
        let errors = format!("{:?}", parsed.errors());
        let file = parsed.ontology.unwrap_or_else(|| panic!("parse failed: {errors}"));
        let index = SymbolIndex::from_file(&file);
        let resolved = crate::resolve::resolve_file(&file, &index);
        validate(&file, &index, &resolved)
    }

    /// The source text each diagnostic of `code` points at.
    fn at(src: &str, code: DiagnosticCode) -> Vec<String> {
        diags(src)
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| {
                let s = d.span.expect("span");
                src[s.start.offset..s.end.offset].to_string()
            })
            .collect()
    }

    fn export_codes(src: &str) -> Vec<DiagnosticCode> {
        diags(src).into_iter().map(|d| d.code).filter(|c| matches!(c, DiagnosticCode::Semantic(21..=28))).collect()
    }

    fn named(map: &str, to: &str) -> String {
        format!("{QUERY}\nexport\n  from query bulletin\n{map}  to:\n{to}")
    }

    #[test]
    fn clean_named_and_inline_exports() {
        let src = named("  map:\n    \"Numéro\" as ?num\n    Nom as ?nom as string\n", "    <export://b.xlsx> as XLSX\n    sheet \"S1\"\n");
        assert_eq!(export_codes(&src), vec![]);
        let src = format!("{QUERY}\nexport\n  from query bulletin\n  to:\n    <export://b.csv> as CSV\n");
        assert_eq!(export_codes(&src), vec![]);
        let src = format!(
            "{QUERY}\nexport\n  from:\n    ?e a Etudiant\n      nom ?nom\n  map:\n    \"$.nom\" as ?nom\n      order desc\n  to:\n    <export://dir/b.json> as JSONPath\n    for each \"$.etudiants[*]\"\n"
        );
        assert_eq!(export_codes(&src), vec![]);
    }

    #[test]
    fn unknown_query_s021() {
        let src = format!("{QUERY}\nexport\n  from query bultin\n  to:\n    <export://b.csv> as CSV\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_UNKNOWN_QUERY), vec!["bultin"]);
        // a concept is not a query
        let src = format!("{QUERY}\nexport\n  from query Etudiant\n  to:\n    <export://b.csv> as CSV\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_UNKNOWN_QUERY), vec!["Etudiant"]);
    }

    fn s021(src: &str) -> Vec<Diagnostic> {
        diags(src).into_iter().filter(|d| d.code == DiagnosticCode::EXPORT_UNKNOWN_QUERY).collect()
    }

    #[test]
    fn unknown_query_s021_suggests_close_query() {
        let src = format!("{QUERY}\nexport\n  from query bultin\n  to:\n    <export://b.csv> as CSV\n");
        let d = s021(&src);
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(d[0].help.as_deref().unwrap_or("").contains("did you mean `bulletin`?"), "{:?}", d[0].help);
        let fix = d[0].fix.as_ref().expect("S021 fix");
        assert_eq!(fix.edits.len(), 1);
        assert_eq!(fix.edits[0].replacement, "bulletin");
        // Fix anchors on the name only, not the whole `from …` line.
        let sp = &fix.edits[0].span;
        assert_eq!(&src[sp.start.offset..sp.end.offset], "bultin");
    }

    #[test]
    fn unknown_query_s021_no_suggestion_when_far_or_concept() {
        for name in ["zzzzzz", "Etudiant"] {
            let src = format!("{QUERY}\nexport\n  from query {name}\n  to:\n    <export://b.csv> as CSV\n");
            let d = s021(&src);
            assert_eq!(d.len(), 1, "{name}: {d:?}");
            assert!(d[0].help.is_none() && d[0].fix.is_none(), "{name}: {:?}", d[0]);
        }
    }

    #[test]
    fn unbound_column_s022() {
        // checked against the returned variable, not the `Numero` label
        let src = named("  map:\n    Numero as ?Numero\n    N as ?num\n", "    <export://b.csv> as CSV\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_UNBOUND_COLUMN), vec!["Numero as ?Numero"]);
        let src = format!("{QUERY}\nexport\n  from:\n    ?e a Etudiant\n      nom ?nom\n  map:\n    Nom as ?nom\n    X as ?num\n  to:\n    <export://b.csv> as CSV\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_UNBOUND_COLUMN), vec!["X as ?num"]);
    }

    #[test]
    fn modifiers_with_named_query_s023() {
        let src = named("  map:\n    N as ?num\n      order asc\n", "    <export://b.csv> as CSV\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_MODIFIER_ON_NAMED), vec!["N as ?num"]);
        let src = named("  map:\n    N as ?num\n    limit 3\n", "    <export://b.csv> as CSV\n");
        let got = at(&src, DiagnosticCode::EXPORT_MODIFIER_ON_NAMED);
        assert_eq!(got.len(), 1);
        assert!(got[0].starts_with("map:"), "{got:?}");
    }

    #[test]
    fn header_line_for_format_s024() {
        let src = named("", "    <export://b.csv> as CSV\n    sheet \"S\"\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_HEADER_LINE), vec!["sheet \"S\""]);
        let src = named("", "    <export://b.xlsx> as XLSX\n    for each \"$[*]\"\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_HEADER_LINE), vec!["for each \"$[*]\""]);
    }

    #[test]
    fn header_row_and_inline_without_map_are_parse_errors() {
        let src = named("", "    <export://b.xlsx> as XLSX\n    header row 2\n");
        assert!(parse_ontology(&src).ontology.is_none());
        let src = format!("{QUERY}\nexport\n  from:\n    ?e a Etudiant\n  to:\n    <export://b.csv> as CSV\n");
        assert!(parse_ontology(&src).ontology.is_none());
    }

    #[test]
    fn bad_target_s025() {
        for target in ["package://b.csv", "export://../b.csv", "export:///etc/b.csv", "export://a/../../b.csv", "export://"] {
            let src = named("", &format!("    <{target}> as CSV\n"));
            assert_eq!(at(&src, DiagnosticCode::EXPORT_BAD_TARGET), vec![format!("<{target}>")], "{target}");
        }
    }

    #[test]
    fn duplicate_target_s026() {
        let two = |a: &str, b: &str| format!("{}\nexport\n  from query bulletin\n  to:\n{b}", named("", a));
        let src = two("    <export://b.csv> as CSV\n", "    <export://b.csv> as CSV\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_DUPLICATE_TARGET).len(), 1);
        let src = two("    <export://b.xlsx> as XLSX\n    sheet \"A\"\n", "    <export://b.xlsx> as XLSX\n    sheet \"A\"\n");
        assert_eq!(at(&src, DiagnosticCode::EXPORT_DUPLICATE_TARGET), vec!["<export://b.xlsx>"]);
        // distinct sheets of one workbook are fine
        let src = two("    <export://b.xlsx> as XLSX\n    sheet \"A\"\n", "    <export://b.xlsx> as XLSX\n    sheet \"B\"\n");
        assert!(at(&src, DiagnosticCode::EXPORT_DUPLICATE_TARGET).is_empty());
    }

    #[test]
    fn json_path_not_writable_s027() {
        let src = named(
            "  map:\n    \"$.a.b\" as ?num\n    \"$..x\" as ?nom\n    nom as ?nom\n",
            "    <export://b.json> as JSONPath\n    for each \"$.a[0]\"\n",
        );
        assert_eq!(
            at(&src, DiagnosticCode::EXPORT_PATH_NOT_WRITABLE),
            vec!["\"$..x\" as ?nom", "nom as ?nom", "for each \"$.a[0]\""]
        );
    }

    #[test]
    fn extension_mismatch_s028_is_a_warning() {
        let src = named("", "    <export://b.csv> as XLSX\n");
        let d: Vec<_> = diags(&src).into_iter().filter(|d| d.code == DiagnosticCode::EXPORT_EXTENSION_MISMATCH).collect();
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].severity, dolfin_diagnostic::Severity::Warning);
        assert_eq!(at(&src, DiagnosticCode::EXPORT_EXTENSION_MISMATCH), vec!["<export://b.csv>"]);
    }

    #[test]
    fn writable_paths() {
        assert!(rowl::mapping::writable_json_path("$.a", false));
        assert!(rowl::mapping::writable_json_path("$.a.b_c", false));
        assert!(!rowl::mapping::writable_json_path("$", false));
        assert!(!rowl::mapping::writable_json_path("$.a[*]", false));
        assert!(!rowl::mapping::writable_json_path("$.1a", false));
        assert!(rowl::mapping::writable_json_path("$[*]", true));
        assert!(rowl::mapping::writable_json_path("$.a.b[*]", true));
        assert!(!rowl::mapping::writable_json_path("$.a[*].b[*]", true));
        assert!(!rowl::mapping::writable_json_path("$.a", true));
    }

    // ── S032: `list(...)` fact values ─────────────────────────────────────────

    // any: these list-shape tests leave follower / n unset (not about S010).
    const LIST_ONTO: &str = "\
concept Algo:
  has steps: list of Step
  has follower: any Person
  has tags: set of string
  has path: list of int
  has n: any int

concept Person:
  has id: int

concept Step:
  has name: string

";

    fn list_diags(facts: &str) -> Vec<Diagnostic> {
        diags(&format!("{LIST_ONTO}{facts}"))
    }

    fn list_at(facts: &str, code: DiagnosticCode) -> Vec<String> {
        at(&format!("{LIST_ONTO}{facts}"), code)
    }

    const LIST_FACTS_OK: &str = "\
fact a1 a Algo
  steps list(step3, step4)
  follower alice, bob
  tags \"a\", \"b\"
  path list(1, 2)

fact a2 a Algo
  steps list([
    a Step
    name \"step 1\"
  ], [
    a Step
    name \"Step 2\"
  ])

fact a3 a Algo
  steps list()

fact step3 a Step
  name \"Step 3\"

fact step4 a Step
  name \"Step 4\"

fact alice a Person
  id 0

fact bob a Person
  id 1
";

    #[test]
    fn list_valid_example_has_no_diagnostics() {
        // step3/step4 are forward references.
        let d = list_diags(LIST_FACTS_OK);
        assert!(d.is_empty(), "{d:?}");
    }

    #[test]
    fn list_on_plain_or_set_field_is_error() {
        assert_eq!(list_at("fact x a Algo\n  follower list(alice)\nfact alice a Person\n  id 0\n", DiagnosticCode::LIST_VALUE), ["list(alice)"]);
        assert_eq!(list_at("fact x a Algo\n  tags list(\"a\")\n", DiagnosticCode::LIST_VALUE), ["list(\"a\")"]);
    }

    #[test]
    fn several_or_bare_values_on_list_field_is_error() {
        let tail = "fact step3 a Step\n  name \"s\"\nfact step4 a Step\n  name \"s\"\n";
        assert_eq!(list_at(&format!("fact x a Algo\n  steps step3, step4\n{tail}"), DiagnosticCode::LIST_VALUE), ["steps step3, step4"]);
        assert_eq!(list_at(&format!("fact x a Algo\n  steps step3\n{tail}"), DiagnosticCode::LIST_VALUE).len(), 1);
    }

    #[test]
    fn unknown_reference_in_list_is_error() {
        let d = list_diags("fact step3 a Step\n  name \"s\"\nfact x a Algo\n  steps list(step3, nope)\n");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, DiagnosticCode::UNRESOLVED_REFERENCE);
    }

    #[test]
    fn wrong_literal_in_list_is_error() {
        assert_eq!(list_at("fact x a Algo\n  path list(1, \"x\")\n", DiagnosticCode::LIST_VALUE), ["\"x\""]);
        // int widens to float, not float to int.
        assert_eq!(list_at("fact x a Algo\n  path list(1, 2.0)\n", DiagnosticCode::LIST_VALUE), ["2.0"]);
    }

    #[test]
    fn set_literals_checked_plain_not() {
        assert_eq!(list_at("fact x a Algo\n  tags \"a\", 3\n", DiagnosticCode::LIST_VALUE), ["3"]);
        // Known gap: plain fields get no literal check yet.
        assert!(list_at("fact x a Algo\n  n \"x\"\n", DiagnosticCode::LIST_VALUE).is_empty());
    }

    #[test]
    fn nested_list_and_inverse_list_are_errors() {
        let tail = "fact step3 a Step\n  name \"s\"\n";
        assert_eq!(list_at(&format!("fact x a Algo\n  steps list(list(step3))\n{tail}"), DiagnosticCode::LIST_VALUE), ["list(step3)"]);
        assert_eq!(list_at(&format!("fact p a Person\n  is follower of list(a1)\nfact a1 a Algo\n"), DiagnosticCode::LIST_VALUE).len(), 1);
    }

    #[test]
    fn typo_property_in_list_block_is_unknown_property() {
        let src = "fact x a Algo\n  steps list([\n    a Step\n    nmae \"x\"\n  ])\n";
        assert_eq!(list_at(src, DiagnosticCode::UNKNOWN_PROPERTY), ["nmae"]);
    }

}
