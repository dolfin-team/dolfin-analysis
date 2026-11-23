//! Type-level validation.
//!
//! Checks that types are used *correctly*, not merely that they exist
//! (existence is handled by [`crate::resolve`] + [`crate::validate`]).
//!
//! Rules checked here:
//!
//! - **S004** A `sub` parent is not a concept (e.g. it's an enum). A `with p: X`
//!   filler that is a fact or a member of an enum on p's value side gets a
//!   quick fix inserting `= ` (`with p: = X`).
//! - **S005** A property domain is not a concept.
//! - **S052** A cardinality range has `min > max`.
//! - **S004** The `p` of a `with p: …` restriction is not a declared property.
//! - **S004** / **S008** A `with p: > v` comparison on an object property, an
//!   inverse, or with a value that does not fit `p` ([`check_compare`]).
//! - **S043** (info) A `with p: > v` OWL cannot express (a quantity, `!=`).
//! - **S014** A property domain or range given twice with different types
//!   (one-line form + body line, or two body lines); **S014w** (warning) the
//!   same type restated.
//! - **S019** Two `has` fields of the same name (one property) giving
//!   different `@iri_name <IRI>`.
//! - **S045** `now()` compared with a value that is not a date, time or
//!   date_time (an int, a duration, a concept…); **S046** (warning) with a
//!   field whose type is unknown; **S047** (warning) a non-literal field
//!   bound (`[ <= now() ]`, `[ >= $g ]`) on an unparenthesized `list of T [ … ]`
//!   field, not enforced (quick fix `list of (T [ … ])`);
//!   **S048** (warning) a `[ != x ]` bound with a non-literal `x`, not
//!   enforced ([`check_now_comparisons`], [`field_bounds`]).
//! - **S049** A concept that can have no instance (merged cardinality,
//!   disjoint required ranges, too few enum members, empty superconcept or
//!   required range, see [`crate::infer::empty`]). Facts typed with one are
//!   in `validate.rs`. See [`check_unsatisfiable`].

use std::cell::LazyCell;

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode, FixSuggestion, TextEdit};
use dolfin_units::UnitRegistry;
use rowl::{
    Cardinality, Collection, ComparisonOp, ConceptCondition, Condition, ConditionBlock, ConditionOperand, Constraint, ConstraintBlock,
    Declaration, Expr, FieldConstraint, Object, Pattern, HasDeclaration, Literal, OntologyFile, PrimitiveKind, PropertyAxiom, PropertyDef,
    QualifiedName, RestrictionFiller, TemporalKind, TypeRef, error::Span,
};

use crate::index::{Symbol, SymbolIndex, SymbolKind};
use crate::infer::empty::Emptiness;
use crate::infer::{ClassId, PropId, TypeIndex, ValueType};

/// Built on the first `with p: > v`, or (`ti`) on the first S004 `with p: X`
/// whose `X` is an individual, only: other files pay nothing.
struct Lazies<'a> {
    ti: LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + 'a>>,
    units: LazyCell<UnitRegistry, Box<dyn FnOnce() -> UnitRegistry + 'a>>,
}

/// Run all type-level checks and return diagnostics.
pub fn check_types(file: &OntologyFile, index: &SymbolIndex) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    check_field_iris_agree(file, &mut diags);
    let lazies = Lazies {
        ti: LazyCell::new(Box::new(|| index.type_index())),
        units: LazyCell::new(Box::new(|| crate::units::build_registry_from_units(index.units()).0)),
    };
    check_now_comparisons(file, &lazies.ti, &mut diags);
    check_unsatisfiable(file, index, &lazies.ti, &mut diags);

    for decl in &file.declarations {
        // `(type, on an equivalent to statement)`
        let type_refs: Vec<(&TypeRef, bool)> = match decl {
            Declaration::Concept(c) => c
                .parents
                .iter()
                .map(|t| (t, false))
                .chain(c.equivalent_to.iter().map(|t| (t, true)))
                .chain(c.has_declarations.iter().map(|h| (&h.type_ref, false)))
                .collect(),
            Declaration::Property(p) => {
                p.domains().chain(p.ranges()).chain(p.has.iter().map(|h| &h.type_ref)).map(|t| (t, false)).collect()
            }
            _ => vec![],
        };
        for (t, equivalent) in type_refs {
            check_restrictions(t, equivalent, file, index, &lazies, &mut diags);
        }
        match decl {
            Declaration::Concept(c) => {
                for parent in c.parents.iter().chain(&c.equivalent_to) {
                    check_is_concept_type_ref(parent, index, &lazies, None, 4, &|name, kind| {
                        format!(
                            "`{name}` is {kind}, not a concept; \
                             only concepts can appear after `sub` or `equivalent to`"
                        )
                    }, &mut diags);
                }

                for has in &c.has_declarations {
                    if let Some(card) = &has.cardinality {
                        check_cardinality(card, has.span, &mut diags);
                    }
                }
            }

            Declaration::Property(p) => {
                for domain in p.domains() {
                    check_is_concept_type_ref(domain, index, &lazies, None, 5, &|name, kind| {
                        format!("property domain `{name}` must be a concept, not {kind}")
                    }, &mut diags);
                }
                check_sides_given_once(p, &mut diags);

                if let Some(card) = &p.domain_cardinality {
                    check_cardinality(card, p.span, &mut diags);
                }
                if let Some(card) = &p.range_cardinality {
                    check_cardinality(card, p.span, &mut diags);
                }
                for has in &p.has {
                    if let Some(card) = &has.cardinality {
                        check_cardinality(card, has.span, &mut diags);
                    }
                }
            }

            Declaration::Rule(_) => {}
            Declaration::Fact(_) => {}
            Declaration::Query(_) => {}
            Declaration::Unit(_) => {}
            Declaration::Alias(_) => {}
            // Nothing to do, for the same reason `Fact` above does nothing:
            // every check in this module is about *declarations* (a `sub`
            // parent, a property domain, a declared cardinality range), and a
            // mapping declares no type. Its `to:` templates are instance data;
            // their names are checked by `validate::validate_mappings`.
            Declaration::Export(_) => {}
            Declaration::Mapping(_) => {}
        }
    }

    diags
}

/// Checks a (possibly nested class-expression) type reference names only
/// concepts, recursing into every operand so `(A or B)` is checked member-by-member.
/// `with` is the `(property, inverse)` of the `with p: X` whose plain filler
/// `type_ref` is: a fact or a member of an enum on p's value side there gets
/// the `= X` quick fix.
fn check_is_concept_type_ref(
    type_ref: &TypeRef,
    index: &SymbolIndex,
    lazies: &Lazies,
    with: Option<(&QualifiedName, bool)>,
    code: u16,
    msg: &dyn Fn(&str, &str) -> String,
    diags: &mut Vec<Diagnostic>,
) {
    match type_ref {
        TypeRef::Named { name, span } => {
            let resolved = index.get(&name.last()).or_else(|| index.get(&name.full()));
            if let Some(sym) = resolved
                && sym.kind != SymbolKind::Concept
            {
                let mut b = DiagnosticBuilder::error(
                    DiagnosticCode::Semantic(code),
                    msg(&name.last(), kind_label(&sym.kind)),
                )
                .span_opt(span.map(Into::into));
                let start = span.map(|s| dolfin_diagnostic::Span::from(s).start);
                if let (Some((p, inverse)), Some(start)) = (with, start) {
                    let n = name.last();
                    // ponytail: `sym` is name-keyed, so a fact and an individual
                    // sharing a name in two files can mask each other.
                    let is_value = sym.kind == SymbolKind::FactInstance
                        || matches!(sym.kind, SymbolKind::Individual { .. }) && {
                            let ti = &*lazies.ti;
                            ti.props_named(&p.last())
                                .iter()
                                .any(|&id| ti.value_owner(id, inverse, &n, |full| index.concept_ast(full)).is_some())
                        };
                    if is_value {
                        b = b.help(format!("a value is written `= {n}`")).fix(FixSuggestion::single(
                            format!("Use the value: `= {n}`"),
                            dolfin_diagnostic::Span::at(start),
                            "= ",
                        ));
                    }
                }
                diags.push(b.build());
            }
        }
        TypeRef::Union { members, .. } | TypeRef::Intersection { members, .. } => {
            for m in members {
                check_is_concept_type_ref(m, index, lazies, None, code, msg, diags);
            }
        }
        TypeRef::Complement { inner, .. } => check_is_concept_type_ref(inner, index, lazies, None, code, msg, diags),
        TypeRef::Restriction { property, inverse, filler, .. } => {
            if let Some(class) = filler.class() {
                // `= ` only fits the plain `with p: X` (not `only X`, counts).
                let with = matches!(filler, RestrictionFiller::Some { .. }).then_some((property, *inverse));
                check_is_concept_type_ref(class, index, lazies, with, code, msg, diags);
            }
        }
        TypeRef::Primitive { .. } => {}
    }
}

/// Every `with p: …` in `t` must restrict a declared property: an unknown
/// name gets the usual S004, a concept (or any non-property) a dedicated one.
/// Prefixed names, aliases and names in a direct import's namespace are not
/// checked here (`check_property_qname` accepts imported properties).
fn check_restrictions(
    t: &TypeRef,
    equivalent: bool,
    file: &OntologyFile,
    index: &SymbolIndex,
    lazies: &Lazies,
    diags: &mut Vec<Diagnostic>,
) {
    if let TypeRef::Restriction { property, inverse, filler, span } = t {
        match index.get(&property.last()).or_else(|| index.get(&property.full())) {
            Some(sym) if sym.kind == SymbolKind::Property => {
                if let RestrictionFiller::Compare { value, .. } = filler {
                    match check_compare(property, *inverse, value, sym, &lazies.ti, &lazies.units) {
                        Err(d) => diags.push(d),
                        Ok(()) if filler.is_owl_inexpressible() => diags.push(
                            DiagnosticBuilder::info(
                                DiagnosticCode::OWL_COMPARISON_DROPPED,
                                format!(
                                    "not expressible in OWL: left out of the OWL output; the rule and validation still check it{}",
                                    if equivalent { "; written as `rdfs:subClassOf`" } else { "" }
                                ),
                            )
                            .span_opt(span.map(Into::into))
                            .build(),
                        ),
                        Ok(()) => {}
                    }
                }
            }
            Some(sym) => diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::UNKNOWN_PROPERTY,
                    format!(
                        "`{}` is {}, not a property; `with` needs a property",
                        property.last(),
                        kind_label(&sym.kind)
                    ),
                )
                .span_opt(property.span.map(Into::into))
                .build(),
            ),
            None if crate::resolve::decided_by_alias_or_import(property, file, index) => {}
            None => {
                crate::validate::check_property_qname(property, index, file, "`with` restriction", diags);
            }
        }
    }
    for m in t.operands() {
        check_restrictions(m, equivalent, file, index, lazies, diags);
    }
}

/// Whether `with property: OP value` can hold: `property` (resolved to `sym`)
/// is a datatype property, not an inverse, whose values `value` compares
/// with (S004), of the right dimension for a quantity property (S008). An
/// imported property the type index does not know passes. Shared with the
/// `equivalent to` rule/shape generation, which skips a failing comparison.
pub fn check_compare(
    property: &QualifiedName,
    inverse: bool,
    value: &Literal,
    sym: &Symbol,
    ti: &TypeIndex,
    units: &UnitRegistry,
) -> Result<(), Diagnostic> {
    let p = property.last();
    let s004 = |msg: String| {
        DiagnosticBuilder::error(DiagnosticCode::UNKNOWN_PROPERTY, msg).span_opt(property.span.map(Into::into)).build()
    };
    if inverse {
        return Err(s004(format!("`with ^{p}: > …` compares values of `{p}`: an inverse has no literal value")));
    }
    let ids = ti.props_named(&p);
    if ids.is_empty() {
        return Ok(());
    }
    if ids.iter().all(|&id| ti.range(id).iter().all(|v| matches!(v, ValueType::Class(_)))) {
        return Err(s004(format!("`{p}` is an object property: `with {p}: > …` needs a datatype property")));
    }
    let label = || {
        ids.iter()
            .flat_map(|&id| ti.range(id))
            .find_map(|v| match v {
                ValueType::Primitive(k) => Some(k.name().to_string()),
                _ => None,
            })
            .or_else(|| sym.dimension.as_ref().and_then(dolfin_units::dimension_label).map(str::to_string))
            .unwrap_or_else(|| "a datatype property".to_string())
    };
    let value_kind = match value {
        Literal::Quantity { .. } => "a quantity",
        Literal::Temporal { kind: TemporalKind::Date, .. } => "a date",
        Literal::Temporal { kind: TemporalKind::Time, .. } => "a time",
        Literal::Temporal { kind: TemporalKind::DateTime, .. } => "a date_time",
        Literal::Temporal { kind: TemporalKind::Duration, .. } => "a duration",
        _ => "a number",
    };
    let cannot = || s004(format!("`{p}` is {}, cannot compare with {value_kind}", label()));
    if let Some(expected) = &sym.dimension {
        if matches!(value, Literal::Temporal { kind, .. } if *kind != TemporalKind::Duration) {
            return Err(cannot());
        }
        return match crate::validate::dimension_mismatch(value, value.span(), &p, expected, units) {
            Some(d) => Err(d),
            None => Ok(()),
        };
    }
    if matches!(value, Literal::Quantity { .. }) || !ids.iter().any(|&id| ti.literal_fits(id, value)) {
        return Err(cannot());
    }
    Ok(())
}

/// **S019**: every `has` of one name in a file is one property, so all the
/// `@iri_name` they give must agree; each differing one is reported.
fn check_field_iris_agree(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    let mut first: std::collections::HashMap<&str, &str> = std::collections::HashMap::new();
    for decl in &file.declarations {
        let Declaration::Concept(c) = decl else { continue };
        for h in &c.has_declarations {
            let Some(iri) = &h.iri_name else { continue };
            let seen = *first.entry(h.name.as_str()).or_insert(iri.as_str());
            if seen != iri.as_str() {
                diags.push(
                    DiagnosticBuilder::error(
                        DiagnosticCode::CONFLICTING_FIELD_IRI,
                        format!("field `{}` already has the IRI <{seen}>: all fields of one name are one property", h.name),
                    )
                    .span_opt(h.span.map(Into::into))
                    .build(),
                );
            }
        }
    }
}

/// **S014** / **S014w**: each `domain` / `range` line after the side's first
/// mention (the one-line `D -> R` comes first) is compared with that first
/// mention: the same type is a warning (S014w), another type an error (S014).
fn check_sides_given_once(p: &PropertyDef, diags: &mut Vec<Diagnostic>) {
    for side in ["domain", "range"] {
        let mut first = if side == "domain" { p.domain.as_ref() } else { p.range.as_ref() };
        for axiom in &p.axioms {
            let type_ref = match axiom {
                PropertyAxiom::Domain { type_ref, .. } if side == "domain" => type_ref,
                PropertyAxiom::Range { type_ref, .. } if side == "range" => type_ref,
                _ => continue,
            };
            let Some(f) = first else {
                first = Some(type_ref);
                continue;
            };
            let name = p.name.get();
            let d = if same_type(f, type_ref) {
                DiagnosticBuilder::warning(
                    DiagnosticCode::DUPLICATE_PROPERTY_SIDE_SAME,
                    format!("the {side} of property `{name}` is already given"),
                )
            } else {
                DiagnosticBuilder::error(
                    DiagnosticCode::DUPLICATE_PROPERTY_SIDE,
                    format!("the {side} of property `{name}` conflicts with itself"),
                )
            };
            diags.push(d.span_opt(axiom.span().map(Into::into)).build());
        }
    }
}

/// Structural equality of two type expressions, ignoring spans (`TypeRef`'s
/// derived `PartialEq` compares them). Names compare as `QualifiedName`
/// does: `ex:A` and `ex.A` differ, so a real conflict is never a warning.
// ponytail: union/intersection operand order counts, `(A or B)` != `(B or A)` (S014);
// `with p: = <reference/block/list>` values print via Debug (spans) so never match.
fn same_type(a: &TypeRef, b: &TypeRef) -> bool {
    use TypeRef::*;
    match (a, b) {
        (Named { name: x, .. }, Named { name: y, .. }) => x == y,
        (Primitive { kind: x, .. }, Primitive { kind: y, .. }) => x == y,
        (Union { members: x, .. }, Union { members: y, .. })
        | (Intersection { members: x, .. }, Intersection { members: y, .. }) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same_type(p, q))
        }
        (Complement { inner: x, .. }, Complement { inner: y, .. }) => same_type(x, y),
        (
            Restriction { property: p, inverse: i, filler: f, .. },
            Restriction { property: q, inverse: j, filler: g, .. },
        ) => p == q && i == j && match (f, g) {
            (RestrictionFiller::Some { class: x }, RestrictionFiller::Some { class: y })
            | (RestrictionFiller::Only { class: x }, RestrictionFiller::Only { class: y }) => same_type(x, y),
            (
                RestrictionFiller::Count { cardinality: m, class: x },
                RestrictionFiller::Count { cardinality: n, class: y },
            ) => m.to_string() == n.to_string() && same_type(x, y),
            // `= x` / `> v`: Display prints names and literals without spans.
            (f, g) if f.class().is_none() && g.class().is_none() => f.to_string() == g.to_string(),
            _ => false,
        },
        _ => false,
    }
}

fn check_cardinality(card: &Cardinality, span: Option<Span>, diags: &mut Vec<Diagnostic>) {
    if let Cardinality::Range {
        min,
        max: Some(max),
        ..
    } = card
        && min > max {
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::INVALID_CARDINALITY,
                    format!("invalid cardinality range {min}..{max}: min must be ≤ max"),
                )
                .span_opt(span.map(Into::into))
                .build(),
            );
        }
}

/// **S049** — one error per concept of `file` that can have no instance, at
/// its name. A concept empty only through an empty superconcept is left to
/// that root. A min > max on one line is S052's, so not repeated here.
// ponytail: no gate (property sides in other files constrain a concept too),
// so this may build the TypeIndex when no other check did; validate_facts
// builds its own too. Cache it (index.rs `type_index`) if profiles show it.
fn check_unsatisfiable(
    file: &OntologyFile,
    index: &SymbolIndex,
    ti: &LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + '_>>,
    diags: &mut Vec<Diagnostic>,
) {
    let concepts = file.concepts_as_ref();
    if concepts.is_empty() {
        return;
    }
    let ti: &TypeIndex = ti;
    let empty = ti.empty_classes();
    if empty.is_empty() {
        return;
    }
    for c in concepts {
        let Some(id) = local_class(ti, file, c.name.get()) else { continue };
        let Some(reason) = empty.get(&id) else { continue };
        let mut b = DiagnosticBuilder::error(DiagnosticCode::UNSATISFIABLE_CONCEPT, ti.explain_empty(id, &empty))
            .span_opt(c.name.span.or(c.span).map(Into::into));
        match reason {
            Emptiness::Super(_) => continue,
            Emptiness::Bounds { prop, min, max, min_from, max_from } => {
                let lo = bound_span(ti, file, index, *min_from, *prop, |lo, _| lo == *min);
                let hi = bound_span(ti, file, index, *max_from, *prop, |_, hi| hi == Some(*max));
                if lo.is_some() && lo == hi {
                    continue; // one declaration: S052
                }
                for (s, msg) in [(lo, format!("at least {min} here")), (hi, format!("at most {max} here"))] {
                    if let Some((span, true)) = s {
                        b = b.label(span.into(), msg);
                    }
                }
            }
            _ => {}
        }
        diags.push(b.build());
    }
}

/// The class of concept `name` declared in `file`: the exact
/// `<header>.<name>` id, else the one class a bare `name` resolves to.
// ponytail: a header-less file in a stem namespace with an ambiguous name is
// skipped; give the checks the file's own namespace if it matters.
fn local_class(ti: &TypeIndex, file: &OntologyFile, name: &str) -> Option<ClassId> {
    if let Some(id) = file.namespace_header.as_ref().and_then(|h| ti.class_id(&format!("{}.{name}", h.full()))) {
        return Some(id);
    }
    match ti.classes_for(&QualifiedName::default(), file, &QualifiedName::from_single(name.to_owned()))[..] {
        [id] => Some(id),
        _ => None,
    }
}

/// Span of the declaration of `prop` on `class` whose `(min, max)` passes
/// `fits`: a `has` line, else a `property prop: Class -> …` side. `true`
/// when it is in `file`.
fn bound_span(
    ti: &TypeIndex,
    file: &OntologyFile,
    index: &SymbolIndex,
    class: ClassId,
    prop: PropId,
    fits: impl Fn(usize, Option<usize>) -> bool,
) -> Option<(Span, bool)> {
    let last = ti.last_name(class);
    let (def, schema, here) = if local_class(ti, file, last) == Some(class) {
        (file.concepts_as_ref().into_iter().find(|d| *d.name.get() == last)?, file, true)
    } else {
        let (path, def) = index.concept_in_file(ti.class_name(class))?;
        (def, index.file_schema(path)?, false)
    };
    let name = ti.prop_last_name(prop);
    let has = def.has_declarations.iter().filter(|h| h.name == name).find(|h| {
        let (lo, hi) = crate::infer::has_bounds(h);
        fits(lo, hi)
    });
    let span = has.map(|h| h.span).unwrap_or_else(|| {
        schema.declarations.iter().find_map(|d| match d {
            Declaration::Property(p)
                if *p.name.get() == name
                    && p.domains().any(|t| matches!(t, TypeRef::Named { name, .. } if name.last() == last))
                    && {
                        let (lo, hi) = crate::infer::side_bounds(p.range_cardinality.as_ref());
                        fits(lo, hi)
                    } =>
            {
                Some(p.span)
            }
            _ => None,
        })?
    })?;
    Some((span, here))
}

fn kind_label(kind: &SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Concept => "a concept",
        SymbolKind::Property => "a property",
        SymbolKind::Rule => "a rule",
        SymbolKind::Query => "a query",
        SymbolKind::Prefix => "a prefix",
        SymbolKind::Individual { .. } => "an individual",
        SymbolKind::FactInstance => "a fact",
    }
}

/// What `now()` stands for against a value of type `t`: the instant
/// (`DateTime`), its UTC date part (`Date`) or time-of-day part (`Time`).
/// `Err`: what `t` is (`type int`), for a value that never compares with it.
pub fn now_kind_of(t: &TypeRef) -> Result<TemporalKind, String> {
    match t {
        TypeRef::Primitive { kind, .. } => now_kind_of_primitive(kind),
        TypeRef::Named { name, .. } => Err(format!("type `{}`", name.last())),
        _ => Err("a class expression".into()),
    }
}

/// [`now_kind_of`] of a primitive type.
pub fn now_kind_of_primitive(kind: &PrimitiveKind) -> Result<TemporalKind, String> {
    match kind {
        PrimitiveKind::Date => Ok(TemporalKind::Date),
        PrimitiveKind::Time => Ok(TemporalKind::Time),
        PrimitiveKind::DateTime => Ok(TemporalKind::DateTime),
        k => Err(format!("type {}", k.name())),
    }
}

/// [`now_kind_of`] of the values of property `name`: `own`, the type of the
/// owner's own `has name` (exact), else every range the type index knows for
/// a property of that local name. `Ok(None)`: no such property. Shared by
/// S045 / S046 and the SHACL / N3 lowering, so both read one type.
pub fn now_kind(own: Option<&TypeRef>, ti: Option<&TypeIndex>, name: &str) -> Result<Option<TemporalKind>, String> {
    if let Some(t) = own {
        return now_kind_of(t).map(Some);
    }
    let Some(ti) = ti else { return Ok(None) };
    let mut kinds: Vec<Result<TemporalKind, String>> = Vec::new();
    for v in ti.props_named(name).iter().flat_map(|&id| ti.range(id)) {
        let k = match v {
            ValueType::Primitive(k) => now_kind_of_primitive(k),
            ValueType::Class(_) => Err("a concept".to_string()),
            ValueType::Quantity(d) => Err(format!("a quantity ({d})")),
        };
        if !kinds.contains(&k) {
            kinds.push(k);
        }
    }
    match kinds.as_slice() {
        [] => Ok(None),
        [one] => one.clone().map(Some),
        _ => {
            let label = |k: &Result<TemporalKind, String>| match k {
                Ok(k) => k.keyword().to_string(),
                Err(e) => e.trim_start_matches("type ").to_string(),
            };
            Err(format!("several types ({})", kinds.iter().map(label).collect::<Vec<_>>().join(", ")))
        }
    }
}

/// A bound operand that is a literal, a negated numeric literal (`-90`,
/// parsed as `UnaryOp::Neg(Literal)`) folded: the single "facet or check"
/// test. A literal bound is an `xsd:` / `sh:` facet, any other a check.
pub fn literal_bound(e: &Expr) -> Option<Literal> {
    match e {
        Expr::Literal { value, .. } => Some(value.clone()),
        Expr::UnaryOp { op: rowl::UnaryOp::Neg, operand, .. } => match &**operand {
            Expr::Literal { value: Literal::Int { value, span }, .. } => Some(Literal::Int { value: -value, span: *span }),
            Expr::Literal { value: Literal::Float { value, span }, .. } => Some(Literal::Float { value: -value, span: *span }),
            _ => None,
        },
        _ => None,
    }
}

/// The `has` line bounds whose operand is not a literal (`now()`, `$g`,
/// arithmetic; [`literal_bound`]), `=` excluded (a derived field), each with
/// whether it is enforced: the lowering turns those into checks
/// (`irukame::shacl::now_bound_checks`). Not enforced: an unparenthesized
/// `list of T [ op x ]` one (S047: the check would read the list node;
/// `list of (T [ op x ])` checks each member, SHACL by `rdf:rest*/rdf:first`,
/// N3 up to `MAX_LIST_KEY`+1 members), a `!=` one (S048).
pub fn field_bounds(has: &[HasDeclaration]) -> impl Iterator<Item = (&HasDeclaration, &FieldConstraint, bool)> {
    has.iter().flat_map(|h| {
        h.constraints
            .iter()
            .filter(|c| c.operator != ComparisonOp::Equal && literal_bound(&c.value).is_none())
            .map(move |c| (h, c, c.operator.facet().is_some() && (h.collection != Some(Collection::List) || h.element_constraints)))
    })
}

const NOW_HELP: &str =
    "`now()` compares with a `date_time`, and with its UTC date / time-of-day part for a `date` / `time` field";

/// **S045** / **S046** over every comparison with `now()`, **S047** / **S048**
/// over non-literal `has` bounds: the
/// `has … [ <= now() ]` bounds of concepts and reified properties, and the
/// `check` / `equivalent to` blocks (`[ f [ <= now() ] ]`, `[ now() < x ]`).
/// The type index is built only on a field the owner does not declare.
fn check_now_comparisons(file: &OntologyFile, ti: &LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + '_>>, diags: &mut Vec<Diagnostic>) {
    let s045 = |what: &str, err: &str, span: Option<Span>| {
        DiagnosticBuilder::error(DiagnosticCode::NOW_INCOMPARABLE, format!("{what} is {err}: it never compares with `now()`"))
            .span_opt(span.map(Into::into))
            .help(NOW_HELP)
            .build()
    };
    for decl in &file.declarations {
        let (has, conditions): (&[HasDeclaration], &[ConceptCondition]) = match decl {
            Declaration::Concept(c) => (&c.has_declarations, &c.conditions),
            Declaration::Property(p) => (&p.has, &[]),
            Declaration::Rule(r) => {
                now_patterns(&r.match_block.patterns, ti, &s045, diags);
                continue;
            }
            _ => continue,
        };
        // One S047 fix per `has` line: it moves the whole block, a second one
        // would nest the parentheses (`--fix` applies every fix).
        let mut fixed: Option<&HasDeclaration> = None;
        for (h, c, enforced) in field_bounds(has) {
            let not_enforced = |code, why: String| {
                DiagnosticBuilder::warning(
                    code,
                    format!("`[ {} {} ]` on `{}` is not enforced: {why}", c.operator.symbol(), c.value, h.name),
                )
                .span_opt(c.span.map(Into::into))
            };
            // S045 is about `now()` only: a `$g` / arithmetic operand's
            // comparability is the condition compiler's (S015).
            if let (Expr::Now { .. }, Err(e)) = (&c.value, now_kind_of(&h.type_ref)) {
                diags.push(s045(&format!("`{}`", h.name), &e, c.span));
            } else if c.operator.facet().is_none() {
                let why = format!("`{}` bounds are not supported with a non-literal operand", c.operator.symbol());
                diags.push(not_enforced(DiagnosticCode::NOW_BOUND_UNSUPPORTED_OPERATOR, why).build());
            } else if !enforced {
                let why = format!("`{}` is a `list of` field: the bound reads the list, not its members", h.name);
                let mut d = not_enforced(DiagnosticCode::NOW_BOUND_NOT_ENFORCED, why).help(format!("write `list of ({} [ … ])` to bound each element", h.type_ref));
                if let (None, None, Some(ts), Some(hs)) = (fixed.filter(|f| std::ptr::eq(*f, h)), h.derived_value(), h.type_ref.span(), h.span) {
                    fixed = Some(h);
                    let (ts, hs): (dolfin_diagnostic::Span, dolfin_diagnostic::Span) = (ts.into(), hs.into());
                    d = d.fix(FixSuggestion::new(
                        format!("Bound each element: `list of ({} [ … ])`", h.type_ref),
                        vec![TextEdit::new(dolfin_diagnostic::Span::at(ts.start), "("), TextEdit::new(dolfin_diagnostic::Span::at(hs.end), ")")],
                    ));
                }
                diags.push(d.build());
            }
        }
        for cond in conditions {
            let block = match cond {
                ConceptCondition::EquivalentTo { block, .. } | ConceptCondition::Check { block, .. } => block,
            };
            now_block(block, None, false, has, ti, &s045, diags);
        }
    }
}

/// **S045** / **S046** for `now()` compared with the values of property
/// `name`: `own`, the owner's `has name` type, else by name over the package.
fn now_field(
    name: &str,
    own: Option<&TypeRef>,
    ti: &LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + '_>>,
    s045: &dyn Fn(&str, &str, Option<Span>) -> Diagnostic,
    span: Option<Span>,
    diags: &mut Vec<Diagnostic>,
) {
    let kind = if own.is_some() { now_kind(own, None, name) } else { now_kind(None, Some(&**ti), name) };
    match kind {
        Ok(Some(_)) => {}
        Err(e) => diags.push(s045(&format!("`{name}`"), &e, span)),
        Ok(None) => diags.push(
            DiagnosticBuilder::warning(
                DiagnosticCode::NOW_TYPE_UNKNOWN,
                format!("cannot tell the type of `{name}`: `now()` is compared as a date_time; declare it with `has` in this concept"),
            )
            .span_opt(span.map(Into::into))
            .help(NOW_HELP)
            .build(),
        ),
    }
}

/// A rule's `match:` patterns: `?x p [ op now() ]` (and `[ ?v op now() ]`,
/// nested `[ p [ … ] ]`) is typed by `p`, as a condition's `[ p [ … ] ]`.
/// A `?v [ op now() ]` filter names no property: typed at lowering only.
fn now_patterns(
    patterns: &[Pattern],
    ti: &LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + '_>>,
    s045: &dyn Fn(&str, &str, Option<Span>) -> Diagnostic,
    diags: &mut Vec<Diagnostic>,
) {
    fn block(
        b: &ConstraintBlock,
        property: Option<&str>,
        ti: &LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + '_>>,
        s045: &dyn Fn(&str, &str, Option<Span>) -> Diagnostic,
        diags: &mut Vec<Diagnostic>,
    ) {
        for c in &b.constraints {
            match c {
                Constraint::Comparison { value: Expr::Now { span }, .. } => {
                    if let Some(name) = property {
                        now_field(name, None, ti, s045, *span, diags);
                    }
                }
                Constraint::PropertyConstraint { property, block: b, .. } => {
                    block(b, Some(&property.last()), ti, s045, diags)
                }
                Constraint::PropertyValue { property, value: Object::Constraint { block: b }, .. } => {
                    block(b, Some(&property.last()), ti, s045, diags)
                }
                _ => {}
            }
        }
    }
    for p in patterns {
        match p {
            Pattern::Triple { property, object: Object::Constraint { block: b }, .. } => {
                block(b, Some(&property.last()), ti, s045, diags)
            }
            Pattern::Quantified { patterns, .. } | Pattern::Aggregate { patterns, .. } => {
                now_patterns(patterns, ti, s045, diags)
            }
            _ => {}
        }
    }
}

/// `block` on `subject` (`None`: the focus node, a concept); `direct`:
/// `subject` is a field of the focus node, whose `has` lines are `focus`.
fn now_block(
    block: &ConditionBlock,
    subject: Option<&str>,
    direct: bool,
    focus: &[HasDeclaration],
    ti: &LazyCell<TypeIndex, Box<dyn FnOnce() -> TypeIndex + '_>>,
    s045: &dyn Fn(&str, &str, Option<Span>) -> Diagnostic,
    diags: &mut Vec<Diagnostic>,
) {
    let field = |name: &str, own_field: bool, span: Option<Span>, diags: &mut Vec<Diagnostic>| {
        let own = own_field.then(|| focus.iter().find(|h| h.name == name)).flatten().map(|h| &h.type_ref);
        now_field(name, own, ti, s045, span, diags);
    };
    for c in &block.conditions {
        match c {
            Condition::Comparison { value: ConditionOperand::Expr { value: Expr::Now { span } }, .. } => match subject {
                None => diags.push(s045("the focus node", "a concept", *span)),
                Some(name) => field(name, direct, *span, diags),
            },
            Condition::NowComparison { value, span, .. } => match value {
                ConditionOperand::Expr { value: Expr::Literal { value: Literal::Temporal { kind, .. }, .. } }
                    if *kind != TemporalKind::Duration => {}
                ConditionOperand::Expr { value: Expr::Literal { .. } } => {
                    diags.push(s045("the value", "not a date, time or date_time", *span))
                }
                ConditionOperand::Focus { focus: f } => match &f.field {
                    Some(name) => field(name, true, *span, diags),
                    None => diags.push(s045("`$`", "a concept", *span)),
                },
                // `?v`, arithmetic: typed at lowering only.
                ConditionOperand::Expr { .. } => {}
            },
            Condition::Property { property, block: Some(b), .. } => {
                now_block(b, Some(&property.last()), subject.is_none(), focus, ti, s045, diags);
            }
            _ => {}
        }
    }
}
