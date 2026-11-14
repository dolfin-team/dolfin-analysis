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
//! - **S006** A cardinality range has `min > max`.
//! - **S004** The `p` of a `with p: …` restriction is not a declared property.
//! - **S004** / **S008** A `with p: > v` comparison on an object property, an
//!   inverse, or with a value that does not fit `p` ([`check_compare`]).
//! - **S043** (info) A `with p: > v` OWL cannot express (a quantity, `!=`).
//! - **S014** A property domain or range given twice (one-line form + body
//!   line, or two body lines).
//! - **S019** Two `has` fields of the same name (one property) giving
//!   different `@iri_name <IRI>`.

use std::cell::LazyCell;

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode, FixSuggestion};
use dolfin_units::UnitRegistry;
use rowl::{
    Cardinality, Declaration, Literal, OntologyFile, PropertyAxiom, PropertyDef, QualifiedName, RestrictionFiller,
    TemporalKind, TypeRef, error::Span,
};

use crate::index::{Symbol, SymbolIndex, SymbolKind};
use crate::infer::{TypeIndex, ValueType};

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

/// **S014**: each `domain` / `range` line after the side's first mention
/// (the one-line `D -> R` comes first) is reported on that line.
fn check_sides_given_once(p: &PropertyDef, diags: &mut Vec<Diagnostic>) {
    for side in ["domain", "range"] {
        let mut given = if side == "domain" { p.domain.is_some() } else { p.range.is_some() };
        for axiom in &p.axioms {
            let is_side = match axiom {
                PropertyAxiom::Domain { .. } => side == "domain",
                PropertyAxiom::Range { .. } => side == "range",
                _ => false,
            };
            if !is_side {
                continue;
            }
            if given {
                diags.push(
                    DiagnosticBuilder::error(
                        DiagnosticCode::DUPLICATE_PROPERTY_SIDE,
                        format!("the {side} of property `{}` is already given", p.name.get()),
                    )
                    .span_opt(axiom.span().map(Into::into))
                    .build(),
                );
            }
            given = true;
        }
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
                    DiagnosticCode::Semantic(6),
                    format!("invalid cardinality range {min}..{max}: min must be ≤ max"),
                )
                .span_opt(span.map(Into::into))
                .build(),
            );
        }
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
