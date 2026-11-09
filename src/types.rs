//! Type-level validation.
//!
//! Checks that types are used *correctly*, not merely that they exist
//! (existence is handled by [`crate::resolve`] + [`crate::validate`]).
//!
//! Rules checked here:
//!
//! - **S004** A `sub` parent is not a concept (e.g. it's an enum).
//! - **S005** A property domain is not a concept.
//! - **S006** A cardinality range has `min > max`.
//! - **S004** The `p` of a `with p: …` restriction is not a declared property.
//! - **S014** A property domain or range given twice (one-line form + body
//!   line, or two body lines).
//! - **S019** Two `has` fields of the same name (one property) giving
//!   different `@iri_name <IRI>`.

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use rowl::{Cardinality, Declaration, OntologyFile, PropertyAxiom, PropertyDef, TypeRef, error::Span};

use crate::index::{SymbolIndex, SymbolKind};

/// Run all type-level checks and return diagnostics.
pub fn check_types(file: &OntologyFile, index: &SymbolIndex) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    check_field_iris_agree(file, &mut diags);

    for decl in &file.declarations {
        let type_refs: Vec<&TypeRef> = match decl {
            Declaration::Concept(c) => {
                c.parents.iter().chain(&c.equivalent_to).chain(c.has_declarations.iter().map(|h| &h.type_ref)).collect()
            }
            Declaration::Property(p) => p.domains().chain(p.ranges()).chain(p.has.iter().map(|h| &h.type_ref)).collect(),
            _ => vec![],
        };
        for t in type_refs {
            check_restrictions(t, file, index, &mut diags);
        }
        match decl {
            Declaration::Concept(c) => {
                for parent in c.parents.iter().chain(&c.equivalent_to) {
                    check_is_concept_type_ref(parent, index, 4, &|name, kind| {
                        format!(
                            "`{name}` is a {kind}, not a concept; \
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
                    check_is_concept_type_ref(domain, index, 5, &|name, kind| {
                        format!("property domain `{name}` must be a concept, not a {kind}")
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
fn check_is_concept_type_ref(
    type_ref: &TypeRef,
    index: &SymbolIndex,
    code: u16,
    msg: &dyn Fn(&str, &str) -> String,
    diags: &mut Vec<Diagnostic>,
) {
    match type_ref {
        TypeRef::Named { name, span } => {
            let resolved = index.get(&name.last()).or_else(|| index.get(&name.full()));
            if let Some(sym) = resolved
                && sym.kind != SymbolKind::Concept {
                    diags.push(
                        DiagnosticBuilder::error(
                            DiagnosticCode::Semantic(code),
                            msg(&name.last(), kind_label(&sym.kind)),
                        )
                        .span_opt(span.map(Into::into))
                        .build(),
                    );
                }
        }
        TypeRef::Union { members, .. } | TypeRef::Intersection { members, .. } => {
            for m in members {
                check_is_concept_type_ref(m, index, code, msg, diags);
            }
        }
        TypeRef::Complement { inner, .. } => check_is_concept_type_ref(inner, index, code, msg, diags),
        TypeRef::Restriction { filler, .. } => {
            if let Some(class) = filler.class() {
                check_is_concept_type_ref(class, index, code, msg, diags);
            }
        }
        TypeRef::Primitive { .. } => {}
    }
}

/// Every `with p: …` in `t` must restrict a declared property: an unknown
/// name gets the usual S004, a concept (or any non-property) a dedicated one.
/// Prefixed names, aliases and names in a direct import's namespace are not
/// checked here (`check_property_qname` accepts imported properties).
fn check_restrictions(t: &TypeRef, file: &OntologyFile, index: &SymbolIndex, diags: &mut Vec<Diagnostic>) {
    if let TypeRef::Restriction { property, .. } = t {
        match index.get(&property.last()).or_else(|| index.get(&property.full())) {
            Some(sym) if sym.kind == SymbolKind::Property => {}
            Some(sym) => diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::UNKNOWN_PROPERTY,
                    format!(
                        "`{}` is a {}, not a property; `with` needs a property",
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
        check_restrictions(m, file, index, diags);
    }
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
        SymbolKind::Concept => "concept",
        SymbolKind::Property => "property",
        SymbolKind::Rule => "rule",
        SymbolKind::Query => "query",
        SymbolKind::Prefix => "prefix",
        SymbolKind::Individual { .. } => "individual",
        SymbolKind::FactInstance => "fact",
    }
}
