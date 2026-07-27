//! Name resolution.
//!
//! Given a parsed `OntologyFile` and a `SymbolIndex`, walks every `TypeRef`
//! in the file and attempts to resolve it to a symbol in the index.
//!
//! The resulting `ResolvedFile` is consumed by [`crate::validate`] and
//! [`crate::types`] to produce diagnostics.

use rowl::{
    Declaration, FactDef, HasDeclaration, OntologyFile, TypeRef,
    ast::{MappingAssertion, MappingDef, MappingValue},
    error::Span,
};

use crate::index::SymbolIndex;

// ── ResolvedRef ───────────────────────────────────────────────────────────────

/// A single name reference found in the source and its resolution outcome.
#[derive(Debug, Clone)]
pub struct ResolvedRef {
    /// The name as written in source (last component of a qualified name).
    pub name: String,
    /// Source span of the reference (not the definition).
    pub source_span: Option<Span>,
    /// The canonical name in the index, if resolution succeeded.
    pub resolved: Option<String>,
}

impl ResolvedRef {
    pub fn is_unresolved(&self) -> bool {
        self.resolved.is_none()
    }
}

// ── ResolvedFile ──────────────────────────────────────────────────────────────

/// All resolved (and unresolved) name references in a single file.
#[derive(Debug, Default)]
pub struct ResolvedFile {
    pub refs: Vec<ResolvedRef>,
}

impl ResolvedFile {
    /// All references that failed to resolve.
    pub fn unresolved(&self) -> impl Iterator<Item = &ResolvedRef> {
        self.refs.iter().filter(|r| r.is_unresolved())
    }

    /// All references that resolved successfully.
    pub fn resolved(&self) -> impl Iterator<Item = &ResolvedRef> {
        self.refs.iter().filter(|r| !r.is_unresolved())
    }
}

// ── Resolution pass ───────────────────────────────────────────────────────────

/// Walk all type references in `file` and resolve them against `index`.
pub fn resolve_file(file: &OntologyFile, index: &SymbolIndex) -> ResolvedFile {
    let mut result = ResolvedFile::default();

    for decl in &file.declarations {
        match decl {
            Declaration::Concept(c) => {
                for parent in &c.parents {
                    resolve_type_ref(parent, index, &mut result);
                }
                for has in &c.has_declarations {
                    resolve_has(has, index, &mut result);
                }
            }
            Declaration::Property(p) => {
                resolve_type_ref(&p.domain, index, &mut result);
                resolve_type_ref(&p.range, index, &mut result);
            }
            Declaration::Rule(_) => {}
            Declaration::Fact(f) => resolve_fact(f, index, &mut result),
            Declaration::Query(_) => {}
            Declaration::Unit(_) => {}
            // A `to:` template's types resolve exactly like a hand-written
            // fact's (spec benefit #2). Property names are checked by
            // `validate::validate_mappings`, mirroring facts, which resolve
            // types here and properties there.
            Declaration::Mapping(m) => resolve_mapping(m, index, &mut result),
        }
    }

    result
}

fn resolve_has(has: &HasDeclaration, index: &SymbolIndex, out: &mut ResolvedFile) {
    resolve_type_ref(&has.type_ref, index, out);
}

fn resolve_fact(f: &FactDef, index: &SymbolIndex, out: &mut ResolvedFile) {
    for type_qn in &f.types {
        let type_ref = TypeRef::Named { name: type_qn.clone(), span: type_qn.span };
        resolve_type_ref(&type_ref, index, out);
    }
}

/// Resolve every type name a mapping's `to:` templates instantiate — the types
/// after `a`, plus any `a <Type>` hint inside an anonymous block.
fn resolve_mapping(m: &MappingDef, index: &SymbolIndex, out: &mut ResolvedFile) {
    for template in &m.templates {
        for type_qn in &template.types {
            let type_ref = TypeRef::Named { name: type_qn.clone(), span: type_qn.span };
            resolve_type_ref(&type_ref, index, out);
        }
        resolve_mapping_assertions(&template.assertions, index, out);
    }
}

fn resolve_mapping_assertions(
    assertions: &[MappingAssertion],
    index: &SymbolIndex,
    out: &mut ResolvedFile,
) {
    for assertion in assertions {
        match assertion {
            MappingAssertion::TypeHint { type_ref, .. } => {
                let named = TypeRef::Named { name: type_ref.clone(), span: type_ref.span };
                resolve_type_ref(&named, index, out);
            }
            MappingAssertion::Property { values, .. } => {
                for value in values {
                    resolve_mapping_value(value, index, out);
                }
            }
            MappingAssertion::Inverse { value, .. } => resolve_mapping_value(value, index, out),
        }
    }
}

fn resolve_mapping_value(value: &MappingValue, index: &SymbolIndex, out: &mut ResolvedFile) {
    match value {
        MappingValue::Block { type_hint, assertions, .. } => {
            if let Some(hint) = type_hint {
                let named = TypeRef::Named { name: hint.clone(), span: hint.span };
                resolve_type_ref(&named, index, out);
            }
            resolve_mapping_assertions(assertions, index, out);
        }
        // Literals, `?var` holes, templated IRIs and `case` tables name no type.
        MappingValue::Static { .. }
        | MappingValue::Var { .. }
        | MappingValue::Template { .. }
        | MappingValue::Case { .. } => {}
    }
}

fn resolve_type_ref(type_ref: &TypeRef, index: &SymbolIndex, out: &mut ResolvedFile) {
    if let TypeRef::Union { members, .. } = type_ref {
        for m in members {
            resolve_type_ref(m, index, out);
        }
        return;
    }
    let TypeRef::Named { name, span } = type_ref else {
        // Primitives are always resolved.
        return;
    };

    // External URI-prefix reference (e.g. `ee:Truc` where `ee` maps to an IRI) —
    // mark as resolved immediately; the type lives outside this package.
    // Deliberate and language-wide (mapping `a transit:Stop` included): no
    // vocabulary is loaded or fetched. See specs/csv-mapping-spec.md §5.1 and
    // CSV-Plan.md §4 C4 for the decision and when to revisit it.
    if name.is_prefixed {
        out.refs.push(ResolvedRef {
            name: name.full(),
            source_span: *span,
            resolved: Some(name.full()),
        });
        return;
    }

    let full = name.full();
    let last = name.last();

    // Try unqualified last segment first, then the full qualified name.
    // A well-known physical dimension name (`Mass`, `Speed`, ...) is always
    // resolved even with no matching symbol in the index: dimension typing is
    // a built-in the tooling knows about directly (see `dolfin_units`), not a
    // concept the user has to declare or drop `units.dlf` in their project
    // for. See dolfin-analysis::index::dimension_of for the matching S008 check.
    let resolved = if index.get(&last).is_some() {
        Some(last.clone())
    } else if index.get(&full).is_some() {
        Some(full.clone())
    } else if dolfin_units::named_dimension(&last).is_some() {
        Some(last.clone())
    } else {
        None
    };

    out.refs.push(ResolvedRef {
        name: full,
        source_span: *span,
        resolved,
    });
}
