//! Name resolution.
//!
//! Given a parsed `OntologyFile` and a `SymbolIndex`, walks every `TypeRef`
//! in the file and attempts to resolve it to a symbol in the index.
//!
//! The resulting `ResolvedFile` is consumed by [`crate::validate`] and
//! [`crate::types`] to produce diagnostics. A fact's assertions (property
//! names and `a X` hints, at any depth) add only refs that resolve: they are
//! go-to-definition and hover targets, never diagnostics.

use rowl::{
    Declaration, FactAssertion, FactDef, FactValue, HasDeclaration, ImportedOntology, OntologyFile, QualifiedName, TypeRef,
    ast::{MappingAssertion, MappingDef, MappingValue},
    error::Span,
};

use crate::index::SymbolIndex;

// ── ResolvedRef ───────────────────────────────────────────────────────────────

/// A single name reference found in the source and its resolution outcome.
#[derive(Debug, Clone)]
pub struct ResolvedRef {
    /// The name as written in source (`hr:Ghost`, `org.hr.Ghost`).
    pub name: String,
    /// Source span of the reference (not the definition).
    pub source_span: Option<Span>,
    /// The canonical name in the index, if resolution succeeded.
    pub resolved: Option<String>,
    /// IRI of the direct import whose namespace the reference points into,
    /// when that import does not define it.
    pub not_in_import: Option<String>,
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
    let cx = Scope { index, file };

    for decl in &file.declarations {
        match decl {
            Declaration::Concept(c) => {
                for parent in c.parents.iter().chain(&c.equivalent_to) {
                    resolve_type_ref(parent, &cx, &mut result);
                }
                for has in &c.has_declarations {
                    resolve_has(has, &cx, &mut result);
                }
                if let Some(f) = c.instance_fact() {
                    resolve_fact(&f, &cx, &mut result);
                }
            }
            Declaration::Property(p) => {
                for t in p.domains().chain(p.ranges()) {
                    resolve_type_ref(t, &cx, &mut result);
                }
                for has in &p.has {
                    resolve_has(has, &cx, &mut result);
                }
            }
            Declaration::Rule(_) => {}
            Declaration::Fact(f) => resolve_fact(f, &cx, &mut result),
            Declaration::Query(_) => {}
            Declaration::Unit(_) => {}
            Declaration::Alias(_) => {}
            // A `to:` template's types resolve exactly like a hand-written
            // fact's (spec benefit #2). Property names are checked by
            // `validate::mappings_exports`, mirroring facts, which resolve
            // types here and properties there.
            Declaration::Export(_) => {}
            Declaration::Mapping(m) => resolve_mapping(m, &cx, &mut result),
        }
    }

    result
}

/// What a reference resolves against: the index and its own file (whose
/// prefixes and aliases are file-scoped).
struct Scope<'a> {
    index: &'a SymbolIndex,
    file: &'a OntologyFile,
}

fn resolve_has(has: &HasDeclaration, cx: &Scope, out: &mut ResolvedFile) {
    resolve_type_ref(&has.type_ref, cx, out);
}

fn resolve_fact(f: &FactDef, cx: &Scope, out: &mut ResolvedFile) {
    for type_qn in &f.types {
        let type_ref = TypeRef::Named { name: type_qn.clone(), span: type_qn.span };
        resolve_type_ref(&type_ref, cx, out);
    }
    resolve_fact_assertions(&f.assertions, cx, out);
}

/// Names in a fact's assertions, at any depth. Only names that resolve are
/// kept: properties are checked by `validate::check_property_qname` and a
/// block's `a X` by nothing, so this walk must add no diagnostic.
fn resolve_fact_assertions(assertions: &[FactAssertion], cx: &Scope, out: &mut ResolvedFile) {
    for assertion in assertions {
        match assertion {
            FactAssertion::Property { property, values, .. } => {
                push_fact_property(property, cx, out);
                for value in values {
                    resolve_fact_value(value, cx, out);
                }
            }
            FactAssertion::Inverse { property, value, .. } => {
                push_fact_property(property, cx, out);
                resolve_fact_value(value, cx, out);
            }
            FactAssertion::TypeHint { type_ref, .. } => resolve_fact_type(type_ref, cx, out),
        }
    }
}

fn resolve_fact_value(value: &FactValue, cx: &Scope, out: &mut ResolvedFile) {
    match value {
        FactValue::Block { type_hint, assertions, .. } => {
            if let Some(hint) = type_hint {
                resolve_fact_type(hint, cx, out);
            }
            resolve_fact_assertions(assertions, cx, out);
        }
        FactValue::List { items, .. } => {
            for i in items {
                resolve_fact_value(i, cx, out);
            }
        }
        FactValue::Annotated { target, annotations, .. } => {
            resolve_fact_value(target, cx, out);
            resolve_fact_assertions(annotations, cx, out);
        }
        // Literals, expressions, `:x` references and named values name no type or property.
        FactValue::Literal { .. } | FactValue::Expr { .. } | FactValue::Reference { .. } | FactValue::Named { .. } => {}
    }
}

fn push_fact_property(written: &QualifiedName, cx: &Scope, out: &mut ResolvedFile) {
    if let Some(iri) = imported_property_iri(written, cx.file, cx.index) {
        out.refs.push(ResolvedRef {
            name: as_written(written),
            source_span: written.span,
            resolved: Some(iri),
            not_in_import: None,
        });
    }
}

/// A block's `a X`: resolved like any type name, or, for a bare name, as the
/// one direct import defining it. Kept only when resolved.
fn resolve_fact_type(written: &QualifiedName, cx: &Scope, out: &mut ResolvedFile) {
    let mut r = name_ref(written, &written.span, cx);
    if r.resolved.is_none() {
        r.resolved = bare_import_iri(written, cx.index, false);
        r.not_in_import = None;
    }
    if r.resolved.is_some() {
        out.refs.push(r);
    }
}

/// Resolve every type name a mapping's `to:` templates instantiate — the types
/// after `a`, plus any `a <Type>` hint inside an anonymous block.
fn resolve_mapping(m: &MappingDef, cx: &Scope, out: &mut ResolvedFile) {
    for template in &m.templates {
        for type_qn in &template.types {
            let type_ref = TypeRef::Named { name: type_qn.clone(), span: type_qn.span };
            resolve_type_ref(&type_ref, cx, out);
        }
        resolve_mapping_assertions(&template.assertions, cx, out);
    }
}

fn resolve_mapping_assertions(
    assertions: &[MappingAssertion],
    cx: &Scope,
    out: &mut ResolvedFile,
) {
    for assertion in assertions {
        match assertion {
            MappingAssertion::TypeHint { type_ref, .. } => {
                let named = TypeRef::Named { name: type_ref.clone(), span: type_ref.span };
                resolve_type_ref(&named, cx, out);
            }
            MappingAssertion::Property { values, .. } => {
                for value in values {
                    resolve_mapping_value(value, cx, out);
                }
            }
            MappingAssertion::Inverse { value, .. } => resolve_mapping_value(value, cx, out),
        }
    }
}

fn resolve_mapping_value(value: &MappingValue, cx: &Scope, out: &mut ResolvedFile) {
    match value {
        MappingValue::Block { type_hint, assertions, .. } => {
            if let Some(hint) = type_hint {
                let named = TypeRef::Named { name: hint.clone(), span: hint.span };
                resolve_type_ref(&named, cx, out);
            }
            resolve_mapping_assertions(assertions, cx, out);
        }
        // Literals, `?var` holes, templated IRIs and `case` tables name no type.
        MappingValue::Static { .. }
        | MappingValue::Var { .. }
        | MappingValue::Template { .. }
        | MappingValue::Case { .. } => {}
    }
}

fn resolve_type_ref(type_ref: &TypeRef, cx: &Scope, out: &mut ResolvedFile) {
    let (written, span) = match type_ref {
        TypeRef::Named { name, span } => (name, span),
        TypeRef::Union { members, .. } | TypeRef::Intersection { members, .. } => {
            for m in members {
                resolve_type_ref(m, cx, out);
            }
            return;
        }
        TypeRef::Complement { inner, .. } => return resolve_type_ref(inner, cx, out),
        // The property is checked by `types::check_restrictions`.
        TypeRef::Restriction { filler, .. } => {
            if let Some(class) = filler.class() {
                resolve_type_ref(class, cx, out);
            }
            // `= x`: a bare name is a fact (checked by `validate`); only a
            // name into an import's namespace (or via an alias) resolves here.
            if let Some(value) = filler.value_name() {
                if decided_by_alias_or_import(value, cx.file, cx.index) {
                    resolve_name(value, &value.span, cx, out);
                }
            }
            return;
        }
        // Primitives are always resolved.
        TypeRef::Primitive { .. } => return,
    };
    resolve_name(written, span, cx, out);
}

fn resolve_name(written: &QualifiedName, span: &Option<Span>, cx: &Scope, out: &mut ResolvedFile) {
    out.refs.push(name_ref(written, span, cx));
}

fn name_ref(written: &QualifiedName, span: &Option<Span>, cx: &Scope) -> ResolvedRef {
    let aliased = expand_alias(written, cx.file);
    let name = aliased.as_ref().unwrap_or(written);

    // A ref into a direct import's namespace must name an IRI it defines.
    if let Some((import, iri)) = imported_iri(name, cx) {
        let defined = cx.index.imports().contains_key(&iri);
        return ResolvedRef {
            name: as_written(written),
            source_span: *span,
            resolved: defined.then_some(iri),
            not_in_import: (!defined).then(|| import.iri.clone()),
        };
    }

    // External URI-prefix reference (e.g. `ee:Truc` where `ee` maps to an IRI) —
    // mark as resolved immediately; the type lives outside this package.
    // Deliberate and language-wide (mapping `a transit:Stop` included): no
    // vocabulary is loaded or fetched. See specs/csv-mapping-spec.md §5.1 and
    // CSV-Plan.md §4 C4 for the decision and when to revisit it.
    if name.is_prefixed {
        return ResolvedRef {
            name: as_written(written),
            source_span: *span,
            resolved: Some(name.full()),
            not_in_import: None,
        };
    }

    let full = name.full();
    let last = name.last();

    // Try unqualified last segment first, then the full qualified name.
    // A well-known physical dimension name (`Mass`, `Speed`, ...) is always
    // resolved even with no matching symbol in the index: dimension typing is
    // a built-in the tooling knows about directly (see `dolfin_units`), not a
    // concept the user has to declare or drop `units.dlf` in their project
    // for. See dolfin-analysis::index::dimension_of for the matching S008 check.
    let resolved = if cx.index.get(&last).is_some() {
        Some(last.clone())
    } else if cx.index.get(&full).is_some() {
        Some(full.clone())
    } else if dolfin_units::named_dimension(&last).is_some() {
        Some(last.clone())
    } else {
        None
    };

    ResolvedRef { name: as_written(written), source_span: *span, resolved, not_in_import: None }
}

/// `name` as the user wrote it: `hr:Ghost` for a prefixed name, dotted otherwise.
fn as_written(name: &QualifiedName) -> String {
    match name.parts.split_first() {
        Some((alias, local)) if name.is_prefixed => format!("{alias}:{}", local.join(".")),
        _ => name.full(),
    }
}

/// `name` with its first segment replaced by the target of the file's `alias`
/// of that name, if any.
fn expand_alias(name: &QualifiedName, file: &OntologyFile) -> Option<QualifiedName> {
    if name.is_prefixed {
        return None;
    }
    let (first, rest) = name.parts.split_first()?;
    let target = file.declarations.iter().find_map(|d| match d {
        Declaration::Alias(a) if a.name == *first => Some(&a.target),
        _ => None,
    })?;
    Some(QualifiedName {
        parts: target.parts.iter().chain(rest).cloned().collect(),
        is_prefixed: target.is_prefixed,
        span: name.span,
    })
}

/// Whether `resolve_type_ref` alone decides `written`: a use of a file-scoped
/// alias (a bad target is reported once, on the alias line) or a name in a
/// direct import's namespace (S012 when the import does not define it). Other
/// checks over the same names skip these so they never contradict or repeat
/// this pass.
pub(crate) fn decided_by_alias_or_import(
    written: &QualifiedName,
    file: &OntologyFile,
    index: &SymbolIndex,
) -> bool {
    expand_alias(written, file).is_some() || imported_iri(written, &Scope { index, file }).is_some()
}

/// The IRI of the direct import's property `written` names: through a file
/// alias or an import's namespace, or, for a bare name no project file
/// defines, the one import defining it (never guessed among several).
pub(crate) fn imported_property_iri(
    written: &QualifiedName,
    file: &OntologyFile,
    index: &SymbolIndex,
) -> Option<String> {
    let aliased = expand_alias(written, file);
    let name = aliased.as_ref().unwrap_or(written);
    imported_iri(name, &Scope { index, file })
        .map(|(_, iri)| iri)
        .filter(|iri| index.is_imported_property(iri))
        .or_else(|| bare_import_iri(written, index, true))
}

/// A bare name no project file defines, defined by exactly one direct import:
/// that import's IRI for it. `property` picks properties or other terms.
fn bare_import_iri(written: &QualifiedName, index: &SymbolIndex, property: bool) -> Option<String> {
    rowl::package::bare_imported_iri(written, index.imported_ontologies(), property, |s| {
        // A project property shadows the import; a same-named rule does not.
        if property { index.property(s).is_some() } else { index.get(s).is_some() }
    })
        .map(str::to_owned)
}

/// The direct import whose namespace `name` points into, and the full IRI it
/// names there (see [`rowl::package::imported_iri`]).
fn imported_iri<'a>(name: &QualifiedName, cx: &Scope<'a>) -> Option<(&'a ImportedOntology, String)> {
    rowl::package::imported_iri(name, &cx.file.prefixes, cx.index.imported_ontologies(), |full| {
        cx.index.get(full).is_some()
    })
}
