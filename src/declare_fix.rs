//! "Declare property" quick-fix for S004 on a fact: add `has <prop>: <type>`
//! to the concept the fact is typed with, the type inferred from the values.
//!
//! Lives in the analysis pass (not a lint rule) so every front-end gets it:
//! the owner concept's AST is reachable through [`SymbolIndex::file_schema`].

use dolfin_diagnostic::{FixSuggestion, TextEdit};
use rowl::error::Span;
use rowl::ast::FactDef;
use rowl::{Collection, ConceptDef, Declaration, FactValue, OntologyFile, QualifiedName};

use crate::index::{SymbolIndex, SymbolKind};

/// Where the edit lands.
enum Target {
    /// The file being analysed (`TextEdit::new`).
    Current,
    /// Another project file, by its index key (`TextEdit::new_in_file`).
    File(String),
}

struct Owner<'a> {
    def: &'a ConceptDef,
    schema: &'a OntologyFile,
    target: Target,
}

/// What the fact asserts for the unknown property.
pub(crate) enum Asserted<'a> {
    /// `prop v1, v2`: the field's type comes from the values.
    Values(&'a [&'a FactValue]),
    /// `is prop of x`: the field belongs to `x`'s concept and holds the
    /// current fact, so its type is one of the current fact's types.
    /// ponytail: `x` must be a fact of this file, written bare (the parser
    /// yields a one-part `Named`); `:x` (a `Reference`) gets no fix.
    InverseOf(&'a FactValue),
}

/// The concept `t` names, in a project file. `None` for an alias or an
/// import (read-only), or an unknown type (S001 covers it). Imports are never
/// indexed per file, so `file_schema` never yields an imported concept.
fn resolve_owner<'a>(t: &QualifiedName, file: &'a OntologyFile, index: &'a SymbolIndex) -> Option<Owner<'a>> {
    if crate::resolve::decided_by_alias_or_import(t, file, index) {
        return None;
    }
    let name = t.last();
    let find = |schema: &'a OntologyFile| {
        schema.declarations.iter().find_map(|d| match d {
            Declaration::Concept(c) if *c.name.get() == name => Some(c),
            _ => None,
        })
    };
    // Local first: a concept declared here and elsewhere edits this file.
    if t.parts.len() == 1 {
        if let Some(def) = find(file) {
            return Some(Owner { def, schema: file, target: Target::Current });
        }
    }
    // Another file: the concept's own symbol names its file, and the edit
    // offsets come from that same file's AST.
    let sym = index.get(&t.full()).or_else(|| index.get(&name))?;
    if !matches!(sym.kind, SymbolKind::Concept) {
        return None;
    }
    let key = sym.file.as_deref()?;
    let schema = index.file_schema(key)?;
    let def = find(schema)?;
    Some(Owner { def, schema, target: Target::File(key.to_owned()) })
}

/// The fix, or `None` when: dotted name, no resolvable owner type (untyped
/// fact, unknown type), type not inferable, name already taken by another
/// kind of symbol, or no insertion point in the concept body.
pub(crate) fn declare_property_fix(
    property: &QualifiedName,
    fact: &FactDef,
    asserted: Asserted<'_>,
    file: &OntologyFile,
    index: &SymbolIndex,
) -> Option<FixSuggestion> {
    if property.parts.len() != 1 {
        return None;
    }
    let name = property.last();
    // A concept, fact or individual of that name: a field would clash (S002).
    // A rule lives in its own namespace and does not clash.
    if index.get(&name).is_some_and(|s| !matches!(s.kind, SymbolKind::Rule)) {
        return None;
    }
    let (owner_types, ty) = match asserted {
        Asserted::Values(values) => (&fact.types, infer_field_type(values, file, index)?),
        Asserted::InverseOf(FactValue::Named { name, .. }) if name.parts.len() == 1 => (
            &local_fact(file, &name.last())?.types,
            fact.types.iter().find_map(|t| concept_type(t, index))?,
        ),
        Asserted::InverseOf(_) => return None,
    };
    // First resolvable type; one declare fix per diagnostic.
    let owner = owner_types.iter().find_map(|t| resolve_owner(t, file, index))?;
    // A list is already optional (`0..1`); any other field gets an explicit
    // `any`, since no keyword is required (`1..*`, decision 2026-11-21) and
    // would raise S010 on every other fact of the concept.
    let is_list = matches!(asserted, Asserted::Values([FactValue::List { .. }]));
    let decl = if is_list { ty.clone() } else { format!("{} {ty}", rowl::ast::Cardinality::Any { span: None }) };
    let written = rowl::lexer::escape_name(&name);
    let line = format!("has {written}: {decl}");
    let (span, text) = concept_field_insert(owner.def, &line, &field_indent(owner.schema))?;
    let edit = match owner.target {
        Target::Current => TextEdit::new(span, text),
        Target::File(key) => TextEdit::new_in_file(key, span, text),
    };
    Some(FixSuggestion::new(
        format!("Declare property `{name}: {ty}` in `{}`", owner.def.name.get()),
        vec![edit],
    ))
}

/// The indent of the file's first plain `has` line, else the default.
fn field_indent(schema: &OntologyFile) -> String {
    let column = schema
        .declarations
        .iter()
        .filter_map(|d| match d {
            Declaration::Concept(c) => Some(c),
            _ => None,
        })
        .flat_map(|c| &c.has_declarations)
        .find(|h| !h.is_key)
        .and_then(|h| h.span)
        .map_or(rowl::DEFAULT_INDENT + 1, |s| s.start.column);
    " ".repeat(column - 1)
}

/// `t` when it names a concept of the package (written by its last segment).
fn concept_type(t: &QualifiedName, index: &SymbolIndex) -> Option<String> {
    let name = t.last();
    matches!(index.get(&name)?.kind, SymbolKind::Concept).then_some(name)
}

/// The fact `id` of this file.
fn local_fact<'a>(file: &'a OntologyFile, id: &str) -> Option<&'a FactDef> {
    file.declarations.iter().find_map(|d| match d {
        Declaration::Fact(f) if f.id == id => Some(f),
        _ => None,
    })
}

/// The field type the values fit: all the same type, else `string` when all
/// are literals, else `None`.
// ponytail: same-file fact refs only; a fact of another file gets no fix.
fn infer_field_type(values: &[&FactValue], file: &OntologyFile, index: &SymbolIndex) -> Option<String> {
    if let [FactValue::List { items, .. }] = values {
        let items: Vec<&FactValue> = items.iter().collect();
        let inner = infer_field_type(&items, file, index)?;
        return Some(format!("{} of {inner}", Collection::List.keyword()));
    }
    let types: Vec<String> = values.iter().map(|v| value_type(v, file, index)).collect::<Option<_>>()?;
    let first = types.first()?;
    if types.iter().all(|t| t == first) {
        return Some(first.clone());
    }
    values
        .iter()
        .all(|v| matches!(v, FactValue::Literal { .. }))
        .then(|| rowl::PrimitiveKind::String.name().to_owned())
}

fn value_type(v: &FactValue, file: &OntologyFile, index: &SymbolIndex) -> Option<String> {
    match v {
        // IRI and quantity literals map to `None`: no fix.
        FactValue::Literal { value, .. } => crate::infer::facts::primitive(value).map(|p| p.name().to_owned()),
        FactValue::Block { type_hint: Some(t), .. } => concept_type(t, index),
        FactValue::Named { name, .. } if name.parts.len() == 1 => {
            let id = name.last();
            let fact_type = local_fact(file, &id).and_then(|f| f.types.iter().find_map(|t| concept_type(t, index)));
            fact_type.or_else(|| match &index.get(&id)?.kind {
                SymbolKind::Individual { parent } => Some(parent.clone()),
                _ => None,
            })
        }
        _ => None,
    }
}

/// Where and what to insert so `line` becomes the concept's last field.
fn concept_field_insert(c: &ConceptDef, line: &str, indent: &str) -> Option<(Span, String)> {
    let bodyless = c.has_declarations.is_empty()
        && c.parents.is_empty()
        && c.equivalent_to.is_empty()
        && c.one_of.is_none()
        && c.conditions.is_empty()
        && c.iri_name.is_none();
    if bodyless {
        // `concept Animal` (`concept Animal:` alone does not parse); the span
        // ends at the name, before the newline. The colon is added too: the
        // grammar takes a body without it, the formatter does not.
        let at = c.span?.end;
        return Some((Span { start: at, end: at }, format!(":\n{indent}{line}")));
    }
    // ponytail: a body with no plain `has` line (only `sub`, `one of`,
    // `check`, `key:`) gets no fix; anchor on those lines if asked for.
    let last = c
        .has_declarations
        .iter()
        .filter(|h| !h.is_key && h.span.is_some())
        .max_by_key(|h| h.span.map(|s| s.start.offset))?;
    let span = last.span?;
    let pad = " ".repeat(span.start.column - 1);
    if last.iri_name.is_some() {
        // The `@iri_name` body line has no span: insert before the field.
        return Some((Span { start: span.start, end: span.start }, format!("{line}\n{pad}")));
    }
    let end = last.axioms.iter().filter_map(|a| a.span()).map(|s| s.end).fold(span.end, |a, b| {
        if b.offset > a.offset { b } else { a }
    });
    Some((Span { start: end, end }, format!("\n{pad}{line}")))
}

/// Title of the S010 fix on a bare field.
pub(crate) const ADD_ANY_TITLE: &str = "Add `any` (field may be absent)";

/// S010 fix for a field `field` of class `class` written with no cardinality
/// keyword (required since 2026-11-21): insert `any ` before its type, in each
/// project file that declares it bare on `class` or an ancestor. `None` when a
/// keyword (or a key) also requires it, when a property side requires it (the
/// fix would not clear S010), or when no declaration has the canonical
/// `name: T` layout (no source text here, so no other layout is edited).
/// Imported concepts are not in the type index, so never edited.
pub(crate) fn add_any_fix(
    field: &str,
    class: crate::infer::ClassId,
    types: &crate::infer::TypeIndex,
    file: &OntologyFile,
    index: &SymbolIndex,
) -> Option<FixSuggestion> {
    let mut ancestors: Vec<_> = types.superclasses(class).iter().copied().collect();
    ancestors.sort_by_key(|&c| types.class_name(c)); // HashSet order is not stable
    let ns = QualifiedName::default();
    // (target, concept, the file its spans come from).
    let owners: Vec<(Target, &ConceptDef, &OntologyFile)> = std::iter::once(class)
        .chain(ancestors)
        .filter_map(|c| {
            let full = types.class_name(c);
            let local = types.last_name(c);
            // Same file first, when the fact's own resolution picks this class.
            let here = file.concepts_as_ref().into_iter().find(|d| *d.name.get() == local);
            if let Some(def) = here.filter(|_| types.classes_for(&ns, file, &QualifiedName::from_single(local.to_owned())) == [c]) {
                return Some((Target::Current, def, file));
            }
            let (key, def) = index.concept_in_file(full)?;
            Some((Target::File(key.to_owned()), def, index.file_schema(key)?))
        })
        .collect();
    let decls = || owners.iter().flat_map(|(t, d, f)| d.has_declarations.iter().filter(|h| h.name == field).map(move |h| (t, h, *f)));
    if decls().any(|(_, h, _)| !h.is_bare() && h.is_required()) {
        return None;
    }
    // ponytail: any same-named required property side in these files blocks the fix, whatever its domain.
    let side_required = owners.iter().map(|(_, _, f)| *f).chain([file]).flat_map(|f| &f.declarations).any(|d| {
        matches!(d, Declaration::Property(p) if *p.name.get() == field
            && crate::infer::side_bounds(p.range_cardinality.as_ref()).0 >= 1)
    });
    if side_required {
        return None;
    }
    let prefix = rowl::ast::Cardinality::any_prefix();
    let mut edits: Vec<TextEdit> = decls()
        .filter(|(_, h, _)| h.is_bare() && h.derived_value().is_none())
        .filter_map(|(target, h, _)| {
            let start = h.type_ref.span()?.start;
            (start.offset == h.name_span?.end.offset + rowl::ast::NAME_TYPE_GAP).then(|| {
                let span = Span { start, end: start };
                match target {
                    Target::Current => TextEdit::new(span, prefix.clone()),
                    Target::File(key) => TextEdit::new_in_file(key.clone(), span, prefix.clone()),
                }
            })
        })
        .collect();
    edits.sort_by(|a, b| (&a.file, a.span.start.offset).cmp(&(&b.file, b.span.start.offset)));
    edits.dedup_by(|a, b| a.file == b.file && a.span.start.offset == b.span.start.offset);
    (!edits.is_empty()).then(|| FixSuggestion::new(ADD_ANY_TITLE, edits))
}
