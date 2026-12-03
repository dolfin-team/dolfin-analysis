//! Symbol index — the single source of truth for what names exist in the
//! workspace.
//!
//! The index is *multi-file aware*: each file contributes its own symbols
//! which are merged into a global lookup table.  Files can be added, updated,
//! or removed independently, making the index suitable for incremental updates
//! as the user edits files.
//!
//! For single-file usage see [`SymbolIndex::from_file`].

use std::collections::HashMap;
use std::sync::Arc;

use dolfin_units::Dimensions;
use rowl::{AliasDecl, ConceptDef, Constraint, ConstraintBlock, Declaration, FactAssertion, FactDef, FactValue, ImportedOntology, Object, OntologyFile, PrefixDecl, PrimitiveKind, PropertyDef, QualifiedName, QueryDef, ReasoningSet, RuleDef, Subject, ThenBlock, ThenItem, TypeRef, UnitDef, error::Span};
use rowl::comment::{Comment, CommentMap};

use crate::infer::TypeIndex;

/// Extra hover / detail lines for a concept with `equivalent to` (911): what
/// it is defined as, whether a rule infers its instances, its parents. Empty
/// without `equivalent to`, so every other hover / detail is unchanged.
pub fn defined_concept_lines(c: &ConceptDef) -> Vec<String> {
    if c.equivalent_to.is_empty() {
        return vec![];
    }
    let mut out: Vec<String> = c.equivalent_to.iter().map(|e| format!("defined as {e}")).collect();
    out.push(match c.equivalence_refusal() {
        None => "instances inferred by rule".into(),
        Some((why, _)) => format!("not turned into a rule: {why}"),
    });
    let parents: Vec<String> = c.all_parents().iter().map(|p| p.to_string()).collect();
    if !parents.is_empty() {
        out.push(format!("inherits from {}", parents.join(", ")));
    }
    out
}

// ── Symbol kind ──────────────────────────────────────────────────────────────

/// What kind of entity a symbol represents.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolKind {
    Concept,
    Property,
    Rule,
    Query,
    Prefix,
    /// A named individual declared in a concept's 'one of:' block.
    Individual {
        parent: String,
    },
    /// A fact (ABox instance) declaration.
    FactInstance,
}

// ── Symbol ───────────────────────────────────────────────────────────────────

/// A fully resolved symbol entry inside the index.
#[derive(Debug, Clone)]
pub struct Symbol {
    /// The canonical name as it appears in source.
    pub name: String,
    pub kind: SymbolKind,
    /// Span of the *definition* site (not a reference).
    pub definition_span: Option<Span>,
    /// Short human-readable description (used for hover / completion).
    pub detail: String,
    /// Source file path or URI this symbol originated from.
    /// `None` for symbols added without a file path (e.g. in tests).
    pub file: Option<String>,
    /// For a `Property` symbol whose declared range is a well-known physical
    /// dimension (its type ref's last name segment matches
    /// `dolfin_units::named_dimension`, e.g. `has weight: unit.Mass`) — the
    /// dimension a `quantity(...)` value assigned to it must have.
    pub dimension: Option<Dimensions>,
    /// For a file-scoped `alias`, its target as written (`hr:Employee`).
    pub alias_of: Option<String>,
}

// ── Fact links ───────────────────────────────────────────────────────────────

/// A triple between two facts, `subject property object`, asserted by a
/// top-level fact line: `p x` in fact `s` gives `s p x`, `is p of x` in fact
/// `s` gives `x p s`. Names are last segments (`a.b` → `b`), as S010 compares
/// them. Values that are not names (literals, `[ … ]` blocks, `list(…)`) give
/// no link.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactLink {
    pub subject: String,
    pub property: String,
    pub object: String,
}

fn fact_value_id(v: &FactValue) -> Option<String> {
    match v {
        FactValue::Named { name, .. } => Some(name.last()),
        FactValue::Reference { name, .. } => Some(name.clone()),
        // The asserted edge of an annotated value.
        FactValue::Annotated { target, .. } => fact_value_id(target),
        // A list is one `rdf:List` node (`s p _:l`), not a link to its members.
        FactValue::Literal { .. } | FactValue::Expr { .. } | FactValue::Block { .. } | FactValue::List { .. } => None,
    }
}

fn fact_links(f: &FactDef, out: &mut Vec<FactLink>) {
    for a in &f.assertions {
        match a {
            FactAssertion::Property { property, values, .. } => {
                for o in values.iter().filter_map(fact_value_id) {
                    out.push(FactLink { subject: f.id.clone(), property: property.last(), object: o });
                }
            }
            FactAssertion::Inverse { property, value, .. } => {
                if let Some(s) = fact_value_id(value) {
                    out.push(FactLink { subject: s, property: property.last(), object: f.id.clone() });
                }
            }
            FactAssertion::TypeHint { .. } => {}
        }
    }
}

/// Last segment of every property a rule's `then:` can assert: triple heads,
/// the properties of `[ … ]` blocks in them, and nested rules' heads.
fn rule_head_props(then: &ThenBlock, out: &mut Vec<String>) {
    fn block(b: &ConstraintBlock, out: &mut Vec<String>) {
        for c in &b.constraints {
            match c {
                Constraint::PropertyValue { property, value, .. } | Constraint::Inverse { property, value, .. } => {
                    out.push(property.last());
                    object(value, out);
                }
                Constraint::PropertyConstraint { property, block: b, .. }
                | Constraint::InverseNested { property, block: b, .. } => {
                    out.push(property.last());
                    block(b, out);
                }
                Constraint::TypeIs { .. } | Constraint::Comparison { .. } => {}
            }
        }
    }
    fn object(o: &Object, out: &mut Vec<String>) {
        if let Object::Constraint { block: b } = o {
            block(b, out);
        }
    }
    for item in &then.items {
        match item {
            ThenItem::AssertionTriple { assertion, .. } => {
                out.push(assertion.property.last());
                if let Subject::Constraint { block: b, .. } = &assertion.subject {
                    block(b, out);
                }
                object(&assertion.object, out);
            }
            ThenItem::AssertionTyping { subject: Subject::Constraint { block: b, .. }, .. } => block(b, out),
            ThenItem::AssertionTyping { .. } => {}
            ThenItem::NestedRule { rule } => rule_head_props(&rule.then_block, out),
        }
    }
}

// ── Per-file symbols ──────────────────────────────────────────────────────────

/// All symbols declared in a single file.
#[derive(Debug, Default, Clone)]
struct FileSymbols {
    symbols: HashMap<String, Symbol>,
    /// Every property the file declares (top-level `property`, `has` fields,
    /// reified annotations, plus `<stem>.<name>` aliases), kept apart from
    /// `symbols`: a rule/query/fact/concept of the same name never shadows it (S004).
    properties: HashMap<String, Symbol>,
    /// `unitdef` declarations; project-wide, see [`SymbolIndex::units`].
    units: Vec<UnitDef>,
    /// The file's queries by name, for what an `export` reads
    /// ([`SymbolIndex::query_def`]).
    queries: HashMap<String, Arc<QueryDef>>,
    /// The file's prefixes, concepts and properties: what
    /// [`SymbolIndex::type_index`] needs (shared, so cloning the index is cheap).
    schema: Option<Arc<OntologyFile>>,
    /// The file's comments, for descriptions shown outside it (hover on a
    /// reference in another file). Empty when indexed without comments.
    comments: Arc<CommentMap>,
    /// Fact-to-fact triples of the file's facts, for S010.
    links: Vec<FactLink>,
    /// Properties the file's rules assert, for S010.
    head_props: Vec<String>,
}

impl FileSymbols {
    fn from_ontology(file: &OntologyFile, path: Option<&str>) -> Self {
        let mut fs = FileSymbols {
            schema: Some(Arc::new(OntologyFile {
                declarations: file
                    .declarations
                    .iter()
                    .filter(|d| matches!(d, Declaration::Concept(_) | Declaration::Property(_)))
                    .cloned()
                    .collect(),
                namespace_header: file.namespace_header.clone(),
                iri_name: None,
                prefixes: file.prefixes.clone(),
                locale: None,
                timezone: None,
                span: None,
            })),
            ..FileSymbols::default()
        };
        for prefix in &file.prefixes {
            fs.insert_prefix(prefix, path);
        }
        let mut aliases = Vec::new();
        for decl in &file.declarations {
            match decl {
                Declaration::Concept(c) => fs.insert_concept(c, path),
                Declaration::Property(p) => fs.insert_property(p, path),
                Declaration::Rule(r) => {
                    fs.insert_rule(r, path);
                    rule_head_props(&r.then_block, &mut fs.head_props);
                }
                Declaration::Query(q) => {
                    fs.insert_query(q, path);
                    fs.queries.insert(q.name.clone(), Arc::new(q.clone()));
                }
                Declaration::Fact(f) => {
                    fs.insert_fact(f, path);
                    fact_links(f, &mut fs.links);
                }
                // Unit declarations feed a separate project-wide unit registry
                // (see `crate::units`), not the concept/property symbol map.
                Declaration::Unit(u) => fs.units.push(u.clone()),
                Declaration::Alias(a) => aliases.push(a),
                // A mapping contributes no symbol to this index, by design.
                // It declares no name of its own, and its `?var`s are scoped
                // to their own mapping (spec §4) — indexing them here would
                // publish them workspace-wide and make two mappings that each
                // bind `?id` resolve to one another. Their (mapping-scoped)
                // lookup lives in `references::mapping_var_references`. The
                // concept/property names its `to:` templates *use* are
                // references, not declarations: they are resolved by
                // `resolve::resolve_mapping` and checked by
                // `validate::mappings_exports`.
                Declaration::Export(_) => {}
                Declaration::Mapping(_) => {}
            }
        }
        // After the declarations, so an alias never shadows a declared name
        // (rowl reports that clash).
        for a in aliases {
            fs.insert_alias(a, path);
        }
        fs
    }

    fn insert(&mut self, sym: Symbol) {
        self.symbols.insert(sym.name.clone(), sym);
    }

    fn insert_alias(&mut self, a: &AliasDecl, path: Option<&str>) {
        if self.symbols.contains_key(&a.name) {
            return;
        }
        self.insert(Symbol {
            name: a.name.clone(),
            kind: SymbolKind::Concept,
            definition_span: a.span,
            detail: format!("alias {} as {}", a.target.full(), a.name),
            file: path.map(str::to_owned),
            dimension: None,
            alias_of: Some(a.target.full()),
        });
    }

    fn insert_prefix(&mut self, prefix: &PrefixDecl, path: Option<&str>) {
        self.insert(Symbol {
            name: prefix.alias.clone(),
            kind: SymbolKind::Prefix,
            definition_span: prefix.span,
            detail: format!("prefix {} → {}", prefix.alias, prefix.path),
            file: path.map(str::to_owned),
            dimension: None,
            alias_of: None,
        });
    }

    fn insert_concept(&mut self, c: &ConceptDef, path: Option<&str>) {
        let parents: Vec<String> = c.all_parents().iter().map(|p| p.to_string()).collect();
        let head = if parents.is_empty() {
            format!("concept {}", c.name.get())
        } else {
            format!("concept {} sub {}", c.name.get(), parents.join(", "))
        };
        let detail = std::iter::once(head).chain(defined_concept_lines(c)).collect::<Vec<_>>().join("\n");
        self.insert(Symbol {
            name: c.name.get().clone(),
            kind: SymbolKind::Concept,
            definition_span: c.span,
            detail,
            file: path.map(str::to_owned),
            dimension: None,
            alias_of: None,
        });
        if let Some(variants) = &c.one_of {
            for variant in variants {
                self.insert(Symbol {
                    name: variant.name.clone(),
                    kind: SymbolKind::Individual {
                        parent: c.name.get().clone(),
                    },
                    definition_span: variant.name_span.or(variant.span),
                    detail: format!("individual {} of {}", variant.name, c.name.get()),
                    file: path.map(str::to_owned),
                    dimension: None,
                    alias_of: None,
                });
            }
        }
        self.insert_has_fields("property", c.name.get(), &c.has_declarations, path);
    }

    /// Properties declared inline in a `has` block (a concept's fields, or a
    /// reified property's annotations) are real properties too: index them so
    /// references in queries/rules/facts (S004) don't see them as unknown. A
    /// top-level `property` decl with the same name wins (richer detail), so
    /// don't clobber an existing one.
    fn insert_has_fields(&mut self, kind: &str, owner: &str, fields: &[rowl::HasDeclaration], path: Option<&str>) {
        for has in fields {
            let sym = Symbol {
                name: has.name.clone(),
                kind: SymbolKind::Property,
                definition_span: has.span,
                detail: format!("{kind} {} of {owner}: {}", has.name, has.type_ref),
                file: path.map(str::to_owned),
                dimension: dimension_of(&has.type_ref),
                alias_of: None,
            };
            // keep in sync with self.symbols; not behind the guard below, which
            // a rule/query/fact declared earlier under that name would trip.
            self.properties.entry(has.name.clone()).or_insert_with(|| sym.clone());
            if !self.symbols.contains_key(&has.name) {
                self.insert(sym);
            }
        }
    }

    fn insert_property(&mut self, p: &PropertyDef, path: Option<&str>) {
        let sym = Symbol {
            name: p.name.get().clone(),
            kind: SymbolKind::Property,
            definition_span: p.span,
            detail: property_detail(p),
            file: path.map(str::to_owned),
            dimension: p.ranges().next().and_then(dimension_of),
            alias_of: None,
        };
        // keep in sync with self.symbols (a top-level decl beats a `has` field)
        self.properties.insert(sym.name.clone(), sym.clone());
        self.insert(sym);
        self.insert_has_fields("annotation", p.name.get(), &p.has, path);
    }

    fn insert_rule(&mut self, r: &RuleDef, path: Option<&str>) {
        self.insert(Symbol {
            name: r.name.clone(),
            kind: SymbolKind::Rule,
            definition_span: r.span,
            detail: format!("rule {}", r.name),
            file: path.map(str::to_owned),
            dimension: None,
            alias_of: None,
        });
    }

    fn insert_query(&mut self, q: &QueryDef, path: Option<&str>) {
        self.insert(Symbol {
            name: q.name.clone(),
            kind: SymbolKind::Query,
            definition_span: q.span,
            detail: format!("query {}", q.name),
            file: path.map(str::to_owned),
            dimension: None,
            alias_of: None,
        });
    }

    fn insert_fact(&mut self, f: &FactDef, path: Option<&str>) {
        let type_names: Vec<String> = f.types.iter().map(|t| t.full()).collect();
        let detail = if type_names.is_empty() {
            format!("fact {}", f.id)
        } else {
            format!("fact {} a {}", f.id, type_names.join(", "))
        };
        self.insert(Symbol {
            name: f.id.clone(),
            kind: SymbolKind::FactInstance,
            definition_span: f.span,
            detail,
            file: path.map(str::to_owned),
            dimension: None,
            alias_of: None,
        });
    }
}

/// `property p: D → R`, an absent side shown as `Thing` (anything);
/// `property p` when neither side is given.
fn property_detail(p: &PropertyDef) -> String {
    let (d, r) = (p.domains().next(), p.ranges().next());
    if d.is_none() && r.is_none() {
        return format!("property {}", p.name.get());
    }
    let side = |t: Option<&TypeRef>| t.map_or_else(|| "Thing".to_string(), ToString::to_string);
    format!("property {}: {} → {}", p.name.get(), side(d), side(r))
}

/// The physical dimension a field/range type denotes: a built-in quantity
/// type (`mass`, `speed`, …), `duration` (T¹, so it combines like any time
/// quantity: `length / duration` = `speed`), or, legacy, a named reference
/// whose last segment is a well-known dimension (`unit.Mass`, `Speed`, …).
fn dimension_of(type_ref: &TypeRef) -> Option<Dimensions> {
    match type_ref {
        TypeRef::Primitive { kind: PrimitiveKind::Quantity(q), .. } => Some(q.dimensions()),
        TypeRef::Primitive { kind: PrimitiveKind::Duration, .. } => dolfin_units::builtin_dimension_type("duration"),
        TypeRef::Named { name, .. } => dolfin_units::named_dimension(&name.last()),
        _ => None,
    }
}

/// `<stem>.<name>` copies of the unqualified `syms`.
fn qualify<'a>(stem: &str, syms: impl Iterator<Item = &'a Symbol>) -> Vec<Symbol> {
    syms.filter(|s| !s.name.contains('.')).map(|s| Symbol { name: format!("{stem}.{}", s.name), ..s.clone() }).collect()
}

// ── SymbolIndex ───────────────────────────────────────────────────────────────

/// Cross-file symbol index.  Supports incremental add / remove of files.
#[derive(Debug, Default, Clone)]
pub struct SymbolIndex {
    /// Per-file symbol maps, keyed by the file path/URI string.
    by_file: HashMap<String, FileSymbols>,
    /// Merged global view for fast single-lookup resolution.
    /// When the same name exists in multiple files the last writer wins
    /// (deterministic within a single `add_file` call).
    global: HashMap<String, Symbol>,
    /// Symbols defined by direct imports, keyed by full IRI (`file: None`).
    /// Kept apart from `global`: imports are only reachable by IRI.
    imports: HashMap<String, Symbol>,
    /// The direct imports themselves, for mapping refs to their namespaces.
    imported: Vec<ImportedOntology>,
    /// The package manifest's `reasoning` line; `None` when absent or when
    /// no manifest is known (single file, playground): automatic.
    reasoning: Option<ReasoningSet>,
}

impl SymbolIndex {
    // ── Constructors ─────────────────────────────────────────────────────────

    /// Build an index from a single parsed file (no path recorded).
    pub fn from_file(file: &OntologyFile) -> Self {
        let mut idx = SymbolIndex::default();
        idx.add_file("", file);
        idx
    }

    // ── Mutation ─────────────────────────────────────────────────────────────

    /// Index (or re-index) an ontology file under the given `path`.
    ///
    /// If the file was previously indexed under the same path its old symbols
    /// are removed first.
    ///
    /// Cross-file qualified names (`<stem>.<Name>`) are also registered so
    /// that `there.Far` resolves when `Far` is declared in `there.dlf`.
    pub fn add_file(&mut self, path: &str, file: &OntologyFile) {
        self.remove_file(path);
        let mut fs = FileSymbols::from_ontology(file, Some(path));

        // The last segment of the file's `namespace` header, else its file
        // stem ("there" from "/path/to/there.dlf" or "file:///path/to/there.dlf"):
        // add `<stem>.<Name>` aliases so qualified cross-file references resolve.
        if let Some(stem) = file_namespace_stem(path, file) {
            let qualified =
                qualify(&stem, fs.symbols.values().filter(|s| !matches!(s.kind, SymbolKind::Prefix) && s.alias_of.is_none()));
            let qualified_props = qualify(&stem, fs.properties.values());
            for sym in qualified {
                fs.insert(sym);
            }
            // keep in sync with fs.symbols
            for sym in qualified_props {
                fs.properties.insert(sym.name.clone(), sym);
            }
        }

        // Aliases are file-scoped: they stay out of the global view.
        for sym in fs.symbols.values().filter(|s| s.alias_of.is_none()) {
            self.global.insert(sym.name.clone(), sym.clone());
        }
        self.by_file.insert(path.to_owned(), fs);
    }

    /// [`add_file`](Self::add_file), keeping `comments` so the leading
    /// comments of its declarations can be read from other files.
    pub fn add_file_with_comments(&mut self, path: &str, file: &OntologyFile, comments: CommentMap) {
        self.add_file(path, file);
        if let Some(fs) = self.by_file.get_mut(path) {
            fs.comments = Arc::new(comments);
        }
    }

    /// Remove all symbols that originated from `path` (its `properties` go
    /// with its `FileSymbols`).
    pub fn remove_file(&mut self, path: &str) {
        if let Some(fs) = self.by_file.remove(path) {
            for name in fs.symbols.keys() {
                // Another file still defining it takes over the global entry,
                // so `get` never returns the removed file's symbol.
                let survivor = self
                    .by_file
                    .values()
                    .find_map(|other| other.symbols.get(name).filter(|s| s.alias_of.is_none()))
                    .cloned();
                match survivor {
                    Some(sym) => self.global.insert(name.clone(), sym),
                    None => self.global.remove(name),
                };
            }
        }
    }

    /// Replace the direct imports. Only their own `defined` IRIs are indexed
    /// (non-transitive).
    pub fn set_imports(&mut self, imports: &[ImportedOntology]) {
        self.imports = imports
            .iter()
            .flat_map(|imp| {
                let from = match &imp.version {
                    Some(v) => format!("{}@{v}", imp.iri),
                    None => imp.iri.clone(),
                };
                imp.defined.iter().map(move |iri| Symbol {
                    name: iri.clone(),
                    kind: if imp.properties.contains(iri) { SymbolKind::Property } else { SymbolKind::Concept },
                    definition_span: None,
                    detail: format!("imported from {from}"),
                    file: None,
                    dimension: None,
                    alias_of: None,
                })
            })
            .map(|s| (s.name.clone(), s))
            .collect();
        self.imported = imports.to_vec();
    }

    /// Point imported symbols at their definition in the importee's source:
    /// `(iri, file URI, span)`, from [`import_definitions`]. Call after
    /// [`set_imports`](Self::set_imports), which drops them.
    pub fn locate_imports(&mut self, locations: impl IntoIterator<Item = (String, String, Span)>) {
        for (iri, file, span) in locations {
            if let Some(sym) = self.imports.get_mut(&iri) {
                sym.file = Some(file);
                sym.definition_span = Some(span);
            }
        }
    }

    /// Symbols defined by direct imports, keyed by full IRI.
    pub fn imports(&self) -> &HashMap<String, Symbol> {
        &self.imports
    }

    /// Whether `iri` is a property defined by a direct import.
    pub fn is_imported_property(&self, iri: &str) -> bool {
        self.imports.get(iri).is_some_and(|s| s.kind == SymbolKind::Property)
    }

    /// The direct imports defining a property whose local name (after the
    /// last `#` or `/`) is `local`, with that property's IRI. Non-transitive.
    pub fn imported_property_candidates(&self, local: &str) -> Vec<(&ImportedOntology, &str)> {
        rowl::package::imported_named(local, &self.imported, true)
    }

    /// The direct imports set by [`set_imports`](Self::set_imports).
    pub fn imported_ontologies(&self) -> &[ImportedOntology] {
        &self.imported
    }

    // ── Queries ───────────────────────────────────────────────────────────────

    /// Look up a symbol by name in the global (cross-file) scope.
    pub fn get(&self, name: &str) -> Option<&Symbol> {
        self.global.get(name)
    }

    /// A property named `name` declared by some indexed file, even when a
    /// rule/query/fact/concept of the same name holds [`get`](Self::get).
    // ponytail: O(files) per lookup; merge into a global map if S004 shows in profiles.
    pub fn property(&self, name: &str) -> Option<&Symbol> {
        self.by_file.values().find_map(|fs| fs.properties.get(name))
    }

    /// A property declared by the file at `path`, even when a same-named
    /// rule/query/fact/concept holds [`get_in_file`](Self::get_in_file).
    pub fn property_in_file(&self, path: &str, name: &str) -> Option<&Symbol> {
        self.by_file.get(path)?.properties.get(name)
    }

    /// The property `name` from the declaring file with the smallest path:
    /// deterministic, unlike [`property`](Self::property) (HashMap order).
    // ponytail: O(files) per lookup; merge into a sorted global map if it shows in profiles.
    pub fn property_any_file(&self, name: &str) -> Option<&Symbol> {
        self.by_file
            .iter()
            .filter_map(|(p, fs)| Some((p, fs.properties.get(name)?)))
            .min_by(|a, b| a.0.cmp(b.0))
            .map(|(_, s)| s)
    }

    /// Every property declared by the indexed files (with `<stem>.` aliases;
    /// a name declared by several files repeats).
    pub fn properties(&self) -> impl Iterator<Item = &Symbol> {
        self.by_file.values().flat_map(|fs| fs.properties.values())
    }

    /// Symbol for a property reference: the property declaration first (so a
    /// same-named rule/query/fact/concept never hides its `dimension`), then
    /// the shared symbol; the last segment before the full name.
    pub fn property_or_symbol(&self, q: &QualifiedName) -> Option<&Symbol> {
        let (last, full) = (q.last(), q.full());
        self.property(&last)
            .or_else(|| self.property(&full))
            .or_else(|| self.get(&last))
            .or_else(|| self.get(&full))
    }

    /// Look up a symbol restricted to a single file.
    pub fn get_in_file(&self, path: &str, name: &str) -> Option<&Symbol> {
        self.by_file.get(path)?.symbols.get(name)
    }

    /// Description comments (`CommentMap::description_comments`) of the node
    /// at `span` in the file `path` (a symbol's `file`), or in any file when
    /// `path` is `None`.
    pub fn description_comments(&self, path: Option<&str>, span: Span) -> &[Comment] {
        match path {
            Some(path) => self.by_file.get(path).map(|fs| fs.comments.description_comments(&span)),
            None => self.by_file.values().map(|fs| fs.comments.description_comments(&span)).find(|c| !c.is_empty()),
        }
        .unwrap_or(&[])
    }

    /// The query a [`SymbolKind::Query`] symbol names (also under its
    /// `<stem>.` name).
    pub fn query_def(&self, sym: &Symbol) -> Option<&QueryDef> {
        let name = sym.name.rsplit('.').next()?;
        self.by_file.get(sym.file.as_deref()?)?.queries.get(name).map(|q| &**q)
    }

    /// Every query across all indexed files.
    pub fn query_defs(&self) -> impl Iterator<Item = &QueryDef> {
        self.by_file.values().flat_map(|fs| fs.queries.values().map(|q| &**q))
    }

    /// Set the package manifest's `reasoning` line (`PackageFile::reasoning`).
    pub fn set_reasoning(&mut self, reasoning: Option<ReasoningSet>) {
        self.reasoning = reasoning;
    }

    /// The package manifest's `reasoning` line, `None` when automatic.
    pub fn reasoning(&self) -> Option<ReasoningSet> {
        self.reasoning
    }

    /// Every fact-to-fact triple asserted across all indexed files.
    pub fn fact_links(&self) -> impl Iterator<Item = &FactLink> {
        self.by_file.values().flat_map(|fs| fs.links.iter())
    }

    /// Every property some rule of the indexed files asserts in its `then:`.
    pub fn rule_head_props(&self) -> impl Iterator<Item = &str> {
        self.by_file.values().flat_map(|fs| fs.head_props.iter().map(String::as_str))
    }

    /// Every `unitdef` declaration across all indexed files.
    pub fn units(&self) -> impl Iterator<Item = &UnitDef> {
        self.by_file.values().flat_map(|fs| fs.units.iter())
    }

    /// Type-inference view (hierarchy, inherited cardinalities) of every
    /// indexed file, each under its declared namespace, else its file stem.
    /// ponytail: rebuilt per call, O(package schema); cache it next to
    /// `global` if it shows up in profiles.
    pub fn type_index(&self) -> TypeIndex {
        let files: Vec<(&str, QualifiedName, &OntologyFile)> = self.schemas().collect();
        TypeIndex::build(files.iter().map(|(_, ns, f)| (ns, *f)))
    }

    /// Every indexed file's schema, under its declared namespace, else its
    /// file stem (the namespaces [`type_index`](Self::type_index) uses).
    fn schemas(&self) -> impl Iterator<Item = (&str, QualifiedName, &OntologyFile)> {
        self.by_file.iter().filter_map(|(path, fs)| {
            let schema = fs.schema.as_deref()?;
            // Deliberate asymmetry: a header gives all its parts, a path
            // file keeps today's single-segment stem.
            let parts = match &schema.namespace_header {
                Some(h) => h.parts.clone(),
                None => file_stem(path).into_iter().collect(),
            };
            Some((path.as_str(), QualifiedName::new(parts, None), schema))
        })
    }

    /// The concept of [`type_index`](Self::type_index) name `full_name`
    /// (`ns.Concept`, or bare in the root namespace).
    pub fn concept_ast(&self, full_name: &str) -> Option<&rowl::ConceptDef> {
        self.concept_in_file(full_name).map(|(_, c)| c)
    }

    /// [`concept_ast`](Self::concept_ast) and the index key of its file.
    pub fn concept_in_file(&self, full_name: &str) -> Option<(&str, &rowl::ConceptDef)> {
        let (ns, local) = full_name.rsplit_once('.').unwrap_or(("", full_name));
        self.schemas()
            .filter(|(_, q, _)| q.full() == ns)
            .find_map(|(path, _, f)| f.concepts_as_ref().into_iter().find(|c| *c.name.get() == local).map(|c| (path, c)))
    }

    /// The concepts and properties of the project file indexed under `path`
    /// (the same AST [`type_index`](Self::type_index) reads). Imports are
    /// never indexed per file, so this is `None` for them.
    pub fn file_schema(&self, path: &str) -> Option<&OntologyFile> {
        self.by_file.get(path)?.schema.as_deref()
    }

    /// Iterate all symbols across all files.
    pub fn iter(&self) -> impl Iterator<Item = &Symbol> {
        self.global.values()
    }

    /// Returns `true` if `name` resolves to a concept (i.e. a type).
    pub fn is_type(&self, name: &str) -> bool {
        matches!(
            self.global.get(name).map(|s| &s.kind),
            Some(SymbolKind::Concept)
        )
    }

    /// All names that are valid types (concepts).
    pub fn type_names(&self) -> Vec<&str> {
        self.global
            .values()
            .filter(|s| s.kind == SymbolKind::Concept)
            .map(|s| s.name.as_str())
            .collect()
    }

    /// All names that are valid concepts.
    pub fn concept_names(&self) -> Vec<&str> {
        self.global
            .values()
            .filter(|s| s.kind == SymbolKind::Concept)
            .map(|s| s.name.as_str())
            .collect()
    }

    /// All names that are valid properties.
    pub fn property_names(&self) -> Vec<&str> {
        self.properties()
            .map(|s| s.name.as_str())
            .chain(self.imported.iter().flat_map(|imp| imp.properties.iter().map(|i| rowl::package::iri_local_name(i))))
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect()
    }
}

// ── Helpers ───────────────────────────────────────────────────────────────────

/// Extract the file stem from a path or `file://` URI.
///
/// `"/path/to/there.dlf"` → `Some("there")`
/// `"file:///path/to/my-file.dlf"` → `Some("my_file")` (its namespace part)
pub fn file_stem(path: &str) -> Option<String> {
    let stripped = path.strip_prefix("file://").unwrap_or(path);
    std::path::Path::new(stripped)
        .file_stem()
        .and_then(|s| s.to_str())
        .map(rowl::package::namespace_part_lossy)
}

/// Namespace parts of a file: its `namespace` header, else its path
/// (`models/my-file.dlf` → `models.my_file`, via rowl's lossy rule).
/// `path` may be a `file://` URI or a plain path.
pub fn file_namespace_parts(path: &str, file: &OntologyFile) -> Vec<String> {
    match &file.namespace_header {
        Some(h) => h.parts.clone(),
        None => {
            let stripped = path.strip_prefix("file://").unwrap_or(path);
            rowl::package::dotted_namespace_lossy(stripped).split('.').filter(|s| !s.is_empty()).map(String::from).collect()
        }
    }
}

/// The namespace part `<stem>.<Name>` aliases use: the last segment of the
/// file's `namespace` header (`namespace hr.people` → `people`, like
/// `models/people.dlf`), else its path stem ([`file_stem`]).
pub fn file_namespace_stem(path: &str, file: &OntologyFile) -> Option<String> {
    match &file.namespace_header {
        Some(h) => h.parts.last().cloned(),
        None => file_stem(path),
    }
}

/// Where each IRI `imp` defines is declared in its `.dlf` `files` (`(path,
/// source)`, e.g. a release's frozen sources): `(iri, path, span)`. A term is
/// looked up by its local name, in the file whose declared namespace, else
/// path namespace (`hr/person.dlf` → `hr.person`), ends the namespace of the IRI's stem, else
/// in any file. ponytail: an `@iri_name` term (local name ≠ Dolfin name) is not found.
pub fn import_definitions(imp: &ImportedOntology, files: &[(String, String)]) -> Vec<(String, String, Span)> {
    let mut index = SymbolIndex::default();
    let mut paths = Vec::new();
    for (path, source) in files.iter().filter(|(p, _)| p.ends_with(".dlf") && p != "package.dlf") {
        if let Some(ast) = rowl::parser::parse_ontology(source).ontology {
            index.add_file(path, &ast);
            paths.push((path.as_str(), file_namespace_parts(path, &ast)));
        }
    }
    let mut out = Vec::new();
    for iri in &imp.defined {
        let Some(end) = iri.rfind('#').or_else(|| iri.rfind('/')) else { continue };
        let (stem, local) = (&iri[..=end], &iri[end + 1..]);
        let ns = imp.namespaces.iter().find(|(_, s)| s == stem).map(|(q, _)| &q.parts);
        let in_ns = |(_, file_ns): &&(&str, Vec<String>)| ns.is_some_and(|parts| parts.ends_with(file_ns));
        let found = paths
            .iter()
            .filter(in_ns)
            .chain(paths.iter())
            .find_map(|(path, _)| index.get_in_file(path, local).and_then(|s| s.definition_span).map(|sp| (path, sp)));
        if let Some((path, span)) = found {
            out.push((iri.clone(), path.to_string(), span));
        }
    }
    out
}

#[cfg(test)]
mod import_definition_tests {
    use super::*;

    #[test]
    fn finds_each_term_in_the_file_of_its_namespace() {
        let ns = |parts: &[&str], stem: &str| {
            (QualifiedName::new(parts.iter().map(|p| p.to_string()).collect(), None), stem.to_string())
        };
        let imp = ImportedOntology {
            iri: "http://acme.com/hr".into(),
            version: Some("1.0".into()),
            namespaces: vec![
                ns(&["com", "acme", "hr", "person"], "http://acme.com/hr/person#"),
                ns(&["com", "acme", "hr", "org"], "http://acme.com/hr/org#"),
            ],
            defined: ["http://acme.com/hr/person#Employee", "http://acme.com/hr/org#Employee", "http://acme.com/hr/org#Nope"]
                .map(String::from)
                .into(),
            ..Default::default()
        };
        let files = [
            ("package.dlf".to_string(), "package com.acme.hr\n".to_string()),
            ("person.dlf".to_string(), "concept Employee\n".to_string()),
            ("org.dlf".to_string(), "concept Team\n\nconcept Employee\n".to_string()),
        ];
        let mut got: Vec<_> =
            import_definitions(&imp, &files).into_iter().map(|(iri, f, sp)| (iri, f, sp.start.line)).collect();
        got.sort();
        assert_eq!(
            got,
            [
                ("http://acme.com/hr/org#Employee".to_string(), "org.dlf".to_string(), 3),
                ("http://acme.com/hr/person#Employee".to_string(), "person.dlf".to_string(), 1),
            ]
        );
    }

    #[test]
    fn finds_term_in_header_file() {
        let imp = ImportedOntology {
            iri: "http://acme.com/hr".into(),
            namespaces: vec![(
                QualifiedName::new(["com", "acme", "hr", "person"].map(String::from).into(), None),
                "http://acme.com/hr/person#".to_string(),
            )],
            defined: ["http://acme.com/hr/person#Employee".to_string()].into(),
            ..Default::default()
        };
        let files = [
            ("package.dlf".to_string(), "package com.acme.hr\n".to_string()),
            ("org.dlf".to_string(), "concept Employee\n".to_string()),
            ("odd/x y.dlf".to_string(), "namespace hr.person\nconcept Employee\n".to_string()),
        ];
        let got: Vec<_> = import_definitions(&imp, &files).into_iter().map(|(iri, f, _)| (iri, f)).collect();
        assert_eq!(got, [("http://acme.com/hr/person#Employee".to_string(), "odd/x y.dlf".to_string())]);
    }
}
