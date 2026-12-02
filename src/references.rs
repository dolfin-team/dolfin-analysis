//! Find all references to a named symbol within an ontology file.
//!
//! Given a target name (simple like `"Far"` or qualified like `"there.Far"`),
//! this module walks every place a name can appear as a type reference and
//! collects the source spans.

use crate::SymbolKind;
use rowl::{
    Declaration, OntologyFile,
    ast::{
        AggregationQuery, Constraint, ConstraintBlock, DisjBranch, ExistenceBlock, FactAssertion,
        FactDef, FactValue, HasDeclaration, InverseTriple, MappingAssertion, MappingDef,
        MappingValue, Object, Pattern, PropertyAxiom, PropertyPattern, QueryClause, QueryComposition, QueryDef,
        RuleDef, SubjectBlock, SubjectPattern, ThenBlock, ThenItem, TypeRef,
    },
    error::{Location, Span},
};

/// Return every span in `file` where `target` is referenced by name.
///
/// `target` may be a simple name (`"Far"`) or a qualified name (`"there.Far"`).
/// A [`TypeRef::Named`] matches when either its `full()` or its `last()` part
/// equals `target`.
pub fn find_references_in_file(file: &OntologyFile, target: &str) -> Vec<Span> {
    collect_file(file, Target { name: target, only: None, owners: None, in_annotation: false })
}

/// Spans of annotation `annotation` used in the `[…]` brackets of edges of
/// any property in `properties` (matched by last segment): facts, rule
/// patterns, query patterns. Nothing else matches: not a `has` line, not a
/// same-named field of a concept.
// ponytail: link-concept reads (`a Loan / amount ?x`) are not bracket uses and
// are not found; scoping them needs the subject's inferred type.
pub fn find_annotation_references_in_file(file: &OntologyFile, properties: &[&str], annotation: &str) -> Vec<Span> {
    collect_file(file, Target { name: annotation, only: None, owners: Some(properties), in_annotation: false })
}

/// [`find_references_in_file`] restricted to the uses that fit `kind`: a
/// concept counts only where the name stands as a type (parents, ranges, `a X`,
/// fact types), a property only where it stands as a property (assertions,
/// axioms, triple patterns, and the top-level type of a `has` line unless a
/// concept of that name is declared in the same file). Without it a property
/// and a concept sharing a name would list each other's uses. Other kinds
/// match by name alone.
pub fn find_references_in_file_of_kind(
    file: &OntologyFile,
    target: &str,
    kind: &SymbolKind,
) -> Vec<Span> {
    let only = match kind {
        SymbolKind::Concept => Some(Role::Type),
        SymbolKind::Property => Some(Role::Property),
        _ => None,
    };
    collect_file(file, Target { name: target, only, owners: None, in_annotation: false })
}

/// Keep only the trailing segment of `span`, where `name` is the simple
/// (unescaped) name being rewritten.
///
/// A reference span covers the whole written name, which for a qualified
/// reference (`pkg.Status`) is longer than the symbol being renamed. Rewriting
/// the full span would drop the namespace prefix. The length is that of the
/// name as written, so backticks (`` `Family-member` ``) are counted.
// ponytail: a name written with optional backticks it does not need
// (`` `person` ``) still narrows wrongly; upgrade by reading the source text.
pub fn narrow_to_last_segment(span: Span, name: &str) -> Span {
    let len = rowl::lexer::escape_name(name).len();
    // A written name never spans lines; bail out if the span looks unusual.
    if span.start.line != span.end.line
        || span.end.offset.saturating_sub(span.start.offset) <= len
        || span.end.column <= len
    {
        return span;
    }
    Span {
        start: Location { line: span.end.line, column: span.end.column - len, offset: span.end.offset - len },
        end: span.end,
    }
}

/// What a name stands for at one use site.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Type,
    Property,
    /// An individual, constant or query name.
    Other,
}

#[derive(Clone, Copy)]
struct Target<'a> {
    name: &'a str,
    /// `None` matches every role.
    only: Option<Role>,
    /// `Some(props)`: annotation mode. `name` is an annotation and matches
    /// only as a top-level name in the `[…]` of an edge on one of `props`.
    owners: Option<&'a [&'a str]>,
    /// Set by [`Target::bracket_of`] while testing those bracket names.
    in_annotation: bool,
}

impl Target<'_> {
    fn matches(self, name: &rowl::ast::QualifiedName, role: Role) -> bool {
        self.fits(role) && name_matches(name, self.name)
    }

    fn matches_str(self, name: &str, role: Role) -> bool {
        self.fits(role) && name == self.name
    }

    fn fits(self, role: Role) -> bool {
        (self.owners.is_none() || self.in_annotation) && self.only.is_none_or(|r| r == role)
    }

    /// In annotation mode, the target that tests the top-level names of the
    /// `[…]` on an edge of `property`, when it is one of the owners.
    fn bracket_of(self, property: &rowl::ast::QualifiedName) -> Option<Self> {
        let owners = self.owners?;
        owners.iter().any(|o| name_matches(property, o)).then_some(Target { in_annotation: true, ..self })
    }
}

/// The annotation names heading a pattern's `[…]` block (`[amount [?x > 1]]`).
fn collect_bracket_names(cb: &ConstraintBlock, t: Target, out: &mut Vec<Span>) {
    for c in &cb.constraints {
        if let Constraint::PropertyValue { property, .. } | Constraint::PropertyConstraint { property, .. } = c {
            if t.matches(property, Role::Property) {
                out.extend(property.span);
            }
        }
    }
}

fn collect_file(file: &OntologyFile, target: Target) -> Vec<Span> {
    let mut out = Vec::new();
    // A `has` line may name a property as its top-level type (viz `has_type_ids`).
    // Only Property-kind queries need the extra branch: unfiltered ones already
    // match it through Role::Type. A same-file concept of that name wins, as in
    // viz `local_node_id`. The property need not be declared here: `requalify`
    // runs on text with the declaration cut out.
    // ponytail: name_matches is looser than viz local_node_id (foreign prefix /
    // alias); collect_type_ref has the same looseness for concepts.
    let has_names_property = target.only == Some(Role::Property) && {
        let last = target.name.rsplit('.').next().unwrap_or(target.name);
        !file.declarations.iter().any(|d| matches!(d, Declaration::Concept(c) if c.name.get() == last))
    };
    for decl in &file.declarations {
        match decl {
            Declaration::Concept(c) => {
                for parent in c.parents.iter().chain(&c.equivalent_to) {
                    collect_type_ref(parent, target, &mut out);
                }
                for has in &c.has_declarations {
                    collect_has(has, target, has_names_property, &mut out);
                }
                if let Some(f) = c.instance_fact() {
                    collect_fact(&f, target, &mut out);
                }
            }
            Declaration::Property(p) => {
                for t in p.domains().chain(p.ranges()) {
                    collect_type_ref(t, target, &mut out);
                }
                for has in &p.has {
                    collect_has(has, target, has_names_property, &mut out);
                }
                for a in &p.axioms {
                    if let PropertyAxiom::Sub { property, .. } | PropertyAxiom::InverseOf { property, .. } = a {
                        if target.matches(property, Role::Property) {
                            out.extend(property.span);
                        }
                    }
                }
            }
            Declaration::Rule(r) => {
                collect_rule(r, target, &mut out);
            }
            Declaration::Query(q) => {
                collect_query(q, target, &mut out);
            }
            Declaration::Fact(f) => collect_fact(f, target, &mut out),
            Declaration::Unit(_) => {}
            Declaration::Alias(_) => {}
            // A mapping's `to:` templates name concepts and properties exactly
            // as a hand-written fact does, so rename / find-references must
            // reach into them. The `?var`s are *not* collected here: they are
            // mapping-local (spec §4) and a name-keyed workspace search would
            // cross-link two mappings that happen to bind the same `?id`. See
            // [`mapping_var_references`] for their own, mapping-scoped, lookup.
            // `from query X` names a query; an inline `from:` is a query body.
            Declaration::Export(e) => match &e.source {
                rowl::ast::ExportSource::Named(q) => {
                    if target.matches(q, Role::Other) {
                        out.extend(q.span);
                    }
                }
                rowl::ast::ExportSource::Inline { clauses, .. } => collect_query_clauses(clauses, target, &mut out),
            },
            Declaration::Mapping(m) => collect_mapping(m, target, &mut out),
        }
    }
    out
}

// ── Helpers ───────────────────────────────────────────────────────────────────

fn collect_fact(f: &FactDef, target: Target, out: &mut Vec<Span>) {
    for type_qn in &f.types {
        if target.matches(type_qn, Role::Type)
            && let Some(s) = type_qn.span {
                out.push(s);
            }
    }
    for assertion in &f.assertions {
        collect_fact_assertion(assertion, target, out);
    }
}

fn collect_fact_assertion(assertion: &FactAssertion, target: Target, out: &mut Vec<Span>) {
    match assertion {
        FactAssertion::Property { property, values, .. } => {
            if target.matches(property, Role::Property)
                && let Some(s) = property.span {
                    out.push(s);
                }
            for v in values {
                collect_fact_value(v, target, out);
            }
            if let Some(t) = target.bracket_of(property) {
                for v in values {
                    if let FactValue::Annotated { annotations, .. } = v {
                        for a in annotations {
                            if let FactAssertion::Property { property: name, .. } = a
                                && t.matches(name, Role::Property)
                            {
                                out.extend(name.span);
                            }
                        }
                    }
                }
            }
        }
        FactAssertion::Inverse { property, value, .. } => {
            if target.matches(property, Role::Property)
                && let Some(s) = property.span {
                    out.push(s);
                }
            collect_fact_value(value, target, out);
        }
        FactAssertion::TypeHint { type_ref, .. } => {
            if target.matches(type_ref, Role::Type)
                && let Some(s) = type_ref.span {
                    out.push(s);
                }
        }
    }
}

fn collect_fact_value(value: &FactValue, target: Target, out: &mut Vec<Span>) {
    match value {
        // `:Name` is the package namespace, which declares nothing.
        FactValue::Reference { qualifier: None, .. } => {}
        FactValue::Reference { name, span, .. } => {
            if target.matches_str(name, Role::Other)
                && let Some(s) = span {
                    out.push(*s);
                }
        }
        FactValue::Named { name, .. } => {
            if target.matches(name, Role::Other)
                && let Some(s) = name.span {
                    out.push(s);
                }
        }
        FactValue::Block { assertions, .. } => {
            for a in assertions {
                collect_fact_assertion(a, target, out);
            }
        }
        FactValue::Annotated { target: edge, annotations, .. } => {
            collect_fact_value(edge, target, out);
            for a in annotations {
                collect_fact_assertion(a, target, out);
            }
        }
        FactValue::List { items, .. } => {
            for i in items {
                collect_fact_value(i, target, out);
            }
        }
        FactValue::Literal { .. } | FactValue::Expr { .. } => {}
    }
}

// ── Mapping type / property references ────────────────────────────────────────

fn collect_mapping(m: &MappingDef, target: Target, out: &mut Vec<Span>) {
    for template in &m.templates {
        for type_qn in &template.types {
            if target.matches(type_qn, Role::Type) {
                if let Some(s) = type_qn.span {
                    out.push(s);
                }
            }
        }
        collect_mapping_assertions(&template.assertions, target, out);
    }
}

fn collect_mapping_assertions(assertions: &[MappingAssertion], target: Target, out: &mut Vec<Span>) {
    for assertion in assertions {
        match assertion {
            MappingAssertion::Property { property, values, .. } => {
                if target.matches(property, Role::Property) {
                    if let Some(s) = property.span {
                        out.push(s);
                    }
                }
                for v in values {
                    collect_mapping_value(v, target, out);
                }
            }
            MappingAssertion::Inverse { property, value, .. } => {
                if target.matches(property, Role::Property) {
                    if let Some(s) = property.span {
                        out.push(s);
                    }
                }
                collect_mapping_value(value, target, out);
            }
            MappingAssertion::TypeHint { type_ref, .. } => {
                if target.matches(type_ref, Role::Type) {
                    if let Some(s) = type_ref.span {
                        out.push(s);
                    }
                }
            }
        }
    }
}

fn collect_mapping_value(value: &MappingValue, target: Target, out: &mut Vec<Span>) {
    match value {
        // A non-templated value is an ordinary `FactValue` and matches the same way.
        MappingValue::Static { value, .. } => collect_fact_value(value, target, out),
        MappingValue::Block { type_hint, assertions, .. } => {
            if let Some(hint) = type_hint {
                if target.matches(hint, Role::Type) {
                    if let Some(s) = hint.span {
                        out.push(s);
                    }
                }
            }
            collect_mapping_assertions(assertions, target, out);
        }
        // Each `case` arm is a plain `FactValue` (`"voirie" -> OnStreet`).
        MappingValue::Case { arms, default, .. } => {
            for value in arms.iter().map(|a| &a.value).chain(default) {
                collect_fact_value(value, target, out);
            }
        }
        // `?var` / `{?var}` holes name no schema symbol — only a mapping-local
        // binding, handled by [`mapping_var_references`].
        MappingValue::Var { .. } | MappingValue::Template { .. } => {}
    }
}

// ── Mapping-local `?var` references ───────────────────────────────────────────

/// Every occurrence of one mapping-local `?var`, split into its binding site and
/// its uses (spec §4).
///
/// The `map:` binding is the definition; every `{?var}` / `?var` in the same
/// mapping's `to:` block is a reference. Variables are scoped to *their own
/// mapping* — two mappings binding `?id` are two unrelated variables — so this
/// is deliberately keyed on a source offset rather than on a name: there is no
/// workspace-global `?id` to look up.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MappingVarReferences {
    /// The variable name, without the leading `?`.
    pub var: String,
    /// Span of the `?var` token in the `map:` binding that introduces it.
    /// `None` only for a variable used but never bound, which the grammar
    /// rejects (`unbound variable ?foo in mapping template`).
    pub definition: Option<Span>,
    /// Spans of every `?var` token in the `to:` block, in source order.
    pub references: Vec<Span>,
}

impl MappingVarReferences {
    /// Definition and references together — what a rename has to rewrite.
    pub fn all_spans(&self) -> Vec<Span> {
        self.definition
            .into_iter()
            .chain(self.references.iter().copied())
            .collect()
    }
}

/// Resolve the `?var` occurrence at `byte_offset` to its whole reference set.
///
/// `source` is the text `file` was parsed from. Returns `None` when the offset
/// is not inside a mapping, or not on a `?var` token.
pub fn mapping_var_at(
    file: &OntologyFile,
    source: &str,
    byte_offset: usize,
) -> Option<MappingVarReferences> {
    for decl in &file.declarations {
        let Declaration::Mapping(m) = decl else { continue };
        let Some(span) = m.span else { continue };
        if byte_offset < span.start.offset || byte_offset > span.end.offset {
            continue;
        }
        // A `?` inside a `map:` path, a `for each` path or a `sheet` name
        // string is plain text, not a variable.
        let path_spans = m.bindings.iter().filter_map(|b| b.span).chain(m.iterator_span).chain(m.sheet_span);
        for path_span in path_spans {
            if (path_span.start.offset..path_span.end.offset).contains(&byte_offset) {
                let text = source.get(path_span.start.offset..path_span.end.offset)?;
                if in_string(text, byte_offset - path_span.start.offset) {
                    return None;
                }
            }
        }
        let var = var_token_at(source, byte_offset)?;
        return Some(mapping_var_references(m, source, &var));
    }
    None
}

/// Collect one mapping's occurrences of `?var` — the `map:` binding plus every
/// use in `to:`.
///
/// `source` is the text the mapping was parsed from. The AST records spans for
/// whole bindings (`stop id as ?id`) and whole values (`{?stop} as int`) rather
/// than for the `?var` token inside them, so the token is pinpointed by a
/// lexical scan *within* those AST spans. That keeps the result exact enough to
/// drive a rename while leaving the AST — and the Python bindings over it —
/// untouched.
pub fn mapping_var_references(
    m: &MappingDef,
    source: &str,
    var: &str,
) -> MappingVarReferences {
    let definition = m
        .bindings
        .iter()
        .find(|b| b.var == var)
        .and_then(|b| b.span)
        .and_then(|span| find_var_token(source, span, var));

    let mut references = Vec::new();
    for filter in m.filters.iter().filter(|f| f.var == var) {
        collect_var_tokens(source, filter.span, var, &mut references);
    }
    for template in &m.templates {
        if template.subject.vars().iter().any(|v| v == var) {
            collect_var_tokens(source, template.subject.span, var, &mut references);
        }
        collect_var_tokens_in_assertions(&template.assertions, source, var, &mut references);
    }
    references.sort_by_key(|s| s.start);

    MappingVarReferences {
        var: var.to_string(),
        definition,
        references,
    }
}

fn collect_var_tokens_in_assertions(
    assertions: &[MappingAssertion],
    source: &str,
    var: &str,
    out: &mut Vec<Span>,
) {
    for assertion in assertions {
        match assertion {
            MappingAssertion::Property { values, .. } => {
                for value in values {
                    collect_var_tokens_in_value(value, source, var, out);
                }
            }
            MappingAssertion::Inverse { value, .. } => {
                collect_var_tokens_in_value(value, source, var, out)
            }
            MappingAssertion::TypeHint { .. } => {}
        }
    }
}

fn collect_var_tokens_in_value(
    value: &MappingValue,
    source: &str,
    var: &str,
    out: &mut Vec<Span>,
) {
    match value {
        MappingValue::Var { var: name, span, .. } if name == var => {
            collect_var_tokens(source, *span, var, out)
        }
        MappingValue::Template { template, .. } if template.vars().iter().any(|v| v == var) => {
            collect_var_tokens(source, template.span, var, out)
        }
        MappingValue::Case { var: name, span, .. } if name == var => {
            collect_var_tokens(source, *span, var, out)
        }
        MappingValue::Block { assertions, .. } => {
            collect_var_tokens_in_assertions(assertions, source, var, out)
        }
        _ => {}
    }
}

/// Push every `?var` token found inside `span`.
fn collect_var_tokens(source: &str, span: Option<Span>, var: &str, out: &mut Vec<Span>) {
    let Some(span) = span else { return };
    let Some(text) = source.get(span.start.offset..span.end.offset) else {
        return;
    };
    let needle = format!("?{}", var);
    let mut from = 0;
    while let Some(found) = text[from..].find(&needle) {
        let token_start = from + found;
        let token_end = token_start + needle.len();
        // `?id` must not match the `?ident` of `?identifier`.
        if !is_ident_byte(text.as_bytes().get(token_end).copied()) {
            out.push(Span {
                start: advance(span.start, text, token_start),
                end: advance(span.start, text, token_end),
            });
        }
        from = token_end;
    }
}

/// The [`Location`] `delta` bytes into `text`, which itself starts at `base`.
fn advance(base: Location, text: &str, delta: usize) -> Location {
    let consumed = &text[..delta];
    let column = match consumed.rfind('\n') {
        // 1-based column counted from the start of the last line consumed.
        Some(newline) => delta - newline,
        None => base.column + delta,
    };
    Location {
        line: base.line + consumed.matches('\n').count(),
        column,
        offset: base.offset + delta,
    }
}

/// The `?var` token of a `map:` binding span (`<source> as ?var`). A quoted
/// source is skipped first: a path such as `"$.a?id"` may itself contain the
/// text `?id`.
fn find_var_token(source: &str, span: Span, var: &str) -> Option<Span> {
    let text = source.get(span.start.offset..span.end.offset)?;
    let skip = if text.starts_with('"') { string_end(text) } else { 0 };
    let after_source = Span { start: advance(span.start, text, skip), end: span.end };
    let mut found = Vec::new();
    collect_var_tokens(source, Some(after_source), var, &mut found);
    found.into_iter().next()
}

/// Byte offset just past the `"…"` string opening `text`, honouring `\`
/// escapes like the lexer's STRING token (`text.len()` if unterminated).
fn string_end(text: &str) -> usize {
    let bytes = text.as_bytes();
    let mut i = 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return i + 1,
            _ => i += 1,
        }
    }
    text.len()
}

/// Whether byte `pos` of `text` lies inside a `"…"` string, scanning from the
/// start of `text`.
fn in_string(text: &str, pos: usize) -> bool {
    let mut i = 0;
    while i < pos {
        if text.as_bytes()[i] == b'"' {
            let end = i + string_end(&text[i..]);
            if pos < end {
                return true;
            }
            i = end;
        } else {
            i += 1;
        }
    }
    false
}

/// The `?var` token the cursor sits on, without its `?`.
fn var_token_at(source: &str, byte_offset: usize) -> Option<String> {
    let bytes = source.as_bytes();
    let offset = byte_offset.min(source.len());
    // The cursor may sit on the `?` itself, or anywhere in the name after it.
    let start = if bytes.get(offset).copied() == Some(b'?') {
        offset + 1
    } else {
        let mut start = offset;
        while start > 0 && is_ident_byte(bytes.get(start - 1).copied()) {
            start -= 1;
        }
        if start == 0 || bytes.get(start - 1).copied() != Some(b'?') {
            return None;
        }
        start
    };
    let mut end = start;
    while is_ident_byte(bytes.get(end).copied()) {
        end += 1;
    }
    if end == start {
        return None;
    }
    Some(source[start..end].to_string())
}

fn is_ident_byte(b: Option<u8>) -> bool {
    matches!(b, Some(c) if c.is_ascii_alphanumeric() || c == b'_')
}

fn name_matches(name: &rowl::ast::QualifiedName, target: &str) -> bool {
    name.full() == target || name.last() == target
}

fn collect_type_ref(tr: &TypeRef, target: Target, out: &mut Vec<Span>) {
    match tr {
        TypeRef::Named { name, span } => {
            if target.matches(name, Role::Type)
                && let Some(s) = span {
                    out.push(*s);
                }
        }
        TypeRef::Union { members, .. } | TypeRef::Intersection { members, .. } => {
            for m in members {
                collect_type_ref(m, target, out);
            }
        }
        TypeRef::Complement { inner, .. } => collect_type_ref(inner, target, out),
        TypeRef::Restriction { property, filler, .. } => {
            if target.matches(property, Role::Property) {
                out.extend(property.span);
            }
            if let Some(class) = filler.class() {
                collect_type_ref(class, target, out);
            }
            if let Some(value) = filler.value_name() {
                if target.matches(value, Role::Other) {
                    out.extend(value.span);
                }
            }
        }
        TypeRef::Primitive { .. } => {}
    }
}

fn collect_has(has: &HasDeclaration, target: Target, names_property: bool, out: &mut Vec<Span>) {
    if let (true, TypeRef::Named { name, span }) = (names_property, &has.type_ref) {
        if target.matches(name, Role::Property) {
            out.extend(*span);
        }
    }
    collect_type_ref(&has.type_ref, target, out);
}

fn collect_rule(r: &RuleDef, target: Target, out: &mut Vec<Span>) {
    for pattern in &r.match_block.patterns {
        collect_pattern(pattern, target, out);
    }
    collect_then(&r.then_block, target, out);
}

fn collect_pattern(p: &Pattern, target: Target, out: &mut Vec<Span>) {
    match p {
        Pattern::Type { type_ref, .. } => {
            collect_type_ref(type_ref, target, out);
        }
        Pattern::Aggregate { patterns, .. } => {
            for inner in patterns {
                collect_pattern(inner, target, out);
            }
        }
        Pattern::Filter { block, .. } => collect_constraint_block(block, target, out),
        // Variables and literals only: no named symbols.
        Pattern::Bind { .. } => {}
        Pattern::Quantified { patterns, constraint, .. } => {
            for inner in patterns {
                collect_pattern(inner, target, out);
            }
            if let Some(cb) = constraint {
                collect_constraint_block(cb, target, out);
            }
        }
        Pattern::Triple { property, object, .. } | Pattern::AnnotatedTriple { property, object, .. } => {
            if target.matches(property, Role::Property)
                && let Some(s) = property.span {
                    out.push(s);
                }
            collect_object(object, target, out);
            // Annotation names are the namespace-wide `has q` properties.
            if let Some(b) = p.annotations() {
                collect_constraint_block(b, target, out);
                if let Some(t) = target.bracket_of(property) {
                    collect_bracket_names(b, t, out);
                }
            }
        }
        Pattern::QueryCall { name, args: _, .. } => {
            if target.matches(name, Role::Other)
                && let Some(s) = name.span {
                    out.push(s);
                }
        }
        Pattern::Inverse { property, object, .. } => {
            if target.matches(property, Role::Property)
                && let Some(s) = property.span {
                    out.push(s);
                }
            collect_object(object, target, out);
        }
        Pattern::PathTriple { path, object, .. } => {
            for property in path.names() {
                if target.matches(property, Role::Property)
                    && let Some(s) = property.span {
                        out.push(s);
                    }
            }
            collect_object(object, target, out);
        }
    }
}

fn collect_constraint_block(cb: &ConstraintBlock, target: Target, out: &mut Vec<Span>) {
    for c in &cb.constraints {
        match c {
            Constraint::TypeIs { type_ref, .. } => {
                collect_type_ref(type_ref, target, out);
            }
            Constraint::PropertyValue { property, value, .. } => {
                if target.matches(property, Role::Property)
                    && let Some(s) = property.span {
                        out.push(s);
                    }
                collect_object(value, target, out);
            }
            Constraint::PropertyConstraint { property, block, .. } => {
                if target.matches(property, Role::Property)
                    && let Some(s) = property.span {
                        out.push(s);
                    }
                collect_constraint_block(block, target, out);
            }
            Constraint::Comparison { .. } => {}
            Constraint::Inverse { property, value, .. } => {
                if target.matches(property, Role::Property)
                    && let Some(s) = property.span {
                        out.push(s);
                    }
                collect_object(value, target, out);
            }
            Constraint::InverseNested { property, block, .. } => {
                if target.matches(property, Role::Property)
                    && let Some(s) = property.span {
                        out.push(s);
                    }
                collect_constraint_block(block, target, out);
            }
        }
    }
}

fn collect_query(q: &QueryDef, target: Target, out: &mut Vec<Span>) {
    collect_query_clauses(&q.body.clauses, target, out);
}

fn collect_query_clauses(clauses: &[QueryClause], target: Target, out: &mut Vec<Span>) {
    for clause in clauses {
        match clause {
            QueryClause::Composition(qc) => collect_composition(qc, target, out),
            QueryClause::SubjectPattern(sp) => collect_subject_pattern(sp, target, out),
            QueryClause::ExistenceBlock(eb) => collect_existence_block(eb, target, out),
            QueryClause::InverseTriple(it) => collect_inverse_triple(it, target, out),
            QueryClause::AggregationQuery(aq) => collect_aggregation(aq, target, out),
            // Boolean filters compare variables and literals — no named symbols.
            QueryClause::BooleanFilter(_) | QueryClause::Bind(_) => {}
        }
    }
}

fn collect_subject_pattern(sp: &SubjectPattern, target: Target, out: &mut Vec<Span>) {
    if let Some(tr) = &sp.type_ref {
        collect_type_ref(tr, target, out);
    }
    for pp in &sp.properties {
        collect_property_pattern(pp, target, out);
    }
}

fn collect_subject_block(sb: &SubjectBlock, target: Target, out: &mut Vec<Span>) {
    for pp in &sb.properties {
        collect_property_pattern(pp, target, out);
    }
}

fn collect_existence_block(eb: &ExistenceBlock, target: Target, out: &mut Vec<Span>) {
    collect_query_clauses(&eb.clauses, target, out);
}

fn collect_aggregation(aq: &AggregationQuery, target: Target, out: &mut Vec<Span>) {
    collect_query_clauses(&aq.sub_clauses, target, out);
}

fn collect_inverse_triple(it: &InverseTriple, target: Target, out: &mut Vec<Span>) {
    if target.matches(&it.property, Role::Property)
        && let Some(s) = it.property.span {
            out.push(s);
        }
    collect_object(&it.object, target, out);
}

fn collect_property_pattern(pp: &PropertyPattern, target: Target, out: &mut Vec<Span>) {
    let push_property = |property: &rowl::ast::QualifiedName, out: &mut Vec<Span>| {
        if target.matches(property, Role::Property)
            && let Some(s) = property.span {
                out.push(s);
            }
    };
    match pp {
        PropertyPattern::Value { property, object, .. }
        | PropertyPattern::AnnotatedValue { property, object, .. }
        | PropertyPattern::Optional { property, object, .. } => {
            push_property(property, out);
            collect_object(object, target, out);
            if let Some(b) = pp.annotations() {
                collect_constraint_block(b, target, out);
                if let Some(t) = target.bracket_of(property) {
                    collect_bracket_names(b, t, out);
                }
            }
        }
        PropertyPattern::Constrained { property, block, .. }
        | PropertyPattern::InverseNested { property, block, .. } => {
            push_property(property, out);
            collect_constraint_block(block, target, out);
        }
        PropertyPattern::Inverse { property, .. } => push_property(property, out),
        PropertyPattern::Nested { property, block, .. } => {
            push_property(property, out);
            collect_subject_block(block, target, out);
        }
        PropertyPattern::Disjunction { either_branch, or_branches, .. } => {
            collect_disj_branch(either_branch, target, out);
            for b in or_branches {
                collect_disj_branch(b, target, out);
            }
        }
    }
}

fn collect_disj_branch(b: &DisjBranch, target: Target, out: &mut Vec<Span>) {
    if target.matches(&b.property, Role::Property)
        && let Some(s) = b.property.span {
            out.push(s);
        }
    collect_constraint_block(&b.block, target, out);
}

/// An object position can hold a nested constraint block *or* a named constant
/// (`status OVERDUE`) — the latter is how `one of:` individuals are referenced.
fn collect_object(o: &Object, target: Target, out: &mut Vec<Span>) {
    match o {
        Object::Constraint { block } => collect_constraint_block(block, target, out),
        Object::Constant { value, span } => {
            if target.matches(value, Role::Other)
                && let Some(s) = value.span.or(*span) {
                    out.push(s);
                }
        }
        Object::Variable { .. } | Object::Literal { .. } => {}
    }
}

fn collect_composition(qc: &QueryComposition, target: Target, out: &mut Vec<Span>) {
    if target.matches(&qc.query_name, Role::Other)
        && let Some(s) = qc.span {
            out.push(s);
        }
}

fn collect_then(then: &ThenBlock, target: Target, out: &mut Vec<Span>) {
    for item in &then.items {
        match item {
            ThenItem::AssertionTyping { typing, span, .. } => {
                if target.matches(typing, Role::Type)
                    && let Some(s) = span {
                        out.push(*s);
                    }
            }
            ThenItem::NestedRule { rule } => {
                collect_rule(rule, target, out);
            }
            ThenItem::AssertionTriple { assertion, .. } => {
                if target.matches(&assertion.property, Role::Property)
                    && let Some(s) = assertion.property.span {
                        out.push(s);
                    }
                collect_object(&assertion.object, target, out);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowl::parser::parse_ontology;

    fn loc(line: usize, column: usize, offset: usize) -> Location {
        Location { line, column, offset }
    }

    #[test]
    fn narrow_to_last_segment_keeps_trailing_name() {
        // `new_file_2.person` = 17 bytes, ends col 21 / offset 40
        let span = Span { start: loc(3, 4, 23), end: loc(3, 21, 40) };
        let n = narrow_to_last_segment(span, "person");
        assert_eq!(n.start, loc(3, 15, 34));
        assert_eq!(n.end, loc(3, 21, 40));
    }

    #[test]
    fn narrow_to_last_segment_unqualified_unchanged() {
        let span = Span { start: loc(3, 15, 34), end: loc(3, 21, 40) };
        assert_eq!(narrow_to_last_segment(span, "person"), span);
    }

    #[test]
    fn narrow_to_last_segment_multiline_unchanged() {
        let span = Span { start: loc(2, 4, 23), end: loc(3, 21, 40) };
        assert_eq!(narrow_to_last_segment(span, "person"), span);
    }

    #[test]
    fn narrow_to_last_segment_counts_backticks() {
        // `ns.` + "`Family-member`" (15 bytes) = 18 bytes, ends col 30 / offset 60
        let span = Span { start: loc(3, 12, 42), end: loc(3, 30, 60) };
        let n = narrow_to_last_segment(span, "Family-member");
        assert_eq!(n.start, loc(3, 15, 45));
        assert_eq!(n.end, span.end);
        // Unqualified backticked name: span length equals written length.
        let bare = Span { start: loc(3, 15, 45), end: loc(3, 30, 60) };
        assert_eq!(narrow_to_last_segment(bare, "Family-member"), bare);
    }

    fn parse(src: &str) -> OntologyFile {
        let result = parse_ontology(src);
        result.ontology.expect("parse failed")
    }

    #[test]
    fn finds_property_in_rule_match_triple() {
        // Triple pattern: ?subject property_name ?object  (no colon after property)
        let src = "concept Animal\nproperty has_owner: Animal -> Animal\nrule owns:\n  match:\n    ?x has_owner ?y\n  then:\n    ?x has_owner ?y\n";
        let file = parse(src);
        let refs = find_references_in_file(&file, "has_owner");
        // Two references: one in match triple, one in then assertion triple
        assert_eq!(
            refs.len(),
            2,
            "expected 2 refs to has_owner in rule, got {}: {:?}",
            refs.len(),
            refs
        );
    }

    #[test]
    fn kind_splits_a_concept_and_a_property_sharing_a_name() {
        use crate::SymbolKind;
        let src = "concept Tag\nproperty Tag: Tag -> Tag\nproperty more\n  sub Tag\nrule r:\n  match:\n    ?x a Tag\n    ?x Tag ?y\n  then:\n    ?y a Tag\nfact t1 a Tag\n  Tag t1\n";
        let file = parse(src);
        let all = find_references_in_file(&file, "Tag").len();
        let concept = find_references_in_file_of_kind(&file, "Tag", &SymbolKind::Concept).len();
        let property = find_references_in_file_of_kind(&file, "Tag", &SymbolKind::Property).len();
        // Domain, range, both `a Tag` in the rule, the fact type.
        assert_eq!(concept, 5);
        // `sub of`, the match triple, the fact assertion.
        assert_eq!(property, 3);
        // The `t1` object value is an individual, neither kind.
        assert_eq!(all, concept + property);
    }

    #[test]
    fn finds_fact_inside_list_value() {
        let src = "concept Algo:\n  has steps: list of Step\nconcept Step\nfact x a Algo\n  steps list(step3, [\n    a Step\n    next step3\n  ])\nfact step3 a Step\n";
        let file = parse(src);
        let refs = find_references_in_file(&file, "step3");
        let texts: Vec<&str> = refs.iter().map(|s| &src[s.start.offset..s.end.offset]).collect();
        // The list member and the reference inside the block member.
        assert_eq!(texts, ["step3"; 2], "{refs:?}");
    }

    #[test]
    fn finds_property_in_rule_then_triple() {
        let src = "concept Animal\nproperty has_owner: Animal -> Animal\nrule set_owner:\n  match:\n    ?x a Animal\n  then:\n    ?x has_owner ?x\n";
        let file = parse(src);
        let refs = find_references_in_file(&file, "has_owner");
        assert!(
            !refs.is_empty(),
            "expected at least one ref to has_owner in then block"
        );
    }

    #[test]
    fn finds_property_in_sub_and_inverse_of_lines() {
        let src = "property occurrentPartOf\nproperty other\nproperty pp\n  sub occurrentPartOf\nproperty qq\n  inverse of occurrentPartOf\n";
        let file = parse(src);
        let refs = find_references_in_file(&file, "occurrentPartOf");
        assert_eq!(refs.len(), 2, "expected the `sub` and `inverse of` names, got {:?}", refs);
        // The span is the name only, not the `sub` keyword.
        assert_eq!(&src[refs[0].start.offset..refs[0].end.offset], "occurrentPartOf");
        assert!(find_references_in_file(&file, "other").is_empty());
    }

    // ── Mappings ─────────────────────────────────────────────────────────────

    const TWO_MAPPINGS: &str = "\
concept Stop:
  has name: one string

mapping from <package://a.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
    fact ap:{?id} a Stop
      name ?label

mapping from <package://b.csv> as CSV
  map:
    ref as ?id
  to:
    fact bp:{?id} a Stop
";

    /// A concept named by a `to:` template is a reference like any other, so
    /// rename / find-references reach into mappings.
    #[test]
    fn finds_concept_used_in_mapping_template() {
        let file = parse(TWO_MAPPINGS);
        let refs = find_references_in_file(&file, "Stop");
        assert_eq!(refs.len(), 2, "expected both `a Stop` uses, got {:?}", refs);
    }

    /// So is a property named in a `to:` assertion.
    #[test]
    fn finds_property_used_in_mapping_template() {
        let file = parse(TWO_MAPPINGS);
        let refs = find_references_in_file(&file, "name");
        assert_eq!(refs.len(), 1, "expected the `name ?label` use, got {:?}", refs);
    }

    /// A `?var` is not a workspace symbol — the name-keyed search must not see
    /// it, or renaming a concept called `id` would rewrite `?id` holes.
    #[test]
    fn mapping_vars_are_not_name_keyed_references() {
        let file = parse(TWO_MAPPINGS);
        assert!(find_references_in_file(&file, "id").is_empty());
        assert!(find_references_in_file(&file, "label").is_empty());
    }

    fn span_text<'a>(source: &'a str, span: &Span) -> &'a str {
        &source[span.start.offset..span.end.offset]
    }

    /// The `map:` binding is the definition, the `to:` uses are references.
    #[test]
    fn mapping_var_binding_is_the_definition() {
        let file = parse(TWO_MAPPINGS);
        // Cursor on the `?label` use inside `name ?label`.
        let offset = TWO_MAPPINGS.find("name ?label").unwrap() + "name ?".len();
        let refs = mapping_var_at(&file, TWO_MAPPINGS, offset).expect("a ?var is under the cursor");

        assert_eq!(refs.var, "label");
        let definition = refs.definition.expect("bound in map:");
        assert_eq!(span_text(TWO_MAPPINGS, &definition), "?label");
        // The definition is the `map:` line, not the `to:` use.
        assert!(definition.start.offset < offset);
        assert_eq!(refs.references.len(), 1);
        assert_eq!(span_text(TWO_MAPPINGS, &refs.references[0]), "?label");
        assert_eq!(refs.references[0].start.offset, offset - "?".len());
        assert_eq!(refs.all_spans().len(), 2);
    }

    /// A `{?var}` hole inside a subject template is a reference too, and its
    /// span covers just the `?var` token — not the surrounding `ap:{…}`.
    #[test]
    fn mapping_var_in_subject_template_is_a_reference() {
        let file = parse(TWO_MAPPINGS);
        let offset = TWO_MAPPINGS.find("id as ?id").unwrap() + "id as ?".len();
        let refs = mapping_var_at(&file, TWO_MAPPINGS, offset).expect("a ?var is under the cursor");

        assert_eq!(refs.var, "id");
        assert_eq!(
            span_text(TWO_MAPPINGS, &refs.definition.unwrap()),
            "?id"
        );
        assert_eq!(refs.references.len(), 1, "{:?}", refs.references);
        assert_eq!(span_text(TWO_MAPPINGS, &refs.references[0]), "?id");
        // …and it is the *first* mapping's `ap:{?id}`, not the second's.
        assert!(refs.references[0].start.offset < TWO_MAPPINGS.find("bp:{?id}").unwrap());
    }

    /// Part II §5.2: `{?n as int}` is a reference to `?n` like `{?n} as int`.
    #[test]
    fn mapping_var_with_cast_inside_braces_is_a_reference() {
        let src = "\
mapping from <package://a.csv> as CSV
  map:
    route as ?n
  to:
    fact ap:{?n} a Stop
      route {?n as int}
";
        let file = parse(src);
        let offset = src.find("{?n as").unwrap() + "{?".len();
        let refs = mapping_var_at(&file, src, offset).expect("a ?var is under the cursor");
        assert_eq!(refs.references.len(), 2, "{:?}", refs.references);
        assert_eq!(refs.references[1].start.offset, offset - "?".len());
        assert_eq!(span_text(src, &refs.references[1]), "?n");
    }

    /// Spec §4: `?var`s are scoped to their own mapping. Two mappings each
    /// binding `?id` are two unrelated variables.
    #[test]
    fn same_var_name_in_two_mappings_does_not_cross_link() {
        let file = parse(TWO_MAPPINGS);

        let first = TWO_MAPPINGS.find("id as ?id").unwrap() + "id as ?".len();
        let second = TWO_MAPPINGS.find("ref as ?id").unwrap() + "ref as ?".len();

        let first_refs = mapping_var_at(&file, TWO_MAPPINGS, first).unwrap();
        let second_refs = mapping_var_at(&file, TWO_MAPPINGS, second).unwrap();

        assert_eq!(first_refs.var, "id");
        assert_eq!(second_refs.var, "id");
        // Same name, disjoint span sets — one per mapping, definition included.
        assert_eq!(first_refs.all_spans().len(), 2);
        assert_eq!(second_refs.all_spans().len(), 2);
        for a in first_refs.all_spans() {
            for b in second_refs.all_spans() {
                assert_ne!(a.start.offset, b.start.offset, "spans must not be shared");
            }
        }
        // The second mapping's set lives entirely below the first mapping's end.
        let boundary = TWO_MAPPINGS.find("mapping from <package://b.csv>").unwrap();
        assert!(first_refs.all_spans().iter().all(|s| s.start.offset < boundary));
        assert!(second_refs.all_spans().iter().all(|s| s.start.offset > boundary));
    }

    /// Outside any mapping — or on something that is not a `?var` — there is no
    /// variable to resolve.
    #[test]
    fn mapping_var_at_returns_none_off_a_var() {
        let file = parse(TWO_MAPPINGS);
        let concept = TWO_MAPPINGS.find("concept Stop").unwrap() + "concept ".len();
        assert!(mapping_var_at(&file, TWO_MAPPINGS, concept).is_none());
        let keyword = TWO_MAPPINGS.find("  to:").unwrap() + 2;
        assert!(mapping_var_at(&file, TWO_MAPPINGS, keyword).is_none());
    }

    /// A JSON mapping whose path strings contain `?` — a filter in `for each`,
    /// and binding paths spelling `?b` / `?id` (one non-ASCII, one escaped).
    const JSON_MAPPING: &str = "\
mapping from <package://v.json> as JSONPath
  for each \"$.items[?(@.x)]\"
  map:
    \"$['é?b']\" as ?b
    \"$[\\\"x?id\\\"]\" as ?id
  to:
    fact ap:{?id} a Stop
      label ?b
      code ?id
";

    /// The real `?id` resolves to the token after `as`, never to the `?id`
    /// spelled inside its own path string.
    #[test]
    fn json_mapping_var_definition_skips_path_string() {
        let file = parse(JSON_MAPPING);
        let def_at = JSON_MAPPING.find("\" as ?id").unwrap() + "\" as ?".len();
        let refs = mapping_var_at(&file, JSON_MAPPING, def_at).expect("a ?var is under the cursor");

        assert_eq!(refs.var, "id");
        let definition = refs.definition.expect("bound in map:");
        assert_eq!(definition.start.offset, def_at - 1);
        assert_eq!(span_text(JSON_MAPPING, &definition), "?id");
        // `ap:{?id}` and `code ?id` — nothing from the path strings.
        assert_eq!(refs.references.len(), 2, "{:?}", refs.references);
        let to = JSON_MAPPING.find("  to:").unwrap();
        assert!(refs.references.iter().all(|s| s.start.offset > to));
        assert!(refs.all_spans().iter().all(|s| span_text(JSON_MAPPING, s) == "?id"));

        // Same for the binding whose path holds a multi-byte character.
        let b_at = JSON_MAPPING.find("as ?b").unwrap() + "as ?".len();
        let b = mapping_var_at(&file, JSON_MAPPING, b_at).unwrap();
        assert_eq!(b.definition.unwrap().start.offset, b_at - 1);
        assert_eq!(b.all_spans().len(), 2);
    }

    /// A `?` inside a `map:` or `for each` path string is not a variable.
    #[test]
    fn json_mapping_question_mark_in_path_is_not_a_var() {
        let file = parse(JSON_MAPPING);
        for needle in ["x?id", "é?b", "[?(@"] {
            let q = JSON_MAPPING.find(needle).unwrap() + needle.find('?').unwrap();
            assert!(mapping_var_at(&file, JSON_MAPPING, q).is_none(), "on `?` of {needle}");
            assert!(mapping_var_at(&file, JSON_MAPPING, q + 1).is_none(), "after `?` of {needle}");
        }
    }

    /// An XPath mapping (X9) whose path strings hold `?` in single-quoted and
    /// `\"`-escaped predicate literals, `[`, `]`, `@`, `:`, a multi-byte
    /// character, and a `\\` escape right before an escaped quote.
    const XPATH_MAPPING: &str = "\
prefix <http://trans.example.com/ns#> as t

mapping from <package://T.xml> as XPath
  for each \"/t:transport/t:bus[@id='a?b']\"
  map:
    \"/t:transport/t:bus[@id='a?b']/@id\" as ?id
    \"//stop[2]/@x\" as ?x
    \"//a[@q=\\\"x?y\\\"]\" as ?y
    \"//c[@k='?v']/@v\" as ?v
    \"//é[@n='ü?w\\\\']\" as ?w
  to:
    fact ap:{?id} a Stop
      label ?x
      code ?y
      note ?v
      name ?w
      ref ?id
";

    /// Each real `?var` after `as` resolves to its own token, with references
    /// only from `to:` — never from the `?…` spelled inside the path strings.
    #[test]
    fn xpath_mapping_var_definition_skips_path_string() {
        let file = parse(XPATH_MAPPING);
        let to = XPATH_MAPPING.find("  to:").unwrap();
        for (var, uses) in [("id", 2), ("x", 1), ("y", 1), ("v", 1), ("w", 1)] {
            let needle = format!("\" as ?{var}\n");
            let def_at = XPATH_MAPPING.find(&needle).unwrap() + "\" as ?".len();
            let refs = mapping_var_at(&file, XPATH_MAPPING, def_at).expect("a ?var is under the cursor");
            assert_eq!(refs.var, var);
            let definition = refs.definition.expect("bound in map:");
            assert_eq!(definition.start.offset, def_at - 1, "?{var}");
            assert_eq!(definition.end.offset, def_at + var.len(), "?{var}");
            assert_eq!(refs.references.len(), uses, "?{var}: {:?}", refs.references);
            assert!(refs.references.iter().all(|s| s.start.offset > to), "?{var}");
            let token = format!("?{var}");
            assert!(refs.all_spans().iter().all(|s| span_text(XPATH_MAPPING, s) == token));
        }
    }

    /// A `?` inside a `map:` or `for each` XPath string is not a variable.
    #[test]
    fn xpath_mapping_question_mark_in_path_is_not_a_var() {
        let file = parse(XPATH_MAPPING);
        for needle in ["a?b']\"\n", "a?b']/@id", "x?y", "'?v'", "ü?w"] {
            let q = XPATH_MAPPING.find(needle).unwrap() + needle.find('?').unwrap();
            assert!(mapping_var_at(&file, XPATH_MAPPING, q).is_none(), "on `?` of {needle}");
            assert!(mapping_var_at(&file, XPATH_MAPPING, q + 1).is_none(), "after `?` of {needle}");
        }
    }

    /// A spreadsheet mapping (S5): a `?` inside the `sheet` name or a quoted
    /// column is not a variable; the real ones still resolve.
    const SHEET_MAPPING: &str = "\
mapping from <package://W.xlsx> as XLSX
  sheet \"Q?id sheet\"
  header row 3
  map:
    \"what?id\" as ?id
  to:
    fact ap:{?id} a Stop
";

    #[test]
    fn sheet_mapping_question_mark_in_sheet_is_not_a_var() {
        let file = parse(SHEET_MAPPING);
        for needle in ["Q?id", "what?id"] {
            let q = SHEET_MAPPING.find(needle).unwrap() + needle.find('?').unwrap();
            assert!(mapping_var_at(&file, SHEET_MAPPING, q).is_none(), "on `?` of {needle}");
            assert!(mapping_var_at(&file, SHEET_MAPPING, q + 1).is_none(), "after `?` of {needle}");
        }
        let def_at = SHEET_MAPPING.find("as ?id").unwrap() + "as ?".len();
        let refs = mapping_var_at(&file, SHEET_MAPPING, def_at).unwrap();
        assert_eq!(refs.definition.unwrap().start.offset, def_at - 1);
        assert_eq!(refs.references.len(), 1);
    }

    /// `\\` is a complete escape: the quote after it closes the string.
    #[test]
    fn string_end_after_escaped_backslash() {
        assert_eq!(string_end(r#""a\\" as ?x"#), 5);
        assert_eq!(string_end(r#""a\"" as ?x"#), 5);
        assert_eq!(string_end(r#""a\\\"b" as ?x"#), 8);
    }

    #[test]
    fn does_not_match_other_properties() {
        let src = "concept Animal\nproperty has_owner: Animal -> Animal\nproperty has_age: Animal -> string\nrule test_rule:\n  match:\n    ?x has_age ?y\n  then:\n    ?x has_age ?y\n";
        let file = parse(src);
        let refs = find_references_in_file(&file, "has_owner");
        assert!(
            refs.is_empty(),
            "should not find has_owner refs in a rule using has_age"
        );
    }
}
