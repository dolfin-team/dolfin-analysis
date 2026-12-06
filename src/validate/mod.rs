//! Semantic validation.
//!
//! Produces [`dolfin_diagnostic::Diagnostic`]s for structural problems. Each
//! code's checks live in the submodule of the declaration kind they read:
//!
//! | Code | Meaning | Owner |
//! |---|---|---|
//! | S001 | Unresolved type reference; unresolved `:name` in a mapping | `mod.rs` (`check_unresolved`), `mappings_exports` |
//! | S002 | Duplicate declaration name within the same file | `concepts` |
//! | S003 | Circular inheritance (a concept that is its own ancestor through `sub`) | `concepts` |
//! | S004 | Unknown property reference in a query, rule, fact or mapping | `mod.rs` (`check_property_qname`), called from `fact_values`, `mappings_exports`, `queries`, `rules` and `types.rs` |
//! | S005 | Invalid temporal literal or `@locale` / `@timezone` directive (fact values) | `temporal_units` |
//! | S006 | Unbound variable in a rule `then` block (not bound by `match`); aggregate variable binding; a comparison operand (`[ = ?x ]`) that no `match:` line binds; a query `return` expression column that reads an unbound variable or clashes with a body variable, another column, or a group-by / aggregate name; a variable in a fact value expression | `rules`, `rule_vars`, `queries`, `temporal_units` (fact expressions) |
//! | S007 | Malformed `quantity(...)` literal (facts, queries, rules); unit error in a fact value expression (`quantity(1 kg) + quantity(1 m)`) | `temporal_units` |
//! | S008 | Dimension mismatch: error on a fact value, warning on a query comparison (which can only match nothing) | `temporal_units` (facts), `patterns` (queries / rules) |
//! | S009 | Bare fact value that is not a fact, enum member or concept (of the package, or one enum member of a direct import; several: ambiguous); `:name` into the package namespace | `fact_values` |
//! | S010 | Fact missing a required field (`one`, `some`, `exactly n`, `at least n`, or no keyword: bare `has`) | `facts` |
//! | S012 | Name not defined by the direct import whose namespace it uses | `mod.rs` (`check_unresolved`) |
//! | S020 | Rule aggregate or `?v [ … ]` condition with no N3 encoding (runs as SHACL-AF only); `?m = …` line or `then:` value computing on unit quantities (rule not compiled) | `rules` |
//! | S021–S028 | `export` checks: unknown query, unbound column, modifiers on a named query, header lines, bad / duplicate target, unwritable JSON path, extension mismatch | `mappings_exports` |
//! | S030 | `symmetric` / `transitive` axiom while the `reasoning` line leaves OWL off | `properties` |
//! | S031 | Rule that only restates a `symmetric` / `transitive` / `inverse of` axiom (warning + delete fix; hint to enable OWL when OWL is off) | `rules` |
//! | S032 | `list(...)` value that does not fit its field's collection | `fact_values` |
//! | S033 | `inverse of` pair where both properties have `has` annotation lines | `properties` |
//! | S034 | `transitive` on a reified property (`has` lines / `via`): error if a required annotation (own or inherited), else warning | `properties` |
//! | S035 | `reflexive` on a reified property with a required annotation | `properties` |
//! | S036 | `symmetric` property whose domain and range cardinalities differ (warning) | `properties` |
//! | S037 | `p sub q` where p's domain or range is not q's or narrower (classes: equal or subclass; datatypes: equal) | `properties` |
//! | S038 | Annotated fact edge `p x [q v]`, or pattern bracket `?s p ?o [q ?v]` in a query / rule `match:`, that does not fit reified property `p` | `fact_values` (fact edges), `patterns` (brackets) |
//! | S039 | `symmetric` reified property whose domain and range differ (warning) | `properties` |
//! | S042 | `equivalent to` that gets no generated rule or validation (warning) | `concepts` |
//! | S044 | (info) property `equivalent to <path>` other than `q` / `^q`: only path ⇒ p is inferred (plus a no-self-loop note for a top-level `q*` without a self-loop domain) | `properties` |
//! | S049 | Fact typed with a concept that can have no instance | `facts` (concept side: `types.rs`) |
//! | S053 | `unitdef` whose reference never resolves (unknown / calendar unit, broken reference, cycle) | `temporal_units` |
//! | S056 | Fact value arithmetic that cannot be computed (division by zero, overflow, string / date operand) | `temporal_units` |
//! | S057 | Language tag on a fact string value that does not fit the property's range (tag on a non-text range; no tag on a langstring-only range) | `fact_values` |
//!
//! S054 / S055 are Agrafe (Form IR) codes, not emitted here.
//!
//! Not emitted here: S041 (Agrafe, splash-web `validation::EQUIV_DIAG_CODE`:
//! asserted `C` fails a part of its `equivalent to`), and the `types.rs` codes
//! below.
//!
//! **Boundary with [`crate::types`].** `validate` checks references and
//! structure per declaration: does a name exist, is it declared once, is a
//! fact, rule, query, mapping or export consistent with the schema.
//! [`crate::types::check_types`] runs after it (`lib.rs`, unsorted: the order
//! is observable) and checks how concept and property declarations use types:
//! S004 (`sub` parent, `with p`), S005 (domain), S008 / S043 (`with`
//! comparisons), S014, S019, S045–S048, S049 (concept side), S052. Some codes
//! (S004, S005, S008, S049) appear on both sides by design; codes are not
//! renamed.

use std::{
    cell::OnceCell,
    collections::{HashMap, HashSet},
};

use dolfin_diagnostic::{
    did_you_mean, fuzzy_ranked, Diagnostic, DiagnosticBuilder, DiagnosticCode, FixSuggestion,
};
use dolfin_units::UnitRegistry;
use rowl::{Declaration, OntologyFile, QualifiedName};

use crate::{
    index::SymbolIndex,
    infer::{empty::Emptiness, ClassId, TypeIndex},
    resolve::ResolvedFile,
};

mod concepts;
mod fact_values;
mod facts;
mod mappings_exports;
mod patterns;
mod properties;
mod queries;
mod rule_vars;
mod rules;
mod temporal_units;

pub use temporal_units::invalid_quantities;
pub use rules::{filter_bound_vars, filter_n3_encodable, FILTER_SHACL_ONLY};
pub(crate) use temporal_units::dimension_mismatch;

// ── Validation entry point ────────────────────────────────────────────────────

/// What every per-declaration check may read. The lazy caches live here:
/// [`SymbolIndex::type_index`] rebuilds a `TypeIndex` on every call, so a
/// run builds it once, and only when some check needs it.
struct Ctx<'a> {
    file: &'a OntologyFile,
    index: &'a SymbolIndex,
    /// Quantities resolve against every `unitdef` in the indexed package.
    units: &'a UnitRegistry,
    /// Every fact id of the file, for forward `:name` references (facts and
    /// mapping templates). A lookup set, not a pass.
    fact_ids: HashSet<&'a str>,
    /// OWL rules run: an explicit `reasoning` line with `owl`, or no line.
    owl: bool,
    types: OnceCell<TypeIndex>,
    entailed: OnceCell<facts::Entailed<'a>>,
    empty_classes: OnceCell<HashMap<ClassId, Emptiness>>,
}

impl<'a> Ctx<'a> {
    fn new(file: &'a OntologyFile, index: &'a SymbolIndex, units: &'a UnitRegistry) -> Self {
        let fact_ids = file
            .declarations
            .iter()
            .filter_map(|d| match d {
                Declaration::Fact(f) => Some(f.id.as_str()),
                _ => None,
            })
            .collect();
        Ctx {
            file,
            index,
            units,
            fact_ids,
            owl: index.reasoning().is_none_or(|r| r.owl),
            types: OnceCell::new(),
            entailed: OnceCell::new(),
            empty_classes: OnceCell::new(),
        }
    }

    fn types(&self) -> &TypeIndex {
        self.types.get_or_init(|| self.index.type_index())
    }

    fn entailed(&self) -> &facts::Entailed<'a> {
        self.entailed.get_or_init(|| facts::Entailed::new(self.index, self.owl))
    }

    fn empty_classes(&self) -> &HashMap<ClassId, Emptiness> {
        self.empty_classes.get_or_init(|| self.types().empty_classes())
    }
}

/// One output bucket per pass, in emission order: `validate` returns the
/// buckets concatenated in this order, whenever each pass runs. The order is
/// observable (`lib.rs` appends `types::check_types` and sorts nothing).
/// A new pass: one variant here (move the `COUNT` anchor if it goes last),
/// plus its call in `validate` or `walk`.
#[derive(Clone, Copy)]
enum Pass {
    Unresolved,
    Duplicates,
    Circular,
    Equivalence,
    PropertyEquivalence,
    Unitdefs,
    Facts,
    OwlOff,
    Restates,
    ReifiedSub,
    ReifiedAxioms,
    Mappings,
    Exports,
    Queries,
    Rules,
    Temporals,
    Quantities,
    Dimensions,
}

impl Pass {
    const COUNT: usize = Pass::Dimensions as usize + 1;
}

/// One `Vec` per pass (not one tagged `Vec`): `check_property_qname` returns
/// an index into the `Vec` it pushed to, which the caller then edits.
struct Buckets([Vec<Diagnostic>; Pass::COUNT]);

impl Default for Buckets {
    fn default() -> Self {
        Buckets(std::array::from_fn(|_| Vec::new()))
    }
}

impl Buckets {
    fn out(&mut self, p: Pass) -> &mut Vec<Diagnostic> {
        &mut self.0[p as usize]
    }

    fn finish(self) -> Vec<Diagnostic> {
        self.0.into_iter().flatten().collect()
    }
}

/// Run all structural validation checks and return every diagnostic found.
///
/// File-level passes run here, outside [`walk`]:
/// - `check_unresolved`: driven by `resolved`, not by declarations;
/// - `check_duplicates`, `check_circular`: need the whole file;
/// - `check_unitdefs`: needs the package registry and its errors;
/// - `check_temporals`, `quantity_diags_for`: their `fact_literals` walk pops
///   one stack shared by all facts (literals come out in reverse across
///   facts), so a per-fact run would reorder S005 / S007.
pub fn validate(
    file: &OntologyFile,
    index: &SymbolIndex,
    resolved: &ResolvedFile,
) -> Vec<Diagnostic> {
    let (units, unit_errors) = crate::units::build_registry_from_units(index.units());
    let cx = Ctx::new(file, index, &units);
    let mut b = Buckets::default();
    check_unresolved(file, resolved, b.out(Pass::Unresolved));
    concepts::check_duplicates(file, b.out(Pass::Duplicates));
    concepts::check_circular(file, b.out(Pass::Circular));
    temporal_units::check_unitdefs(file, &unit_errors, &units, b.out(Pass::Unitdefs));
    temporal_units::check_temporals(file, b.out(Pass::Temporals));
    b.out(Pass::Quantities).extend(temporal_units::quantity_diags_for(file, &units));
    walk(&cx, &mut b);
    b.finish()
}

/// The one walk over `file.declarations`: each declaration goes to the
/// checks of its kind. No `_` arm, so a new `Declaration` variant needs a
/// decision here.
fn walk(cx: &Ctx, b: &mut Buckets) {
    // S026 compares export targets across the file's exports.
    let mut targets = HashMap::new();
    for decl in &cx.file.declarations {
        match decl {
            Declaration::Concept(c) => {
                concepts::check_equivalence(c, b.out(Pass::Equivalence));
                properties::check_owl_off_concept(c, cx, b.out(Pass::OwlOff));
                properties::check_sub_sites_concept(c, cx, b.out(Pass::ReifiedSub));
                // `a T` / value lines: the concept read as a fact (OWL 2 punning).
                if let Some(f) = c.instance_fact() {
                    facts::check_fact(&f, cx, b.out(Pass::Facts));
                    temporal_units::check_dimensions(&f, cx, b.out(Pass::Dimensions));
                }
            }
            Declaration::Property(p) => {
                properties::check_property_equivalence(p, b.out(Pass::PropertyEquivalence));
                properties::check_owl_off_property(p, cx, b.out(Pass::OwlOff));
                properties::check_sub_site_property(p, cx, b.out(Pass::ReifiedSub));
                properties::check_reified_axioms(p, cx, b.out(Pass::ReifiedAxioms));
            }
            Declaration::Fact(f) => {
                facts::check_fact(f, cx, b.out(Pass::Facts));
                temporal_units::check_dimensions(f, cx, b.out(Pass::Dimensions));
            }
            Declaration::Rule(r) => {
                rules::check_restates_axiom(r, cx, b.out(Pass::Restates));
                rules::check_rule_decl(r, cx, b.out(Pass::Rules));
            }
            Declaration::Query(q) => queries::check_query(q, cx, b.out(Pass::Queries)),
            Declaration::Mapping(m) => mappings_exports::check_mapping(m, cx, b.out(Pass::Mappings)),
            Declaration::Export(e) => mappings_exports::check_export(e, cx, &mut targets, b.out(Pass::Exports)),
            // Units: `temporal_units::check_unitdefs` (file-level). Aliases:
            // used through `resolved` only.
            Declaration::Unit(_) | Declaration::Alias(_) => {}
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
                .span_opt(r.source_span)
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
            .span_opt(r.source_span)
            .build(),
        );
    }
}

/// Last name segment of a property, as S010 compares them.
fn prop_last(types: &crate::infer::TypeIndex, p: crate::infer::PropId) -> &str {
    types.prop_last_name(p)
}

/// The candidates of an ambiguous imported name, for a diagnostic: each
/// "`{iri}` ({import iri})", sorted, joined with ", ".
fn import_choices(several: &[(&rowl::ImportedOntology, &str)]) -> String {
    let mut from: Vec<String> = several.iter().map(|(imp, iri)| format!("`{iri}` ({})", imp.iri)).collect();
    from.sort();
    from.join(", ")
}

// ── Shared property-reference check ───────────────────────────────────────────

pub(crate) fn check_property_qname(
    property: &QualifiedName,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) -> Option<usize> {
    // Properties have their own namespace: a same-named rule/query/fact/concept
    // does not hide one.
    let is_property = |name: &str| index.property(name).is_some();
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
    if property.parts.len() == 1 && index.property(&name).is_none() {
        match index.imported_property_candidates(&name)[..] {
            [] | [_] => {}
            ref several => {
                diags.push(
                    DiagnosticBuilder::error(
                        DiagnosticCode::UNKNOWN_PROPERTY,
                        format!("ambiguous property `{name}` in {ctx}: defined by several imports"),
                    )
                    .help(format!("write it with the prefix of one import: {}", import_choices(several)))
                    .span_opt(property.span)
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
    .span_opt(property.span);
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
            builder = builder.fix(FixSuggestion::single(format!("Replace with `{s}`"), span, s));
        }
    }
    builder
}

// ── Re-export for downstream crates that still import from here ───────────────
pub use dolfin_diagnostic::Severity;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod export_tests;
