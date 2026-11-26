//! Fact declarations: S010 required fields, S049 (fact side); value checks in [`super::fact_values`].

use std::collections::{HashMap, HashSet};

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use rowl::{FactAssertion, OntologyFile, QualifiedName};

use crate::{declare_fix, index::SymbolIndex};
use super::{fact_values::{check_edge_annotations, check_fact_assertions}, prop_last, Ctx};

// ── Fact validation ───────────────────────────────────────────────────────────

pub(super) fn check_fact(f: &rowl::ast::FactDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    let types = cx.types();
    check_required_fields(f, cx.file, cx.index, types, cx.entailed(), diags);
    check_fact_satisfiable(f, cx.file, types, cx.empty_classes(), diags);
    check_edge_annotations(f, cx.file, types, diags);

    // Fact types: S001 / S012 come from check_unresolved (resolve::resolve_fact).
    // TODO: the declare-concept quick fix still lives in lint
    // `semantic/unresolved-type` (+ `lint_covers`); move it into S001 later.

    // §8 — forward/unknown fact references (`:name` with no qualifier)
    // and unknown property names (S004).
    let ctx = format!("fact `{}`", f.id);
    check_fact_assertions(&f.assertions, f, &cx.fact_ids, cx.index, types, cx.file, &ctx, true, diags);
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
            .span_opt(type_qn.span.or(f.id_span))
            .build(),
        );
    }
}

/// What the package's other lines entail about facts, for S010: every
/// fact-to-fact triple of the package, by subject and by object (property
/// last segment), and the properties a rule asserts.
pub(super) struct Entailed<'a> {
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
    pub(super) fn new(index: &'a SymbolIndex, owl: bool) -> Self {
        let (mut out, mut into) = (HashMap::<_, HashSet<_>>::new(), HashMap::<_, HashSet<_>>::new());
        for l in index.fact_links() {
            out.entry(l.subject.as_str()).or_default().insert(l.property.as_str());
            into.entry(l.object.as_str()).or_default().insert(l.property.as_str());
        }
        Entailed {
            out,
            into,
            rule_heads: index.rule_head_props().collect(),
            owl,
        }
    }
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
        .span_opt(f.id_span.or(f.span));
        if let Some(fix) = declare_fix::add_any_fix(&field, class, types, file, index) {
            b = b.fix(fix);
        }
        diags.push(b.build());
    }
}
