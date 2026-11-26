//! Property declarations: S030 OWL off, S033–S037 / S039 reified properties and `sub`, S044.

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use rowl::{OntologyFile, PropertyAxiom, QualifiedName};

use crate::infer::{PropId, Reified, TypeIndex};
use super::Ctx;

/// **S044**: a property's `equivalent to <path>` other than `q` / `^q` is
/// one-way in the live store (retox): only path ⇒ p.
pub(super) fn check_property_equivalence(p: &rowl::PropertyDef, diags: &mut Vec<Diagnostic>) {
    use rowl::ast::PropertyPath;
    for a in &p.axioms {
        let PropertyAxiom::EquivalentTo { path, span } = a else { continue };
        match path {
            PropertyPath::Name { .. } => continue,
            PropertyPath::Inverse { inner, .. } if matches!(**inner, PropertyPath::Name { .. }) => continue,
            _ => {}
        }
        let name = p.name.get();
        let shown = path.render(&QualifiedName::render);
        let mut b = DiagnosticBuilder::info(
            DiagnosticCode::EQUIVALENT_PATH_ONE_WAY,
            format!("a `{name}` fact does not imply `{shown}`; only `{shown}` implies `{name}`"),
        )
        .span_opt(span.map(Into::into));
        let nullable = matches!(path, PropertyPath::ZeroOrMore { .. } | PropertyPath::ZeroOrOne { .. });
        if nullable && p.self_loop_domains().0.is_empty() {
            b = b.help(format!("no self-loop is inferred: `{name}` has no domain to loop on"));
        }
        diags.push(b.build());
    }
}

/// **S030** — a `symmetric` / `transitive` axiom on a concept field while the
/// package's `reasoning` line leaves `owl` off: its links are never inferred.
/// An absent line is automatic (OWL turns on by itself), so it never warns.
pub(super) fn check_owl_off_concept(c: &rowl::ConceptDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    for h in &c.has_declarations {
        check_owl_off(h.name.as_str(), &h.axioms, cx, diags);
    }
}

/// **S030** on a standalone property (see [`check_owl_off_concept`]).
pub(super) fn check_owl_off_property(p: &rowl::PropertyDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    check_owl_off(p.name.get().as_str(), &p.axioms, cx, diags);
}

fn check_owl_off(name: &str, axs: &[PropertyAxiom], cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    if cx.owl {
        return;
    }
    for a in axs {
        let (kind, what) = match a {
            PropertyAxiom::Symmetric { .. } => ("symmetric", "inverse links"),
            PropertyAxiom::Transitive { .. } => ("transitive", "chained links"),
            _ => continue,
        };
        diags.push(
            DiagnosticBuilder::warning(
                DiagnosticCode::OWL_REASONING_OFF,
                format!("`{name}` is {kind} but OWL reasoning is off: {what} won't be inferred"),
            )
            .help("add `owl` to the `reasoning` line of package.dlf")
            .span_opt(a.span())
            .build(),
        );
    }
}

/// (full name, reified info) of every property `q` may name.
fn reified(types: &TypeIndex, file: &OntologyFile, q: &QualifiedName) -> Vec<(String, Reified)> {
    let ns = QualifiedName::default(); // as rules::check_restates_axiom
    types
        .props_for(&ns, file, q)
        .into_iter()
        .filter_map(|id| types.reified(id).map(|r| (types.prop_name(id).to_owned(), r.clone())))
        .collect()
}

/// The link owner (see `TypeIndex::link_owner`) of property `name` declared here.
fn link_owner(types: &TypeIndex, file: &OntologyFile, name: &str) -> Option<PropId> {
    let ns = QualifiedName::default();
    types.props_for(&ns, file, &QualifiedName::from_single(name.to_owned())).into_iter().find_map(|id| types.link_owner(id))
}

fn error(code: DiagnosticCode, msg: String, help: &str, a: &PropertyAxiom) -> Diagnostic {
    DiagnosticBuilder::error(code, msg).help(help).span_opt(a.span()).build()
}

/// Why `p` (link owner `owner`) needs annotation `q` from `origin`; shared by S034 / S035.
fn required_what(types: &TypeIndex, p: &rowl::PropertyDef, owner: PropId, origin: PropId, q: &str) -> String {
    if origin == owner && p.is_reified() {
        format!("its annotation `{q}` is required")
    } else {
        format!("it inherits required annotation `{q}` from `{}`", types.prop_name(origin))
    }
}

/// **S033–S036, S039** — static checks on reified properties (`has` lines / `via`);
/// S036 applies to every symmetric property. S037 is [`check_sub_sides`].
pub(super) fn check_reified_axioms(p: &rowl::PropertyDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    // No axiom, nothing to report: do not build the TypeIndex.
    if p.axioms.is_empty() {
        return;
    }
    let (types, file) = (cx.types(), cx.file);
    let name = p.name.get();
    for a in &p.axioms {
        match a {
            PropertyAxiom::InverseOf { property, .. } if !p.has.is_empty() => {
                if let Some((q, _)) = reified(types, file, property).into_iter().find(|(_, r)| r.has_lines) {
                    diags.push(error(
                        DiagnosticCode::INVERSE_BOTH_ANNOTATED,
                        format!("`{name}` and `{q}` both declare `has` annotations: an `inverse of` pair shares one link"),
                        "declare the annotations on one side only",
                        a,
                    ));
                }
            }
            // Both gated on the link `p`'s edges have: its own, or the
            // reified property it is `inverse of` (`link_owner`). A plain
            // `p sub r` has no own link here, so S034/S035 stay silent for
            // it; inherited required annotations on implied edges are an
            // open follow-up (see clarification.md).
            PropertyAxiom::Transitive { .. } => {
                let Some(owner) = link_owner(types, file, name) else { continue };
                let why = if p.is_reified() {
                    "reified (`has` lines / `via`)".to_owned()
                } else {
                    format!("the inverse of reified `{}` (they share one link)", types.prop_name(owner))
                };
                // A required annotation (own, `sub`, `inverse of`) makes chained
                // links invalid: error. All optional: chained links are merely bare.
                let d = if let Some((origin, h)) = types.effective_required(owner) {
                    let q = &h.name;
                    let what = required_what(types, p, owner, origin, q);
                    error(
                        DiagnosticCode::REIFIED_TRANSITIVE,
                        format!("`{name}` is {why} and `transitive`, and {what}: chaining would invent links without `{q}`"),
                        "drop `transitive`, make the annotation `optional`, or write a rule that builds the chained links with their annotations",
                        a,
                    )
                } else {
                    let via_note = match &p.via {
                        Some(l) if p.has.is_empty() => {
                            format!(" (`via {l}` carries no annotations, but chained links still get no `{l}` link record)")
                        }
                        _ => String::new(),
                    };
                    DiagnosticBuilder::warning(DiagnosticCode::REIFIED_TRANSITIVE, format!("`{name}` is {why} and `transitive`{via_note}"))
                        .help("chained links get no annotations; fine here since all are optional. Drop `transitive` if annotations matter, or write a rule that fills them")
                        .span_opt(a.span())
                        .build()
                };
                diags.push(d);
            }
            PropertyAxiom::Reflexive { .. } => {
                let Some(owner) = link_owner(types, file, name) else { continue };
                let Some((origin, h)) = types.effective_required(owner) else { continue };
                let q = &h.name;
                let what = required_what(types, p, owner, origin, q);
                diags.push(error(
                    DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED,
                    format!("`{name}` is reflexive but {what}: the implied `x {name} x` links would have no `{q}`"),
                    "make the annotation `optional` or `any`, or drop `reflexive`",
                    a,
                ));
            }
            PropertyAxiom::Symmetric { .. } => {
                let (d, r) = (p.domains().next().map(ToString::to_string), p.ranges().next().map(ToString::to_string));
                if p.is_reified() && d != r {
                    let show = |t: Option<String>| t.unwrap_or_else(|| "none".to_owned());
                    diags.push(
                        DiagnosticBuilder::warning(
                            DiagnosticCode::SYMMETRIC_SIDES_MISMATCH,
                            format!("`{name}` is symmetric and reified but its domain (`{}`) differs from its range (`{}`)", show(d), show(r)),
                        )
                        .help("a symmetric link's source / target order means nothing: give both sides the same type")
                        .span_opt(a.span())
                        .build(),
                    );
                }
                let (dc, rc) = (p.domain_cardinality.as_ref(), p.range_cardinality.as_ref());
                if crate::infer::side_bounds(dc) != crate::infer::side_bounds(rc) {
                    let show = |c: Option<&rowl::Cardinality>| c.map_or_else(|| "none".to_owned(), |c| c.to_string());
                    diags.push(
                        DiagnosticBuilder::warning(
                            DiagnosticCode::SYMMETRIC_CARDINALITY_MISMATCH,
                            format!(
                                "`{name}` is symmetric but its domain cardinality (`{}`) differs from its range cardinality (`{}`)",
                                show(dc),
                                show(rc)
                            ),
                        )
                        .help("a symmetric link counts the same both ways: give both sides the same cardinality")
                        .span_opt(a.span())
                        .build(),
                    );
                }
            }
            _ => {}
        }
    }
}

/// One site that can carry `sub`, with the sides S037 compares: standalone
/// properties and concept fields. Annotation bodies carry no `sub` site: an
/// annotation's subject is the link node, which has no class, and infer never
/// records an annotation body's `sub`: nothing to compare.
struct SubSite<'a> {
    name: &'a str,
    axioms: &'a [PropertyAxiom],
    /// Property sites: written domain. Concept-field sites: `None`.
    domain: Option<&'a rowl::TypeRef>,
    /// Concept-field sites: the owning concept (the domain). Property sites: `None`.
    owner_concept: Option<&'a str>,
    range: Option<&'a rowl::TypeRef>,
}

/// **S037** on the fields of concept `c` (see [`check_sub_sides`]).
pub(super) fn check_sub_sites_concept(c: &rowl::ConceptDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    for h in &c.has_declarations {
        let site = SubSite {
            name: h.name.as_str(),
            axioms: &h.axioms,
            domain: None,
            owner_concept: Some(c.name.get().as_str()),
            range: Some(&h.type_ref),
        };
        check_sub_sides(&site, cx, diags);
    }
}

/// **S037** on standalone property `p` (see [`check_sub_sides`]).
pub(super) fn check_sub_site_property(p: &rowl::PropertyDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    // Same `.next()` as infer's pass 2.
    let site = SubSite {
        name: p.name.get().as_str(),
        axioms: &p.axioms,
        domain: p.domains().next(),
        owner_concept: None,
        range: p.ranges().next(),
    };
    check_sub_sides(&site, cx, diags);
}

/// **S037** on the `sub q` axioms of one site: `p`'s written domain and range
/// against `q`'s declared ones (see [`side_within`]). One error per axiom.
fn check_sub_sides(site: &SubSite, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    use crate::infer::ValueType;
    // No `sub`, nothing to report: do not build the TypeIndex.
    if !site.axioms.iter().any(|a| matches!(a, PropertyAxiom::Sub { .. })) {
        return;
    }
    let (types, file, ns) = (cx.types(), cx.file, &QualifiedName::default());
    // A written side as value types. `None`: cannot judge (unresolved, or an
    // intersection / `not` / restriction infer only approximates), skip it.
    // `Some(vec![])`: no side written, unconstrained.
    let written = |t: Option<&rowl::TypeRef>| -> Option<Vec<ValueType>> {
        let Some(t) = t else { return Some(Vec::new()) };
        let vs = if exact_type(t) { types.values_for(ns, file, t) } else { Vec::new() };
        (!vs.is_empty()).then_some(vs)
    };
    let domain = match site.owner_concept {
        Some(c) => {
            let ids = types.classes_for(ns, file, &QualifiedName::from_single(c.to_owned()));
            (!ids.is_empty()).then(|| ids.into_iter().map(ValueType::Class).collect())
        }
        None => written(site.domain),
    };
    let range = written(site.range);
    let show = |vs: &[ValueType]| -> String {
        if vs.is_empty() {
            return "none".to_owned();
        }
        vs.iter()
            .map(|v| match v {
                ValueType::Class(c) => types.display_name(*c),
                ValueType::Primitive(k) => k.to_string(),
                ValueType::Quantity(q) => (*q).to_owned(),
            })
            .collect::<Vec<_>>()
            .join(" or ")
    };
    for a in site.axioms {
        let PropertyAxiom::Sub { property, .. } = a else { continue };
        // Unresolved: S004's job, no false positive.
        let qs = types.props_for(ns, file, property);
        // The failing sides of `p` against candidate `q`: (side, p's types, q's types).
        let failing = |q: crate::infer::PropId| {
            let q_domain: Vec<ValueType> = types.domain(q).iter().copied().map(ValueType::Class).collect();
            let q_range = types.range(q).to_vec();
            [("domain", &domain, q_domain), ("range", &range, q_range)]
                .into_iter()
                .filter_map(|(side, p, q)| p.as_ref().filter(|p| !side_within(types, p, &q)).map(|p| (side, p.clone(), q)))
                .collect::<Vec<_>>()
        };
        // Ambiguous parent: benefit of the doubt (any candidate that fits
        // clears it); the ambiguity itself is reported elsewhere.
        let mut checked: Vec<_> = qs.iter().map(|&q| (q, failing(q))).collect();
        if checked.is_empty() || checked.iter().any(|(_, f)| f.is_empty()) {
            continue;
        }
        checked.sort_by_key(|(q, _)| types.prop_name(*q));
        let (q, fails) = &checked[0];
        let parts: Vec<String> = fails
            .iter()
            .map(|(side, pt, qt)| format!("its {side} `{}` is not `{}` or narrower", show(pt), show(qt)))
            .collect();
        diags.push(error(
            DiagnosticCode::SUB_DOMAIN_RANGE,
            format!("`{}` is a sub-property of `{}`, but {}", site.name, types.prop_name(*q), parts.join(", and ")),
            "a sub-property narrows both sides: use the parent's type or a subclass of it (datatypes must be equal), or drop the `sub`",
            a,
        ));
    }
}

/// Whether infer resolves `t` exactly: a name, a datatype, or a union of
/// those. Intersections, `not` and restrictions are only approximated.
fn exact_type(t: &rowl::TypeRef) -> bool {
    use rowl::TypeRef;
    match t {
        TypeRef::Named { .. } | TypeRef::Primitive { .. } => true,
        TypeRef::Union { members, .. } => members.iter().all(exact_type),
        TypeRef::Intersection { .. } | TypeRef::Complement { .. } | TypeRef::Restriction { .. } => false,
    }
}

/// S037 rule for one side: `p` (the sub-property's types) is `q`'s or narrower.
/// - `q` empty (absent, unresolved, or a top class like `owl:Thing`, which
///   is never registered as a class): always satisfied.
/// - `p` empty but `q` not: `p` is wider.
/// - else every `p` member equals, or is a subclass of, some `q` member.
///   Quantities compare case-insensitively; datatypes are equal only (no
///   hierarchy); a class never fits a datatype.
fn side_within(types: &crate::infer::TypeIndex, p: &[crate::infer::ValueType], q: &[crate::infer::ValueType]) -> bool {
    use crate::infer::ValueType;
    q.is_empty()
        || (!p.is_empty()
            && p.iter().all(|t| {
                q.iter().any(|u| match (t, u) {
                    (ValueType::Class(a), ValueType::Class(b)) => a == b || types.superclasses(*a).contains(b),
                    (ValueType::Quantity(a), ValueType::Quantity(b)) => a.eq_ignore_ascii_case(b),
                    (a, b) => a == b,
                })
            }))
}
