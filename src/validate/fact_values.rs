//! Values of fact lines: S004 (with declare fix), S009, S032 `list(...)`, S038 fact edges,
//! S057 language tags against the range.

use std::collections::{HashMap, HashSet};

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode, FixSuggestion};
use rowl::{FactAssertion, FactValue, OntologyFile, QualifiedName};

use crate::{declare_fix::{self, Asserted}, index::{SymbolIndex, SymbolKind}};
use super::{check_property_qname, import_choices, patterns::edge_annotation_error};

#[allow(clippy::too_many_arguments)]
pub(super) fn check_fact_assertions(
    assertions: &[FactAssertion],
    fact: &rowl::ast::FactDef,
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    types: &crate::infer::TypeIndex,
    file: &OntologyFile,
    ctx: &str,
    top_level: bool,
    diags: &mut Vec<Diagnostic>,
) {
    for assertion in assertions {
        match assertion {
            FactAssertion::Property { property, values, span, .. } => {
                let unknown = check_property_qname(property, index, file, ctx, diags);
                if top_level && unknown.is_some() {
                    // Every value the fact gives this property: one field type fits all.
                    let all: Vec<&FactValue> = assertions
                        .iter()
                        .filter_map(|a| match a {
                            FactAssertion::Property { property: p, values, .. } if p.parts == property.parts => Some(values),
                            _ => None,
                        })
                        .flatten()
                        .collect();
                    let fix = declare_fix::declare_property_fix(property, fact, Asserted::Values(&all), file, index);
                    attach_declare_fix(diags, unknown, fix);
                }
                check_list_shape(property, values, *span, file, types, diags);
                // The range of a direct import's property picks the enum of a bare member.
                let range = crate::resolve::imported_property_iri(property, file, index)
                    .map_or(&[][..], |iri| rowl::package::imported_range(&iri, index.imported_ontologies()));
                check_lang_tags(property, values, range, file, types, diags);
                for v in values {
                    if !top_level {
                        nested_edge_error(v, diags);
                    }
                    check_fact_value_ref(v, range, fact, known_ids, index, types, file, ctx, diags);
                }
            }
            FactAssertion::Inverse { property, value, .. } => {
                let unknown = check_property_qname(property, index, file, ctx, diags);
                if top_level && unknown.is_some() {
                    let fix = declare_fix::declare_property_fix(property, fact, Asserted::InverseOf(value), file, index);
                    attach_declare_fix(diags, unknown, fix);
                }
                if let FactValue::List { span, .. } = value {
                    let p = property.last();
                    diags.push(list_value_error(format!("`is {p} of` takes one fact, not a `list(...)`"), *span));
                }
                nested_edge_error(value, diags);
                check_fact_value_ref(value, &[], fact, known_ids, index, types, file, ctx, diags);
            }
            FactAssertion::TypeHint { .. } => {}
        }
    }
}

/// Put the "Declare property" fix on the S004 at `unknown`. `Diagnostic.fix`
/// holds one fix: when the S004 already carries "Replace with …", the declare
/// fix rides a companion hint on the same span. New pattern (no other check
/// emits such a hint); it shows as a second S004 row in `radeau check` and
/// MCP `get_problems`.
/// Batch application: Agrafe's Problems-panel "Fix all" skips this companion
/// hint (it is an alternative to the S004's own fix; see `fixes_of` in
/// splash-web problems_panel.rs) and applies it only from its own row button.
/// `radeau check --fix` never applies dolfin-analysis fixes. Two facts with the
/// same unknown property get byte-identical declare edits; the panel's
/// `non_overlapping_edits` keeps one copy.
fn attach_declare_fix(diags: &mut Vec<Diagnostic>, unknown: Option<usize>, fix: Option<FixSuggestion>) {
    let (Some(i), Some(fix)) = (unknown, fix) else { return };
    if diags[i].fix.is_none() {
        diags[i].fix = Some(fix);
        return;
    }
    let hint = DiagnosticBuilder::hint(DiagnosticCode::UNKNOWN_PROPERTY, fix.description.clone())
        .span_opt(diags[i].span)
        .fix(fix)
        .build();
    diags.push(hint);
}

#[allow(clippy::too_many_arguments)]
fn check_fact_value_ref(
    value: &FactValue,
    range: &[String],
    fact: &rowl::ast::FactDef,
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    types: &crate::infer::TypeIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match value {
        // `:Name` is the package-default prefix, as in Turtle. `package.dlf`
        // only holds the manifest, so no fact is declared there: `:Name` is
        // unresolved, and most likely a slip for the bare `Name`.
        FactValue::Reference { qualifier: None, name, span } => {
            let help = if known_ids.contains(name.as_str()) {
                format!("write `{name}` for the fact `{name}` of this file")
            } else {
                format!("write `{name}` for a fact of this package")
            };
            diags.push(
                DiagnosticBuilder::warning(
                    DiagnosticCode::UNRESOLVED_REFERENCE,
                    format!(
                        "`:{name}` in fact `{}` points at the package namespace, where `{name}` is not declared",
                        fact.id
                    ),
                )
                .help(help)
                .span_opt(span.map(Into::into))
                .build(),
            );
        }
        FactValue::Block { assertions, .. } => {
            // Nested block: its owning concept is not the fact's, no declare fix.
            check_fact_assertions(assertions, fact, known_ids, index, types, file, ctx, false, diags);
        }
        FactValue::List { items, .. } => {
            for i in items {
                nested_edge_error(i, diags);
                check_fact_value_ref(i, range, fact, known_ids, index, types, file, ctx, diags);
            }
        }
        // Annotation names are checked by `check_edge_annotations` (no S004
        // on top of its error); their values like any value.
        FactValue::Annotated { target, annotations, .. } => {
            check_fact_value_ref(target, range, fact, known_ids, index, types, file, ctx, diags);
            for v in annotations.iter().flat_map(|a| match a {
                FactAssertion::Property { values, .. } => values.as_slice(),
                FactAssertion::Inverse { value, .. } => std::slice::from_ref(value),
                FactAssertion::TypeHint { .. } => &[],
            }) {
                nested_edge_error(v, diags);
                check_fact_value_ref(v, &[], fact, known_ids, index, types, file, ctx, diags);
            }
        }
        // A bare name is a fact, an enum member or a concept, from any file of
        // the package, else the one enum member of that name of the direct
        // imports (`range` picks the enum first; clarification.md, "Enum
        // members of direct imports"). ponytail: qualified names (`a.b.x`)
        // are not checked yet.
        FactValue::Named { name, span } if name.parts.len() == 1 => {
            let known = index.get(&name.last()).is_some_and(|s| {
                matches!(
                    s.kind,
                    SymbolKind::FactInstance | SymbolKind::Individual { .. } | SymbolKind::Concept
                )
            });
            if known {
                return;
            }
            let short = name.last();
            let message = match rowl::package::imported_variants(&short, range, index.imported_ontologies())[..] {
                [_] => return,
                [] => format!("`{short}` in {ctx} is not a fact, enum member or concept of this package"),
                ref several => format!(
                    "ambiguous enum member `{short}` in {ctx}: declared by several imports; write it qualified, \
                     through the prefix of one import: {}",
                    import_choices(several)
                ),
            };
            diags.push(
                DiagnosticBuilder::error(DiagnosticCode::UNRESOLVED_REFERENCE, message)
                    .span_opt(span.map(Into::into))
                    .build(),
            );
        }
        _ => {}
    }
}


/// S032: one assertion's values against its field's collection (spec:
/// clarification.md, "Fact values for list of T fields"). Inspects only this
/// assertion; `check_fact_value_ref` does the walk.
fn check_list_shape(
    property: &QualifiedName,
    values: &[FactValue],
    span: Option<rowl::error::Span>,
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    let props = types.props_for(&QualifiedName::default(), file, property);
    // Unknown property: S004 reports it. Ambiguous collections: say nothing.
    let Some(&first) = props.first() else { return };
    let coll = types.collection(first);
    if props.iter().any(|&p| types.collection(p) != coll) {
        return;
    }
    let p = property.last();
    let check_literal = |v: &FactValue, diags: &mut Vec<Diagnostic>| {
        if let FactValue::Literal { value, span } = v {
            // A tag that does not fit is S057's (`check_lang_tags`), not S032's.
            if let rowl::Literal::String { lang, .. } = value
                && (lang.is_some() || props.iter().all(|&q| range_is_text(types, q)))
            {
                return;
            }
            if props.iter().any(|&q| !types.literal_fits(q, value)) {
                diags.push(list_value_error(format!("a member of `{p}` does not fit its element type"), *span));
            }
        }
    };
    match coll {
        Some(rowl::Collection::List) => match values {
            [FactValue::List { items, .. }] => {
                for i in items {
                    if let FactValue::List { span, .. } = i {
                        diags.push(list_value_error(format!("a member of `{p}` cannot be a `list(...)`"), *span));
                    }
                    check_literal(i, diags);
                }
            }
            _ => diags.push(list_value_error(
                format!("`{p}` is a `list of` field: it expects one `list(...)` value"),
                span,
            )),
        },
        _ => {
            for v in values {
                if let FactValue::List { span, .. } = v {
                    diags.push(list_value_error(
                        format!("`{p}` is not a `list of` field: write its values as `{p} a, b`"),
                        *span,
                    ));
                } else if coll == Some(rowl::Collection::Set) {
                    check_literal(v, diags);
                }
            }
        }
    }
}

fn range_is_text(types: &crate::infer::TypeIndex, p: crate::infer::PropId) -> bool {
    use rowl::PrimitiveKind::{LangString, String as Str};
    types.range(p).iter().any(|t| matches!(t, crate::infer::ValueType::Primitive(Str | LangString)))
}

/// **S057** — language tags against the property's range (clarification.md,
/// "Language tag and range"): `string` takes an optional tag, `langstring`
/// needs one, any other range takes none. An unknown range (undeclared,
/// external, empty, a named `rdf:langString`) is not checked. Several ranges:
/// a tag is fine if any is text; a missing tag is an error only when
/// `langstring` is a range and `string` is not. `imported`: a direct import's
/// range, class IRIs only (never text).
fn check_lang_tags(
    property: &QualifiedName,
    values: &[FactValue],
    imported: &[String],
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    use crate::infer::ValueType::Primitive;
    use rowl::PrimitiveKind::{LangString, String as Str};
    let props = types.props_for(&QualifiedName::default(), file, property);
    let (text, needs_tag, shown) = if !props.is_empty() {
        if props.iter().any(|&p| types.range(p).is_empty()) {
            return;
        }
        let range: Vec<_> = props.iter().flat_map(|&p| types.range(p)).copied().collect();
        let has = |k| range.contains(&Primitive(k));
        let labels: std::collections::BTreeSet<String> =
            range.iter().map(|t| crate::infer::rules::value_type_label(t, types)).collect();
        (has(Str) || has(LangString), has(LangString) && !has(Str), labels.into_iter().collect::<Vec<_>>().join(" or "))
    } else if !imported.is_empty() {
        let local = |i: &String| i.rsplit(['#', '/']).next().unwrap_or(i).to_owned();
        (false, false, imported.iter().map(local).collect::<Vec<_>>().join(" or "))
    } else {
        return;
    };
    let p = property.render();
    for v in values.iter().flat_map(FactValue::members).map(FactValue::edge_target) {
        let FactValue::Literal { value: rowl::Literal::String { lang, .. }, span } = v else { continue };
        let msg = match lang {
            Some(_) if !text => format!("language tag on '{p}': its range is {shown}, expected string or langstring"),
            None if needs_tag => format!("'{p}' has range langstring: add a language tag ({p}@en \"…\" or \"…\"@en)"),
            _ => continue,
        };
        diags.push(DiagnosticBuilder::error(DiagnosticCode::LANG_TAG_RANGE, msg).span_opt(*span).build());
    }
}

/// **S038** — the annotated edges `p x [q v]` on a fact's direct lines,
/// against the own and inherited (`sub` parents) annotations of `p` (see
/// `TypeIndex::edge_link` / `edge_annotations`). A plain edge `p x` needs
/// every annotation optional.
pub(super) fn check_edge_annotations(
    f: &rowl::ast::FactDef,
    file: &OntologyFile,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    let ns = QualifiedName::default(); // as check_list_shape
    for a in &f.assertions {
        let FactAssertion::Property { property, values, .. } = a else { continue };
        let props = types.props_for(&ns, file, property);
        let links: Vec<_> = props.iter().copied().filter(|&p| types.edge_link(p).is_some()).collect();
        let p = property.last();
        match links[..] {
            // Unknown property: S004 reports it.
            [] if props.is_empty() => {}
            [] => {
                for v in values {
                    if let FactValue::Annotated { span, .. } = v {
                        let msg = dolfin_query::not_reified_msg(&p);
                        diags.push(edge_annotation_error(msg, *span));
                    }
                }
            }
            [pid] => {
                let anns = types.edge_annotations(pid);
                for v in values {
                    check_edge(&p, &anns, v, types, diags);
                }
            }
            // ponytail: several reified properties under one name; checked
            // once namespaces reach the validator.
            _ => {}
        }
    }
}

/// One value of property `p` with link annotations `anns` (see [`check_edge_annotations`]).
fn check_edge(
    p: &str,
    anns: &[(crate::infer::PropId, &crate::infer::EdgeAnnotation)],
    v: &FactValue,
    types: &crate::infer::TypeIndex,
    diags: &mut Vec<Diagnostic>,
) {
    let FactValue::Annotated { target, annotations, span } = v else {
        if let Some((_, q)) = anns.iter().find(|(_, a)| a.min > 0) {
            let x = edge_target_text(v);
            let msg = format!("`{p}` has required annotations: write `{p} {x} [{} …]`", q.name);
            diags.push(edge_annotation_error(msg, v.span()));
        }
        return;
    };
    let declared = || anns.iter().map(|(_, a)| a.name.as_str()).collect::<Vec<_>>().join(", ");
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for a in annotations {
        let FactAssertion::Property { property, values, span: line, .. } = a else {
            let (FactAssertion::Inverse { span, .. } | FactAssertion::TypeHint { span, .. } | FactAssertion::Property { span, .. }) = a;
            let msg = format!("an annotation of `{p}` is `name value`: no `a X` or `is … of` in `[ … ]`");
            diags.push(edge_annotation_error(msg, *span));
            continue;
        };
        let name = property.last();
        let Some((_, ann)) = anns.iter().find(|(_, x)| x.name == name) else {
            let msg = dolfin_query::unknown_annotation_msg(&name, p, &declared());
            diags.push(edge_annotation_error(msg, property.span.or(*line)));
            continue;
        };
        *counts.entry(ann.name.as_str()).or_default() += values.len();
        for val in values {
            if let FactValue::Literal { value, span } = val {
                if !types.literal_fits(ann.prop, value) {
                    diags.push(edge_annotation_error(dolfin_query::literal_misfit_msg(&name), *span));
                }
            }
        }
    }
    for (_, ann) in anns {
        let n = counts.get(ann.name.as_str()).copied().unwrap_or(0);
        if n < ann.min {
            let x = edge_target_text(target);
            let msg = format!("missing required annotation `{}` of `{p}` on `{x}`", ann.name);
            diags.push(edge_annotation_error(msg, *span));
        }
        if let Some(max) = ann.max.filter(|&m| n > m) {
            diags.push(edge_annotation_error(format!("at most {max} `{}` on one `{p}` edge", ann.name), *span));
        }
    }
}

/// How an edge target reads in a message: its name, else `…`.
fn edge_target_text(v: &FactValue) -> String {
    match v {
        FactValue::Named { name, .. } => name.full(),
        FactValue::Reference { qualifier: Some(q), name, .. } => format!("{q}:{name}"),
        FactValue::Reference { qualifier: None, name, .. } => format!(":{name}"),
        _ => "…".to_owned(),
    }
}

/// S038 on an annotated edge nested in a block, list, annotation or `is … of`.
fn nested_edge_error(v: &FactValue, diags: &mut Vec<Diagnostic>) {
    if let FactValue::Annotated { span, .. } = v {
        diags.push(edge_annotation_error("an annotated edge must be a direct line of a fact".to_owned(), *span));
    }
}

fn list_value_error(msg: String, span: Option<rowl::error::Span>) -> Diagnostic {
    DiagnosticBuilder::error(DiagnosticCode::LIST_VALUE, msg).span_opt(span).build()
}
