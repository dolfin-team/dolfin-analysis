//! Concept declarations: S002 duplicates, S003 circular inheritance, S042 `equivalent to`.

use std::collections::{HashMap, HashSet};

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use rowl::OntologyFile;

pub(super) fn check_duplicates(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    let mut seen: HashMap<&str, Option<rowl::error::Span>> = HashMap::new();
    for decl in &file.declarations {
        // A mapping declares no name — `Declaration::name` yields its `package://`
        // source, and two mappings reading the same CSV under different `to:`
        // templates are perfectly legal (spec §2 allows several templates; two
        // blocks are just the multi-file spelling of that).
        // Alias clashes are checked by alias resolution (imports P1), not here.
        if !decl.defines_symbol() {
            continue;
        }
        let (name, span) = (decl.name(), decl.span());
        if let Some(prev_span) = seen.get(name) {
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::DUPLICATE_DECLARATION,
                    format!("duplicate declaration `{name}`"),
                )
                .span_opt(prev_span.map(Into::into))
                .build(),
            );
        } else {
            seen.insert(name, span);
        }
    }
}

/// **S042**: an `equivalent to` the rule / S041 shape generation refuses
/// ([`rowl::ConceptDef::equivalence_refusal`]), on the refused construct.
pub(super) fn check_equivalence(c: &rowl::ConceptDef, diags: &mut Vec<Diagnostic>) {
    use rowl::ast::Refusal;
    let Some((refusal, span)) = c.equivalence_refusal() else { return };
    let message = if refusal == Refusal::Several {
        "only a single `equivalent to` is turned into a rule: this one gets no rule or validation (the OWL is unchanged)".to_string()
    } else {
        format!("{refusal} in `equivalent to`: no rule or validation is generated (the OWL is unchanged)")
    };
    diags.push(
        DiagnosticBuilder::warning(DiagnosticCode::EQUIVALENT_NOT_OPERATIONAL, message)
            .span_opt(Some(span))
            .build(),
    );
}

pub(super) fn check_circular(file: &OntologyFile, diags: &mut Vec<Diagnostic>) {
    let concepts = file.concepts_as_ref();
    let full: Vec<(&str, Vec<String>)> = concepts
        .iter()
        .map(|c| {
            let ps = c
                .parents
                .iter()
                .filter_map(|p| match p {
                    rowl::TypeRef::Named { name, .. } => Some(name.full()),
                    _ => None,
                })
                .collect();
            (c.name.get().as_str(), ps)
        })
        .collect();
    let parents: HashMap<&str, Vec<&str>> = full
        .iter()
        .map(|(n, ps)| (*n, ps.iter().map(String::as_str).collect()))
        .collect();
    // ponytail: one walk per concept, O(V·(V+E)); one Tarjan SCC pass if packages get huge.
    let mut seen = HashSet::new();
    for c in concepts {
        let start = c.name.get().as_str();
        if !seen.insert(start) {
            continue; // duplicate name: S002 already
        }
        let on_cycle =
            crate::infer::reachable(start, |n| parents.get(n).map(Vec::as_slice).unwrap_or(&[]))
                .contains(start);
        if on_cycle {
            diags.push(
                DiagnosticBuilder::error(
                    DiagnosticCode::CIRCULAR_INHERITANCE,
                    format!("concept `{start}` has circular inheritance"),
                )
                .span_opt(c.span)
                .build(),
            );
        }
    }
}
