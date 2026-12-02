//! Unit tests of [`super`], one file per declaration kind.

use rowl::parser::parse_ontology;

use super::*;

fn parse(src: &str) -> OntologyFile {
    parse_ontology(src).ontology.expect("parse failed")
}

fn make_index(file: &OntologyFile) -> SymbolIndex {
    SymbolIndex::from_file(file)
}

fn make_resolved(file: &OntologyFile, index: &SymbolIndex) -> crate::resolve::ResolvedFile {
    crate::resolve::resolve_file(file, index)
}

/// The S006 diagnostics of `src`.
fn unbound(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNBOUND_VARIABLE)
        .collect()
}

/// The diagnostics of `src` with `code`.
fn with_code(src: &str, code: DiagnosticCode) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved).into_iter().filter(|d| d.code == code).collect()
}

const TRUC: &str = "\
concept Truc:
  has link: one Truc
    symmetric

fact tete a Truc
  link pied

fact pied a Truc
";

/// Every diagnostic of `src` under the manifest `reasoning` line given
/// (`None`: no line).
fn with_reasoning(src: &str, reasoning: Option<rowl::ReasoningSet>) -> Vec<Diagnostic> {
    let file = parse(src);
    let mut index = SymbolIndex::default();
    index.add_file("a.dlf", &file);
    index.set_reasoning(reasoning);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
}

const RDFS: Option<rowl::ReasoningSet> = Some(rowl::ReasoningSet { rdfs: true, owl: false });

const PARENTS: &str = "\
concept Human:
  has parent: one Human
  has child: any Human
    inverse of parent
";

fn s004(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .collect()
}

fn dimension_diags(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::DIMENSION_MISMATCH)
        .collect()
}

mod concepts;
mod declare_fix;
mod facts;
mod mappings;
mod properties;
mod queries;
mod rules;
mod temporal_units;
mod walker;
