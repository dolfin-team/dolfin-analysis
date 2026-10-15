//! Names in a concept's `equivalent to` line are resolved like `sub` parents.
use dolfin_analysis::references::find_references_in_file;
use dolfin_analysis::{analyze, DiagnosticCode};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn codes(src: &str) -> Vec<(DiagnosticCode, String)> {
    analyze(parse(src)).diagnostics.into_iter().map(|d| (d.code, d.message)).collect()
}

#[test]
fn undefined_name_is_reported() {
    let d = codes("concept Parent:\n  equivalent to Ghost\n");
    assert!(d.iter().any(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Ghost")), "{d:?}");
}

#[test]
fn undefined_name_in_block_is_reported() {
    let d = codes("concept Person:\n  has hasChild: Person\nconcept Parent:\n  equivalent to Person\n    with hasChild: Ghost\n    with ghostProp: Person\n");
    assert!(d.iter().any(|(_, m)| m.contains("Ghost")), "{d:?}");
    assert!(d.iter().any(|(c, m)| *c == DiagnosticCode::UNKNOWN_PROPERTY && m.contains("ghostProp")), "{d:?}");
}

#[test]
fn defined_names_are_clean() {
    let d = codes("concept Person:\n  has hasChild: Person\nconcept Parent:\n  equivalent to Person\n    with hasChild: Person\n");
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn self_equivalence_does_not_hang() {
    let _ = codes("concept A:\n  equivalent to A\nconcept B:\n  equivalent to C\nconcept C:\n  equivalent to B\n");
}

#[test]
fn references_include_equivalent_to() {
    let src = "concept Person\nconcept Parent:\n  equivalent to Person\n";
    let refs = find_references_in_file(&parse(src), "Person");
    assert!(refs.iter().any(|s| &src[s.start.offset..s.end.offset] == "Person" && s.start.offset > 20), "{refs:?}");
}
