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
    assert_eq!(d.iter().filter(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Ghost")).count(), 1, "{d:?}");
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

const HEAD: &str = "concept Dog\nconcept Person\nproperty weight: Dog -> float\nproperty owner: Dog -> Person\n";

fn concept(src: &str, name: &str) -> rowl::ast::ConceptDef {
    parse(src).concepts().into_iter().find(|c| c.name.get() == name).unwrap()
}

#[test]
fn equivalent_named_conjunct_is_superclass() {
    let x = concept(&format!("{HEAD}concept X:\n  equivalent to Dog with owner: Person\n"), "X");
    let parents: Vec<String> = x.all_parents().iter().map(|p| p.to_string()).collect();
    assert_eq!(parents, ["Dog"]);
    // The extra TypeIndex parent raises nothing.
    let d = codes(&format!("{HEAD}concept X:\n  equivalent to Dog with owner: Person\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn no_superclass_edge_when_refused() {
    let x = concept(&format!("{HEAD}concept X:\n  equivalent to Dog with owner: only Person\n"), "X");
    assert!(x.all_parents().is_empty());
}

fn has42(d: &[(DiagnosticCode, String)]) -> usize {
    d.iter().filter(|(c, _)| *c == DiagnosticCode::EQUIVALENT_NOT_OPERATIONAL).count()
}

#[test]
fn s042_on_only_and_or() {
    for e in ["Dog with owner: only Person", "(Dog or Person)", "Dog with owner: at most 1 Person", "not Dog"] {
        let d = codes(&format!("{HEAD}concept X:\n  equivalent to {e}\n"));
        assert_eq!(has42(&d), 1, "{e}: {d:?}");
        assert!(d.iter().any(|(_, m)| m.contains("no rule or validation is generated")), "{d:?}");
    }
    let ok = codes(&format!("{HEAD}concept X:\n  equivalent to Dog with owner: Person\n"));
    assert_eq!(has42(&ok), 0, "{ok:?}");
}

#[test]
fn two_equivalents_warn_on_second() {
    for (src, line) in [
        (format!("{HEAD}concept X:\n  equivalent to Dog\n  equivalent to Person\n"), 7),
        (format!("{HEAD}concept Y:\n  equivalent to Dog, Person\n"), 6),
    ] {
        let diags = analyze(parse(&src)).diagnostics;
        let w: Vec<_> = diags.iter().filter(|d| d.code == DiagnosticCode::EQUIVALENT_NOT_OPERATIONAL).collect();
        assert_eq!(w.len(), 1, "{diags:?}");
        assert!(w[0].message.contains("only a single `equivalent to`"), "{w:?}");
        let span = w[0].span.as_ref().expect("span");
        assert_eq!((span.start.line, &src[span.start.offset..span.end.offset]), (line, "Person"), "{span:?}");
    }
}
