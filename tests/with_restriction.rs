//! `with p: …` must restrict a declared property (S004): unknown names and
//! concepts used as properties are errors; `has` fields, `property`
//! declarations and names from another package file resolve.
use dolfin_analysis::{analyze, analyze_with_index, DiagnosticCode, SymbolIndex};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn s004(src: &str) -> Vec<String> {
    analyze(parse(src))
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .map(|d| d.message)
        .collect()
}

#[test]
fn declared_properties_resolve() {
    let src = "\
concept Person:
  has hasChild: Person
property knows: Person -> Person
concept Parent:
  sub Person
    with hasChild: Person
    with ^knows: only Person
property likes: (Person with knows: 2 Person) -> Person
";
    assert!(s004(src).is_empty(), "{:?}", s004(src));
}

#[test]
fn undeclared_property_is_s004() {
    let src = "\
concept Person
property likes: (Person with ghost: Person) -> Person
";
    let d = s004(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("unknown property `ghost`"), "{d:?}");
}

#[test]
fn nested_undeclared_property_is_s004() {
    let src = "\
concept Person:
  has hasChild: Person
concept Parent:
  sub Person
    with hasChild: Person
      with ^ghost: Person
";
    let d = s004(src);
    assert_eq!(d.len(), 1, "{d:?}");
}

#[test]
fn concept_as_property_is_s004() {
    let src = "\
concept Person
concept Parent:
  sub Person
    with Person: Person
";
    let d = s004(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("`Person` is a concept, not a property"), "{d:?}");
}

#[test]
fn property_from_another_package_file_resolves() {
    let bfo = parse(
        "\
concept Process
concept TemporalRegion
property occupiesTemporalRegion: Process -> TemporalRegion
",
    );
    let main = parse(
        "\
property p: bfo.Process with bfo.occupiesTemporalRegion: bfo.TemporalRegion -> bfo.Process
property q: (with ^bfo.occupiesTemporalRegion: bfo.Process) -> bfo.Process
",
    );
    let mut index = SymbolIndex::default();
    index.add_file("bfo.dlf", &bfo);
    index.add_file("main.dlf", &main);
    let d: Vec<_> = analyze_with_index(main, index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .collect();
    assert!(d.is_empty(), "{d:?}");
}
