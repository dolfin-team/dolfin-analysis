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
    let d: Vec<_> = analyze_with_index(&main, index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .collect();
    assert!(d.is_empty(), "{d:?}");
}

/// S004 "not a concept" diagnostics.
fn s004_concept(src: &str) -> Vec<dolfin_diagnostic::Diagnostic> {
    analyze(parse(src))
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::Semantic(4) && d.message.contains("not a concept"))
        .collect()
}

const SPECIES_BIRD: &str = "concept Species:\n  one of:\n    Bird\n    Cat\nconcept Birdy\n\
                            concept Animal:\n  has species: one Species\n";

/// `with p: X`, X a member of p's range enum: the S004 error offers `= X`.
#[test]
fn individual_filler_suggests_value() {
    let src = format!("{SPECIES_BIRD}concept B:\n  sub Animal\n  equivalent to Animal with species: Bird\n");
    let d = s004_concept(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`Bird` is an individual, not a concept"), "{}", d[0].message);
    let fix = d[0].fix.as_ref().expect("fix");
    assert!(fix.description.contains("`= Bird`"), "{fix:?}");
    assert_eq!(fix.edits[0].replacement, "= ");
    let span = fix.edits[0].span;
    assert_eq!(span.start, span.end, "zero-width insert");
    assert_eq!(&src[span.start.offset..][..4], "Bird");
}

#[test]
fn only_filler_has_no_fix() {
    let src = format!("{SPECIES_BIRD}concept B:\n  equivalent to Animal with species: only Bird\n");
    let d = s004_concept(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].fix.is_none());
}

#[test]
fn member_outside_range_has_no_fix() {
    let src = "concept Other:\n  one of:\n    Bird\nconcept Species:\n  one of:\n    Cat\n\
               concept Animal:\n  has species: one Species\n\
               concept B:\n  equivalent to Animal with species: Bird\n";
    let d = s004_concept(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].fix.is_none(), "{d:?}");
}

#[test]
fn member_in_two_enums_fix_independent_of_order() {
    let other = "concept Other:\n  one of:\n    Bird\n";
    let rest = "concept Species:\n  one of:\n    Bird\n    Cat\nconcept Animal:\n  has species: one Species\n\
                concept B:\n  equivalent to Animal with species: Bird\n";
    for src in [format!("{other}{rest}"), format!("{rest}{other}")] {
        let d = s004_concept(&src);
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(d[0].fix.is_some(), "{src}\n{d:?}");
    }
}

#[test]
fn fact_filler_suggests_value() {
    let src = "concept Animal:\n  has species: one Animal\nfact tweety a Animal\n\
               concept B:\n  equivalent to Animal with species: tweety\n";
    let d = s004_concept(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].fix.is_some(), "{d:?}");
}

#[test]
fn inverse_filler_uses_domain_enum() {
    let src = "concept Keeper:\n  one of:\n    Zoo\n    Farm\nconcept Animal\n\
               property keeps: Keeper -> Animal\n\
               concept K:\n  equivalent to Animal with ^keeps: Farm\n";
    let d = s004_concept(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].fix.as_ref().expect("fix").description.contains("`= Farm`"), "{d:?}");
}
