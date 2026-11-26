//! A file with a `namespace` header is indexed under its declared namespace,
//! whatever its path (even one that is not a valid namespace).
use dolfin_analysis::{
    analyze_with_index,
    index::{file_namespace_parts, file_namespace_stem},
    SymbolIndex,
};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

#[test]
fn header_file_indexes_under_declared_namespace() {
    let mut index = SymbolIndex::default();
    index.add_file("file:///p/x/odd name.dlf", &parse("namespace people\nconcept Person\n"));
    let main = parse("concept E:\n  has p: people.Person\n");
    index.add_file("file:///p/main.dlf", &main);
    let person = index.get("people.Person").expect("people.Person indexed");
    assert!(person.file.as_deref().is_some_and(|f| f.ends_with("odd name.dlf")), "{:?}", person.file);
    assert!(index.get("odd_name.Person").is_none());
    assert!(index.get("x.Person").is_none());
    let diags = analyze_with_index(&main, index).diagnostics;
    assert!(diags.is_empty(), "{diags:?}");
}

#[test]
fn multi_segment_header_aliases_last_segment() {
    let mut index = SymbolIndex::default();
    index.add_file("file:///p/odd name.dlf", &parse("namespace hr.people\nconcept Person\n"));
    assert!(index.get("people.Person").is_some());
    // Parity with path files: `hr.people.Person` resolves by suffix matching, as `hr/people.dlf` does.
    let main = parse("concept E:\n  has p: hr.people.Person\n");
    index.add_file("file:///p/main.dlf", &main);
    let diags = analyze_with_index(&main, index).diagnostics;
    assert!(diags.is_empty(), "{diags:?}");
}

#[test]
fn type_index_uses_header() {
    let mut index = SymbolIndex::default();
    index.add_file("file:///p/odd name.dlf", &parse("namespace hr.people\nconcept Person\n"));
    // Header files get ALL header parts; path files get one segment (deliberate asymmetry).
    let ti = index.type_index();
    assert!(ti.class_id("hr.people.Person").is_some());
    assert!(ti.class_id("odd_name.Person").is_none());
}

#[test]
fn file_namespace_parts_header_beats_path() {
    let f = parse("namespace hr.people\nconcept A\n");
    assert_eq!(file_namespace_parts("file:///p/x y.dlf", &f), vec!["hr", "people"]);
    assert_eq!(file_namespace_stem("file:///p/x y.dlf", &f).as_deref(), Some("people"));
    let g = parse("concept A\n");
    assert_eq!(file_namespace_parts("models/my-file.dlf", &g), vec!["models", "my_file"]);
    assert_eq!(file_namespace_stem("models/my-file.dlf", &g).as_deref(), Some("my_file"));
}
