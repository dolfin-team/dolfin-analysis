//! A dashed file (`my-file.dlf`) is reached as `my_file.X`: go-to-definition
//! lands in the dashed file and validation sees no unresolved reference.
use dolfin_analysis::{analyze_with_index, index::file_stem, SymbolIndex};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

#[test]
fn dashed_file_goto_definition_and_resolution() {
    assert_eq!(file_stem("x/my-file.dlf").as_deref(), Some("my_file"));
    let lib = parse("concept Dog\n");
    let main = parse("concept Cat:\n  has pet: my_file.Dog\n");
    let mut index = SymbolIndex::default();
    index.add_file("file:///p/my-file.dlf", &lib);
    index.add_file("file:///p/main.dlf", &main);
    let dog = index.get("my_file.Dog").expect("my_file.Dog indexed");
    assert!(dog.definition_span.is_some());
    assert!(dog.file.as_deref().is_some_and(|f| f.ends_with("my-file.dlf")), "{:?}", dog.file);
    let diags = analyze_with_index(&main, index).diagnostics;
    assert!(diags.is_empty(), "{diags:?}");
}
