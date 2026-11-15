//! A property named as the top-level type of a `has` line counts as a
//! reference to that property (kind-filtered finder), exactly once.
use dolfin_analysis::references::{find_references_in_file, find_references_in_file_of_kind};
use dolfin_analysis::SymbolKind;

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

const SRC: &str = "concept Person\nconcept Org\nproperty audits: Person -> Org\nproperty worksFor: Person -> Org\n  has since: date\n  has auditedBy: audits\n";

#[test]
fn has_type_counts_for_the_property() {
    let f = parse(SRC);
    let spans = find_references_in_file_of_kind(&f, "audits", &SymbolKind::Property);
    assert_eq!(spans.len(), 1, "{spans:?}");
    let at = SRC.find("has auditedBy: audits").unwrap() + "has auditedBy: ".len();
    assert_eq!(spans[0].start.offset, at);
    assert_eq!(spans[0].end.offset, at + "audits".len());
}

#[test]
fn unfiltered_finder_counts_it_once() {
    // This is the set rename uses; guards against a double push.
    let f = parse(SRC);
    let spans = find_references_in_file(&f, "audits");
    assert_eq!(spans.len(), 1, "{spans:?}");
    let at = SRC.find("has auditedBy: audits").unwrap() + "has auditedBy: ".len();
    assert_eq!(spans[0].start.offset, at);
}

#[test]
fn property_decl_absent_still_counts() {
    // requalify regression: text without the property declaration.
    let f = parse("concept Box:\n  has x: audits\n");
    let spans = find_references_in_file_of_kind(&f, "audits", &SymbolKind::Property);
    assert_eq!(spans.len(), 1, "{spans:?}");
}

#[test]
fn same_file_concept_wins_the_has_type() {
    let f = parse("concept Person\nconcept Tag\nproperty Tag: Person -> Person\nconcept Box:\n  has label: Tag\n");
    assert_eq!(find_references_in_file_of_kind(&f, "Tag", &SymbolKind::Property).len(), 0);
    assert_eq!(find_references_in_file_of_kind(&f, "Tag", &SymbolKind::Concept).len(), 1);
}

#[test]
fn has_concept_type_still_counts_for_concept() {
    let src = format!("{SRC}concept Box:\n  has owner: Person\n");
    let f = parse(&src);
    let at = src.find("has owner: Person").unwrap() + "has owner: ".len();
    let concept = find_references_in_file_of_kind(&f, "Person", &SymbolKind::Concept);
    assert!(concept.iter().any(|s| s.start.offset == at), "{concept:?}");
    assert_eq!(find_references_in_file_of_kind(&f, "Person", &SymbolKind::Property).len(), 0);
}

#[test]
fn domain_range_stay_concept_only() {
    let f = parse("concept Person\nproperty audits: Person -> Person\nproperty p: audits -> Person\n");
    assert_eq!(find_references_in_file_of_kind(&f, "audits", &SymbolKind::Property).len(), 0);
}
