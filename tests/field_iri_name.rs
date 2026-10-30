//! S019: `has` fields of one name are one property, so their `@iri_name`
//! must agree.
use dolfin_analysis::{analyze, DiagnosticCode};

fn s019(src: &str) -> usize {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    analyze(parsed.ontology.unwrap())
        .diagnostics
        .iter()
        .filter(|d| d.code == DiagnosticCode::CONFLICTING_FIELD_IRI)
        .count()
}

#[test]
fn agreeing_or_single_iri_is_fine() {
    assert_eq!(s019("concept A\n  has p: A\n    @iri_name <http://x.org/p>\nconcept B\n  has p: A\n"), 0);
    assert_eq!(
        s019("concept A\n  has p: A\n    @iri_name <http://x.org/p>\nconcept B\n  has p: A\n    @iri_name <http://x.org/p>\n"),
        0
    );
}

#[test]
fn differing_iris_are_s019() {
    assert_eq!(
        s019("concept A\n  has p: A\n    @iri_name <http://x.org/p>\nconcept B\n  has p: A\n    @iri_name <http://x.org/q>\n"),
        1
    );
}
