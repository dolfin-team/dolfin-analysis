//! Load-time checks on reified properties (`has` annotation lines / `via`):
//! S033–S037, plus resolution and references of annotation types.
use dolfin_analysis::references::find_references_in_file;
use dolfin_analysis::{analyze, analyze_with_index, DiagnosticCode, SymbolIndex};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn lines_of(src: &str, code: DiagnosticCode) -> Vec<usize> {
    analyze(parse(src)).diagnostics.into_iter().filter(|d| d.code == code).map(|d| d.span.unwrap().start.line).collect()
}

fn count(src: &str, code: DiagnosticCode) -> usize {
    lines_of(src, code).len()
}

const D: &str = "concept A\nconcept B\nconcept Unit\n";

// S033
#[test]
fn s033_both_sides_annotated_one_error_on_second() {
    let src = format!("{D}property p: A -> B\n  has q: one string\nproperty q2: B -> A\n  has r: one string\n  inverse of p\n");
    assert_eq!(lines_of(&src, DiagnosticCode::INVERSE_BOTH_ANNOTATED), vec![8]);
}
#[test]
fn s033_mutual_inverse_fires_twice() {
    let src = format!("{D}property p: A -> B\n  has q: one string\n  inverse of q2\nproperty q2: B -> A\n  has r: one string\n  inverse of p\n");
    assert_eq!(count(&src, DiagnosticCode::INVERSE_BOTH_ANNOTATED), 2);
}
#[test]
fn s033_one_side_only_ok() {
    let src = format!("{D}property p: A -> B\n  has q: one string\nproperty q2: B -> A\n  inverse of p\n");
    assert_eq!(count(&src, DiagnosticCode::INVERSE_BOTH_ANNOTATED), 0);
}

// S034
#[test]
fn s034_transitive_with_has() {
    let src = format!("{D}property p: A -> A\n  has q: optional string\n  transitive\n");
    assert_eq!(count(&src, DiagnosticCode::REIFIED_TRANSITIVE), 1);
}
#[test]
fn s034_transitive_with_via_only() {
    let src = format!("{D}property p: A -> A via L\n  transitive\n");
    assert_eq!(count(&src, DiagnosticCode::REIFIED_TRANSITIVE), 1);
}
#[test]
fn s034_plain_transitive_ok() {
    let src = format!("{D}property p: A -> A\n  transitive\n");
    assert_eq!(count(&src, DiagnosticCode::REIFIED_TRANSITIVE), 0);
}

// S035
#[test]
fn s035_reflexive_required_annotation() {
    let src = format!("{D}property p: A -> A\n  has q: one string\n  reflexive\n");
    assert_eq!(count(&src, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 1);
}
#[test]
fn s035_reflexive_optional_or_any_ok() {
    let src = format!("{D}property p: A -> A\n  has q: optional string\n  has r: any string\n  reflexive\n");
    assert_eq!(count(&src, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 0);
}

// S036
#[test]
fn s036_symmetric_mismatch_warns() {
    let src = format!("{D}property p: one A -> some A\n  symmetric\n");
    assert_eq!(count(&src, DiagnosticCode::SYMMETRIC_CARDINALITY_MISMATCH), 1);
}
#[test]
fn s036_equal_or_absent_no_warning() {
    for head in ["A -> A", "one A -> one A", "any A -> A"] {
        let src = format!("{D}property p: {head}\n  symmetric\n");
        assert_eq!(count(&src, DiagnosticCode::SYMMETRIC_CARDINALITY_MISMATCH), 0, "{head}");
    }
}
#[test]
fn symmetric_optional_vs_any_no_s036() {
    // `optional` is 0..*, same as `any` (decision 2026-11-21): no mismatch.
    let src = format!("{D}property p: optional A -> any A\n  symmetric\n");
    assert_eq!(count(&src, DiagnosticCode::SYMMETRIC_CARDINALITY_MISMATCH), 0);
    // Control: a real mismatch still warns, so nothing masks the zero.
    let bad = format!("{D}property p: optional A -> one A\n  symmetric\n");
    assert_eq!(count(&bad, DiagnosticCode::SYMMETRIC_CARDINALITY_MISMATCH), 1);
}

// S037
const R_REQ: &str = "property r: A -> B\n  has q: one string\n";
#[test]
fn s037_standalone_non_reified_sub() {
    let src = format!("{D}{R_REQ}property p: A -> B\n  sub r\n");
    assert_eq!(count(&src, DiagnosticCode::SUB_OF_REIFIED), 1);
}
#[test]
fn s037_sub_in_concept_field_body() {
    let src = format!("{D}{R_REQ}concept C:\n  has p: B\n    sub r\n");
    assert_eq!(count(&src, DiagnosticCode::SUB_OF_REIFIED), 1);
}
#[test]
fn s037_sub_in_annotation_body() {
    let src = format!("{D}{R_REQ}property p: A -> B\n  has z: optional string\n    sub r\n");
    assert_eq!(count(&src, DiagnosticCode::SUB_OF_REIFIED), 1);
}
#[test]
fn s037_allowed_when_p_reified_or_parent_optional() {
    let a = format!("{D}{R_REQ}property p: A -> B\n  has q: one string\n  sub r\n");
    assert_eq!(count(&a, DiagnosticCode::SUB_OF_REIFIED), 0);
    let b = format!("{D}property r: A -> B\n  has q: optional string\nproperty p: A -> B\n  sub r\n");
    assert_eq!(count(&b, DiagnosticCode::SUB_OF_REIFIED), 0);
}
#[test]
fn s037_across_files() {
    let lib = parse("concept A\nconcept B\nproperty r: A -> B\n  has q: one string\n");
    for sub in ["r", "lib.r"] {
        let main = parse(&format!("property p: lib.A -> lib.B\n  sub {sub}\n"));
        let mut index = SymbolIndex::default();
        index.add_file("lib.dlf", &lib);
        index.add_file("main.dlf", &main);
        let n = analyze_with_index(main, index).diagnostics.into_iter().filter(|d| d.code == DiagnosticCode::SUB_OF_REIFIED).count();
        assert_eq!(n, 1, "sub {sub}");
    }
}

// Annotation bodies feed no other check.
#[test]
fn annotation_body_axioms_do_not_touch_toplevel_property() {
    let with = format!("{D}property q: A -> A\nproperty p: A -> B\n  has q: string\n    symmetric\n    transitive\n");
    let without = format!("{D}property q: A -> A\nproperty p: A -> B\n  has q: string\n");
    let codes = |s: &str| {
        let mut v: Vec<_> = analyze(parse(s)).diagnostics.into_iter().map(|d| format!("{:?}", d.code)).collect();
        v.sort();
        v
    };
    assert_eq!(codes(&with), codes(&without));
}

// Resolution and references.
#[test]
fn unknown_annotation_type_is_s001() {
    let d = analyze(parse(&format!("{D}property p: A -> B\n  has q: Ghost\n"))).diagnostics;
    assert!(d.iter().any(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE && d.message.contains("Ghost")), "{d:?}");
}
#[test]
fn known_annotation_type_is_clean() {
    let d = analyze(parse(&format!("{D}property p: A -> B\n  has q: one Unit\n"))).diagnostics;
    assert!(d.iter().all(|d| d.code != DiagnosticCode::UNRESOLVED_TYPE), "{d:?}");
}
#[test]
fn references_find_annotation_type() {
    let f = parse(&format!("{D}property p: A -> B\n  has q: one Unit\n"));
    assert!(!find_references_in_file(&f, "Unit").is_empty());
}
