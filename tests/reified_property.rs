//! Load-time checks on reified properties (`has` annotation lines / `via`):
//! S033–S037, plus resolution and references of annotation types.
use dolfin_analysis::references::find_references_in_file;
use dolfin_analysis::{analyze, analyze_with_index, DiagnosticCode, Severity, SymbolIndex};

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

fn severities(src: &str, code: DiagnosticCode) -> Vec<Severity> {
    analyze(parse(src)).diagnostics.into_iter().filter(|d| d.code == code).map(|d| d.severity).collect()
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
    assert_eq!(severities(&src, DiagnosticCode::REIFIED_TRANSITIVE), vec![Severity::Warning]);
}
#[test]
fn s034_transitive_required_annotation_is_error() {
    let src = format!("{D}property p: A -> A\n  has q: one string\n  transitive\n");
    assert_eq!(severities(&src, DiagnosticCode::REIFIED_TRANSITIVE), vec![Severity::Error]);
}
#[test]
fn s034_transitive_with_via_only() {
    let src = format!("{D}property p: A -> A via L\n  transitive\n");
    assert_eq!(severities(&src, DiagnosticCode::REIFIED_TRANSITIVE), vec![Severity::Warning]);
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

// S037: `p sub q` narrows both sides.
const R: &str = "property r: A -> B\n";
const R_REQ: &str = "property r: A -> B\n  has q: one string\n";
/// Subclasses of `A` / `B`, for narrowing.
const SUBS: &str = "concept A2:\n  sub A\nconcept B2:\n  sub B\n";
const S037: DiagnosticCode = DiagnosticCode::SUB_DOMAIN_RANGE;

fn msgs(src: &str, code: DiagnosticCode) -> Vec<String> {
    analyze(parse(src)).diagnostics.into_iter().filter(|d| d.code == code).map(|d| d.message).collect()
}

#[test]
fn s037_domain_mismatch() {
    let src = format!("{D}{R}property p: Unit -> B\n  sub r\n");
    let m = msgs(&src, S037);
    assert_eq!(m.len(), 1, "{m:?}");
    assert!(m[0].contains("domain") && m[0].contains("`Unit`") && m[0].contains("`A`") && !m[0].contains("range"), "{}", m[0]);
    assert!(m[0].contains("`p`") && m[0].contains("`r`"), "{}", m[0]);
}
#[test]
fn s037_range_mismatch() {
    let m = msgs(&format!("{D}{R}property p: A -> Unit\n  sub r\n"), S037);
    assert_eq!(m.len(), 1, "{m:?}");
    assert!(m[0].contains("range") && !m[0].contains("domain"), "{}", m[0]);
}
#[test]
fn s037_both_sides_one_error() {
    let m = msgs(&format!("{D}{R}property p: Unit -> Unit\n  sub r\n"), S037);
    assert_eq!(m.len(), 1, "{m:?}");
    assert!(m[0].contains("domain") && m[0].contains("range"), "{}", m[0]);
}
#[test]
fn s037_narrowing_and_equal_ok() {
    for head in ["A2 -> B2", "A -> B", "any A2 -> one B"] {
        assert_eq!(count(&format!("{D}{SUBS}{R}property p: {head}\n  sub r\n"), S037), 0, "{head}");
    }
}
#[test]
fn s037_widening_rejected() {
    assert_eq!(count(&format!("{D}{SUBS}property r: A2 -> B2\nproperty p: A -> B\n  sub r\n"), S037), 1);
    assert_eq!(count(&format!("{D}{R}property p: (A or Unit) -> B\n  sub r\n"), S037), 1);
    // No side on `p` against a typed parent side: wider.
    assert_eq!(count(&format!("{D}{R}property p\n  sub r\n"), S037), 1);
    // No side on the parent: anything fits.
    assert_eq!(count(&format!("{D}property r\nproperty p: Unit -> Unit\n  sub r\n"), S037), 0);
}
#[test]
fn s037_datatype_range() {
    let r = "property r: A -> date\n";
    assert_eq!(count(&format!("{D}{r}property p: A -> date\n  sub r\n"), S037), 0);
    assert_eq!(count(&format!("{D}{r}property p: A -> string\n  sub r\n"), S037), 1);
    assert_eq!(count(&format!("{D}{r}property p: A -> B\n  sub r\n"), S037), 1);
}
#[test]
fn s037_reified_parent_matching_sub_ok() {
    // The old S037 fire case: `p` inherits `q`, nothing to report.
    assert_eq!(count(&format!("{D}{R_REQ}property p: A -> B\n  sub r\n"), S037), 0);
}
#[test]
fn s037_reified_child_checked() {
    assert_eq!(count(&format!("{D}{R}property p: Unit -> B\n  has z: optional string\n  sub r\n"), S037), 1);
}
#[test]
fn s037_concept_field() {
    // The field's domain is its concept.
    assert_eq!(count(&format!("{D}{R}concept C:\n  has p: B\n    sub r\n"), S037), 1);
    assert_eq!(count(&format!("{D}{R}concept A3:\n  sub A\n  has p: B\n    sub r\n"), S037), 0);
}
#[test]
fn s037_annotation_body_skipped() {
    assert_eq!(count(&format!("{D}{R_REQ}property p: A -> B\n  has z: optional string\n    sub r\n"), S037), 0);
}
#[test]
fn s037_unresolved_parent_or_type_silent() {
    assert_eq!(count(&format!("{D}property p: A -> B\n  sub nope\n"), S037), 0);
    assert_eq!(count(&format!("{D}{R}property p: Nope -> B\n  sub r\n"), S037), 0);
}
#[test]
fn s037_across_files() {
    let lib = parse("concept A\nconcept B\nproperty r: A -> B\n  has q: one string\n");
    for sub in ["r", "lib.r"] {
        for (head, want) in [("lib.A -> lib.B", 0), ("lib.B -> lib.B", 1)] {
            let main = parse(&format!("property p: {head}\n  sub {sub}\n"));
            let mut index = SymbolIndex::default();
            index.add_file("lib.dlf", &lib);
            index.add_file("main.dlf", &main);
            let n = analyze_with_index(&main, index).diagnostics.into_iter().filter(|d| d.code == S037).count();
            assert_eq!(n, want, "sub {sub}, {head}");
        }
    }
}
#[test]
fn s038_plain_sub_edge_missing_inherited_required() {
    let base = format!("{D}{R_REQ}property p: A -> B\n  sub r\nfact y a B\nfact x a A\n");
    let bad = format!("{base}  p y\n");
    assert_eq!(count(&bad, DiagnosticCode::EDGE_ANNOTATION), 1);
    assert_eq!(count(&bad, S037), 0);
    let ok = format!("{base}  p y [q \"v\"]\n");
    assert_eq!(count(&ok, DiagnosticCode::EDGE_ANNOTATION), 0, "{:?}", msgs(&ok, DiagnosticCode::EDGE_ANNOTATION));
}
#[test]
fn s038_inverse_partner_annotations_not_demanded_on_edges() {
    // Fact edges follow `sub` only: `p`'s edge does not carry partner `r`'s `q`.
    let src = format!("{D}{R_REQ}property p: B -> A\n  inverse of r\nfact x a A\nfact y a B\n  p x\n");
    assert_eq!(count(&src, DiagnosticCode::EDGE_ANNOTATION), 0, "{:?}", msgs(&src, DiagnosticCode::EDGE_ANNOTATION));
}
#[test]
fn s037_example_raises_only_s037() {
    let src = include_str!("../../examples/semantic-errors/s037-sub-domain-range/model.dlf");
    let errors: Vec<_> = analyze(parse(src)).diagnostics.into_iter().filter(|d| d.severity == Severity::Error).collect();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].code, S037);
    assert!(errors[0].message.contains("`engages`") && errors[0].message.contains("employs"), "{}", errors[0].message);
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
    assert_eq!(d.iter().filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE && d.message.contains("Ghost")).count(), 1, "{d:?}");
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
