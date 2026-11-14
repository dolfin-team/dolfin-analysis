//! `with p: OP v` comparison fillers (todo 911a): S004 when `p` has no
//! comparable literal values, S008 on a dimension mismatch, S043 (info) when
//! OWL cannot express the comparison.
use dolfin_analysis::{analyze, DiagnosticCode};

const BASE: &str = "concept Person:\n  has age: int\nconcept Dog:\n  has weight: mass\n  has owner: Person\n";

fn diags(extra: &str) -> Vec<(DiagnosticCode, String)> {
    let parsed = rowl::parser::parse_ontology(&format!("{BASE}{extra}"));
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    analyze(parsed.ontology.unwrap()).diagnostics.into_iter().map(|d| (d.code, d.message)).collect()
}

fn has(d: &[(DiagnosticCode, String)], code: DiagnosticCode, text: &str) -> bool {
    d.iter().any(|(c, m)| *c == code && m.contains(text))
}

#[test]
fn compare_dimension_mismatch_is_s008() {
    let d = diags("concept O:\n  equivalent to Dog with weight: > quantity(3 m)\n");
    assert!(has(&d, DiagnosticCode::DIMENSION_MISMATCH, "weight"), "{d:?}");
    let d = diags("concept O:\n  sub Dog with weight: > 3\n");
    assert!(has(&d, DiagnosticCode::DIMENSION_MISMATCH, "a bare number"), "{d:?}");
}

#[test]
fn compare_on_object_property_is_s004() {
    let d = diags("concept O:\n  equivalent to Dog with owner: > 3\n");
    assert!(has(&d, DiagnosticCode::UNKNOWN_PROPERTY, "`owner` is an object property"), "{d:?}");
    let d = diags("concept O:\n  sub Person with ^age: > 3\n");
    assert!(has(&d, DiagnosticCode::UNKNOWN_PROPERTY, "an inverse has no literal value"), "{d:?}");
}

#[test]
fn compare_unknown_property_is_s004() {
    let d = diags("concept O:\n  sub Dog with ghost: > 3\n");
    assert!(d.iter().any(|(c, _)| *c == DiagnosticCode::UNKNOWN_PROPERTY), "{d:?}");
}

#[test]
fn compare_date_on_int_property_is_s004() {
    let d = diags("concept O:\n  sub Person with age: > date(2020-01-01)\n");
    assert!(has(&d, DiagnosticCode::UNKNOWN_PROPERTY, "`age` is int, cannot compare with a date"), "{d:?}");
    let d = diags("concept O:\n  sub Person with age: > quantity(3 kg)\n");
    assert!(has(&d, DiagnosticCode::UNKNOWN_PROPERTY, "cannot compare with a quantity"), "{d:?}");
    // int widens to float, and fits int
    assert!(diags("concept O:\n  sub Person with age: > 18\n").is_empty());
}

#[test]
fn s043_on_quantity_compare_and_not_equal() {
    let eq = diags("concept O:\n  equivalent to Dog with weight: > quantity(40 kg)\n");
    assert!(has(&eq, DiagnosticCode::OWL_COMPARISON_DROPPED, "written as `rdfs:subClassOf`"), "{eq:?}");
    assert_eq!(eq.len(), 1, "40 kg fits mass: {eq:?}");
    let sub = diags("concept O:\n  sub Dog with weight: > quantity(40kg)\n");
    assert!(has(&sub, DiagnosticCode::OWL_COMPARISON_DROPPED, "not expressible in OWL"), "{sub:?}");
    assert!(!has(&sub, DiagnosticCode::OWL_COMPARISON_DROPPED, "rdfs:subClassOf"), "{sub:?}");
    let ne = diags("concept O:\n  sub Person with age: != 3\n");
    assert!(has(&ne, DiagnosticCode::OWL_COMPARISON_DROPPED, ""), "{ne:?}");
    let d = diags("concept O:\n  equivalent to Person with age: > 18\n");
    assert!(d.is_empty(), "{d:?}");
}
