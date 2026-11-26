use super::*;

// ── S008 in queries (warning) ────────────────────────────────────────────

const MASS_ANIMAL: &str = "\
concept Mass
concept Animal:
  has weight: unit.Mass
  has friend: Animal
";

fn query_dimension_diags(query: &str) -> Vec<Diagnostic> {
    dimension_diags(&format!("{MASS_ANIMAL}{query}"))
}

#[test]
fn query_mismatched_quantity_warns() {
    let src = format!("{MASS_ANIMAL}query heavy:\n  ?dog a Animal\n    weight [ > quantity(40 m) ]\n");
    let diags = dimension_diags(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].severity, dolfin_diagnostic::Severity::Warning);
    assert_eq!(
        diags[0].message,
        "dimension mismatch: `weight` is a Mass but is compared with a Length quantity, this query matches nothing"
    );
    let span = diags[0].span.as_ref().expect("span");
    assert!(src[span.start.offset..span.end.offset].contains("quantity(40 m)"));
}

#[test]
fn query_compatible_quantity_no_warning() {
    for unit in ["kg", "lb"] {
        let q = format!("query heavy:\n  ?dog a Animal\n    weight [ > quantity(40 {unit}) ]\n");
        assert!(query_dimension_diags(&q).is_empty(), "{unit}");
    }
}

#[test]
fn query_bound_comparison_still_checked() {
    let q = "query heavy:\n  ?dog a Animal\n    weight [ ?w > quantity(40 m) ]\n";
    assert_eq!(query_dimension_diags(q).len(), 1);
}

#[test]
fn query_untyped_float_property_not_checked() {
    let src = "\
concept Animal:
  has weight: optional float
query heavy:
  ?dog a Animal
    weight [ > quantity(40 m) ]
";
    assert!(dimension_diags(src).is_empty());
}

#[test]
fn query_nested_and_existence_blocks_checked() {
    let nested = "query q:\n  ?dog a Animal\n    friend [ weight [ > quantity(40 m) ] ]\n";
    assert_eq!(query_dimension_diags(nested).len(), 1, "nested");
    let some = "query q:\n  ?dog a Animal\n  some:\n    ?dog weight [ > quantity(40 m) ]\n";
    assert_eq!(query_dimension_diags(some).len(), 1, "some:");
}

#[test]
fn query_malformed_quantity_no_s008() {
    let q = "query q:\n  ?dog a Animal\n    weight [ > quantity(40 bogusunit) ]\n";
    assert!(query_dimension_diags(q).is_empty());
}

#[test]
fn fact_dimension_mismatch_stays_error() {
    let diags = dimension_diags(&format!("{MASS_ANIMAL}fact rex a Animal\n  weight quantity(3 m)\n"));
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].severity, dolfin_diagnostic::Severity::Error);
}
