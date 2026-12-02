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

// ── S006 for an arithmetic object (`total ?n + 1`) ───────────────────────

const COUNTER: &str = "concept Counter:\n  has step: int\n  has total: int\n";

#[test]
fn arithmetic_object_unbound_var_emits_s006() {
    let src = format!("{COUNTER}\nquery q:\n  ?c a Counter\n    total ?n + 1\n");
    let d = unbound(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("?n") && d[0].message.contains("query `q`"), "{}", d[0].message);
    let start = src.find("total ?n").unwrap();
    let end = start + src[start..].find('\n').unwrap();
    let at = d[0].span.as_ref().expect("span").start.offset;
    assert!(at >= start && at <= end, "span at {at} not on the total line ({start}..{end})");
}

#[test]
fn arithmetic_object_bound_var_is_clean() {
    let d = unbound(&format!("{COUNTER}\nquery q:\n  ?c a Counter\n    step ?n\n    total ?n + 1\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn arithmetic_object_in_inverse_unbound_emits_s006() {
    let d = unbound(&format!("{COUNTER}\nquery q:\n  ?c a Counter\n  is total of ?m + 1\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("?m"), "{}", d[0].message);
}

/// Comparison operands are not checked in queries (`comparisons: false`).
#[test]
fn comparison_only_var_in_query_not_flagged() {
    let d = unbound(&format!("{COUNTER}\nquery q:\n  ?c a Counter\n    total [ > ?k ]\n"));
    assert!(d.is_empty(), "{d:?}");
}

// ── `?m = <expr>` clauses ────────────────────────────────────────────────

const ORDER: &str = "concept Order:\n  has price: float\n  has cost: float\n  has gross: mass\n  has tare: mass\n";

fn bind_query(lines: &str) -> String {
    format!("{ORDER}query q:\n{lines}  return\n    ?m\n")
}

#[test]
fn query_bind_unbound_operand() {
    let d = unbound(&bind_query("  ?o price ?p\n  ?m = ?p - ?c\n  ?o cost ?c\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`?c`") && d[0].message.contains("query `q`"), "{}", d[0].message);
}

#[test]
fn query_bind_rebinding() {
    let d = unbound(&bind_query("  ?o price ?p\n  ?o cost ?m\n  ?m = ?p - 1\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("cannot rebind"), "{}", d[0].message);
}

#[test]
fn query_bind_ok() {
    let d = unbound(&bind_query("  ?o price ?p\n  ?o cost ?c\n  ?m = ?p - ?c\n  ?m > 0\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn query_bind_quantity_s020() {
    let file = parse(&bind_query("  ?o gross ?g\n  ?o tare ?t\n  ?m = ?g - ?t\n"));
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    let d: Vec<_> =
        validate(&file, &index, &resolved).into_iter().filter(|d| d.code == DiagnosticCode::N3_NOT_EMITTED).collect();
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains(dolfin_query::QUANTITY_ARITH), "{}", d[0].message);
}

#[test]
fn arith_object_query_range_mismatch() {
    let q = |line: &str| {
        let src = format!("{COUNTER}\nquery q:\n  ?c a Counter\n    step ?n\n    {line}\n");
        with_code(&src, DiagnosticCode::DIMENSION_MISMATCH)
    };
    assert_eq!(q("total ?n / 2").len(), 1, "{:?}", q("total ?n / 2"));
    assert!(q("total ?n + 1").is_empty(), "{:?}", q("total ?n + 1"));
    assert!(q("total 2.5").is_empty(), "{:?}", q("total 2.5"));
}

// ── `return` expression columns (`margin ?p - ?c`) ───────────────────────

#[test]
fn return_arith_unbound_operand() {
    let d = unbound(&format!("{ORDER}query q:\n  ?o price ?p\n  return\n    ?o\n    margin ?p - ?c\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`?c`") && d[0].message.contains("query `q`"), "{}", d[0].message);
}

#[test]
fn return_arith_ok() {
    let d = unbound(&format!("{ORDER}query q:\n  ?o price ?p\n  ?o cost ?c\n  return\n    ?o\n    margin ?p - ?c\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn return_arith_clash_diag() {
    let d = unbound(&format!(
        "{ORDER}query q:\n  ?o price ?p\n  ?o cost ?c\n  ?o price ?price\n  return\n    price ?p - ?c\n"
    ));
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].message, dolfin_query::return_::ReturnClash::BodyBound { name: "?price".into() }.to_string());
}

#[test]
fn return_arith_quantity_s020() {
    let file = parse(&format!("{ORDER}query q:\n  ?o gross ?g\n  ?o tare ?t\n  return\n    ?o\n    margin ?g - ?t\n"));
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    let d: Vec<_> =
        validate(&file, &index, &resolved).into_iter().filter(|d| d.code == DiagnosticCode::N3_NOT_EMITTED).collect();
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains(dolfin_query::QUANTITY_ARITH), "{}", d[0].message);
}
