//! Aggregates in rule `match:` blocks: binding order of the result and the
//! aggregated variable (S006), and `then:` materialising the result.
use dolfin_analysis::analyze;

const SCHEMA: &str = "concept Owner:\n  has pet_count: int\nconcept BusyOwner:\n  sub Owner\nconcept Pet:\n  has owner: Owner\n  has weight: float\n";

fn diags(rule: &str) -> Vec<String> {
    let src = format!("{SCHEMA}{rule}");
    let parsed = rowl::parser::parse_ontology(&src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    analyze(parsed.ontology.unwrap())
        .diagnostics
        .iter()
        .filter(|d| d.severity == dolfin_analysis::Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect()
}

#[test]
fn result_used_after_and_in_then_is_fine() {
    let d = diags("rule busy_owner:\n  match:\n    ?owner a Owner\n    count ?pet as ?n\n      ?pet owner ?owner\n    ?n [ > 5 ]\n  then:\n    ?owner a BusyOwner\n    ?owner pet_count ?n\n");
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn every_kind_is_accepted() {
    for kind in ["count", "count distinct", "sum", "average", "min", "max"] {
        let d = diags(&format!("rule r:\n  match:\n    ?owner a Owner\n    {kind} ?w as ?total\n      ?pet owner ?owner\n      ?pet weight ?w\n    ?total [ > 5 ]\n  then:\n    ?owner a BusyOwner\n"));
        assert!(d.is_empty(), "{kind}: {d:?}");
    }
}

#[test]
fn result_used_before_its_line_is_an_error() {
    let d = diags("rule r:\n  match:\n    ?owner a Owner\n    ?n [ > 5 ]\n    count ?pet as ?n\n      ?pet owner ?owner\n  then:\n    ?owner a BusyOwner\n");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("S006") && d[0].contains("used before"), "{d:?}");
}

#[test]
fn result_used_inside_its_block_is_an_error() {
    let d = diags("rule r:\n  match:\n    ?owner a Owner\n    count ?pet as ?n\n      ?pet owner ?owner\n      ?n [ > 5 ]\n  then:\n    ?owner a BusyOwner\n");
    assert!(d.iter().any(|m| m.contains("used before")), "{d:?}");
}

#[test]
fn aggregated_variable_must_be_bound_in_the_block() {
    let d = diags("rule r:\n  match:\n    ?owner a Owner\n    ?pet owner ?owner\n    count ?pet as ?n\n      ?owner a BusyOwner\n  then:\n    ?owner pet_count ?n\n");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("not bound inside its aggregate block"), "{d:?}");
}

#[test]
fn inner_only_variable_is_unbound_in_then() {
    let d = diags("rule r:\n  match:\n    ?owner a Owner\n    count ?pet as ?n\n      ?pet owner ?owner\n  then:\n    ?pet a BusyOwner\n");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("unbound variable `?pet`"), "{d:?}");
}

/// S020: the aggregates the N3 output (retox, Agrafe SPARQL) cannot run.
fn n3_warnings(rule: &str) -> Vec<String> {
    let parsed = rowl::parser::parse_ontology(&format!("{SCHEMA}{rule}"));
    analyze(parsed.ontology.unwrap())
        .diagnostics
        .iter()
        .filter(|d| d.code == dolfin_diagnostic::DiagnosticCode::N3_NOT_EMITTED)
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn aggregates_without_an_n3_encoding_warn() {
    let rule = |kind: &str| format!("rule r:\n  match:\n    ?owner a Owner\n    {kind}\n  then:\n    ?owner a BusyOwner\n");
    // A count of the block's only local variable is N3 (`log:collectAllIn`).
    assert!(n3_warnings(&rule("count ?pet as ?n\n      ?pet owner ?owner")).is_empty());
    assert!(n3_warnings(&rule("count distinct ?pet as ?n\n      ?pet owner ?owner\n      ?pet weight ?w")).is_empty());
    // `?w` local too: SPARQL counts a pet once per weight.
    let w = n3_warnings(&rule("count ?pet as ?n\n      ?pet owner ?owner\n      ?pet weight ?w"));
    assert!(w.len() == 1 && w[0].contains("runs as SHACL-AF only"), "{w:?}");
    // sum / min / max / average fold per row in both SPARQL and N3: emitted.
    for kind in ["sum", "min", "max", "average"] {
        let w = n3_warnings(&rule(&format!("{kind} ?w as ?t\n      ?pet owner ?owner\n      ?pet weight ?w")));
        assert!(w.is_empty(), "{kind}: {w:?}");
    }
}

/// S020 for `?v [ … ]` lines: the ones irukame cannot write as N3
/// (`dolfin_analysis::filter_n3_encodable`, shared with the emission).
#[test]
fn filter_conditions_without_an_n3_encoding_warn() {
    let rule = |m: &str| format!("rule r:\n  match:\n    {m}\n  then:\n    ?o a BusyOwner\n");
    // Bound variable, comparison: N3.
    assert!(n3_warnings(&rule("?pet weight ?w\n    ?w [ > 5 ]")).is_empty());
    // Count result, comparison: N3.
    assert!(n3_warnings(&rule("?o a Owner\n    count ?pet as ?n\n      ?pet owner ?o\n    ?n [ < 2 ]")).is_empty());
    // Not a comparison: one warning, no "SPARQL" (Agrafe SPARQL runs every filter).
    let w = n3_warnings(&rule("?pet owner ?o\n    ?o [ a Owner ]"));
    assert!(w.len() == 1 && w[0].contains("runs as SHACL-AF only") && !w[0].contains("SPARQL"), "{w:?}");
    // A `?x > …` capture has no N3 form.
    assert_eq!(n3_warnings(&rule("?pet weight ?w\n    ?w [ ?x > 5 ]")).len(), 1);
    // Unbound right-hand side, plain or count result.
    assert_eq!(n3_warnings(&rule("?pet weight ?w\n    ?w [ > ?_b ]")).len(), 1);
    assert_eq!(n3_warnings(&rule("?o a Owner\n    count ?pet as ?n\n      ?pet owner ?o\n    ?n [ < ?_b ]")).len(), 1);
    // Quantifier body, inner-only variable.
    assert_eq!(n3_warnings(&rule("?o a Owner\n    none ?x:\n      ?x weight ?w2\n      ?w2 [ > 5 ]")).len(), 1);
    // `sum` (N3 even with a local variable), inner filter on an inner-only variable.
    assert_eq!(n3_warnings(&rule("?o a Owner\n    sum ?w as ?t\n      ?pet owner ?o\n      ?pet weight ?w\n      ?pet [ > 1 ]")).len(), 1);
    // `count` with a local variable: the aggregate's own warning plus the filter's.
    assert_eq!(n3_warnings(&rule("?o a Owner\n    count ?pet as ?n\n      ?pet owner ?o\n      ?pet weight ?w\n      ?pet [ > 1 ]")).len(), 2);
    // A filter on that count's result adds none: only the aggregate warns.
    assert_eq!(n3_warnings(&rule("?o a Owner\n    count ?pet as ?n\n      ?pet owner ?o\n      ?pet weight ?w\n    ?n [ < 2 ]")).len(), 1);
}

/// Same nested rules as irukame's `nested_rule_parent_filter_var_is_not_bound`:
/// a child reads its parents' plain lines only.
#[test]
fn filter_on_parent_bound_vars_in_nested_rule() {
    let nested = |parent: &str, child: &str| {
        format!("rule r:\n  match:\n    {parent}\n  then:\n    match:\n      {child}\n    then:\n      ?o a BusyOwner\n")
    };
    assert!(n3_warnings(&nested("?pet weight ?w", "?w [ < 65 ]")).is_empty());
    // Parent filter (warned itself) does not bind `?z` for the child.
    assert_eq!(n3_warnings(&nested("?o a Owner\n    ?z [ > 1 ]", "?z [ < 65 ]")).len(), 2);
    // Parent quantifier does not bind `?b` for the child.
    assert_eq!(n3_warnings(&nested("?o a Owner\n    none ?x:\n      ?x weight ?b", "?b [ > 1 ]")).len(), 1);
}
