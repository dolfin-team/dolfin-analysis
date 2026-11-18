//! S045 / S046 / S047 / S048: comparisons with `now()` that never hold, whose type
//! is unknown, or that are not enforced (non-literal `has` bounds).
use dolfin_analysis::{analyze, DiagnosticCode};

fn codes(src: &str) -> Vec<DiagnosticCode> {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    analyze(parsed.ontology.unwrap()).diagnostics.into_iter().map(|d| d.code).collect()
}

fn has(src: &str, c: DiagnosticCode) -> bool {
    codes(src).contains(&c)
}

#[test]
fn s045_on_int_string_duration_enum() {
    for ty in ["int", "string", "duration", "Color"] {
        let src = format!("concept Color:\n  one of:\n    red\n\nconcept T:\n  has x: one {ty}\n  check\n    [ x [ <= now() ]]\n");
        assert!(has(&src, DiagnosticCode::NOW_INCOMPARABLE), "{ty}: {:?}", codes(&src));
    }
    assert!(has("concept T:\n  has n: one int [ <= now() ]\n", DiagnosticCode::NOW_INCOMPARABLE));
    assert!(has("concept T:\n  has x: one string\n  check\n    [ now() < 3 ]\n", DiagnosticCode::NOW_INCOMPARABLE));
    assert!(has("concept T:\n  has x: one int\n  check\n    [ now() < $x ]\n", DiagnosticCode::NOW_INCOMPARABLE));
    // the focus node itself is a concept
    assert!(has("concept T:\n  has x: one int\n  check\n    [ <= now() ]\n", DiagnosticCode::NOW_INCOMPARABLE));
}

#[test]
fn s045_ambiguous_name() {
    let base = "concept A:\n  has d: one date\n\nconcept B:\n  has d: one int\n\n";
    let other = format!("{base}concept C:\n  has e: one date\n  check\n    [ d [ <= now() ]]\n");
    assert!(has(&other, DiagnosticCode::NOW_INCOMPARABLE), "{:?}", codes(&other));
    let own = format!("{base}concept D:\n  has d: one date\n  check\n    [ d [ <= now() ]]\n");
    let c = codes(&own);
    assert!(!c.contains(&DiagnosticCode::NOW_INCOMPARABLE) && !c.contains(&DiagnosticCode::NOW_TYPE_UNKNOWN), "{c:?}");
}

#[test]
fn s046_unknown_type() {
    let c = codes("concept T:\n  has x: one date\n  check\n    [ ghost [ <= now() ]]\n");
    assert!(c.contains(&DiagnosticCode::NOW_TYPE_UNKNOWN), "{c:?}");
    assert!(!c.contains(&DiagnosticCode::NOW_INCOMPARABLE), "{c:?}");
}

/// Not enforced: a non-literal bound on a `list of` field. Reified lines are enforced now.
#[test]
fn s047_bound_not_enforced() {
    assert!(has("concept T:\n  has at: list of date_time [ <= now() ]\n", DiagnosticCode::NOW_BOUND_NOT_ENFORCED));
    assert!(has("concept T:\n  has x: list of float [ <= $y ]\n  has y: float\n", DiagnosticCode::NOW_BOUND_NOT_ENFORCED));
    let reified = "concept A\nconcept B\nproperty p: A -> B\n  has at: one date_time [ <= now() ]\n";
    assert!(!has(reified, DiagnosticCode::NOW_BOUND_NOT_ENFORCED), "{:?}", codes(reified));
    assert!(!has("concept T:\n  has at: one date_time [ <= now() ]\n", DiagnosticCode::NOW_BOUND_NOT_ENFORCED));
    // an int on a reified line is still S045
    assert!(has("concept A\nconcept B\nproperty p: A -> B\n  has n: one int [ <= now() ]\n", DiagnosticCode::NOW_INCOMPARABLE));
}

/// `[ != $y ]` is not enforced (S048); `[ = $y ]` is a derived field, not a bound.
#[test]
fn s048_unsupported_operator() {
    let c = codes("concept T:\n  has y: float\n  has x: float [ != $y ]\n");
    assert!(c.contains(&DiagnosticCode::NOW_BOUND_UNSUPPORTED_OPERATOR), "{c:?}");
    assert!(!c.contains(&DiagnosticCode::NOW_BOUND_NOT_ENFORCED), "{c:?}");
    for src in [
        "concept T:\n  has y: float\n  has x: float [ = $y ]\n",
        "concept T:\n  has x: float [ != 3 ]\n",
        "concept T:\n  has y: float\n  has x: float [ >= $y ]\n",
    ] {
        let c = codes(src);
        assert!(
            !c.contains(&DiagnosticCode::NOW_BOUND_UNSUPPORTED_OPERATOR) && !c.contains(&DiagnosticCode::NOW_BOUND_NOT_ENFORCED),
            "{src}: {c:?}"
        );
    }
}

/// S045 is about `now()` only: `$g` bounds on an incomparable type never get it.
#[test]
fn s045_only_for_now_operand() {
    assert!(!has("concept T:\n  has y: one string\n  has x: one string [ >= $y ]\n", DiagnosticCode::NOW_INCOMPARABLE));
}

#[test]
fn s045_not_on_temporal_or_years() {
    let src = "concept P:\n  has birthdate: one date\n  has age: duration [ = now() - $birthdate ]\n  has d: one date\n  has t: one time\n  has s: one date_time [ <= now() ]\n  check\n    [ d [ <= now() ], t [ <= now() ], s [ <= now() ], age [ >= duration(18y) ], now() < time(10:00PM), now() <= $d ]\n";
    let c = codes(src);
    for code in [DiagnosticCode::NOW_INCOMPARABLE, DiagnosticCode::NOW_TYPE_UNKNOWN, DiagnosticCode::NOW_BOUND_NOT_ENFORCED] {
        assert!(!c.contains(&code), "{c:?}");
    }
}

#[test]
fn rule_match_now_typed_as_conditions() {
    let rule = |ty: &str, m: &str| {
        format!("concept T:\n  has x: one {ty}\nconcept U\n\nrule r:\n  match:\n    ?t x {m}\n  then:\n    ?t a U\n")
    };
    for m in ["[ <= now() ]", "[ ?v <= now() ]"] {
        assert!(has(&rule("int", m), DiagnosticCode::NOW_INCOMPARABLE), "{m}");
        for ty in ["date", "time", "date_time"] {
            let c = codes(&rule(ty, m));
            assert!(!c.contains(&DiagnosticCode::NOW_INCOMPARABLE) && !c.contains(&DiagnosticCode::NOW_TYPE_UNKNOWN), "{ty} {m}: {c:?}");
        }
    }
    let ghost = "concept U\n\nrule r:\n  match:\n    ?t ghost [ <= now() ]\n  then:\n    ?t a U\n";
    assert!(has(ghost, DiagnosticCode::NOW_TYPE_UNKNOWN), "{:?}", codes(ghost));
}

#[test]
fn s047_parenthesized_form() {
    let n = || DiagnosticCode::NOW_BOUND_NOT_ENFORCED;
    assert!(!has("concept T:\n  has at: list of (date_time [ <= now() ])\n", n()));
    assert!(!has("concept T:\n  has x: list of (float [ <= $y ])\n  has y: float\n", n()));
    assert!(has("concept T:\n  has at: list of date_time [ <= now() ]\n", n()));
    assert!(has("concept T:\n  has y: float\n  has x: list of (float [ != $y ])\n", DiagnosticCode::NOW_BOUND_UNSUPPORTED_OPERATOR));
    assert!(has("concept T:\n  has n: list of (int [ <= now() ])\n", DiagnosticCode::NOW_INCOMPARABLE));
}

#[test]
fn s047_fix_once_per_line() {
    let src = "concept T:\n  has from: one date_time\n  has at: list of date_time [ >= $from, <= now() ]\n";
    let parsed = rowl::parser::parse_ontology(src);
    let ds: Vec<_> = analyze(parsed.ontology.unwrap()).diagnostics.into_iter()
        .filter(|d| d.code == DiagnosticCode::NOW_BOUND_NOT_ENFORCED).collect();
    assert_eq!(ds.len(), 2);
    let fixes: Vec<_> = ds.iter().filter_map(|d| d.fix.as_ref()).collect();
    assert_eq!(fixes.len(), 1);
    let e = &fixes[0].edits;
    assert_eq!(e.len(), 2);
    assert_eq!((e[0].replacement.as_str(), e[1].replacement.as_str()), ("(", ")"));
    // `(` at the start of date_time, `)` right after the closing `]`
    assert_eq!(e[0].span.start.offset, src.find("date_time [ >=").unwrap());
    assert_eq!(e[1].span.start.offset, src.rfind(']').unwrap() + 1);
}

#[test]
fn s047_help_and_fix_use_source_keyword() {
    // `date_time` and `float` fail before the fix (DateTime / Float).
    // `mass` goes through the Quantity path, where Debug already matched name().
    for (src, ty) in [
        ("concept Log:\n  has at: list of date_time [ <= now() ]\n", "date_time"),
        ("concept T:\n  has x: list of float [ <= $y ]\n  has y: float\n", "float"),
        ("concept T:\n  has x: list of mass [ <= $y ]\n  has y: mass\n", "mass"),
    ] {
        let parsed = rowl::parser::parse_ontology(src);
        let d = analyze(parsed.ontology.unwrap())
            .diagnostics
            .into_iter()
            .find(|d| d.code == DiagnosticCode::NOW_BOUND_NOT_ENFORCED)
            .expect(src);
        let want = format!("`list of ({ty} [ … ])`");
        let help = d.help.clone().unwrap();
        let label = d.fix.as_ref().unwrap().description.clone();
        assert_eq!(help, format!("write {want} to bound each element"));
        assert_eq!(label, format!("Bound each element: {want}"));
        assert!(!help.contains("DateTime") && !label.contains("DateTime"));
    }
}
