use super::*;

// ── S006 unbound variable in `then` ──────────────────────────────────────

#[test]
fn unbound_bare_object_variable_in_then_emits_s006() {
    let src = "\
concept Animal
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
  then:
    ?x tag ?y
";
    let diags = unbound(src);
    assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
    assert!(diags[0].message.contains("?y"));
    assert!(diags[0].message.contains("rule `r`"));
}

#[test]
fn unbound_variable_inside_math_expression_in_then_emits_s006() {
    // `?y` appears only inside the math expression `?y + 1`.
    let src = "\
concept Animal
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
  then:
    ?x tag ?y + 1
";
    let diags = unbound(src);
    assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
    assert!(diags[0].message.contains("?y"));
}

#[test]
fn bound_variable_used_in_then_expression_is_clean() {
    // `?y` is bound by the match block, so `?y + 1` in `then` is fine.
    let src = "\
concept Animal
property value: Animal -> int
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
    ?x value ?y
  then:
    ?x tag ?y + 1
";
    let diags = unbound(src);
    assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
}

#[test]
fn unbound_subject_variable_in_then_emits_s006() {
    let src = "\
concept Animal
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
  then:
    ?z tag ?x
";
    let diags = unbound(src);
    assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
    assert!(diags[0].message.contains("?z"));
}

#[test]
fn variable_bound_by_match_constraint_comparison_is_clean() {
    // `?y` is introduced as a comparison binding in the match block.
    let src = "\
concept Animal
property value: Animal -> int
property tag: Animal -> int
rule r:
  match:
    ?x a Animal
    ?x value [ ?y >= 0 ]
  then:
    ?x tag ?y
";
    let diags = unbound(src);
    assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
}


// ── S006 comparison operand nothing binds (todo 1286) ────────────────────

const SMALLEST_HEAD: &str = "\
concept LengthHolder
concept Smallest
concept Longest
property value: LengthHolder -> int
";

const SMALLEST_MATCH: &str = "\
rule smallest:
  match:
    ?one a LengthHolder
    ?one value ?val1
    ?two a LengthHolder
    ?two value [=?val2, > ?val1]
    ?three a LengthHolder
    ?three value [>?val2]
";

const SMALLEST_THEN: &str = "  then:
    ?one a Smallest
    ?three a Longest
";

#[test]
fn comparison_reading_never_bound_variable_emits_s006() {
    let src = format!("{SMALLEST_HEAD}{SMALLEST_MATCH}{SMALLEST_THEN}");
    let diags = unbound(&src);
    assert_eq!(diags.len(), 1, "expected one S006 (deduped), got: {:?}", diags);
    assert!(diags[0].message.contains("?val2"), "{}", diags[0].message);
    assert!(diags[0].message.contains("rule `smallest`"), "{}", diags[0].message);
    let start = src.find("?two value").unwrap();
    let end = start + src[start..].find('\n').unwrap();
    let at = diags[0].span.as_ref().expect("span").start.offset;
    assert!(at >= start && at <= end, "span at {at} not on the ?two line ({start}..{end})");
}

#[test]
fn comparison_variable_bound_elsewhere_is_clean() {
    // ?val2 is bound AFTER the lines that read it: order must not matter.
    let src = format!("{SMALLEST_HEAD}{SMALLEST_MATCH}    ?four a LengthHolder\n    ?four value ?val2\n{SMALLEST_THEN}");
    let diags = unbound(&src);
    assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
}

#[test]
fn comparison_read_bound_by_parent_rule_is_clean() {
    let src = format!(
        "{SMALLEST_HEAD}rule r:\n  match:\n    ?a a LengthHolder\n    ?a value ?v\n  then:\n    match:\n      ?b value [ > ?v ]\n    then:\n      ?b a Longest\n"
    );
    let diags = unbound(&src);
    assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
}

const PET_HEAD: &str = "\
concept Owner
concept Pet
concept BusyOwner
property owner: Pet -> Owner
property weight: Pet -> int
property limit: Pet -> int
";

#[test]
fn aggregate_inner_comparison_reading_inner_variable_is_clean() {
    let src = format!(
        "{PET_HEAD}rule r:\n  match:\n    ?o a Owner\n    sum ?w as ?t\n      ?pet owner ?o\n      ?pet weight ?w\n      ?pet limit [ > ?w ]\n    ?t [ > 5 ]\n  then:\n    ?o a BusyOwner\n"
    );
    let diags = unbound(&src);
    assert!(diags.is_empty(), "unexpected S006: {:?}", diags);
}

#[test]
fn aggregate_inner_comparison_reading_unbound_variable_emits_s006() {
    let src = format!(
        "{PET_HEAD}rule r:\n  match:\n    ?o a Owner\n    sum ?w as ?t\n      ?pet owner ?o\n      ?pet weight ?w\n      ?pet limit [ > ?z ]\n    ?t [ > 5 ]\n  then:\n    ?o a BusyOwner\n"
    );
    let diags = unbound(&src);
    assert_eq!(diags.len(), 1, "expected one S006, got: {:?}", diags);
    assert!(diags[0].message.contains("?z"), "{}", diags[0].message);
}

// ── S031 rule restating an axiom (UX-10) ─────────────────────────────────

const LINKSYM: &str = "rule linksym:\n  match:\n    ?a link ?b\n  then:\n    ?b link ?a\n";

fn s031(src: &str, reasoning: Option<rowl::ReasoningSet>) -> Vec<Diagnostic> {
    with_reasoning(src, reasoning).into_iter().filter(|d| d.code == DiagnosticCode::RULE_RESTATES_AXIOM).collect()
}

/// `src` with the fix of `d` applied.
fn apply_fix(src: &str, d: &Diagnostic) -> String {
    let fix = d.fix.as_ref().expect("fix");
    let [e] = &fix.edits[..] else { panic!("one edit") };
    format!("{}{}{}", &src[..e.span.start.offset], e.replacement, &src[e.span.end.offset..])
}

#[test]
fn symmetric_rule_is_redundant_and_fix_deletes_it() {
    let src = format!("{TRUC}\n{LINKSYM}\nfact x a Truc\n  link tete\n");
    let d = s031(&src, None);
    let [w] = &d[..] else { panic!("{d:?}") };
    assert_eq!(w.severity, dolfin_diagnostic::Severity::Warning);
    assert_eq!(w.message, "rule `linksym` is redundant: `link` is declared symmetric");
    assert_eq!(apply_fix(&src, w), format!("{TRUC}\nfact x a Truc\n  link tete\n"));
    // Explicit `owl` too; renamed variables still match.
    let owl = Some(rowl::ReasoningSet { rdfs: true, owl: true });
    let renamed = format!("{TRUC}rule r:\n  match:\n    ?x link ?y\n  then:\n    ?y link ?x\n");
    assert_eq!(s031(&renamed, owl).len(), 1);
    // At end of file without a trailing newline, the fix stays in bounds.
    let eof = format!("{TRUC}{}", LINKSYM.trim_end());
    assert_eq!(apply_fix(&eof, &s031(&eof, None)[0]), TRUC);
}

#[test]
fn rule_with_extra_condition_or_head_is_not_redundant() {
    let extra_match = format!("{TRUC}rule r:\n  match:\n    ?a link ?b\n    ?b a Truc\n  then:\n    ?b link ?a\n");
    assert!(s031(&extra_match, None).is_empty());
    let extra_head = format!("{TRUC}rule r:\n  match:\n    ?a link ?b\n  then:\n    ?b link ?a\n    ?a link ?a\n");
    assert!(s031(&extra_head, None).is_empty());
    let same_dir = format!("{TRUC}rule r:\n  match:\n    ?a link ?b\n  then:\n    ?a link ?b\n");
    assert!(s031(&same_dir, None).is_empty());
    let constant = format!("{TRUC}rule r:\n  match:\n    ?a link tete\n  then:\n    tete link ?a\n");
    assert!(s031(&constant, None).is_empty());
    // Not symmetric: nothing to restate.
    let plain = "concept T:\n  has link: T\nrule r:\n  match:\n    ?a link ?b\n  then:\n    ?b link ?a\n";
    assert!(s031(plain, None).is_empty());
}

#[test]
fn transitive_rule_is_redundant_in_either_order() {
    let decl = "concept P:\n  has ancestor: P\n    transitive\n";
    for body in ["?a ancestor ?b\n    ?b ancestor ?c", "?y ancestor ?z\n    ?x ancestor ?y"] {
        let head = if body.starts_with("?a") { "?a ancestor ?c" } else { "?x ancestor ?z" };
        let src = format!("{decl}rule anc:\n  match:\n    {body}\n  then:\n    {head}\n");
        assert_eq!(
            s031(&src, None).iter().map(|d| d.message.as_str()).collect::<Vec<_>>(),
            ["rule `anc` is redundant: `ancestor` is declared transitive"],
            "{src}"
        );
    }
    // Head vars not lined up, or a degenerate chain.
    for (body, head) in [("?a ancestor ?b\n    ?b ancestor ?c", "?c ancestor ?a"), ("?a ancestor ?a\n    ?a ancestor ?c", "?a ancestor ?c")] {
        let src = format!("{decl}rule anc:\n  match:\n    {body}\n  then:\n    {head}\n");
        assert!(s031(&src, None).is_empty(), "{src}");
    }
}

#[test]
fn inverse_rule_is_redundant_either_side() {
    for (m, h) in [("parent", "child"), ("child", "parent")] {
        let src = format!("{PARENTS}rule inv:\n  match:\n    ?a {m} ?b\n  then:\n    ?b {h} ?a\n");
        let d = s031(&src, RDFS);
        assert_eq!(
            d.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(),
            [format!("rule `inv` is redundant: `{h}` is declared inverse of `{m}`")],
        );
        assert_eq!(d[0].severity, dolfin_diagnostic::Severity::Warning);
        assert!(d[0].fix.is_some());
    }
}

#[test]
fn owl_off_symmetric_rule_is_a_hint_without_fix() {
    let src = format!("{TRUC}{LINKSYM}");
    let d = s031(&src, RDFS);
    let [h] = &d[..] else { panic!("{d:?}") };
    assert_eq!(h.severity, dolfin_diagnostic::Severity::Hint);
    assert_eq!(h.message, "enable OWL reasoning instead of rule `linksym`: `link` is declared symmetric");
    assert!(h.fix.is_none());
    let none = Some(rowl::ReasoningSet { rdfs: false, owl: false });
    assert_eq!(s031(&src, none)[0].severity, dolfin_diagnostic::Severity::Hint);
}

// ── S006 for an arithmetic object in `match:` ────────────────────────────

const COUNTER_RULE_HEAD: &str = "concept Counter:\n  has step: int\n  has total: int\nconcept Flag\nrule bump:\n  match:\n    ?c a Counter\n";

#[test]
fn arithmetic_object_in_match_unbound_emits_s006() {
    let src = format!("{COUNTER_RULE_HEAD}    ?c total ?n + 1\n  then:\n    ?c a Flag\n");
    let diags = unbound(&src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("?n") && diags[0].message.contains("rule `bump`"), "{}", diags[0].message);
}

#[test]
fn arithmetic_object_in_match_bound_is_clean() {
    let src = format!("{COUNTER_RULE_HEAD}    ?c step ?n\n    ?c total ?n + 1\n  then:\n    ?c a Flag\n");
    assert!(unbound(&src).is_empty(), "{:?}", unbound(&src));
}

/// `COUNTER_RULE_HEAD` + `lines` + `then: ?c a Flag`.
fn counter_rule(lines: &str) -> String {
    format!("{COUNTER_RULE_HEAD}{lines}  then:\n    ?c a Flag\n")
}

#[test]
fn arithmetic_object_in_match_later_bound_emits_s006() {
    let d = unbound(&counter_rule("    ?c total ?n + 1\n    ?c step ?n\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("?n") && d[0].message.contains("earlier line"), "{}", d[0].message);
}

#[test]
fn arithmetic_object_in_match_same_line_bound_emits_s006() {
    let d = unbound(&counter_rule("    [ step ?n ] total ?n + 1\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("earlier line"), "{}", d[0].message);
}

const BOX_RULE_HEAD: &str = "concept Counter:\n  has step: int\n  has total: int\nconcept Flag\n\
concept Box:\n  has item: Counter\nrule bump:\n  match:\n    ?c a Counter\n";

fn box_rule(lines: &str) -> String {
    format!("{BOX_RULE_HEAD}{lines}  then:\n    ?c a Flag\n")
}

#[test]
fn arithmetic_object_in_block_same_block_emits_s006() {
    let d = unbound(&box_rule("    ?b item [ total ?n + 1, step ?n ]\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("earlier line"), "{}", d[0].message);
}

#[test]
fn arithmetic_object_in_block_earlier_line_clean() {
    let d = unbound(&box_rule("    ?c step ?n\n    ?b item [ total ?n + 1 ]\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn arithmetic_object_in_none_block_no_false_s006() {
    let d = unbound(&counter_rule("    none ?y [ a Counter ]:\n      ?y step ?n\n      ?y total ?n + 1\n"));
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn arithmetic_object_in_none_block_later_bound_emits_s006() {
    let d = unbound(&counter_rule("    none ?y [ a Counter ]:\n      ?y total ?n + 1\n    ?c step ?n\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("earlier line"), "{}", d[0].message);
}

#[test]
fn arithmetic_object_in_none_block_outer_earlier_clean() {
    let d = unbound(&counter_rule("    ?c step ?n\n    none ?y [ a Counter ]:\n      ?y total ?n + 1\n"));
    assert!(d.is_empty(), "{d:?}");
}

// ── S008 for an arithmetic object's value type ───────────────────────────

fn s008(src: &str) -> Vec<Diagnostic> {
    with_code(src, DiagnosticCode::DIMENSION_MISMATCH)
}

#[test]
fn arith_object_range_float_into_int_warns() {
    let d = s008(&counter_rule("    ?c step ?n\n    ?c total ?n / 2\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("computes float"), "{}", d[0].message);
}

#[test]
fn arith_object_range_int_into_float_ok() {
    let src = counter_rule("    ?c step ?n\n    ?c total ?n + 1\n").replace("has total: int", "has total: float");
    assert!(s008(&src).is_empty(), "{:?}", s008(&src));
}

#[test]
fn arith_object_range_quantity_dimension() {
    let src = "concept P:\n  has weight: mass\n  has len: length\nconcept Flag\n\
rule r:\n  match:\n    ?c len ?l\n    ?c weight ?l * 2\n  then:\n    ?c a Flag\n";
    assert_eq!(s008(src).len(), 1, "{:?}", s008(src));
}

#[test]
fn arith_object_range_unknown_operand_silent() {
    let src = box_rule("    ?b item ?x\n    ?c total ?x + 1\n");
    assert!(s008(&src).is_empty(), "{:?}", s008(&src));
}

#[test]
fn arith_object_range_in_block() {
    let d = s008(&box_rule("    ?c step ?n\n    ?b item [ total ?n / 2 ]\n"));
    assert_eq!(d.len(), 1, "{d:?}");
}

#[test]
fn arith_object_range_inline_literal_in_block_silent() {
    let src = box_rule("    ?b item [ total 2.5 ]\n");
    assert!(s008(&src).is_empty(), "{:?}", s008(&src));
}

#[test]
fn then_arith_object_range_mismatch() {
    let src = format!("{COUNTER_RULE_HEAD}    ?c step ?n\n  then:\n    ?c total ?n / 2\n");
    assert_eq!(s008(&src).len(), 1, "{:?}", s008(&src));
}

/// `is p of <expr>`: a computed value is never a subject, so the line would
/// match nothing. Error S008, top level, in a block and in a `none:` body.
#[test]
fn is_p_of_expr_in_match_is_an_error() {
    for lines in [
        "    ?c step ?n\n    ?c is total of ?n + 1\n",
        "    ?c step ?n\n    ?b item [ is total of ?n + 1 ]\n",
        "    ?c step ?n\n    none ?y [ a Counter ]:\n      ?y is total of ?n + 1\n",
    ] {
        let d = s008(&box_rule(lines));
        assert_eq!(d.len(), 1, "{lines}: {d:?}");
        assert_eq!(d[0].severity, dolfin_diagnostic::Severity::Error, "{lines}");
        assert!(d[0].message.contains("never the subject"), "{}", d[0].message);
    }
    // A plain or negated literal stays as it was (1555).
    assert!(s008(&box_rule("    ?c is total of 5\n")).is_empty());
}

// ── `?m = <expr>` lines ──────────────────────────────────────────────────

const ORDER: &str = "\
concept Order:
  has price: float
  has cost: float
  has margin: float
  has count: int
  has wait: duration
  has gross: mass
  has tare: mass
  has net: mass
  has start: date
  has end: date
  has at: date_time
";

/// `ORDER` + rule `r` with `lines` in `match:` and `then` in `then:`.
fn bind_rule(lines: &str, then: &str) -> String {
    format!("{ORDER}rule r:\n  match:\n{lines}  then:\n    {then}\n")
}

const MARGIN_LINES: &str = "    ?o price ?p\n    ?o cost ?c\n    ?m = ?p - ?c\n    ?m [ > 0 ]\n";

#[test]
fn bind_unbound_operand() {
    let src = bind_rule("    ?o price ?p\n    ?m = ?p - ?z\n", "?o margin ?m");
    let d = unbound(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`?z`") && d[0].message.contains("before any line binds it"), "{}", d[0].message);
    let at = d[0].span.expect("span").start.offset;
    assert_eq!(&src[at..at + 2], "?z");
}

#[test]
fn bind_operand_bound_later() {
    let d = unbound(&bind_rule("    ?o price ?p\n    ?m = ?p - ?c\n    ?o cost ?c\n", "?o margin ?m"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`?c`"), "{}", d[0].message);
}

#[test]
fn bind_rebinding() {
    let d = unbound(&bind_rule("    ?o price ?p\n    ?o cost ?c\n    ?p = ?c + 1\n", "?o margin ?p"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("cannot rebind"), "{}", d[0].message);
}

#[test]
fn bind_rebinds_aggregate_result() {
    let lines = "    ?o a Order\n    count ?p as ?n\n      ?o price ?p\n    ?n = ?n + 1\n";
    let d = unbound(&bind_rule(lines, "?o count ?n"));
    assert!(d.iter().any(|d| d.message.contains("cannot rebind")), "{d:?}");
}

#[test]
fn bind_rebinds_quantifier_var() {
    let lines = "    ?o price ?p\n    none ?x:\n      ?o cost ?x\n    ?x = ?p + 1\n";
    let d = unbound(&bind_rule(lines, "?o margin ?x"));
    assert!(d.iter().any(|d| d.message.contains("cannot rebind")), "{d:?}");
}

#[test]
fn bind_ok_then_uses_it() {
    let src = bind_rule(MARGIN_LINES, "?o margin ?m");
    assert!(unbound(&src).is_empty(), "{:?}", unbound(&src));
    // A later line reading `?m` joins on it.
    let joined = bind_rule(&format!("{MARGIN_LINES}    ?o margin ?m\n"), "?o a Order");
    assert!(unbound(&joined).is_empty(), "{:?}", unbound(&joined));
}

#[test]
fn then_bind_range_mismatch() {
    let s008 = |lines: &str, then: &str| with_code(&bind_rule(lines, then), DiagnosticCode::DIMENSION_MISMATCH);
    let d = s008("    ?o wait ?w\n    ?m = ?w + ?w\n", "?o margin ?m");
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("computes duration"), "{}", d[0].message);
    assert!(s008(MARGIN_LINES, "?o margin ?m").is_empty());
    assert!(s008("    ?o count ?n\n    ?m = ?n + 1\n", "?o margin ?m").is_empty());
}

#[test]
fn bind_quantity_s020() {
    let d = with_code(&bind_rule("    ?o gross ?g\n    ?o tare ?t\n    ?m = ?g - ?t\n", "?o net ?m"), DiagnosticCode::N3_NOT_EMITTED);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains(dolfin_query::QUANTITY_ARITH), "{}", d[0].message);
}

#[test]
fn then_arith_quantity_s020() {
    let src = bind_rule("    ?o gross ?g\n    ?o tare ?t\n", "?o net ?g - ?t");
    let d = with_code(&src, DiagnosticCode::N3_NOT_EMITTED);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(
        d[0].message.contains(dolfin_query::QUANTITY_ARITH) && d[0].message.contains("`?g - ?t`"),
        "{}",
        d[0].message
    );
    let at = d[0].span.expect("span").start.offset;
    assert!(at > src.find("then:").unwrap(), "S020 on the then: line: {at}");
    // Dimensionless and duration then-arithmetic: no S020.
    let lines = "    ?o price ?p\n    ?o cost ?c\n    ?o count ?n\n    ?o start ?s\n    ?o wait ?w\n";
    for then in ["?o margin ?p - ?c", "?o margin ?p / ?c * 100", "?o count ?n + 1", "?o end ?s + ?w"] {
        assert!(with_code(&bind_rule(lines, then), DiagnosticCode::N3_NOT_EMITTED).is_empty(), "{then}");
    }
}

#[test]
fn bind_duration_no_s020() {
    for bind in ["?e = ?s + ?w", "?e = ?s + duration(30d)"] {
        let src = bind_rule(&format!("    ?o start ?s\n    ?o wait ?w\n    {bind}\n"), "?o end ?e");
        let d = with_code(&src, DiagnosticCode::N3_NOT_EMITTED);
        assert!(d.is_empty(), "{bind}: {d:?}");
        assert!(with_code(&src, DiagnosticCode::DIMENSION_MISMATCH).is_empty(), "{bind}");
    }
}

// ── temporal arithmetic that never computes (S008) ───────────────────────

/// S008 temporal-mismatch messages of `bind_rule(lines, then)`.
fn temporal_s008(lines: &str, then: &str) -> Vec<String> {
    with_code(&bind_rule(lines, then), DiagnosticCode::DIMENSION_MISMATCH)
        .into_iter()
        .map(|d| d.message)
        .filter(|m| m.contains("never computes"))
        .collect()
}

const DATES: &str = "    ?o start ?s\n    ?o end ?e\n    ?o at ?a\n    ?o wait ?w\n    ?o count ?n\n";

#[test]
fn temporal_mismatch_each_pair() {
    for (bind, why) in [
        ("?m = ?s + ?e", "cannot be added"),
        ("?m = ?w - ?s", "subtracted from a duration"),
        ("?m = ?s - ?a", "`date` and `date_time` do not combine"),
        ("?m = ?a + duration(1d) - ?s", "`date_time` and `date` do not combine"),
        ("?m = now() - ?s", "`date_time` and `date` do not combine"),
        ("?m = ?s + ?n", "plain number"),
        ("?m = ?s + 1", "plain number"),
        ("?m = ?w * 2", "`*` and `/`"),
        ("?m = ?a / 2", "`*` and `/`"),
    ] {
        let d = temporal_s008(&format!("{DATES}    {bind}\n"), "?o a Order");
        assert_eq!(d.len(), 1, "{bind}: {d:?}");
        assert!(d[0].contains(why), "{bind}: {}", d[0]);
    }
}

#[test]
fn temporal_mismatch_in_then_value() {
    let d = temporal_s008(DATES, "?o end ?s + ?e");
    assert_eq!(d.len(), 1, "{d:?}");
}

#[test]
fn temporal_valid_or_unknown_silent() {
    for bind in [
        "?m = ?s + duration(18y)",
        "?m = duration(18y) + ?s",
        "?m = ?e - ?s",
        "?m = ?a - duration(30d)",
        "?m = now() - duration(30d)",
        "?m = ?a - now()",
        "?m = ?w + ?w",
        "?m = ?n * 2",
        "?m = ?x + ?s",
    ] {
        let lines = format!("{DATES}    ?x a Order\n    {bind}\n");
        assert!(temporal_s008(&lines, "?o a Order").is_empty(), "{bind}: {:?}", temporal_s008(&lines, "?o a Order"));
    }
    // Quantity arithmetic keeps S020 only.
    assert!(temporal_s008("    ?o gross ?g\n    ?o tare ?t\n    ?m = ?g - ?t\n", "?o net ?m").is_empty());
}
