use super::*;

// ── S006 unbound variable in `then` ──────────────────────────────────────

fn unbound(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNBOUND_VARIABLE)
        .collect()
}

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
