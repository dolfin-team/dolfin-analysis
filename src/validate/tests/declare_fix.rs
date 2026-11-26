use super::*;

// ── S004 "Declare property" fix on a fact ───────────────────────────────

/// The declare fix of `src`'s first unknown property: on the S004 itself
/// or on its companion hint.
fn declare_fix(src: &str) -> Option<FixSuggestion> {
    s004(src)
        .into_iter()
        .filter_map(|d| d.fix)
        .find(|f| f.description.starts_with("Declare property"))
}

/// `src` with the fix's same-file edits applied, by byte offset.
fn apply(src: &str, fix: &FixSuggestion) -> String {
    let mut out = src.to_owned();
    let mut edits: Vec<_> = fix.edits.iter().collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e.span.start.offset));
    for e in edits {
        assert!(e.file.is_empty(), "same-file edit expected: {e:?}");
        out.replace_range(e.span.start.offset..e.span.end.offset, &e.replacement);
    }
    out
}

/// Every diagnostic of a full analysis of `src` (validate + types).
fn analyzed(src: &str) -> Vec<Diagnostic> {
    crate::analyze(parse(src)).diagnostics
}

/// Fixtures it runs on write `any` on fields the facts leave unset: the
/// tests are about the declare fix, not S010 (no keyword is `1..*`).
fn assert_clean_after(src: &str) -> String {
    let fix = declare_fix(src).expect("declare fix");
    let out = apply(src, &fix);
    let left = analyzed(&out);
    assert!(left.is_empty(), "{out}\n{left:?}");
    out
}

#[test]
fn s004_fact_unknown_property_offers_declare_has() {
    let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\n";
    let fix = declare_fix(src).expect("declare fix");
    assert_eq!(fix.description, "Declare property `weight: int` in `Animal`");
    assert_eq!(fix.edits.len(), 1);
    assert_eq!(fix.edits[0].replacement, "\n  has weight: any int");
    let out = assert_clean_after(src);
    assert!(out.starts_with("concept Animal:\n  has name: any string\n  has weight: any int\n"), "{out}");
}

#[test]
fn declare_fix_field_is_not_required() {
    // `tom` sets no weight: the declared field must not raise S010 on it.
    // any: the test is about the declare fix, not S010.
    let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\nfact tom a Animal\n";
    let out = assert_clean_after(src);
    assert!(out.contains("  has weight: any int\n"), "{out}");
}

#[test]
fn declare_bodyless_concept() {
    let src = "concept Animal\nfact rex a Animal\n  weight 12\n";
    let out = assert_clean_after(src);
    assert!(out.starts_with("concept Animal:\n  has weight: any int\nfact"), "{out}");
    // `concept Animal:` with no body is not valid input.
    assert!(parse_ontology("concept Animal:\n").ontology.is_none());
}

#[test]
fn typo_keeps_replace_and_adds_declare_hint() {
    let src = "concept Animal:\n  has weight: int\nfact rex a Animal\n  wieght 12\n";
    let d = s004(src);
    assert_eq!(d.len(), 2, "{d:?}");
    assert_eq!(d[0].fix.as_ref().unwrap().description, "Replace with `weight`");
    assert_eq!(d[1].severity, Severity::Hint);
    assert_eq!(d[1].span, d[0].span);
    assert_eq!(d[1].fix.as_ref().unwrap().edits[0].replacement, "\n  has wieght: any int");
}

#[test]
fn untyped_or_unknown_type_fact_no_declare_fix() {
    // A fact always has a type (`fact f a T`): an untyped fact does not parse.
    assert!(parse_ontology("fact f\n  weight 12\n").ontology.is_none());
    for src in ["fact f a Nope\n  weight 12\n"] {
        let d = s004(src);
        assert_eq!(d.len(), 1, "{src}: {d:?}");
        assert!(d[0].fix.is_none(), "{src}");
    }
}

#[test]
fn insert_after_axioms_and_before_iri_name() {
    let axiom = "concept Animal:\n  has parent: any Animal\n    transitive\nfact rex a Animal\n  weight 12\n";
    let out = assert_clean_after(axiom);
    assert!(out.contains("    transitive\n  has weight: any int\nfact"), "{out}");

    let iri = "concept Animal:\n  has name: any string\n    @iri_name <http://ex.org/name>\nfact rex a Animal\n  weight 12\n";
    let out = assert_clean_after(iri);
    assert!(out.starts_with("concept Animal:\n  has weight: any int\n  has name: any string\n"), "{out}");
}

#[test]
fn literal_type_mapping_uses_primitive_names() {
    use rowl::PrimitiveKind as P;
    let cases = [
        ("\"x\"", P::String.name().to_owned()),
        ("1.5", P::Float.name().to_owned()),
        ("true", P::Boolean.name().to_owned()),
        ("date(March 15th 2025)", P::Date.name().to_owned()),
        ("list(1, 2)", format!("list of {}", P::Int.name())),
        ("other", "Animal".to_owned()),
    ];
    for (value, ty) in cases {
        let src = format!("concept Animal:\n  has name: any string\nfact other a Animal\nfact rex a Animal\n  weight {value}\n");
        let fix = declare_fix(&src).unwrap_or_else(|| panic!("{value}: no fix"));
        let decl = if ty.starts_with("list of") { ty } else { format!("any {ty}") };
        assert_eq!(fix.edits[0].replacement, format!("\n  has weight: {decl}"), "{value}");
        assert_clean_after(&src);
    }
    for value in ["<http://ex.org/x>", "quantity(12 kg)"] {
        let src = format!("concept Animal:\n  has name: any string\nfact rex a Animal\n  weight {value}\n");
        assert!(declare_fix(&src).is_none(), "{value}");
    }
}

#[test]
fn mixed_literals_fall_back_to_string_and_reanalyse_clean() {
    let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\n  weight \"x\"\n";
    // Both lines are S004; each sees every value of the fact.
    let one_line = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12, \"x\"\n";
    assert_clean_after(one_line);
    let fix = declare_fix(src).expect("declare fix");
    assert_eq!(fix.edits[0].replacement, format!("\n  has weight: any {}", rowl::PrimitiveKind::String.name()));
    assert_clean_after(src);
}

#[test]
fn indent_follows_file_or_default() {
    let four = "concept Animal:\n    has name: string\nfact rex a Animal\n  weight 12\n";
    assert_eq!(declare_fix(four).unwrap().edits[0].replacement, "\n    has weight: any int");
    let four_bodyless = "concept Animal\nconcept Plant:\n    has name: string\nfact rex a Animal\n  weight 12\n";
    assert_eq!(declare_fix(four_bodyless).unwrap().edits[0].replacement, ":\n    has weight: any int");
    let none = "concept Animal\nfact rex a Animal\n  weight 12\n";
    let pad = " ".repeat(rowl::DEFAULT_INDENT);
    assert_eq!(declare_fix(none).unwrap().edits[0].replacement, format!(":\n{pad}has weight: any int"));
}

#[test]
fn name_clash_with_concept_gets_no_fix() {
    let src = "concept Animal:\n  has name: string\nconcept Size\nfact rex a Animal\n  Size 12\n";
    assert!(declare_fix(src).is_none());
}

#[test]
fn two_facts_same_unknown_property_identical_edits() {
    let src = "concept Animal:\n  has name: any string\nfact rex a Animal\n  weight 12\nfact tom a Animal\n  weight 3\n";
    let fixes: Vec<_> = s004(src).into_iter().filter_map(|d| d.fix).collect();
    assert_eq!(fixes.len(), 2);
    let (a, b) = (&fixes[0].edits[0], &fixes[1].edits[0]);
    assert_eq!((a.span, &a.replacement), (b.span, &b.replacement));
    // One applied fix clears both (batch application is out of scope).
    let out = assert_clean_after(src);
    assert_eq!(out.matches("has weight").count(), 1);
}

#[test]
fn nested_block_gets_no_declare_fix() {
    let src = "concept Animal:\n  has owner: Animal\nfact rex a Animal\n  owner [\n    weight 12\n  ]\n";
    let d = s004(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].fix.is_none());
}

#[test]
fn query_unknown_property_gets_no_declare_fix() {
    let src = "concept Animal:\n  has name: string\nquery q:\n  ?x a Animal\n    weight ?y\n";
    assert!(declare_fix(src).is_none());
}

#[test]
fn inverse_gets_fix_only_when_range_resolves() {
    // `is owns of alice`: `owns` is a field of alice's concept, holding a Pet.
    let src = "concept Person:\n  has name: any string\nconcept Pet\nfact alice a Person\nfact rex a Pet\n  is owns of alice\n";
    let fix = declare_fix(src).expect("declare fix");
    assert_eq!(fix.description, "Declare property `owns: Pet` in `Person`");
    let out = assert_clean_after(src);
    assert!(out.contains("  has name: any string\n  has owns: any Pet\n"), "{out}");
    // Untyped current fact: no range, no fix.
    let src = "concept Person:\n  has name: string\nfact alice a Person\nfact rex a Nope\n  is owns of alice\n";
    assert!(declare_fix(src).is_none());
    // `alice` not a fact of this file: no owner, no fix.
    let src = "concept Person:\n  has name: string\nconcept Pet\nfact rex a Pet\n  is owns of bob\n";
    assert!(declare_fix(src).is_none());
    // ponytail: the parser yields `Named` for `is p of x`; `:x` (a
    // `Reference`) points at the package namespace and gets no fix.
}
