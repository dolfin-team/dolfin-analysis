//! S049: concepts that can have no instance. Bare `has` = required (1062).
use dolfin_analysis::{analyze, analyze_with_index, Diagnostic, DiagnosticCode, SymbolIndex};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{src}\n{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn all(src: &str) -> Vec<Diagnostic> {
    analyze(parse(src)).diagnostics
}

fn s049(src: &str) -> Vec<Diagnostic> {
    all(src).into_iter().filter(|d| d.code == DiagnosticCode::UNSATISFIABLE_CONCEPT).collect()
}

fn msgs(d: &[Diagnostic]) -> Vec<&str> {
    d.iter().map(|x| x.message.as_str()).collect()
}

/// Source text of a span (single line).
fn text(src: &str, s: &dolfin_diagnostic::Span) -> String {
    src.lines().nth(s.start.line - 1).unwrap().trim().to_owned()
}

const ENUMS: &str = "concept Color:\n  one of:\n    red\n    green\n\nconcept Shape:\n  one of:\n    round\n    square\n\n";
const BOUNDS: &str = "concept Parent:\n  has x: at least 3 int\n\nconcept Child:\n  sub Parent\n  has x: at most 2 int\n";

#[test]
fn case1_merged_bounds_two_spans() {
    let d = s049(BOUNDS);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(
        d[0].message,
        "`Child` can have no instance: `x` needs at least 3 values but at most 2 are allowed (at least 3 in `Parent`, at most 2 in `Child`)"
    );
    assert_eq!(text(BOUNDS, d[0].span.as_ref().unwrap()), "concept Child:");
    let labels: Vec<(String, &str)> = d[0].labels.iter().map(|l| (text(BOUNDS, &l.span), l.message.as_str())).collect();
    assert_eq!(
        labels,
        [("has x: at least 3 int".to_owned(), "at least 3 here"), ("has x: at most 2 int".to_owned(), "at most 2 here")]
    );
}

#[test]
fn case2_disjoint_ranges() {
    let cases = [
        format!("{ENUMS}concept P:\n  has c: Color\nconcept C:\n  sub P\n  has c: Shape\n"),
        format!("{ENUMS}concept P:\n  has c: string\nconcept C:\n  sub P\n  has c: Color\n"),
        "concept P:\n  has c: int\nconcept C:\n  sub P\n  has c: string\n".to_owned(),
        "concept P:\n  has c: mass\nconcept C:\n  sub P\n  has c: length\n".to_owned(),
        "concept Plain\nconcept P:\n  has c: mass\nconcept C:\n  sub P\n  has c: Plain\n".to_owned(),
    ];
    for src in cases {
        let d = s049(&src);
        assert_eq!(d.len(), 1, "{src}\n{d:?}");
        assert!(d[0].message.starts_with("`C` can have no instance: `c` needs a value that is a "), "{}", d[0].message);
        assert!(d[0].message.ends_with(", and no value is both"), "{}", d[0].message);
    }
    let d = s049(&format!("{ENUMS}concept P:\n  has c: Color\nconcept C:\n  sub P\n  has c: Shape\n"));
    assert_eq!(d[0].message, "`C` can have no instance: `c` needs a value that is a `Color` and a `Shape`, and no value is both");
}

#[test]
fn case2_property_side_only() {
    // `A` has no `has` and no parent: property sides alone constrain it.
    let src = format!("{ENUMS}concept A\nproperty p: A -> at least 1 Color\nproperty q: A -> at least 1 Shape\nproperty p: A -> at least 1 Shape\n");
    let d = s049(&src);
    assert!(d.iter().any(|x| x.message.starts_with("`A` can have no instance: `p` needs a value")), "{d:?}");
}

#[test]
fn case2_no_range_is_not_empty() {
    // An unresolved type, a complement or a restriction gives no range: unconstrained.
    for src in ["concept T:\n  has x: Mystery\n", "concept A\nconcept T:\n  has x: not A\n"] {
        assert!(s049(src).is_empty(), "{src}\n{:?}", msgs(&s049(src)));
    }
}

#[test]
fn case3_too_few_members() {
    // A duplicate member is one individual.
    let enums = "concept Color:\n  one of:\n    red\n    green\n    red\n\n";
    let d = s049(&format!("{enums}concept T:\n  has c: at least 3 Color\n"));
    assert_eq!(msgs(&d), ["`T` can have no instance: `c` needs at least 3 values but `Color` has only 2 members"]);
    assert!(s049(&format!("{enums}concept T:\n  has c: at least 2 Color\n")).is_empty());
}

#[test]
fn case3_skipped_when_truncated() {
    // 70 one-member enums in one union: the fold keeps 65 of them, so a
    // `at least 66` must not be reported (the real total is 70).
    let mut src = String::new();
    for i in 0..70 {
        src += &format!("concept E{i}:\n  one of:\n    m{i}\n\n");
    }
    let union = (0..70).map(|i| format!("E{i}")).collect::<Vec<_>>().join(" or ");
    src += &format!("concept T:\n  has c: at least 66 ({union})\n");
    assert!(s049(&src).is_empty(), "{:?}", msgs(&s049(&src)));
    // Above the real total, but the fold is cut: still not reported (safe miss).
    src = src.replace("at least 66", "at least 71");
    assert!(s049(&src).is_empty());
}

#[test]
fn case3_sub_enum_union_not_double_counted() {
    let src = "concept Color:\n  one of:\n    red\n    green\n    blue\n\nconcept Warm:\n  sub Color\n  one of:\n    orange\n\nconcept T:\n  has c: at least 4 (Color or Warm)\n";
    assert!(s049(src).is_empty(), "{:?}", msgs(&s049(src)));
}

#[test]
fn case4_superconcept_reported_once() {
    let src = format!("{BOUNDS}concept Sub:\n  sub Child\n  has x: at most 1 int\n");
    let d = s049(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.starts_with("`Child` can have no instance"), "{}", d[0].message);
}

const CHAIN: &str = "concept Person:\n  has age: one int\nconcept Customer:\n  sub Person\n  has age: at most 0 int\nconcept Order:\n  has customer: one Customer\n";

#[test]
fn case5_and_chain() {
    let d = s049(CHAIN);
    let mut m = msgs(&d);
    m.sort();
    assert_eq!(
        m,
        [
            "`Customer` can have no instance: `age` needs at least 1 value but at most 0 are allowed (at least 1 in `Person`, at most 0 in `Customer`)",
            "`Order` can have no instance: `customer` needs one `Customer`; `Customer` can have no instance: `age` needs at least 1 value but at most 0 are allowed (at least 1 in `Person`, at most 0 in `Customer`)",
        ]
    );
}

#[test]
fn fact_typed_with_empty_concept() {
    let src = format!("{CHAIN}fact o1 a Order\n");
    let d = s049(&src);
    let fact: Vec<_> = d.iter().filter(|x| x.message.starts_with("fact `o1`")).collect();
    assert_eq!(fact.len(), 1, "{d:?}");
    assert!(fact[0].message.starts_with("fact `o1` has type `Order`: `Order` can have no instance: `customer` needs one `Customer`"), "{}", fact[0].message);
    assert_eq!(text(&src, fact[0].span.as_ref().unwrap()), "fact o1 a Order");

    let src = format!("{BOUNDS}concept Sub:\n  sub Child\nfact s a Sub\n");
    let d = s049(&src);
    let fact: Vec<_> = d.iter().filter(|x| x.message.starts_with("fact `s`")).collect();
    assert_eq!(fact.len(), 1, "{d:?}");
    assert!(fact[0].message.contains("its superconcept `Child` can have no instance; `Child` can have no instance: `x` needs"), "{}", fact[0].message);
}

#[test]
fn plain_concepts_not_disjoint() {
    let srcs = [
        "concept A\nconcept B\nconcept P:\n  has x: A\nconcept C:\n  sub P\n  has x: B\nfact f a C\n",
        "concept P:\n  has x: int\nconcept C:\n  sub P\n  has x: float\n",
        // no concept named Mass here (it would resolve as a class)
        "concept P:\n  has x: Mass\nconcept C:\n  sub P\n  has x: mass\n",
    ];
    for s in srcs {
        assert!(s049(s).is_empty(), "{s}\n{:?}", msgs(&s049(s)));
    }
}

#[test]
fn optional_any_never_empty() {
    let src = format!(
        "{ENUMS}{CHAIN}concept H:\n  has c: optional Customer\nconcept K:\n  has y: any Color\nconcept K2:\n  sub K\n  has y: any Shape\n"
    );
    let d = s049(&src);
    assert!(!d.iter().any(|x| ["`H`", "`K`", "`K2`"].iter().any(|n| x.message.starts_with(n))), "{:?}", msgs(&d));
    assert!(d.iter().any(|x| x.message.starts_with("`Customer`")), "{:?}", msgs(&d));
}

#[test]
fn invalid_cardinality_not_duplicated() {
    let src = "concept T:\n  has x: 3..2 int\nconcept U:\n  sub T\nfact t a T\n";
    let d = all(src);
    assert_eq!(d.iter().filter(|x| x.code == DiagnosticCode::INVALID_CARDINALITY).count(), 1, "{d:?}");
    assert!(!d.iter().any(|x| x.code == DiagnosticCode::UNBOUND_VARIABLE), "{d:?}");
    // no concept-level S049 for T nor U; the fact still names the root
    let s: Vec<_> = d.iter().filter(|x| x.code == DiagnosticCode::UNSATISFIABLE_CONCEPT).collect();
    assert_eq!(s.len(), 1, "{s:?}");
    assert!(s[0].message.starts_with("fact `t`"), "{}", s[0].message);
}

#[test]
fn s052_vs_property_side_not_suppressed() {
    // `A` gets `at least 3` from its `has` line and `at most 2` from a property side.
    let src = "concept B\nconcept A:\n  has p: at least 3 B\nproperty p: A -> at most 2 B\n";
    let d = s049(src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].message, "`A` can have no instance: `p` needs at least 3 values but at most 2 are allowed");
    let labels: Vec<String> = d[0].labels.iter().map(|l| text(src, &l.span)).collect();
    assert_eq!(labels, ["has p: at least 3 B", "property p: A -> at most 2 B"]);
}

#[test]
fn sub_enum_not_disjoint() {
    let src = "concept Color:\n  one of:\n    red\n    green\nconcept Warm:\n  sub Color\n  one of:\n    orange\nconcept P:\n  has c: Color\nconcept C:\n  sub P\n  has c: Warm\n";
    assert!(s049(src).is_empty(), "{:?}", msgs(&s049(src)));
}

fn analyze_in(files: &[(&str, &str)], at: usize) -> Vec<Diagnostic> {
    let mut index = SymbolIndex::default();
    let parsed: Vec<_> = files.iter().map(|(p, s)| (*p, parse(s))).collect();
    for (p, f) in &parsed {
        index.add_file(p, f);
    }
    analyze_with_index(parsed[at].1.clone(), index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNSATISFIABLE_CONCEPT)
        .collect()
}

#[test]
fn cross_namespace_by_id() {
    let hr = "namespace hr\n\nconcept Color:\n  one of:\n    red\n    green\n";
    let crm = "namespace crm\n\nconcept Color:\n  one of:\n    blue\n    pink\n\nconcept T:\n  has c: at least 2 Color\n";
    assert!(analyze_in(&[("hr.dlf", hr), ("crm.dlf", crm)], 1).is_empty());
}

#[test]
fn namespaced_file_still_reports() {
    let hr = format!("namespace hr\n\n{BOUNDS}\nfact c a Child\n");
    let crm = "namespace crm\n\nconcept Child\n";
    let d = analyze_in(&[("hr.dlf", &hr), ("crm.dlf", crm)], 0);
    // concept side: exact `hr.Child` id
    assert_eq!(d.len(), 1, "{:?}", msgs(&d));
    assert!(d[0].message.starts_with("`hr.Child` can have no instance: `x` needs at least 3 values"), "{}", d[0].message);
    // fact side: `Child` is ambiguous under the S010 lookup, skipped (accepted false negative)
}
