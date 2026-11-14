//! S044: a property's `equivalent to <path>` other than `q` / `^q` is one-way.
use dolfin_analysis::{analyze, Diagnostic, DiagnosticCode, Severity};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

/// S044 diagnostics only.
fn s44(src: &str) -> Vec<Diagnostic> {
    analyze(parse(src))
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::EQUIVALENT_PATH_ONE_WAY)
        .collect()
}

const HEAD: &str = "concept Person\nconcept Dog\nproperty q: Person -> Person\nproperty r: Person -> Person\nproperty s: Person -> Person\n";

fn one_way(path: &str) {
    let src = format!("{HEAD}property p\n  equivalent to {path}\n");
    let d = s44(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].severity, Severity::Info);
    let want = format!("a `p` fact does not imply `{path}`; only `{path}` implies `p`");
    assert!(d[0].message.contains(&want), "{}", d[0].message);
    assert!(d[0].help.is_none(), "{:?}", d[0].help);
}

fn star_help(property: &str) -> Option<String> {
    let d = s44(&format!("{HEAD}{property}\n  equivalent to q*\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("a `p` fact does not imply `q*`"), "{}", d[0].message);
    d[0].help.clone()
}

#[test]
fn plain_name_is_two_way() {
    assert!(s44(&format!("{HEAD}property p\n  equivalent to q\n")).is_empty());
}

#[test]
fn inverse_name_is_two_way() {
    assert!(s44(&format!("{HEAD}property p\n  equivalent to ^q\n")).is_empty());
}

#[test]
fn chain_is_one_way() {
    one_way("r/s");
}

#[test]
fn alt_is_one_way() {
    one_way("r|s");
}

#[test]
fn plus_is_one_way() {
    one_way("q+");
}

#[test]
fn nested_star_is_generic() {
    one_way("r/q*");
}

#[test]
fn star_without_domain_notes_no_self_loop() {
    let h = star_help("property p");
    assert!(h.as_deref().is_some_and(|h| h.contains("no self-loop")), "{h:?}");
}

#[test]
fn star_with_domain_has_no_note() {
    assert_eq!(star_help("property p: Person -> Person"), None);
}

#[test]
fn star_with_domain_line_has_no_note() {
    assert_eq!(star_help("property p\n  domain Person"), None);
}

#[test]
fn star_with_union_domain_has_no_note() {
    assert_eq!(star_help("property p\n  domain (Person or Dog)"), None);
}

/// Catches an `owl.Thing` vs `owl:Thing` mixup.
#[test]
fn star_with_thing_domain_notes_no_self_loop() {
    let h = star_help("property p\n  domain owl:Thing");
    assert!(h.as_deref().is_some_and(|h| h.contains("no self-loop")), "{h:?}");
}

/// Prefixed names print with `:`, not `.`.
#[test]
fn prefixed_name_renders_with_colon() {
    let d = s44(&format!("{HEAD}property p\n  equivalent to foaf:knows/r\n"));
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`foaf:knows/r`"), "{}", d[0].message);
}

#[test]
fn span_is_the_equivalent_line() {
    let src = format!("{HEAD}property p\n  equivalent to r/s\n");
    let d = s44(&src);
    let s = d[0].span.expect("span");
    let text = &src[s.start.offset..s.end.offset];
    assert!(text.starts_with("equivalent to"), "{text:?}");
}
