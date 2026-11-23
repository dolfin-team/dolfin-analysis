//! `domain X` / `range X` property lines: their names resolve like the
//! one-line `D -> R`, and a side given twice is S014 (another type) or S014w
//! (the same type) on the extra line.
use dolfin_analysis::references::find_references_in_file;
use dolfin_analysis::{analyze, DiagnosticCode, Severity};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn codes(src: &str) -> Vec<(DiagnosticCode, String)> {
    analyze(parse(src)).diagnostics.into_iter().map(|d| (d.code, d.message)).collect()
}

/// `code` diagnostics as the source line they point at.
fn lines_with(src: &str, code: DiagnosticCode) -> Vec<usize> {
    analyze(parse(src))
        .diagnostics
        .into_iter()
        .filter(|d| d.code == code)
        .map(|d| d.span.unwrap().start.line)
        .collect()
}

fn s014_lines(src: &str) -> Vec<usize> {
    lines_with(src, DiagnosticCode::DUPLICATE_PROPERTY_SIDE)
}

fn s014w_lines(src: &str) -> Vec<usize> {
    lines_with(src, DiagnosticCode::DUPLICATE_PROPERTY_SIDE_SAME)
}

const DECLS: &str = "concept Process\nconcept Region\nproperty occupies\n";

#[test]
fn lines_resolve_cleanly() {
    let src = format!("{DECLS}property p\n  domain Process\n    with occupies: Region\n      with ^occupies: Process\n  range Region\n");
    assert!(codes(&src).is_empty(), "{:?}", codes(&src));
}

#[test]
fn undefined_name_in_a_line_is_s001() {
    let d = codes(&format!("{DECLS}property p\n  range Ghost\n"));
    assert_eq!(d.iter().filter(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Ghost")).count(), 1, "{d:?}");
}

#[test]
fn undeclared_with_property_in_a_block_is_s004() {
    let d = codes(&format!("{DECLS}property p\n  domain Process\n    with ghost: Region\n"));
    assert!(d.iter().any(|(c, m)| *c == DiagnosticCode::UNKNOWN_PROPERTY && m.contains("ghost")), "{d:?}");
}

#[test]
fn domain_line_must_be_a_concept() {
    let d = codes("property q\nproperty p\n  domain q\n");
    assert!(d.iter().any(|(_, m)| m.contains("property domain `q` must be a concept")), "{d:?}");
}

#[test]
fn one_line_and_same_line_is_s014w() {
    // Line 5 is the `domain` line.
    let a = format!("{DECLS}property p: Process -> Region\n  domain Process\n");
    assert_eq!(s014w_lines(&a), [5]);
    assert!(s014_lines(&a).is_empty());
    let b = format!("{DECLS}property p: Process -> Region\n  sub occupies\n  range Region\n");
    assert_eq!(s014w_lines(&b), [6]);
    assert!(s014_lines(&b).is_empty());
}

#[test]
fn one_line_and_other_line_is_s014() {
    let a = format!("{DECLS}property p: Process -> Region\n  domain Region\n");
    assert_eq!(s014_lines(&a), [5]);
    assert!(s014w_lines(&a).is_empty());
    let b = format!("{DECLS}property p: Process -> Region\n  range Process\n");
    assert_eq!(s014_lines(&b), [5]);
    assert!(s014w_lines(&b).is_empty());
}

#[test]
fn repeated_line_is_s014() {
    let src = format!("{DECLS}property p\n  domain Process\n  range Region\n  domain Region\n    with occupies: Region\n");
    assert_eq!(s014_lines(&src), [7]);
    assert!(s014w_lines(&src).is_empty());
}

#[test]
fn line_plus_line_same_is_s014w_other_is_s014() {
    let same_d = format!("{DECLS}property p\n  domain Process\n  domain Process\n");
    assert_eq!(s014w_lines(&same_d), [6]);
    assert!(s014_lines(&same_d).is_empty());
    let same_r = format!("{DECLS}property p\n  range Region\n  range Region\n");
    assert_eq!(s014w_lines(&same_r), [6]);
    assert!(s014_lines(&same_r).is_empty());
    let diff_d = format!("{DECLS}property p\n  domain Process\n  domain Region\n");
    assert_eq!(s014_lines(&diff_d), [6]);
    assert!(s014w_lines(&diff_d).is_empty());
    let diff_r = format!("{DECLS}property p\n  range Process\n  range Region\n");
    assert_eq!(s014_lines(&diff_r), [6]);
    assert!(s014w_lines(&diff_r).is_empty());
}

#[test]
fn repeats_compare_with_the_first_mention() {
    let src = format!("{DECLS}property p\n  domain Process\n  domain Process\n  domain Region\n");
    assert_eq!(s014w_lines(&src), [6]);
    assert_eq!(s014_lines(&src), [7]);
}

#[test]
fn same_type_is_structural() {
    // (first `domain` line, repeated `domain` line, expect the warning?)
    let cases: &[(&str, &str, bool)] = &[
        ("(Process or Region)", "(Process or Region)", true),
        ("(Process or Region)", "(Region or Process)", false),
        ("(Process and not Region)", "(Process and not Region)", true),
        ("Process with occupies: only Region", "Process with occupies: only Region", true),
        ("Process with occupies: only Region", "Process with occupies: Region", false),
        ("Process with occupies: 2 Region", "Process with occupies: 2 Region", true),
        ("Process with occupies: 2 Region", "Process with occupies: 3 Region", false),
    ];
    for (a, b, warn) in cases {
        let src = format!("{DECLS}property p\n  domain {a}\n  domain {b}\n");
        let (w, e) = (s014w_lines(&src), s014_lines(&src));
        if *warn {
            assert_eq!((w, e.len()), (vec![6], 0), "{a} / {b}");
        } else {
            assert_eq!((w.len(), e), (0, vec![6]), "{a} / {b}");
        }
    }
}

/// The one diagnostic of `src`: code, severity, message.
fn only(src: &str) -> (DiagnosticCode, Severity, String) {
    let d = analyze(parse(src)).diagnostics;
    assert_eq!(d.len(), 1, "{d:?}");
    let d = d.into_iter().next().unwrap();
    (d.code, d.severity, d.message)
}

const W: &str = "concept Person\nconcept Author\nconcept Book\nconcept Novel\nproperty wrote: Person -> Book\n";

#[test]
fn wrote_examples() {
    let same = DiagnosticCode::DUPLICATE_PROPERTY_SIDE_SAME;
    let conf = DiagnosticCode::DUPLICATE_PROPERTY_SIDE;
    assert_eq!(
        only(&format!("{W}  domain Person\n")),
        (same.clone(), Severity::Warning, "the domain of property `wrote` is already given".into())
    );
    assert_eq!(
        only(&format!("{W}  domain Author\n")),
        (conf.clone(), Severity::Error, "the domain of property `wrote` conflicts with itself".into())
    );
    assert_eq!(
        only(&format!("{W}  range Book\n")),
        (same, Severity::Warning, "the range of property `wrote` is already given".into())
    );
    assert_eq!(
        only(&format!("{W}  range Novel\n")),
        (conf, Severity::Error, "the range of property `wrote` conflicts with itself".into())
    );
}

#[test]
fn one_side_each_way_is_fine() {
    assert!(s014_lines(&format!("{DECLS}property p\n  domain Process\n  range Region\n")).is_empty());
    assert!(s014_lines(&format!("{DECLS}property p: Process -> Region\n  transitive\n")).is_empty());
}

#[test]
fn references_include_lines() {
    let file = parse(&format!("{DECLS}property p\n  domain Process\n    with occupies: Region\n  range Process\n"));
    assert_eq!(find_references_in_file(&file, "Process").len(), 2);
    assert_eq!(find_references_in_file(&file, "Region").len(), 1);
}
