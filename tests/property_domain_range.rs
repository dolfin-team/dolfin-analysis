//! `domain X` / `range X` property lines: their names resolve like the
//! one-line `D -> R`, and a side given twice is S014 on the extra line.
use dolfin_analysis::references::find_references_in_file;
use dolfin_analysis::{analyze, DiagnosticCode};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn codes(src: &str) -> Vec<(DiagnosticCode, String)> {
    analyze(parse(src)).diagnostics.into_iter().map(|d| (d.code, d.message)).collect()
}

/// S014 diagnostics as the source line they point at.
fn s014_lines(src: &str) -> Vec<usize> {
    analyze(parse(src))
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::DUPLICATE_PROPERTY_SIDE)
        .map(|d| d.span.unwrap().start.line)
        .collect()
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
    assert!(d.iter().any(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Ghost")), "{d:?}");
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
fn one_line_and_line_for_the_same_side_is_s014() {
    // Line 5 is the `domain` line.
    assert_eq!(s014_lines(&format!("{DECLS}property p: Process -> Region\n  domain Process\n")), [5]);
    assert_eq!(s014_lines(&format!("{DECLS}property p: Process -> Region\n  sub occupies\n  range Region\n")), [6]);
}

#[test]
fn repeated_line_is_s014() {
    let src = format!("{DECLS}property p\n  domain Process\n  range Region\n  domain Region\n    with occupies: Region\n");
    assert_eq!(s014_lines(&src), [7]);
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
