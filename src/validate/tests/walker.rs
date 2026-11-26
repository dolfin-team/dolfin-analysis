use super::*;

fn codes(src: &str) -> Vec<DiagnosticCode> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved).into_iter().map(|d| d.code).collect()
}

/// Bucket order is observable (lib.rs does not sort): file-level S002
/// (Duplicates) must precede the walker's S004 (Queries).
#[test]
fn walker_keeps_duplicates_before_queries() {
    let c = codes("concept Animal\nconcept Animal\nquery q:\n  ?x a Animal\n    ghost_prop ?y\n");
    let dup = c.iter().position(|x| *x == DiagnosticCode::DUPLICATE_DECLARATION);
    let unk = c.iter().position(|x| *x == DiagnosticCode::UNKNOWN_PROPERTY);
    assert!(dup.is_some() && unk.is_some(), "codes: {c:?}");
    assert!(dup < unk, "S002 must precede S004: {c:?}");
}

/// Single declaration walk in mod.rs.
#[test]
fn mod_rs_has_exactly_one_declaration_loop() {
    let src = include_str!("../mod.rs");
    assert_eq!(src.matches("for decl in &cx.file.declarations").count(), 1);
}

/// Pass count stays tied to the last variant.
#[test]
fn pass_count_matches_dimensions() {
    assert_eq!(Pass::COUNT, Pass::Dimensions as usize + 1);
}
