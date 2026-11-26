use super::*;
use crate::validate::concepts::check_circular;

fn s001(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE)
        .collect()
}

/// Messages of every S003 (circular inheritance) diagnostic, in output order.
fn s003(src: &str) -> Vec<String> {
    let file = parse(src);
    let mut diags = Vec::new();
    check_circular(&file, &mut diags);
    assert!(diags
        .iter()
        .all(|d| d.code == DiagnosticCode::CIRCULAR_INHERITANCE));
    diags.into_iter().map(|d| d.message).collect()
}

/// The old DFS stopped at the first revisited node (`B`, via `C -> D -> B`)
/// and never got back to `A`.
#[test]
fn s003_acd_example_reports_a() {
    let m = s003(
        "concept B\nconcept A:\n  sub B, C\nconcept C:\n  sub A, D\nconcept D:\n  sub B\n",
    );
    assert_eq!(m.len(), 2, "{m:?}");
    assert!(m[0].contains("`A`") && m[1].contains("`C`"), "{m:?}");
}

#[test]
fn s003_self_cycle() {
    assert_eq!(s003("concept A:\n  sub A\n").len(), 1);
}

#[test]
fn s003_two_cycle() {
    assert_eq!(s003("concept A:\n  sub B\nconcept B:\n  sub A\n").len(), 2);
}

#[test]
fn s003_diamond_dag_is_clean() {
    assert!(s003(
        "concept T\nconcept L:\n  sub T\nconcept R:\n  sub T\nconcept D:\n  sub L, R\n"
    )
    .is_empty());
    // 30 stacked diamonds: exponential for a backtracking search, instant here.
    let mut src = String::from("concept D0\n");
    for i in 1..=30 {
        let p = i - 1;
        src += &format!("concept L{i}:\n  sub D{p}\nconcept R{i}:\n  sub D{p}\nconcept D{i}:\n  sub L{i}, R{i}\n");
    }
    assert!(s003(&src).is_empty());
}

/// Only members of the cycle are flagged, not concepts that inherit from it.
#[test]
fn s003_inheriting_from_cycle_not_flagged() {
    let m = s003("concept A:\n  sub B\nconcept B:\n  sub A\nconcept E:\n  sub A\n");
    assert_eq!(m.len(), 2, "{m:?}");
    assert!(m.iter().all(|x| !x.contains("`E`")), "{m:?}");
}

#[test]
fn fact_unknown_type_one_s001() {
    let v = s001("concept A\nfact x a Ghost\n");
    assert_eq!(v.len(), 1, "{v:?}");
    assert!(v[0].message.contains("Ghost"), "{v:?}");
}

#[test]
fn fact_qualified_unknown_type_one_s001() {
    assert_eq!(s001("concept A\nfact x a org.Ghost\n").len(), 1);
}

#[test]
fn two_facts_same_unknown_type_two_s001() {
    assert_eq!(s001("concept A\nfact x a Ghost\nfact y a Ghost\n").len(), 2);
}

/// Fact types now follow the rule of concept parents and mapping types:
/// an external prefixed name and a built-in dimension are not S001.
#[test]
fn fact_dimension_or_external_prefix_no_s001() {
    assert_eq!(s001("concept A\nfact m a Mass\n").len(), 0);
    assert_eq!(
        s001("prefix <http://ex.org/#> as ex\nconcept A\nfact x a ex:Foo\n").len(),
        0
    );
}

#[test]
fn undeclared_type_is_flagged_without_fix() {
    // `Owner` is referenced as a property domain but never declared. This
    // pass flags the error; the "Declare concept" quick-fix now lives in
    // the `semantic/unresolved-type` lint rule (which knows the package
    // layout and can target the right file for a prefixed reference).
    let src = "\
concept Animal
property owns: Owner -> Animal
";
    let diags = s001(src);
    assert_eq!(diags.len(), 1, "expected one S001, got: {:?}", diags);
    assert!(diags[0].message.contains("Owner"));
    assert!(
        diags[0].fix.is_none(),
        "S001 no longer carries a fix — lint owns it, got: {:?}",
        diags[0].fix
    );
}

#[test]
fn well_known_dimension_name_is_not_flagged_without_units_dlf() {
    // `Mass` is a built-in physical dimension name (dolfin_units::named_dimension);
    // it must resolve even with no `concept Mass` declared anywhere in the
    // package (i.e. without dropping `units.dlf` into the project).
    let src = "\
concept Animal:
  has weight: Mass
";
    let diags = s001(src);
    assert!(diags.is_empty(), "expected no S001 for a well-known dimension name, got: {:?}", diags);
}
