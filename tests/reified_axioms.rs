//! Axioms on reified properties (step 4/6): `reflexive` / `transitive`
//! follow the link a property's edges have (its own, or its reified inverse
//! partner's), and inherited required annotations (`inverse of`, `sub`).
//! A plain `p sub r` inherits `r`'s annotations: no S037 for it (S037 is a
//! domain / range mismatch), its edges are S038's.
use dolfin_analysis::infer::TypeIndex;
use dolfin_analysis::{analyze, analyze_with_index, Diagnostic, DiagnosticCode, Severity, SymbolIndex};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn diags(src: &str, code: DiagnosticCode) -> Vec<Diagnostic> {
    analyze(parse(src)).diagnostics.into_iter().filter(|d| d.code == code).collect()
}

fn count(src: &str, code: DiagnosticCode) -> usize {
    diags(src, code).len()
}

const P: &str = "concept Person\nconcept Company\n";
const LENDS: &str = "property lends: any Person -> any Person\n  has amount: one decimal\n";
const USES: &str = "concept Recipe\nconcept Ingredient\nproperty uses: any Recipe -> any Ingredient\n  has q: one float\n";

// Reflexive
#[test]
fn reflexive_optional_only_ok() {
    let s = format!("{P}property knows: any Person -> any Person\n  reflexive\n  has since: optional date\n");
    assert_eq!(count(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 0);
}
#[test]
fn reflexive_required_rejected() {
    let s = format!("{P}property knows: any Person -> any Person\n  reflexive\n  has since: one date\n");
    assert_eq!(count(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 1);
}
#[test]
fn reflexive_with_bare_annotation_is_refused() {
    // No cardinality keyword = required, 1..* (decision 2026-11-21).
    let s = format!("{P}property knows: any Person -> any Person\n  reflexive\n  has since: date\n");
    assert_eq!(count(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 1);
}
#[test]
fn reflexive_optional_with_role_keys_ok() {
    // `has key {p}_source` keys a role: it is no required annotation.
    let s = format!(
        "{P}property knows: any Person -> any Person\n  reflexive\n  has since: optional date\n  has key knows_source: Person\n  has key knows_target: Person\n"
    );
    assert_eq!(count(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 0);
}
#[test]
fn reflexive_inverse_partner_inherits_required_and_names_origin() {
    let s = format!("{P}{LENDS}property borrows_from: any Person -> any Person\n  inverse of lends\n  reflexive\n");
    let d = diags(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("`lends`") && d[0].message.contains("`amount`"), "{}", d[0].message);
    let span = d[0].span.unwrap();
    assert_eq!(span.start.line, 7, "on the `reflexive` line");
}
#[test]
fn reflexive_inverse_declared_on_reified_side() {
    let s = format!(
        "{P}property lends: any Person -> any Person\n  has amount: one decimal\n  inverse of borrows_from\nproperty borrows_from: any Person -> any Person\n  reflexive\n"
    );
    assert_eq!(count(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 1);
}
#[test]
fn reflexive_sub_inherits_required() {
    let s = format!("{USES}property main: any Recipe -> any Ingredient\n  sub uses\n  has rank: optional integer\n  reflexive\n");
    let d = diags(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED);
    assert_eq!(d.len(), 1);
    assert!(d[0].message.contains("`uses`"), "{}", d[0].message);
}
#[test]
fn reflexive_plain_sub_reified_no_s035() {
    // S035 reads the property's own link (`link_owner`): plain `main` has none.
    let s = format!("{USES}property main: any Recipe -> any Ingredient\n  sub uses\n  reflexive\n");
    assert_eq!(count(&s, DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED), 0);
    assert_eq!(count(&s, DiagnosticCode::SUB_DOMAIN_RANGE), 0);
}

// Transitive
#[test]
fn transitive_reified_optional_warns() {
    let s = format!("{P}property knows: any Person -> any Person\n  has since: optional date\n  transitive\n");
    let d = diags(&s, DiagnosticCode::REIFIED_TRANSITIVE);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].severity, Severity::Warning);
}
#[test]
fn transitive_inverse_partner_required_is_error() {
    // LENDS: `amount: one decimal` is required.
    let s = format!("{P}{LENDS}property borrows_from: any Person -> any Person\n  inverse of lends\n  transitive\n");
    let d = diags(&s, DiagnosticCode::REIFIED_TRANSITIVE);
    assert_eq!(d.len(), 1);
    assert!(d[0].message.contains("`lends`") && d[0].message.contains("`amount`"), "{}", d[0].message);
    assert_eq!(d[0].severity, Severity::Error);
}
#[test]
fn transitive_inverse_partner_optional_warns() {
    let s = format!(
        "{P}property knows: any Person -> any Person\n  has since: optional date\nproperty known_by: any Person -> any Person\n  inverse of knows\n  transitive\n"
    );
    let d = diags(&s, DiagnosticCode::REIFIED_TRANSITIVE);
    assert_eq!(d.len(), 1);
    assert!(d[0].message.contains("`knows`"), "{}", d[0].message);
    assert_eq!(d[0].severity, Severity::Warning);
}
#[test]
fn transitive_sub_inherits_required() {
    let s = format!("{USES}property main: any Recipe -> any Ingredient\n  sub uses\n  has rank: optional integer\n  transitive\n");
    let d = diags(&s, DiagnosticCode::REIFIED_TRANSITIVE);
    assert_eq!(d.len(), 1);
    assert!(d[0].message.contains("`uses`") && d[0].message.contains("`q`"), "{}", d[0].message);
    assert_eq!(d[0].severity, Severity::Error);
}
#[test]
fn transitive_plain_sub_reified_optional_ok() {
    let s = format!(
        "{P}property knows: any Person -> any Person\n  has since: optional date\nproperty friend: any Person -> any Person\n  sub knows\n  transitive\n"
    );
    assert_eq!(count(&s, DiagnosticCode::REIFIED_TRANSITIVE), 0);
}

// Kept from step 1
#[test]
fn has_on_both_inverse_sides_rejected() {
    let s = format!("{P}{LENDS}property borrows_from: any Person -> any Person\n  has note: optional string\n  inverse of lends\n");
    assert_eq!(count(&s, DiagnosticCode::INVERSE_BOTH_ANNOTATED), 1);
}
#[test]
fn symmetric_person_company_warns() {
    let s = format!("{P}property works_with: any Person -> any Company\n  symmetric\n  has since: optional date\n");
    let d = diags(&s, DiagnosticCode::SYMMETRIC_SIDES_MISMATCH);
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].severity, dolfin_analysis::Severity::Warning);
    let same = format!("{P}property works_with: any Person -> any Person\n  symmetric\n  has since: optional date\n");
    assert_eq!(count(&same, DiagnosticCode::SYMMETRIC_SIDES_MISMATCH), 0);
    // Plain symmetric properties are left alone.
    let plain = format!("{P}property works_with: any Person -> any Company\n  symmetric\n");
    assert_eq!(count(&plain, DiagnosticCode::SYMMETRIC_SIDES_MISMATCH), 0);
}
#[test]
fn plain_sub_reified_required_ok() {
    let s = format!("{USES}property main: any Recipe -> any Ingredient\n  sub uses\n");
    assert_eq!(count(&s, DiagnosticCode::SUB_DOMAIN_RANGE), 0);
}
#[test]
fn plain_sub_reified_optional_ok() {
    let s = format!(
        "{P}property knows: any Person -> any Person\n  has since: optional date\nproperty friend: any Person -> any Person\n  sub knows\n"
    );
    assert_eq!(count(&s, DiagnosticCode::SUB_DOMAIN_RANGE), 0);
}
#[test]
fn inverse_plus_sub_reified_required_ok() {
    let s = format!(
        "{P}{LENDS}property owes: any Person -> any Person\n  has amount: one decimal\nproperty borrows_from: any Person -> any Person\n  inverse of lends\n  sub owes\n"
    );
    assert_eq!(count(&s, DiagnosticCode::SUB_DOMAIN_RANGE), 0);
}
#[test]
fn cross_file_inverse_inherits_required() {
    let lib = parse(&format!("{P}{LENDS}"));
    let main = parse("property borrows_from: any lib.Person -> any lib.Person\n  inverse of lib.lends\n  reflexive\n");
    let mut index = SymbolIndex::default();
    index.add_file("lib.dlf", &lib);
    index.add_file("main.dlf", &main);
    let n = analyze_with_index(&main, index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::REIFIED_REFLEXIVE_REQUIRED)
        .count();
    assert_eq!(n, 1);
}

// TypeIndex walks
#[test]
fn effective_annotations_terminates_on_cycle_and_walks_inverses() {
    let f = parse(&format!(
        "{P}{LENDS}property borrows_from: any Person -> any Person\n  inverse of lends\nproperty pa: Person -> Person\n  has x: optional string\n  sub pb\nproperty pb: Person -> Person\n  has y: one string\n  sub pa\n"
    ));
    let ns = rowl::QualifiedName::default();
    let idx = TypeIndex::build([(&ns, &f)]);
    let id = |n: &str| idx.prop_id(n).unwrap();
    let names = |p| idx.effective_annotations(p).into_iter().map(|(_, a)| a.name.clone()).collect::<Vec<_>>();
    assert_eq!(names(id("borrows_from")), ["amount"]);
    assert_eq!(idx.link_owner(id("borrows_from")), Some(id("lends")));
    assert_eq!(names(id("pa")), ["x", "y"]);
    assert_eq!(names(id("pb")), ["y", "x"]);
    assert_eq!(idx.effective_required(id("pa")).map(|(o, _)| o), Some(id("pb")));
}
