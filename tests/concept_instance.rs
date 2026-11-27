//! `a T` and value lines in a concept body (OWL 2 punning): `a T` resolves
//! like `sub`, value lines get the diagnostics of a fact with the same types.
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

/// Sorted codes, S001/S002 removed (the fact and concept versions differ there).
fn body_codes(src: &str) -> Vec<String> {
    let mut v: Vec<String> = codes(src)
        .into_iter()
        .map(|(c, _)| c)
        .filter(|c| *c != DiagnosticCode::UNRESOLVED_TYPE && *c != DiagnosticCode::DUPLICATE_DECLARATION)
        .map(|c| c.to_string())
        .collect();
    v.sort();
    v
}

#[track_caller]
fn same_as_fact(head: &str, concept_body: &str, fact_body: &str, expected: DiagnosticCode) {
    let c = body_codes(&format!("{head}{concept_body}"));
    let f = body_codes(&format!("{head}{fact_body}"));
    let expected = expected.to_string();
    assert!(f.contains(&expected), "fact version lacks {expected}: {f:?}");
    assert!(c.contains(&expected), "concept version lacks {expected}: {c:?}");
    assert_eq!(c, f);
}

#[test]
fn unknown_instance_type_is_s001() {
    let d = codes("concept Dog:\n  a Ghost\n");
    assert_eq!(
        d.iter().filter(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Ghost")).count(),
        1,
        "{d:?}"
    );
}

#[test]
fn goal_example_is_clean() {
    let d = codes("concept ConservationStatus:\n  has iucnCode: one string\n\nconcept Animal\n\nconcept Dog:\n  a ConservationStatus\n  sub Animal\n  iucnCode \"LC\"\n  has name: string\n");
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn wrong_value_type_matches_fact() {
    same_as_fact(
        "concept Tagged:\n  has tags: list of string\n",
        "concept Dog:\n  a Tagged\n  tags \"x\"\n",
        "fact rex a Tagged\n  tags \"x\"\n",
        DiagnosticCode::LIST_VALUE,
    );
}

#[test]
fn unknown_property_matches_fact() {
    same_as_fact(
        "concept Tagged:\n  has tags: list of string\n",
        "concept Dog:\n  a Tagged\n  ghost 1\n",
        "fact rex a Tagged\n  ghost 1\n",
        DiagnosticCode::UNKNOWN_PROPERTY,
    );
}

#[test]
fn bad_quantity_matches_fact() {
    same_as_fact(
        "concept Vehicle\n",
        "concept Car:\n  a Vehicle\n  topSpeed quantity(42 zonks)\n",
        "fact car a Vehicle\n  topSpeed quantity(42 zonks)\n",
        DiagnosticCode::INVALID_QUANTITY,
    );
}

#[test]
fn bad_date_matches_fact() {
    same_as_fact(
        "concept Person\n",
        "concept Bob:\n  a Person\n  birthDate date(nonsense)\n",
        "fact bob a Person\n  birthDate date(nonsense)\n",
        DiagnosticCode::INVALID_TEMPORAL,
    );
}

#[test]
fn concept_value_resolves() {
    let d = codes("concept ConservationStatus\nconcept Holder:\n  has status: ConservationStatus\nconcept Dog:\n  a ConservationStatus\nfact h a Holder\n  status Dog\n");
    assert!(d.is_empty(), "{d:?}");
    // as a value line of another concept body
    let d = codes("concept ConservationStatus\nconcept Holder:\n  has status: ConservationStatus\nconcept Dog:\n  a ConservationStatus\nconcept Kennel:\n  a Holder\n  status Dog\n");
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn fact_and_concept_same_name_still_s002() {
    let d = codes("concept Dog\nfact Dog a Dog\n");
    assert!(d.iter().any(|(c, _)| *c == DiagnosticCode::DUPLICATE_DECLARATION), "{d:?}");
}

#[test]
fn references_include_instance_type() {
    let src = "concept ConservationStatus\nconcept Dog:\n  a ConservationStatus\n";
    let refs = find_references_in_file(&parse(src), "ConservationStatus");
    assert!(refs.iter().any(|s| &src[s.start.offset..s.end.offset] == "ConservationStatus" && s.start.offset > 30), "{refs:?}");
}
