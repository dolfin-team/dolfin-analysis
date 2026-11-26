use super::*;
use rowl::parser::parse_ontology;

const QUERY: &str = "\
concept Etudiant:
  has numero: string
  has nom: string
query bulletin:
  ?e a Etudiant
    numero ?num
    nom ?nom
  return
    Numero ?num
    ?nom
";

fn diags(src: &str) -> Vec<Diagnostic> {
    let parsed = parse_ontology(src);
    let errors = format!("{:?}", parsed.errors());
    let file = parsed.ontology.unwrap_or_else(|| panic!("parse failed: {errors}"));
    let index = SymbolIndex::from_file(&file);
    let resolved = crate::resolve::resolve_file(&file, &index);
    validate(&file, &index, &resolved)
}

/// The source text each diagnostic of `code` points at.
fn at(src: &str, code: DiagnosticCode) -> Vec<String> {
    diags(src)
        .into_iter()
        .filter(|d| d.code == code)
        .map(|d| {
            let s = d.span.expect("span");
            src[s.start.offset..s.end.offset].to_string()
        })
        .collect()
}

fn export_codes(src: &str) -> Vec<DiagnosticCode> {
    diags(src).into_iter().map(|d| d.code).filter(|c| matches!(c, DiagnosticCode::Semantic(21..=28))).collect()
}

fn named(map: &str, to: &str) -> String {
    format!("{QUERY}\nexport\n  from query bulletin\n{map}  to:\n{to}")
}

#[test]
fn clean_named_and_inline_exports() {
    let src = named("  map:\n    \"Numéro\" as ?num\n    Nom as ?nom as string\n", "    <export://b.xlsx> as XLSX\n    sheet \"S1\"\n");
    assert_eq!(export_codes(&src), vec![]);
    let src = format!("{QUERY}\nexport\n  from query bulletin\n  to:\n    <export://b.csv> as CSV\n");
    assert_eq!(export_codes(&src), vec![]);
    let src = format!(
        "{QUERY}\nexport\n  from:\n    ?e a Etudiant\n      nom ?nom\n  map:\n    \"$.nom\" as ?nom\n      order desc\n  to:\n    <export://dir/b.json> as JSONPath\n    for each \"$.etudiants[*]\"\n"
    );
    assert_eq!(export_codes(&src), vec![]);
}

#[test]
fn unknown_query_s021() {
    let src = format!("{QUERY}\nexport\n  from query bultin\n  to:\n    <export://b.csv> as CSV\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_UNKNOWN_QUERY), vec!["bultin"]);
    // a concept is not a query
    let src = format!("{QUERY}\nexport\n  from query Etudiant\n  to:\n    <export://b.csv> as CSV\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_UNKNOWN_QUERY), vec!["Etudiant"]);
}

fn s021(src: &str) -> Vec<Diagnostic> {
    diags(src).into_iter().filter(|d| d.code == DiagnosticCode::EXPORT_UNKNOWN_QUERY).collect()
}

#[test]
fn unknown_query_s021_suggests_close_query() {
    let src = format!("{QUERY}\nexport\n  from query bultin\n  to:\n    <export://b.csv> as CSV\n");
    let d = s021(&src);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].help.as_deref().unwrap_or("").contains("did you mean `bulletin`?"), "{:?}", d[0].help);
    let fix = d[0].fix.as_ref().expect("S021 fix");
    assert_eq!(fix.edits.len(), 1);
    assert_eq!(fix.edits[0].replacement, "bulletin");
    // Fix anchors on the name only, not the whole `from …` line.
    let sp = &fix.edits[0].span;
    assert_eq!(&src[sp.start.offset..sp.end.offset], "bultin");
}

#[test]
fn unknown_query_s021_no_suggestion_when_far_or_concept() {
    for name in ["zzzzzz", "Etudiant"] {
        let src = format!("{QUERY}\nexport\n  from query {name}\n  to:\n    <export://b.csv> as CSV\n");
        let d = s021(&src);
        assert_eq!(d.len(), 1, "{name}: {d:?}");
        assert!(d[0].help.is_none() && d[0].fix.is_none(), "{name}: {:?}", d[0]);
    }
}

#[test]
fn unbound_column_s022() {
    // checked against the returned variable, not the `Numero` label
    let src = named("  map:\n    Numero as ?Numero\n    N as ?num\n", "    <export://b.csv> as CSV\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_UNBOUND_COLUMN), vec!["Numero as ?Numero"]);
    let src = format!("{QUERY}\nexport\n  from:\n    ?e a Etudiant\n      nom ?nom\n  map:\n    Nom as ?nom\n    X as ?num\n  to:\n    <export://b.csv> as CSV\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_UNBOUND_COLUMN), vec!["X as ?num"]);
}

#[test]
fn modifiers_with_named_query_s023() {
    let src = named("  map:\n    N as ?num\n      order asc\n", "    <export://b.csv> as CSV\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_MODIFIER_ON_NAMED), vec!["N as ?num"]);
    let src = named("  map:\n    N as ?num\n    limit 3\n", "    <export://b.csv> as CSV\n");
    let got = at(&src, DiagnosticCode::EXPORT_MODIFIER_ON_NAMED);
    assert_eq!(got.len(), 1);
    assert!(got[0].starts_with("map:"), "{got:?}");
}

#[test]
fn header_line_for_format_s024() {
    let src = named("", "    <export://b.csv> as CSV\n    sheet \"S\"\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_HEADER_LINE), vec!["sheet \"S\""]);
    let src = named("", "    <export://b.xlsx> as XLSX\n    for each \"$[*]\"\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_HEADER_LINE), vec!["for each \"$[*]\""]);
}

#[test]
fn header_row_and_inline_without_map_are_parse_errors() {
    let src = named("", "    <export://b.xlsx> as XLSX\n    header row 2\n");
    assert!(parse_ontology(&src).ontology.is_none());
    let src = format!("{QUERY}\nexport\n  from:\n    ?e a Etudiant\n  to:\n    <export://b.csv> as CSV\n");
    assert!(parse_ontology(&src).ontology.is_none());
}

#[test]
fn bad_target_s025() {
    for target in ["package://b.csv", "export://../b.csv", "export:///etc/b.csv", "export://a/../../b.csv", "export://"] {
        let src = named("", &format!("    <{target}> as CSV\n"));
        assert_eq!(at(&src, DiagnosticCode::EXPORT_BAD_TARGET), vec![format!("<{target}>")], "{target}");
    }
}

#[test]
fn duplicate_target_s026() {
    let two = |a: &str, b: &str| format!("{}\nexport\n  from query bulletin\n  to:\n{b}", named("", a));
    let src = two("    <export://b.csv> as CSV\n", "    <export://b.csv> as CSV\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_DUPLICATE_TARGET).len(), 1);
    let src = two("    <export://b.xlsx> as XLSX\n    sheet \"A\"\n", "    <export://b.xlsx> as XLSX\n    sheet \"A\"\n");
    assert_eq!(at(&src, DiagnosticCode::EXPORT_DUPLICATE_TARGET), vec!["<export://b.xlsx>"]);
    // distinct sheets of one workbook are fine
    let src = two("    <export://b.xlsx> as XLSX\n    sheet \"A\"\n", "    <export://b.xlsx> as XLSX\n    sheet \"B\"\n");
    assert!(at(&src, DiagnosticCode::EXPORT_DUPLICATE_TARGET).is_empty());
}

#[test]
fn json_path_not_writable_s027() {
    let src = named(
        "  map:\n    \"$.a.b\" as ?num\n    \"$..x\" as ?nom\n    nom as ?nom\n",
        "    <export://b.json> as JSONPath\n    for each \"$.a[0]\"\n",
    );
    assert_eq!(
        at(&src, DiagnosticCode::EXPORT_PATH_NOT_WRITABLE),
        vec!["\"$..x\" as ?nom", "nom as ?nom", "for each \"$.a[0]\""]
    );
}

#[test]
fn extension_mismatch_s028_is_a_warning() {
    let src = named("", "    <export://b.csv> as XLSX\n");
    let d: Vec<_> = diags(&src).into_iter().filter(|d| d.code == DiagnosticCode::EXPORT_EXTENSION_MISMATCH).collect();
    assert_eq!(d.len(), 1);
    assert_eq!(d[0].severity, dolfin_diagnostic::Severity::Warning);
    assert_eq!(at(&src, DiagnosticCode::EXPORT_EXTENSION_MISMATCH), vec!["<export://b.csv>"]);
}

#[test]
fn writable_paths() {
    assert!(rowl::mapping::writable_json_path("$.a", false));
    assert!(rowl::mapping::writable_json_path("$.a.b_c", false));
    assert!(!rowl::mapping::writable_json_path("$", false));
    assert!(!rowl::mapping::writable_json_path("$.a[*]", false));
    assert!(!rowl::mapping::writable_json_path("$.1a", false));
    assert!(rowl::mapping::writable_json_path("$[*]", true));
    assert!(rowl::mapping::writable_json_path("$.a.b[*]", true));
    assert!(!rowl::mapping::writable_json_path("$.a[*].b[*]", true));
    assert!(!rowl::mapping::writable_json_path("$.a", true));
}

// ── S032: `list(...)` fact values ─────────────────────────────────────────

// any: these list-shape tests leave follower / n unset (not about S010).
const LIST_ONTO: &str = "\
concept Algo:
  has steps: list of Step
  has follower: any Person
  has tags: set of string
  has path: list of int
  has n: any int

concept Person:
  has id: int

concept Step:
  has name: string

";

fn list_diags(facts: &str) -> Vec<Diagnostic> {
    diags(&format!("{LIST_ONTO}{facts}"))
}

fn list_at(facts: &str, code: DiagnosticCode) -> Vec<String> {
    at(&format!("{LIST_ONTO}{facts}"), code)
}

const LIST_FACTS_OK: &str = "\
fact a1 a Algo
  steps list(step3, step4)
  follower alice, bob
  tags \"a\", \"b\"
  path list(1, 2)

fact a2 a Algo
  steps list([
    a Step
    name \"step 1\"
  ], [
    a Step
    name \"Step 2\"
  ])

fact a3 a Algo
  steps list()

fact step3 a Step
  name \"Step 3\"

fact step4 a Step
  name \"Step 4\"

fact alice a Person
  id 0

fact bob a Person
  id 1
";

#[test]
fn list_valid_example_has_no_diagnostics() {
    // step3/step4 are forward references.
    let d = list_diags(LIST_FACTS_OK);
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn list_on_plain_or_set_field_is_error() {
    assert_eq!(list_at("fact x a Algo\n  follower list(alice)\nfact alice a Person\n  id 0\n", DiagnosticCode::LIST_VALUE), ["list(alice)"]);
    assert_eq!(list_at("fact x a Algo\n  tags list(\"a\")\n", DiagnosticCode::LIST_VALUE), ["list(\"a\")"]);
}

#[test]
fn several_or_bare_values_on_list_field_is_error() {
    let tail = "fact step3 a Step\n  name \"s\"\nfact step4 a Step\n  name \"s\"\n";
    assert_eq!(list_at(&format!("fact x a Algo\n  steps step3, step4\n{tail}"), DiagnosticCode::LIST_VALUE), ["steps step3, step4"]);
    assert_eq!(list_at(&format!("fact x a Algo\n  steps step3\n{tail}"), DiagnosticCode::LIST_VALUE).len(), 1);
}

#[test]
fn unknown_reference_in_list_is_error() {
    let d = list_diags("fact step3 a Step\n  name \"s\"\nfact x a Algo\n  steps list(step3, nope)\n");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].code, DiagnosticCode::UNRESOLVED_REFERENCE);
}

#[test]
fn wrong_literal_in_list_is_error() {
    assert_eq!(list_at("fact x a Algo\n  path list(1, \"x\")\n", DiagnosticCode::LIST_VALUE), ["\"x\""]);
    // int widens to float, not float to int.
    assert_eq!(list_at("fact x a Algo\n  path list(1, 2.0)\n", DiagnosticCode::LIST_VALUE), ["2.0"]);
}

#[test]
fn set_literals_checked_plain_not() {
    assert_eq!(list_at("fact x a Algo\n  tags \"a\", 3\n", DiagnosticCode::LIST_VALUE), ["3"]);
    // Known gap: plain fields get no literal check yet.
    assert!(list_at("fact x a Algo\n  n \"x\"\n", DiagnosticCode::LIST_VALUE).is_empty());
}

#[test]
fn nested_list_and_inverse_list_are_errors() {
    let tail = "fact step3 a Step\n  name \"s\"\n";
    assert_eq!(list_at(&format!("fact x a Algo\n  steps list(list(step3))\n{tail}"), DiagnosticCode::LIST_VALUE), ["list(step3)"]);
    assert_eq!(list_at(&format!("fact p a Person\n  is follower of list(a1)\nfact a1 a Algo\n"), DiagnosticCode::LIST_VALUE).len(), 1);
}

#[test]
fn typo_property_in_list_block_is_unknown_property() {
    let src = "fact x a Algo\n  steps list([\n    a Step\n    nmae \"x\"\n  ])\n";
    assert_eq!(list_at(src, DiagnosticCode::UNKNOWN_PROPERTY), ["nmae"]);
}
