use super::*;

// ── Mapping `to:` templates (spec §5, benefit #2) ────────────────────────

fn all_diags(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
}

const MAPPING_SCHEMA: &str = "\
concept Stop:
  has name: one string
  has route: optional int
";

/// The whole point of Phase 6: a typo'd property inside `to:` is an error,
/// with the same S004 shape a hand-written fact would get.
#[test]
fn typo_property_in_mapping_template_emits_s004() {
    let src = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
    fact ap:{{?id}} a Stop
      nmae ?label
"
    );
    let diags: Vec<_> = all_diags(&src)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .collect();
    assert_eq!(diags.len(), 1, "expected exactly one S004, got: {:?}", diags);
    assert!(diags[0].message.contains("nmae"), "{}", diags[0].message);
    assert!(
        diags[0].message.contains("mapping template `ap:{?id}`"),
        "the diagnostic must name the template it came from: {}",
        diags[0].message
    );
    // …and the same diagnostic a hand-written fact with the same typo gets,
    // down to the code and the "did you mean …?" affordance.
    let hand_written = format!(
        "{MAPPING_SCHEMA}
fact zaventem a Stop
  nmae \"Zaventem\"
"
    );
    // Errors only: the fact also gets the "Declare property" companion hint.
    let fact_diags: Vec<_> = all_diags(&hand_written)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY && d.severity == Severity::Error)
        .collect();
    assert_eq!(fact_diags.len(), 1);
    assert_eq!(diags[0].severity, fact_diags[0].severity);
    assert_eq!(diags[0].help, fact_diags[0].help);
    assert_eq!(
        diags[0].message.replace("mapping template `ap:{?id}`", "fact `zaventem`"),
        fact_diags[0].message,
    );
}

/// The correctly-spelled version of the same mapping is clean.
#[test]
fn known_property_in_mapping_template_is_clean() {
    let src = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
    fact ap:{{?id}} a Stop
      name ?label
"
    );
    let diags = all_diags(&src);
    assert!(diags.is_empty(), "expected no diagnostics, got: {:?}", diags);
}

/// An unknown concept after `a` is an error too, exactly as in a fact.
#[test]
fn unknown_type_in_mapping_template_emits_s001() {
    let src = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
  to:
    fact ap:{{?id}} a Stpo
"
    );
    let diags: Vec<_> = all_diags(&src)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE)
        .collect();
    assert_eq!(
        diags.len(),
        1,
        "expected one unresolved-type diagnostic for `Stpo`, got: {diags:?}"
    );
    assert!(diags[0].message.contains("Stpo"), "{diags:?}");
}

/// The spec §10 example is written entirely against external vocabularies
/// (`transit:`, `wgs84_pos:`), which the package cannot declare. It must
/// analyse clean — an error on it would light up the canonical example in
/// every editor.
#[test]
fn spec_example_mapping_has_no_diagnostics() {
    let src = "\
prefix <http://airport.example.com/> as ap
prefix <http://vocab.org/transit/terms/> as transit
prefix <http://www.w3.org/2003/01/geo/wgs84_pos#> as wgs84_pos

mapping from <package://Airport.csv> as CSV
  map:
    id as ?id
    stop as ?stop
    latitude as ?lat
    longitude as ?long
  to:
    fact ap:{?id} a transit:Stop
      transit:route {?stop} as int
      wgs84_pos:lat {?lat}
      wgs84_pos:long {?long}
";
    let diags = all_diags(src);
    assert!(diags.is_empty(), "expected no diagnostics, got: {:?}", diags);
}

/// Two mappings reading the same CSV are not a duplicate declaration — a
/// mapping declares no name at all.
#[test]
fn two_mappings_are_not_duplicate_declarations() {
    let src = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
  to:
    fact ap:{{?id}} a Stop

mapping from <package://stops.csv> as CSV
  map:
    id as ?id
  to:
    fact bp:{{?id}} a Stop
"
    );
    let diags: Vec<_> = all_diags(&src)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::DUPLICATE_DECLARATION)
        .collect();
    assert!(diags.is_empty(), "unexpected duplicate diagnostics: {:?}", diags);
}

/// The `to:` walk is format-blind: a JSON or XPath mapping (`for each`,
/// path bindings) gets exactly the diagnostics of the same CSV mapping.
#[allow(clippy::type_complexity)]
fn csv_vs_json(
    to: &str,
) -> (Vec<(DiagnosticCode, String)>, Vec<(DiagnosticCode, String)>, Vec<(DiagnosticCode, String)>) {
    let csv = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.csv> as CSV
  map:
    id as ?id
    label as ?label
  to:
{to}"
    );
    let json = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.json> as JSONPath
  for each \"$.stops[?(@.id)]\"
  map:
    \"$.id\" as ?id
    \"$['label?']\" as ?label
  to:
{to}"
    );
    let xpath = format!(
        "{MAPPING_SCHEMA}
mapping from <package://stops.xml> as XPath
  for each \"//stop[@kind='a?b']\"
  map:
    \"@id\" as ?id
    \"label[2]/text()\" as ?label
  to:
{to}"
    );
    let codes = |src: &str| all_diags(src).into_iter().map(|d| (d.code, d.message)).collect();
    (codes(&csv), codes(&json), codes(&xpath))
}

/// `resolve_mapping`: an unknown type after `a` resolves the same way
/// for CSV, JSON and XPath.
#[test]
fn json_mapping_resolves_types_like_csv() {
    let (csv, json, xpath) = csv_vs_json("    fact ap:{?id} a Stpo\n      name ?label\n");
    assert!(csv.iter().any(|(c, m)| *c == DiagnosticCode::UNRESOLVED_TYPE && m.contains("Stpo")), "{csv:?}");
    assert_eq!(csv, json);
    assert_eq!(csv, xpath);
}

/// `check_mapping`: a typo'd property is the same S004 for CSV, JSON
/// and XPath.
#[test]
fn json_mapping_validates_like_csv() {
    let (csv, json, xpath) = csv_vs_json("    fact ap:{?id} a Stop\n      nmae ?label\n");
    assert!(csv.iter().any(|(c, _)| *c == DiagnosticCode::UNKNOWN_PROPERTY), "{csv:?}");
    assert_eq!(csv, json);
    assert_eq!(csv, xpath);
    let (csv, json, xpath) = csv_vs_json("    fact ap:{?id} a Stop\n      name ?label\n");
    assert!(csv.is_empty() && json.is_empty() && xpath.is_empty(), "{csv:?} / {json:?} / {xpath:?}");
}

/// Spreadsheet mappings (S5) resolve and validate exactly like the same CSV
/// mapping: `sheet` / `header row` change nothing in the `to:` walk.
#[test]
fn sheet_mapping_validates_like_csv() {
    for to in [
        "    fact ap:{?id} a Stpo\n      name ?label\n",
        "    fact ap:{?id} a Stop\n      nmae ?label\n",
        "    fact ap:{?id} a Stop\n      name ?label\n",
    ] {
        let (csv, _, _) = csv_vs_json(to);
        for format in ["XLSX", "ODS"] {
            let sheet = format!(
                "{MAPPING_SCHEMA}
mapping from <package://stops.xlsx> as {format}
  sheet \"Stops ?id\"
  header row 3
  map:
    id as ?id
    label as ?label
  to:
{to}"
            );
            let got: Vec<_> = all_diags(&sheet).into_iter().map(|d| (d.code, d.message)).collect();
            assert_eq!(got, csv, "{format}: {to}");
        }
    }
}

/// Diagnostics with import `http://ex.org/hr` (namespace `org.hr`,
/// stem `http://ex.org/hr#`) defining only `Employee`.
fn with_hr_import(src: &str) -> Vec<Diagnostic> {
    with_import(src, &["Employee"], &[]).0
}

/// Diagnostics and resolution with import `http://ex.org/hr` (namespace
/// `org.hr`, stem `http://ex.org/hr#`) defining `defined`, of which
/// `properties` are properties.
fn with_import(
    src: &str,
    defined: &[&str],
    properties: &[&str],
) -> (Vec<Diagnostic>, crate::resolve::ResolvedFile) {
    let file = parse(src);
    let mut index = make_index(&file);
    let iris = |names: &[&str]| names.iter().map(|n| format!("http://ex.org/hr#{n}")).collect();
    index.set_imports(&[rowl::ImportedOntology {
        iri: "http://ex.org/hr".to_string(),
        version: None,
        namespaces: vec![(
            rowl::QualifiedName::new(vec!["org".into(), "hr".into()], None),
            "http://ex.org/hr#".to_string(),
        )],
        defined: iris(defined),
        properties: iris(properties),
        ..Default::default()
    }]);
    let resolved = make_resolved(&file, &index);
    (validate(&file, &index, &resolved), resolved)
}

#[test]
fn fact_with_imported_properties_and_nested_hints_adds_no_diagnostic() {
    let src = "prefix org.hr as hr\n\
fact alice a hr:Employee\n  hr:worksFor alice\n  is hr:worksFor of alice\n  aCreation [\n    a Creation\n    hr:aCreation [\n      a Nowhere\n      rdfs:label \"x\"\n    ]\n  ]\n";
    let (diags, resolved) =
        with_import(src, &["Employee", "Creation", "worksFor", "aCreation"], &["worksFor", "aCreation"]);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(resolved.unresolved().count(), 0);
    let iris: Vec<_> = resolved.refs.iter().filter_map(|r| r.resolved.as_deref()).collect();
    for iri in ["http://ex.org/hr#worksFor", "http://ex.org/hr#aCreation", "http://ex.org/hr#Creation"] {
        assert!(iris.contains(&iri), "{iri} not in {iris:?}");
    }
}

#[test]
fn fact_bare_property_defined_by_one_import_is_not_unknown() {
    let src = "prefix org.hr as hr\nfact a1 a hr:Employee\n  worksFor a1\n";
    let (diags, _) = with_import(src, &["Employee", "worksFor"], &["worksFor"]);
    assert!(diags.iter().all(|d| d.code != DiagnosticCode::UNKNOWN_PROPERTY), "{diags:?}");
}

#[test]
fn symbol_not_exported_by_import_is_flagged() {
    for src in [
        "prefix <http://ex.org/hr#> as hr\nconcept Boss:\n  sub hr:Ghost\n",
        "prefix org.hr as hr\nconcept Boss:\n  sub hr:Ghost\n",
        "concept Boss:\n  sub org.hr.Ghost\n",
    ] {
        let diags = with_hr_import(src);
        assert_eq!(diags.len(), 1, "{src}: {diags:?}");
        assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
        assert!(diags[0].message.contains("`http://ex.org/hr`"), "{}", diags[0].message);
    }
}

/// Diagnostics with FOAF imported (namespace `com.xmlns.foaf`) defining
/// only `Agent` and `name`.
fn with_foaf_import(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let mut index = make_index(&file);
    index.set_imports(&[rowl::ImportedOntology {
        iri: "http://xmlns.com/foaf/0.1/".to_string(),
        version: None,
        namespaces: vec![(
            rowl::QualifiedName::new(vec!["com".into(), "xmlns".into(), "foaf".into()], None),
            "http://xmlns.com/foaf/0.1/".to_string(),
        )],
        defined: ["http://xmlns.com/foaf/0.1/Agent", "http://xmlns.com/foaf/0.1/name"]
            .map(String::from)
            .into(),
        ..Default::default()
    }]);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
}

#[test]
fn standard_prefix_into_import_is_checked() {
    for src in ["concept Gadget:\n  sub foaf:Agentx\n", "concept Gadget:\n  sub foaf.Agentx\n"] {
        let diags = with_foaf_import(src);
        assert_eq!(diags.len(), 1, "{src}: {diags:?}");
        assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
        assert!(diags[0].message.contains("is not defined by import `http://xmlns.com/foaf/0.1/`"), "{}", diags[0].message);
    }
    for src in [
        "concept Gadget:\n  sub foaf:Agent\n",
        "concept Gadget:\n  sub owl:Thing\n",
        // The file's own `foaf` prefix wins: not FOAF, unchecked.
        "prefix <http://ex.org/f#> as foaf\nconcept Gadget:\n  sub foaf:Agentx\n",
    ] {
        let diags = with_foaf_import(src);
        assert!(diags.is_empty(), "{src}: {diags:?}");
    }
}

#[test]
fn symbol_exported_by_import_is_clean() {
    for src in [
        "prefix <http://ex.org/hr#> as hr\nconcept Boss:\n  sub hr:Employee\n",
        "prefix org.hr as hr\nconcept Boss:\n  sub hr:Employee\n",
        "concept Boss:\n  sub org.hr.Employee\n",
    ] {
        assert!(with_hr_import(src).is_empty(), "{src}");
    }
}

/// `with p: = hr:x` checks the value against the import like a type name;
/// a bare value is a local fact and stays clean.
#[test]
fn restriction_value_into_import_is_checked() {
    // any: doc1 sets no knows; this test is about import resolution, not S010.
    let base = "prefix <http://ex.org/hr#> as hr\nconcept Person:\n  has knows: any Person\nfact doc1 a Person\nconcept Boss:\n";
    let diags = with_hr_import(&format!("{base}  sub Person with knows: = hr:Ghost\n"));
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
    assert!(diags[0].message.contains("`hr:Ghost` is not defined by import"), "{}", diags[0].message);
    assert!(diags[0].span.is_some(), "{diags:?}");
    for v in ["hr:Employee", "doc1"] {
        let diags = with_hr_import(&format!("{base}  sub Person with knows: = {v}\n"));
        assert!(diags.is_empty(), "{v}: {diags:?}");
    }
}

#[test]
fn alias_resolves_through_import() {
    let ok = "prefix org.hr as hr\nalias hr:Employee as Emp\nconcept X:\n  sub Emp\n";
    assert!(with_hr_import(ok).is_empty());
    // A bad target is reported on the alias line (dolfin-lsp-core), not at `sub G`.
    let bad = "prefix org.hr as hr\nalias hr:Ghost as G\nconcept X:\n  sub G\n";
    assert!(with_hr_import(bad).is_empty());
}

/// Fact and mapping types resolve through prefixes and aliases into the
/// import like `sub` does: clean when defined, S012 (once) when not.
#[test]
fn fact_and_mapping_types_resolve_through_import() {
    for ty in ["hr:Employee", "org.hr.Employee", "Emp"] {
        let src = format!("prefix org.hr as hr\nalias hr:Employee as Emp\nfact bob a {ty}\n");
        assert!(with_hr_import(&src).is_empty(), "{src}: {:?}", with_hr_import(&src));
    }
    let diags = with_hr_import("prefix org.hr as hr\nfact bob a hr:Ghost\n");
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, DiagnosticCode::NOT_DEFINED_BY_IMPORT);
    // Quoted as written: colon for a prefixed name, dots for a dotted one.
    assert!(diags[0].message.contains("`hr:Ghost` is not defined by import"), "{}", diags[0].message);
    assert!(!diags[0].message.contains("hr.Ghost"), "{}", diags[0].message);
    let diags = with_hr_import("fact bob a org.hr.Ghost\n");
    assert!(diags[0].message.contains("`org.hr.Ghost` is not defined by import"), "{}", diags[0].message);
    let diags = with_hr_import("fact bob a Nope\n");
    let s001: Vec<_> = diags.iter().filter(|d| d.code == DiagnosticCode::UNRESOLVED_TYPE).collect();
    assert_eq!(s001.len(), 1, "{diags:?}");
    assert!(s001[0].message.contains("Nope"), "{diags:?}");
    // Mapping `to:` types: an unprefixed alias of an import type.
    let mapping = "prefix org.hr as hr\nalias hr:Employee as Emp\n\
            mapping from <package://e.csv> as CSV\n  map:\n    id as ?id\n  to:\n    fact e:{?id} a Emp\n";
    assert!(with_hr_import(mapping).is_empty(), "{:?}", with_hr_import(mapping));
}

#[test]
fn prefix_outside_imports_stays_opaque() {
    let src = "prefix <http://other.org/x#> as x\nconcept Boss:\n  sub x:Anything\n";
    assert!(with_hr_import(src).is_empty());
}
