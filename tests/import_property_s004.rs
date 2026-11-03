//! S004 accepts a property defined by a direct import: prefixed, or bare when
//! exactly one import defines that local name. Two imports → ambiguous error.
use dolfin_analysis::{analyze_with_index, DiagnosticCode, SymbolIndex};
use rowl::{ImportedOntology, QualifiedName};

fn import(iri: &str, ns: &[&str], props: &[&str]) -> ImportedOntology {
    let stem = format!("{iri}#");
    let defined: std::collections::HashSet<String> =
        ["Activite"].iter().chain(props).map(|n| format!("{stem}{n}")).collect();
    ImportedOntology {
        iri: iri.to_string(),
        namespaces: vec![(QualifiedName::new(ns.iter().map(|s| s.to_string()).collect(), None), stem.clone())],
        properties: props.iter().map(|n| format!("{stem}{n}")).collect(),
        defined,
        ..Default::default()
    }
}

fn s004(src: &str, imports: &[ImportedOntology]) -> Vec<String> {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let file = parsed.ontology.unwrap();
    let mut index = SymbolIndex::default();
    index.add_file("activite.dlf", &file);
    index.set_imports(imports);
    analyze_with_index(file, index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .map(|d| d.message)
        .collect()
}

const HEAD: &str = "prefix org.agri as agri\nconcept ActiviteFertilisation:\n  sub agri:Activite\n";

#[test]
fn imported_property_resolves() {
    let one = [import("http://ex.org/agri", &["org", "agri"], &["aCreation"])];
    // (a) prefixed, through a dotted name or an alias, (b) bare and unique
    for prop in ["agri:aCreation", "org.agri.aCreation", "Cr", "aCreation"] {
        let src = format!("{HEAD}alias agri:aCreation as Cr\nfact f a ActiviteFertilisation\n  {prop} 3\n");
        assert!(s004(&src, &one).is_empty(), "{prop}: {:?}", s004(&src, &one));
    }
}

#[test]
fn bare_property_of_two_imports_is_ambiguous() {
    let two = [
        import("http://ex.org/agri", &["org", "agri"], &["aCreation"]),
        import("http://ex.org/other", &["org", "other"], &["aCreation"]),
    ];
    let d = s004(&format!("{HEAD}fact f a ActiviteFertilisation\n  aCreation 3\n"), &two);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("ambiguous property `aCreation`"), "{d:?}");
}

#[test]
fn typo_is_still_s004() {
    let one = [import("http://ex.org/agri", &["org", "agri"], &["aCreation"])];
    let d = s004(&format!("{HEAD}fact f a ActiviteFertilisation\n  aCreaton 3\n"), &one);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].contains("unknown property `aCreaton`"), "{d:?}");
}

#[test]
fn imported_concept_is_not_a_property() {
    let one = [import("http://ex.org/agri", &["org", "agri"], &[])];
    let d = s004(&format!("{HEAD}fact f a ActiviteFertilisation\n  Activite 3\n"), &one);
    assert_eq!(d.len(), 1, "{d:?}");
}
