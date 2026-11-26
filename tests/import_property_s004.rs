//! S004 accepts a property defined by a direct import: prefixed, or bare when
//! exactly one import defines that local name. Two imports → ambiguous error.
use dolfin_analysis::{analyze_with_index, Diagnostic, DiagnosticCode, SymbolIndex};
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
    s004_diags(src, imports).into_iter().map(|d| d.message).collect()
}

fn s004_diags(src: &str, imports: &[ImportedOntology]) -> Vec<Diagnostic> {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let file = parsed.ontology.unwrap();
    let mut index = SymbolIndex::default();
    index.add_file("activite.dlf", &file);
    index.set_imports(imports);
    analyze_with_index(&file, index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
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
    // A `has` line so a declare fix would have somewhere to go.
    let src = format!("{HEAD}  has name: string\nfact f a ActiviteFertilisation\n  aCreation 3\n");
    let d = s004_diags(&src, &two);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("ambiguous property `aCreation`"), "{d:?}");
    assert!(d[0].fix.is_none(), "no declare fix on an ambiguous import");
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

// ── "Declare property" fix across files ─────────────────────────────────────

/// The declare fix on `facts`'s S004, with `others` indexed as package files
/// and `facts` itself under `facts_key`.
fn declare_fix(facts_key: &str, facts: &str, others: &[(&str, &str)]) -> Option<dolfin_diagnostic::FixSuggestion> {
    let mut index = SymbolIndex::default();
    for (key, src) in others {
        index.add_file(key, &rowl::parser::parse_ontology(src).ontology.unwrap());
    }
    let file = rowl::parser::parse_ontology(facts).ontology.unwrap();
    index.add_file(facts_key, &file);
    analyze_with_index(&file, index)
        .diagnostics
        .into_iter()
        .filter_map(|d| d.fix)
        .find(|f| f.description.starts_with("Declare property"))
}

#[test]
fn cross_file_concept_edit_targets_other_file() {
    let animals = "concept Animal:\n  has name: string\n";
    let fix = declare_fix("facts.dlf", "fact rex a Animal\n  weight 12\n", &[("animals.dlf", animals)]).expect("fix");
    let e = &fix.edits[0];
    assert_eq!(e.file, "animals.dlf");
    assert_eq!(e.replacement, "\n  has weight: any int");
    assert_eq!(e.span.start.offset, animals.trim_end().len(), "end of the `has name` line");
}

#[test]
fn duplicate_fact_never_mixes_offsets() {
    // `rex` in both files, `Animal` only in b.dlf: the edit goes to b.dlf.
    let b = "concept Animal:\n  has name: string\nfact rex a Animal\n";
    let fix = declare_fix("a.dlf", "fact rex a Animal\n  weight 12\n", &[("b.dlf", b)]).expect("fix");
    assert_eq!(fix.edits[0].file, "b.dlf");
    assert_eq!(fix.edits[0].span.start.offset, "concept Animal:\n  has name: string".len());
}

#[test]
fn concept_in_both_current_and_other_uses_current() {
    let current = "concept Animal:\n    has name: string\nfact rex a Animal\n  weight 12\n";
    let other = "concept Animal:\n  has age: int\n  has name: string\n";
    let fix = declare_fix("cur.dlf", current, &[("other.dlf", other)]).expect("fix");
    assert!(fix.edits[0].file.is_empty(), "same-document edit");
    assert_eq!(fix.edits[0].span.start.offset, "concept Animal:\n    has name: string".len());
    assert_eq!(fix.edits[0].replacement, "\n    has weight: any int");
}

#[test]
fn imported_or_aliased_type_gets_no_fix() {
    // `Activite` comes from a direct import (read-only): no fix.
    let one = [import("http://ex.org/agri", &["org", "agri"], &[])];
    let src = "prefix org.agri as agri\nalias agri:Activite as A\nfact f a agri:Activite\n  weight 3\nfact g a A\n  weight 3\n";
    let d = s004_diags(src, &one);
    assert_eq!(d.len(), 2, "{d:?}");
    assert!(d.iter().all(|d| d.fix.is_none()), "{d:?}");
}

#[test]
fn every_add_file_path_keeps_schema() {
    let file = rowl::parser::parse_ontology("concept Animal\n").ontology.unwrap();
    let mut index = SymbolIndex::default();
    index.add_file("a.dlf", &file);
    index.add_file_with_comments("b.dlf", &file, Default::default());
    index.add_file("a.dlf", &file); // re-index
    for key in ["a.dlf", "b.dlf"] {
        assert!(index.file_schema(key).is_some(), "{key}");
    }
    assert!(index.file_schema("missing.dlf").is_none());
}
