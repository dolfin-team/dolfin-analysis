//! A bare enum member of a direct import resolves like a local one (S009 =
//! UNRESOLVED_REFERENCE); several imports with no range to pick one: ambiguous.
use dolfin_analysis::{analyze_with_index, Diagnostic, DiagnosticCode, SymbolIndex};
use rowl::{ImportedOntology, QualifiedName};
use std::collections::{HashMap, HashSet};

/// An import `iri` with namespace `ns`, enum `owner` with member `RED`, and
/// property `prop` whose range is `owner`.
fn imp(iri: &str, ns: &[&str], owner: &str, prop: &str) -> ImportedOntology {
    let stem = format!("{iri}/{}#", ns.last().unwrap());
    let o = format!("{stem}{owner}");
    let m = format!("{stem}{owner}_RED");
    let p = format!("{stem}{prop}");
    ImportedOntology {
        iri: iri.into(),
        namespaces: vec![(QualifiedName::new(ns.iter().map(|s| s.to_string()).collect(), None), stem.clone())],
        defined: HashSet::from([format!("{stem}Car"), o.clone(), m.clone(), p.clone()]),
        properties: HashSet::from([p.clone()]),
        ranges: HashMap::from([(p, vec![o.clone()])]),
        variants: HashMap::from([("RED".to_string(), vec![(o, m)])]),
        ..Default::default()
    }
}

fn p1() -> ImportedOntology {
    imp("http://acme.com/paint", &["com", "acme", "paint", "color"], "Color", "paint")
}

fn p1b() -> ImportedOntology {
    imp("http://acme.com/dye", &["com", "acme", "dye", "tone"], "Tone", "dye")
}

fn s009(src: &str, imports: &[ImportedOntology]) -> Vec<Diagnostic> {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let file = parsed.ontology.unwrap();
    let mut index = SymbolIndex::default();
    index.add_file("p2.dlf", &file);
    index.set_imports(imports);
    analyze_with_index(&file, index)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNRESOLVED_REFERENCE)
        .collect()
}

const HEAD: &str = "prefix com.acme.paint.color as c\nfact car1 a c:Car\n";

#[test]
fn bare_member_of_one_import_resolves() {
    for line in ["  c:paint RED", "  paint RED", "  com.acme.paint.color.paint RED"] {
        let d = s009(&format!("{HEAD}{line}\n"), &[p1()]);
        assert!(d.is_empty(), "{line}: {d:?}");
    }
}

#[test]
fn qualified_forms_still_resolve() {
    for v in ["c:Color_RED", "com.acme.paint.color.Color_RED"] {
        let d = s009(&format!("{HEAD}  c:paint {v}\n"), &[p1()]);
        assert!(d.is_empty(), "{v}: {d:?}");
    }
}

#[test]
fn local_member_wins() {
    let src = format!("{HEAD}  c:paint RED\nconcept Color:\n  one of:\n    RED\n");
    assert!(s009(&src, &[p1(), p1b()]).is_empty());
}

#[test]
fn two_imports_ambiguous_without_range_and_picked_with_range() {
    let two = [p1(), p1b()];
    let d = s009(&format!("{HEAD}fact x a c:Car\n  undeclared RED\n"), &two);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("ambiguous enum member `RED`"), "{d:?}");
    assert!(d[0].message.contains("http://acme.com/dye/tone#Tone_RED"), "{d:?}");
    assert!(s009(&format!("{HEAD}  c:paint RED\n"), &two).is_empty());
    // Bare `paint` is defined by exactly one import: its range picks Color.
    assert!(s009(&format!("{HEAD}  paint RED\n"), &two).is_empty());
}

#[test]
fn unknown_member_keeps_usual_s009() {
    let d = s009(&format!("{HEAD}  paint BLUE\n"), &[p1()]);
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("is not a fact, enum member or concept"), "{d:?}");
}
