//! A rule/query/fact named like a property does not hide that property (S004):
//! properties live in their own namespace (todo 1575).
use dolfin_analysis::{analyze_with_index, Diagnostic, DiagnosticCode, SymbolIndex, SymbolKind};
use rowl::{ImportedOntology, QualifiedName};

fn parse(src: &str) -> rowl::OntologyFile {
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.ontology.unwrap()
}

fn diags_with(path: &str, src: &str, imports: &[ImportedOntology]) -> Vec<Diagnostic> {
    let file = parse(src);
    let mut index = SymbolIndex::default();
    index.add_file(path, &file);
    index.set_imports(imports);
    analyze_with_index(&file, index).diagnostics
}

fn diags(path: &str, src: &str) -> Vec<Diagnostic> {
    diags_with(path, src, &[])
}

fn codes(d: &[Diagnostic]) -> Vec<(DiagnosticCode, String)> {
    d.iter().map(|d| (d.code.clone(), d.message.clone())).collect()
}

const CONCEPT: &str = "concept Order:\n  has price: float\n  has cost: float\n  has margin: float\n";
const RULE: &str = "rule margin:\n  match:\n    ?o price ?p\n    ?o cost ?c\n  then:\n    ?o margin ?p\n";

#[test]
fn rule_after_concept_is_clean() {
    let d = diags("orders.dlf", &format!("{CONCEPT}\n{RULE}"));
    assert!(d.is_empty(), "{:?}", codes(&d));
}

#[test]
fn rule_before_concept_is_clean() {
    let d = diags("orders.dlf", &format!("{RULE}\n{CONCEPT}"));
    assert!(d.is_empty(), "{:?}", codes(&d));
}

#[test]
fn rule_name_in_namespaced_file_is_clean() {
    for body in [format!("{CONCEPT}\n{RULE}"), format!("{RULE}\n{CONCEPT}")] {
        let d = diags("file:///p/odd.dlf", &format!("namespace shop.orders\n{body}"));
        assert!(d.is_empty(), "{:?}", codes(&d));
    }
}

#[test]
fn typo_property_still_s004() {
    let src = format!("{CONCEPT}\n{}", RULE.replace("?o margin ?p", "?o margn ?p"));
    let d: Vec<_> =
        diags("orders.dlf", &src).into_iter().filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY).collect();
    assert_eq!(d.len(), 1, "{d:?}");
    assert!(d[0].message.contains("unknown property `margn`"), "{d:?}");
    // did-you-mean still finds `margin` though the rule `margin` holds the shared name
    let fix = d[0].fix.as_ref().expect("replace fix");
    assert_eq!(fix.edits[0].replacement, "margin", "{d:?}");
}

#[test]
fn query_or_fact_named_like_property_is_clean() {
    let query = "query margin:\n  ?o a Order\n    margin ?m\n  return\n    ?m\n";
    let fact = "fact margin a Order\n  price 3.0\n  cost 1.5\n  margin 1.5\n";
    for extra in [query, fact] {
        for src in [format!("{CONCEPT}\n{extra}"), format!("{extra}\n{CONCEPT}")] {
            let d = diags("orders.dlf", &src);
            assert!(d.is_empty(), "{extra}: {:?}", codes(&d));
        }
    }
}

const DOG: &str = "concept Dog:\n  has weight: mass\n";
const WEIGHT_RULE: &str = "rule weight:\n  match:\n    ?d weight ?w\n  then:\n    ?d weight ?w\n";

#[test]
fn dimension_check_survives_same_named_rule() {
    // fact value (temporal_units), query comparison (patterns), `with` comparison (types)
    for extra in [
        "fact rex a Dog\n  weight quantity(3 m)\n",
        "query heavy:\n  ?d a Dog\n    weight [?w > quantity(3 m)]\n  return\n    ?d\n",
        "concept O:\n  equivalent to Dog with weight: > quantity(3 m)\n",
    ] {
        let dims = |src: String| -> Vec<_> {
            codes(&diags("dogs.dlf", &src)).into_iter().filter(|(c, _)| *c == DiagnosticCode::DIMENSION_MISMATCH).collect()
        };
        let baseline = dims(format!("{DOG}{extra}"));
        assert!(!baseline.is_empty(), "{extra}: no baseline S008");
        for src in [format!("{DOG}{WEIGHT_RULE}{extra}"), format!("{WEIGHT_RULE}{DOG}{extra}")] {
            assert_eq!(dims(src), baseline, "{extra}");
        }
    }
}

#[test]
fn with_restriction_on_shadowed_property() {
    let src = format!("{CONCEPT}concept Pricey:\n  equivalent to Order with margin: > 10.0\n{RULE}");
    let d = codes(&diags("orders.dlf", &src));
    assert!(!d.iter().any(|(_, m)| m.contains("not a property")), "{d:?}");
    assert!(!d.iter().any(|(c, _)| *c == DiagnosticCode::UNKNOWN_PROPERTY), "{d:?}");
}

fn import(iri: &str, ns: &[&str], props: &[&str]) -> ImportedOntology {
    let stem = format!("{iri}#");
    ImportedOntology {
        iri: iri.to_string(),
        namespaces: vec![(QualifiedName::new(ns.iter().map(|s| s.to_string()).collect(), None), stem.clone())],
        properties: props.iter().map(|n| format!("{stem}{n}")).collect(),
        defined: props.iter().map(|n| format!("{stem}{n}")).collect(),
        ..Default::default()
    }
}

#[test]
fn imported_property_not_hidden_by_same_named_rule() {
    // No local `margin` property: the bare name resolves to the one import defining it.
    let imp = [import("http://ex.org/fin", &["org", "fin"], &["margin"])];
    let base = "concept Order:\n  has price: float\n  has cost: float\n";
    for name in ["other", "margin"] {
        let src = format!("{base}{}", RULE.replace("rule margin:", &format!("rule {name}:")));
        let s004: Vec<_> = diags_with("orders.dlf", &src, &imp)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
            .collect();
        assert!(s004.is_empty(), "rule {name}: {s004:?}");
    }
}

#[test]
fn index_property_survives_shadow_and_remove_file() {
    let a = parse(&format!("{CONCEPT}\n{RULE}")); // property, then rule
    let b = parse("rule margin:\n  match:\n    ?o price ?p\n  then:\n    ?o price ?p\n"); // rule only
    let mut index = SymbolIndex::default();
    index.add_file("a.dlf", &a);
    index.add_file("b.dlf", &b);
    assert_eq!(index.get("margin").unwrap().kind, SymbolKind::Rule); // shared map: the rule
    assert!(index.property("margin").is_some());
    assert!(index.property_names().contains(&"margin"));

    index.remove_file("b.dlf");
    assert!(index.property("margin").is_some(), "lives in A");
    let g = index.get("margin").expect("A still declares margin");
    assert_eq!(g.file.as_deref(), Some("a.dlf"), "no dangling symbol of the removed file");

    index.remove_file("a.dlf");
    assert!(index.property("margin").is_none());
    assert!(index.get("margin").is_none());
}

#[test]
fn qualified_alias_property_resolves() {
    let file = parse(&format!("namespace shop.orders\n{RULE}\n{CONCEPT}"));
    let mut index = SymbolIndex::default();
    index.add_file("file:///p/odd.dlf", &file);
    assert!(index.property("orders.margin").is_some());
    assert_eq!(index.get("orders.margin").unwrap().kind, SymbolKind::Rule);
}

#[test]
fn property_in_file_beats_same_named_rule() {
    let (a, b) = (parse(&format!("{RULE}\n{CONCEPT}")), parse("concept Y:\n  has margin: int\n"));
    let mut index = SymbolIndex::default();
    index.add_file("b.dlf", &b);
    index.add_file("a.dlf", &a);
    let p = index.property_in_file("a.dlf", "margin").expect("property");
    assert_eq!((p.kind.clone(), p.file.as_deref()), (SymbolKind::Property, Some("a.dlf")));
    assert_eq!(index.get_in_file("a.dlf", "margin").unwrap().kind, SymbolKind::Rule);
}

#[test]
fn property_any_file_is_smallest_path() {
    let mut index = SymbolIndex::default();
    for (path, src) in [("c.dlf", "concept Z:\n  has margin: int\n"), ("a.dlf", RULE), ("b.dlf", CONCEPT)] {
        index.add_file(path, &parse(src));
    }
    assert_eq!(index.property_any_file("margin").unwrap().file.as_deref(), Some("b.dlf"));
}
