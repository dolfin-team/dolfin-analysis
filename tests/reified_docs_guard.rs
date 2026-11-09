//! Guards the language book's reified-property docs (todo 877): the grammar
//! keeps the annotated-edge form, syntax.md shows the fact side, and the
//! turtle.md section shows both RDF modes without the chain axiom.

use std::fs;

fn page(name: &str) -> String {
    let p = format!(
        "{}/../docs/src/language/reference/{name}",
        env!("CARGO_MANIFEST_DIR")
    );
    fs::read_to_string(p).unwrap()
}

/// Text of the `### Reified properties` section of turtle.md (up to the next `---`).
fn reified_section(t: &str) -> &str {
    let start = t
        .find("### Reified properties")
        .expect("turtle.md lacks '### Reified properties'");
    let rest = &t[start..];
    &rest[..rest.find("\n---").unwrap_or(rest.len())]
}

#[test]
fn grammar_has_annotated_edge_form() {
    let g = page("grammar.md");
    assert!(g.contains("fact_value_core"), "fact_value_core missing");
    assert!(g.contains("edge_target block"), "annotated alternative missing");
    assert!(g.contains("inline_item"), "one-line block form missing");
}

#[test]
fn grammar_annotated_form_not_in_core() {
    let g = page("grammar.md");
    let core = g.split("fact_value_core ::=").nth(1).expect("core rule");
    let core = &core[..core.find("(* The annotated").unwrap_or(core.len())];
    assert!(!core.contains("edge_target"), "annotated form must not be in fact_value_core");
}

#[test]
fn syntax_documents_fact_side() {
    let s = page("syntax.md");
    assert!(s.contains("[q quantity(200 g)]"));
    assert!(s.contains("lends bob [amount 100.0]"));
    assert!(s.contains("turtle.md#reified-properties"));
}

#[test]
fn turtle_reified_section_shapes() {
    let t = page("turtle.md");
    let sec = reified_section(&t);
    for needle in [
        "#### RDF 1.1",
        "#### RDF 1.2",
        "_source",
        "_target",
        "rdf:reifies <<(",
        "owl:equivalentProperty",
        "```turtle",
        "syntax.md#edge-annotations",
    ] {
        assert!(sec.contains(needle), "missing {needle}");
    }
    // the 1.2 inverse shares one reifier: two triple terms on one line
    assert!(sec.contains(">>, <<("), "missing two-term reifier");
}

#[test]
fn turtle_reified_section_omits_chain_axiom() {
    let t = page("turtle.md");
    let sec = reified_section(&t);
    for banned in ["propertyChainAxiom", "≡", "subPropertyOf ["] {
        assert!(!sec.contains(banned), "pitfall: {banned} in reified section");
    }
}
