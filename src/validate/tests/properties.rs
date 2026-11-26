use super::*;

#[test]
fn known_property_no_diagnostic() {
    let src = "\
concept Animal
property age: Animal -> int
query find_animals:
  ?x a Animal
    age ?y
";
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    let diags = validate(&file, &index, &resolved);
    let prop_diags: Vec<_> = diags
        .iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .collect();
    assert!(prop_diags.is_empty(), "unexpected S004 diagnostics: {:?}", prop_diags);
}

#[test]
fn unknown_property_emits_s004() {
    let src = "\
concept Animal
query find_animals:
  ?x a Animal
    ghost_prop ?y
";
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    let diags = validate(&file, &index, &resolved);
    let prop_diags: Vec<_> = diags
        .iter()
        .filter(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY)
        .collect();
    assert_eq!(prop_diags.len(), 1, "expected exactly one S004, got: {:?}", prop_diags);
    assert!(prop_diags[0].message.contains("ghost_prop"));
}

// ── S009 unresolved bare fact value ──────────────────────────────────────

/// S009 for `src`, with `other` indexed as a second file of the package.
fn s009(src: &str, other: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let mut index = SymbolIndex::default();
    index.add_file("a.dlf", &file);
    index.add_file("b.dlf", &parse(other));
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::UNRESOLVED_REFERENCE)
        .collect()
}

#[test]
fn bare_fact_value_resolves_across_files() {
    let other = "concept Plan:\n  one of:\n    Monthly\n\nconcept Customer\n\nfact alice a Customer\n";
    let src = "concept Rental:\n  has customer: one Customer\n  has plan: one Plan\n\n\
                   fact r1 a Rental\n  customer alice\n  plan Monthly\n\n\
                   fact r2 a Rental\n  customer r1\n";
    assert!(s009(src, other).is_empty(), "unexpected S009: {:?}", s009(src, other));
}

#[test]
fn unknown_bare_fact_value_emits_s009() {
    let src = "concept Rental:\n  has customer: one Rental\n\nfact r1 a Rental\n  customer nobody\n";
    let diags = s009(src, "concept Other\n");
    assert_eq!(diags.len(), 1, "expected one S009, got: {diags:?}");
    assert!(diags[0].message.contains("nobody"));
}

/// `:Name` is the package namespace, never the fact `Name` of this file.
#[test]
fn colon_fact_reference_warns_package_namespace() {
    let src = "concept Owner\n\nconcept Dog:\n  has owner: one Owner\n\n\
                   fact JohnSmith a Owner\n\nfact Biscuit a Dog\n  owner :JohnSmith\n";
    let diags = s009(src, "concept Other\n");
    assert_eq!(diags.len(), 1, "expected one S009, got: {diags:?}");
    assert_eq!(diags[0].severity, Severity::Warning);
    assert!(diags[0].message.contains("package namespace"), "{}", diags[0].message);
    assert!(diags[0].message.contains("`:JohnSmith`"), "{}", diags[0].message);

    let bare = src.replace("owner :JohnSmith", "owner JohnSmith");
    assert!(s009(&bare, "concept Other\n").is_empty());
}

#[test]
fn unknown_property_in_rule_emits_s004() {
    let src = "\
concept Animal
rule tag_old:
  match:
    ?x a Animal
    ?x ghost_prop ?y
  then:
    ?x other_ghost ?y
";
    let diags = s004(src);
    assert_eq!(diags.len(), 2, "expected two S004, got: {:?}", diags);
    assert!(diags.iter().any(|d| d.message.contains("ghost_prop")));
    assert!(diags.iter().any(|d| d.message.contains("other_ghost")));
    assert!(diags.iter().all(|d| d.message.contains("rule `tag_old`")));
}


#[test]
fn unknown_property_in_fact_emits_s004() {
    let src = "\
concept Animal
fact rex a Animal
  ghost_prop 3
";
    let diags = s004(src);
    assert_eq!(diags.len(), 1, "expected one S004, got: {:?}", diags);
    assert!(diags[0].message.contains("ghost_prop"));
    assert!(diags[0].message.contains("fact `rex`"));
}

#[test]
fn standard_vocabulary_dotted_property_in_fact_no_s004() {
    // Compiles to `rdfs:seeAlso` (irukame), so not "unknown property".
    let src = "concept Animal\nfact doc1 a Animal\nfact rex a Animal\n  rdfs.seeAlso doc1\n";
    assert!(s004(src).is_empty(), "unexpected S004: {:?}", s004(src));
}

#[test]
fn unknown_dotted_property_in_fact_emits_s004() {
    let src = "concept Animal\nfact rex a Animal\n  zoo.seeAlso 3\n";
    assert_eq!(s004(src).len(), 1, "{:?}", s004(src));
}

#[test]
fn known_property_in_rule_and_fact_no_diagnostic() {
    let src = "\
concept Animal
property age: Animal -> int
rule r:
  match:
    ?x age ?y
  then:
    ?x age ?y
fact rex a Animal
  age 3
";
    assert!(s004(src).is_empty());
}

#[test]
fn has_block_property_no_diagnostic() {
    // A property declared inline in a concept's `has` block must be
    // recognised everywhere a top-level `property` would be (no S004).
    let src = "\
concept Animal:
  has age: int
query find_animals:
  ?x a Animal
    age ?y
fact rex a Animal
  age 3
";
    assert!(s004(src).is_empty(), "unexpected S004: {:?}", s004(src));
}

#[test]
fn unknown_property_suggests_close_match() {
    let src = "\
concept Animal
property weight: Animal -> int
query q:
  ?x a Animal
    wieght ?y
";
    let diags = s004(src);
    assert_eq!(diags.len(), 1, "got: {:?}", diags);
    let help = diags[0].help.as_deref().unwrap_or("");
    assert!(help.contains("weight"), "expected suggestion `weight`, got help: {:?}", help);

    // The suggestion must also be an applyable fix (Quick Fix / apply button),
    // not just a help string.
    let fix = diags[0].fix.as_ref().expect("expected a FixSuggestion on S004");
    assert_eq!(fix.edits.len(), 1, "expected single-edit fix, got: {:?}", fix);
    assert_eq!(fix.edits[0].replacement, "weight");
}
