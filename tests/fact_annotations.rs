//! S038: annotated fact edges `ingredient flour [q quantity(200 g)]` against
//! the reified property's `has` lines.
use dolfin_analysis::{analyze, Diagnostic, DiagnosticCode};

const SCHEMA: &str = "\
concept Recipe
concept Ingredient
concept Usage
property ingredient: any Recipe -> some Ingredient via Usage
  has q: one mass
  has note: optional string
property garnish: Recipe -> Ingredient
  has note: optional string
property plain: Recipe -> Ingredient
property tagged: Recipe -> Ingredient
  has tag: at most 2 string
fact flour a Ingredient
fact sugar a Ingredient
fact crepe a Recipe
  ingredient sugar [q quantity(1 g)]
";

fn diags(facts: &str) -> Vec<Diagnostic> {
    let src = format!("{SCHEMA}{facts}");
    let parsed = rowl::parser::parse_ontology(&src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    analyze(parsed.ontology.unwrap()).diagnostics
}

fn edge_errors(facts: &str) -> Vec<String> {
    diags(facts).into_iter().filter(|d| d.code == DiagnosticCode::EDGE_ANNOTATION).map(|d| d.message).collect()
}

fn has_edge_err(facts: &str, needle: &str) -> bool {
    let errs = edge_errors(facts);
    assert!(errs.iter().any(|m| m.contains(needle)), "no `{needle}` in {errs:?}");
    true
}

const OK: &str = "fact pancake a Recipe\n  ingredient flour [q quantity(200 g)]\n  ingredient flour [q quantity(50 g), note \"x\"]\n";

#[test]
fn valid_edges_have_no_error() {
    let d = diags(OK);
    assert!(d.iter().all(|d| d.severity != dolfin_analysis::Severity::Error), "{d:?}");
}

#[test]
fn plain_edge_with_required_annotation_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  ingredient sugar\n", "has required annotations: write `ingredient sugar [q …]`"));
}

#[test]
fn bracket_on_non_reified_property_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  plain flour [note \"x\"]\n", "`plain` is not a reified property"));
}

#[test]
fn unknown_annotation_name_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  ingredient flour [q quantity(1 g), x 1]\n", "unknown annotation `x` of `ingredient`; declared: q, note"));
    // No S004 on top of it.
    let d = diags("fact pancake a Recipe\n  ingredient flour [q quantity(1 g), x 1]\n");
    assert!(!d.iter().any(|d| d.code == DiagnosticCode::UNKNOWN_PROPERTY), "{d:?}");
}

#[test]
fn missing_required_in_block_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  ingredient flour [note \"x\"]\n", "missing required annotation `q` of `ingredient`"));
}

#[test]
fn too_many_values_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  ingredient flour [q quantity(1 g), q quantity(2 g)]\n", "at most 1 `q`"));
    assert!(has_edge_err("fact pancake a Recipe\n  tagged flour [tag \"a\", \"b\", \"c\"]\n", "at most 2 `tag`"));
    assert!(edge_errors("fact pancake a Recipe\n  tagged flour [tag \"a\", \"b\"]\n").is_empty());
}

#[test]
fn wrong_literal_type_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  garnish flour [note 3]\n", "`note` does not fit its type"));
}

#[test]
fn type_hint_in_annotations_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  garnish flour [a Usage, note \"x\"]\n", "no `a X` or `is … of`"));
}

#[test]
fn bracket_inside_block_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  plain [ ingredient flour [q quantity(1 g)] ]\n", "direct line of a fact"));
}

#[test]
fn bracket_in_inverse_errors() {
    assert!(has_edge_err("fact flour2 a Ingredient\n  is ingredient of crepe [q quantity(1 g)]\n", "direct line of a fact"));
}

#[test]
fn bracket_in_list_errors() {
    assert!(has_edge_err("fact pancake a Recipe\n  garnish list(flour [note \"x\"])\n", "direct line of a fact"));
}

#[test]
fn optional_only_plain_edge_ok() {
    assert!(edge_errors("fact pancake a Recipe\n  garnish sugar\n  plain sugar\n").is_empty());
}

#[test]
fn wrong_dimension_gives_s008() {
    let d = diags("fact pancake a Recipe\n  ingredient flour [q quantity(2 m)]\n");
    assert!(d.iter().any(|d| d.code == DiagnosticCode::DIMENSION_MISMATCH), "{d:?}");
}

#[test]
fn shared_q_widens_literal_fits() {
    // A concept field `note` (int) in the same namespace is the same `:note`
    // as the annotation (string): either literal kind fits. Documented in
    // DOLFIN.md; pinned so it cannot change silently.
    let facts = "concept Box:\n  has note: int\nfact pancake a Recipe\n  garnish flour [note 3]\n  garnish sugar [note \"x\"]\n";
    assert!(edge_errors(facts).is_empty(), "{:?}", edge_errors(facts));
}

// ── `[ … ]` after a query / rule `match:` pattern (todo 885) ─────────────────

const PATTERN_SCHEMA: &str = "\
concept Person
property lends: any Person -> any Person
  has amount: one float
property borrows_from: any Person -> any Person
  inverse of lends
property main_ingredient: Recipe -> Ingredient
  sub ingredient
  has rank: optional int
property heavy_in: Ingredient -> Recipe
";

fn query_errors(body: &str) -> Vec<String> {
    edge_errors(&format!("{PATTERN_SCHEMA}query pq:\n{body}\n"))
}

fn rule_errors(lines: &str) -> Vec<String> {
    edge_errors(&format!("{PATTERN_SCHEMA}rule r:\n  match:\n{lines}  then:\n    ?i heavy_in ?r\n"))
}

#[test]
fn pattern_bracket_valid_has_no_error() {
    let src = format!(
        "{PATTERN_SCHEMA}query pq:\n  ?r ingredient ?i [q ?q, note \"x\"]\n\
         query pqq:\n  ?r ingredient ?i [q [?q > quantity(100 g)]]\n\
         rule r:\n  match:\n    ?r ingredient ?i [q ?q]\n  then:\n    ?i heavy_in ?r\n"
    );
    let d = diags(&src);
    assert!(d.iter().all(|d| d.severity != dolfin_analysis::Severity::Error), "{d:?}");
}

#[test]
fn pattern_bracket_on_non_reified_errors() {
    for b in ["[note ?n]", "[]"] {
        let errs = query_errors(&format!("  ?r plain ?i {b}"));
        assert!(errs.iter().any(|m| m.contains("`plain` is not a reified property")), "{b}: {errs:?}");
    }
    assert!(rule_errors("    ?r plain ?i []\n").iter().any(|m| m.contains("not a reified property")));
}

#[test]
fn pattern_bracket_unknown_annotation_errors() {
    let errs = query_errors("  ?r ingredient ?i [qq ?q]");
    assert!(errs.iter().any(|m| m.contains("unknown annotation `qq` of `ingredient`; declared: q, note")), "{errs:?}");
}

#[test]
fn pattern_bracket_type_mismatch_errors() {
    for b in ["[note 3]", "[note [?n = 3]]"] {
        let errs = rule_errors(&format!("    ?r ingredient ?i {b}\n"));
        assert!(errs.iter().any(|m| m.contains("does not fit its type")), "{b}: {errs:?}");
    }
    // A quantity of the wrong dimension: S008, as on a plain pattern value.
    let src = format!("{PATTERN_SCHEMA}query pq:\n  ?r ingredient ?i [q [?q > quantity(3 m)]]\n");
    let d = diags(&src);
    assert!(d.iter().any(|d| d.code == DiagnosticCode::DIMENSION_MISMATCH), "{d:?}");
}

#[test]
fn pattern_bracket_item_kind_errors() {
    let errs = query_errors("  ?r ingredient ?i [a Usage]");
    assert!(errs.iter().any(|m| m.contains("in a pattern is `name value` or `name [ … ]`")), "{errs:?}");
}

#[test]
fn pattern_bracket_inherited_and_partner_names_ok() {
    assert!(query_errors("  ?r main_ingredient ?i [q ?q, rank ?k]").is_empty());
    assert!(query_errors("  ?b borrows_from ?a [amount ?x]").is_empty());
}

#[test]
fn pattern_bracket_variable_is_bound_for_then() {
    let src = format!(
        "{PATTERN_SCHEMA}property weighs: Recipe -> mass\n\
         rule r:\n  match:\n    ?r ingredient ?i [q ?q]\n  then:\n    ?r weighs ?q\n"
    );
    let d = diags(&src);
    assert!(d.iter().all(|d| d.code != DiagnosticCode::UNBOUND_VARIABLE), "{d:?}");
}

#[test]
fn annotation_refs_scoped_to_property() {
    let src = "\
concept Usage
concept Person:
  has amount: float
property lends: any Person -> any Person via Usage
  has amount: one float
property owes: Person -> Person
  has amount: float
fact alice a Person
  amount 3.0
  lends bob [amount 1.0]
  owes bob [amount 2.0]
fact bob a Person
rule r:
  match:
    ?a lends ?b [amount [?x > 1.0]]
  then:
    ?a owes ?b
query q:
  ?a a Person
    lends ?b [amount ?m]
  return
    ?m
";
    let parsed = rowl::parser::parse_ontology(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let o = parsed.ontology.unwrap();
    let n = |p: &[&str]| dolfin_analysis::references::find_annotation_references_in_file(&o, p, "amount");
    // Fact bracket, rule bracket, query bracket; never `amount 3.0` nor a `has` line.
    assert_eq!(n(&["lends"]).len(), 3);
    assert_eq!(n(&["lends", "owes"]).len(), 4);
    assert!(n(&["lends", "owes"]).iter().all(|s| &src[s.start.offset..s.end.offset] == "amount"));
    let plain = src.find("amount 3.0").unwrap();
    assert!(n(&["lends", "owes"]).iter().all(|s| s.start.offset != plain));
    assert!(n(&["nope"]).is_empty());
}
