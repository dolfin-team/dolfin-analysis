use super::*;

// ── S010 missing required field ──────────────────────────────────────────

const CLINIC: &str = "\
concept Clinic
concept Animal:
  has name: one string
  has nickname: optional string
  has toys: string
  has tags: any string
concept Dog:
  sub Animal
  has neutered: one boolean
concept Appointment:
  has clinic: one Clinic
  has notes: some string
  has vets: at least 2 string
concept Booking:
  has clinic: one Clinic
  has paid: one boolean
";

/// S010 for `src`, with `other` indexed as a second file of the package.
fn s010(src: &str, other: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let mut index = SymbolIndex::default();
    index.add_file("a.dlf", &file);
    index.add_file("b.dlf", &parse(other));
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::MISSING_REQUIRED_VALUE)
        .collect()
}

fn messages(diags: &[Diagnostic]) -> Vec<&str> {
    diags.iter().map(|d| d.message.as_str()).collect()
}

#[test]
fn missing_one_field_emits_s010_on_fact_id() {
    let src = "fact c1 a Clinic\n\nfact visit a Appointment\n  notes \"x\"\n  vets \"a\", \"b\"\n";
    let diags = s010(src, CLINIC);
    assert_eq!(
        messages(&diags),
        ["missing required field `clinic` in fact `visit` (type `Appointment`)"]
    );
    let span = diags[0].span.as_ref().expect("span");
    assert_eq!(&src[span.start.offset..span.end.offset], "visit");
}

#[test]
fn some_and_at_least_fields_are_required() {
    let src = "fact c1 a Clinic\n\nfact visit a Appointment\n  clinic c1\n";
    let diags = s010(src, CLINIC);
    assert_eq!(messages(&diags).len(), 2, "{diags:?}");
    assert!(diags[0].message.contains("`notes`") && diags[1].message.contains("`vets`"));
}

#[test]
fn has_value_counts_as_set_s010() {
    let types = "concept Genre:\n  one of:\n    SciFi\n    Drama\n\
                     concept Movie:\n  has genre: one Genre\n\
                     concept SciFiMovie:\n  sub Movie with genre: = SciFi\n\
                     concept CultSciFi:\n  sub SciFiMovie\n\
                     concept Def:\n  equivalent to Movie with genre: = SciFi\n";
    let src = "fact sf a SciFiMovie\nfact cult a CultSciFi\nfact def a Def\nfact m a Movie\n";
    assert_eq!(messages(&s010(src, types)), ["missing required field `genre` in fact `m` (type `Movie`)"]);
}

#[test]
fn satisfied_fields_no_s010() {
    let src = "fact c1 a Clinic\n\nfact visit a Appointment\n  clinic c1\n  notes \"x\"\n  vets \"a\", \"b\"\n";
    assert!(s010(src, CLINIC).is_empty(), "{:?}", s010(src, CLINIC));
}

#[test]
fn dog_without_neutered_and_inherited_name() {
    let src = "fact rex a Dog\n  toys \"ball\"\n";
    assert_eq!(
        messages(&s010(src, CLINIC)),
        [
            "missing required field `name` in fact `rex` (type `Dog`)",
            "missing required field `neutered` in fact `rex` (type `Dog`)",
        ]
    );
    let ok = "fact rex a Dog\n  name \"Rex\"\n  neutered true\n  toys \"ball\"\n";
    assert!(s010(ok, CLINIC).is_empty(), "{:?}", s010(ok, CLINIC));
}

#[test]
fn optional_and_any_fields_not_required() {
    // nickname (optional = 0..*) and tags (any) stay unset; toys is set.
    let src = "fact tom a Animal\n  name \"Tom\"\n  toys \"ball\"\n";
    assert!(s010(src, CLINIC).is_empty(), "{:?}", s010(src, CLINIC));
}

#[test]
fn bare_field_is_required_s010() {
    // No cardinality keyword = required, 1..* (decision 2026-11-21).
    let src = "fact tom a Animal\n  name \"Tom\"\n";
    assert_eq!(
        messages(&s010(src, CLINIC)),
        ["missing required field `toys` in fact `tom` (type `Animal`)"]
    );
}

#[test]
fn several_types_each_contribute_and_share_a_field() {
    let src = "fact c1 a Clinic\n\nfact v a Appointment, Booking\n  notes \"x\"\n  vets \"a\", \"b\"\n";
    assert_eq!(
        messages(&s010(src, CLINIC)),
        [
            "missing required field `clinic` in fact `v` (type `Appointment`)",
            "missing required field `paid` in fact `v` (type `Booking`)",
        ]
    );
}

#[test]
fn nested_block_and_inverse_do_not_satisfy_the_fact() {
    let src = "\
fact c1 a Clinic
fact b a Booking
  paid true
  meta [
    clinic c1
  ]
fact b2 a Booking
  paid true
  is clinic of c1
";
    let diags = s010(src, CLINIC);
    assert_eq!(diags.len(), 2, "{diags:?}");
    assert!(diags.iter().all(|d| d.message.contains("`clinic`")));
}

#[test]
fn qualified_property_satisfies_field() {
    let src = "fact c1 a Clinic\nfact b a Booking\n  b.paid true\n  b.clinic c1\n";
    assert!(s010(src, CLINIC).is_empty(), "{:?}", s010(src, CLINIC));
}

#[test]
fn unresolved_type_gets_no_s010() {
    let src = "fact x a Ghost\n";
    assert!(s010(src, CLINIC).is_empty());
}

#[test]
fn subtype_cannot_relax_inherited_one() {
    // Restrictions intersect down the hierarchy (clarification.md).
    let src = "concept Puppy:\n  sub Dog\n  has neutered: optional boolean\n\nfact p a Puppy\n  name \"P\"\n";
    assert_eq!(
        messages(&s010(src, CLINIC)),
        [
            "missing required field `neutered` in fact `p` (type `Puppy`)",
            "missing required field `toys` in fact `p` (type `Puppy`)",
        ]
    );
}

// ── S010 entailment (UX-9) ───────────────────────────────────────────────

fn codes(diags: &[Diagnostic], code: DiagnosticCode) -> Vec<&str> {
    diags.iter().filter(|d| d.code == code).map(|d| d.message.as_str()).collect()
}

#[test]
fn symmetric_link_from_other_fact_satisfies_field() {
    let d = with_reasoning(TRUC, None);
    assert!(codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty(), "{d:?}");
    assert!(codes(&d, DiagnosticCode::OWL_REASONING_OFF).is_empty(), "{d:?}");
    let owl = Some(rowl::ReasoningSet { rdfs: true, owl: true });
    assert!(codes(&with_reasoning(TRUC, owl), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
}

#[test]
fn symmetric_link_with_owl_off_is_s010_and_s030() {
    let d = with_reasoning(TRUC, RDFS);
    assert_eq!(
        codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE),
        ["missing required field `link` in fact `pied` (type `Truc`)"]
    );
    assert_eq!(
        codes(&d, DiagnosticCode::OWL_REASONING_OFF),
        ["`link` is symmetric but OWL reasoning is off: inverse links won't be inferred"]
    );
    let w = d.iter().find(|d| d.code == DiagnosticCode::OWL_REASONING_OFF).unwrap();
    let span = w.span.as_ref().expect("span");
    assert_eq!(&TRUC[span.start.offset..span.end.offset], "symmetric");
    // `reasoning none` counts as a line too.
    let none = Some(rowl::ReasoningSet { rdfs: false, owl: false });
    assert_eq!(codes(&with_reasoning(TRUC, none), DiagnosticCode::OWL_REASONING_OFF).len(), 1);
}

#[test]
fn transitive_with_owl_off_warns() {
    let src = "concept P:\n  has ancestor: P\n    transitive\n";
    assert_eq!(
        codes(&with_reasoning(src, RDFS), DiagnosticCode::OWL_REASONING_OFF),
        ["`ancestor` is transitive but OWL reasoning is off: chained links won't be inferred"]
    );
    assert!(codes(&with_reasoning(src, None), DiagnosticCode::OWL_REASONING_OFF).is_empty());
}

#[test]
fn rule_head_field_never_s010() {
    let src = "\
concept Clinic
concept Booking:
  has clinic: one Clinic
rule assign:
  match:
    ?b a Booking
    ?c a Clinic
  then:
    ?b clinic ?c
fact c1 a Clinic
fact b a Booking
";
    let d = with_reasoning(src, RDFS);
    assert!(codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty(), "{d:?}");
}



#[test]
fn inverse_line_from_other_fact_satisfies_field() {
    // `is parent of kid` in `mum`: `kid parent mum`.
    let src = format!("{PARENTS}fact kid a Human\nfact mum a Human\n  parent mum\n  is parent of kid\n");
    let d = with_reasoning(&src, RDFS);
    assert!(codes(&d, DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty(), "{d:?}");
}

#[test]
fn declared_inverse_satisfies_field_both_ways() {
    // `child kid` in `mum` entails `kid parent mum`, owl off or not.
    let src = format!("{PARENTS}fact kid a Human\nfact mum a Human\n  parent mum\n  child kid\n");
    assert!(codes(&with_reasoning(&src, RDFS), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
    // `is child of mum` in `kid`: `mum child kid`, so `kid parent mum`.
    let src = format!("{PARENTS}fact mum a Human\n  parent mum\nfact kid a Human\n  is child of mum\n");
    let none = Some(rowl::ReasoningSet { rdfs: false, owl: false });
    assert!(codes(&with_reasoning(&src, none), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
    // Declared on the other side (`parent` names `child`) works the same.
    let flipped = "concept Human:\n  has child: any Human\n  has parent: one Human\n    inverse of child\n";
    let src = format!("{flipped}fact kid a Human\nfact mum a Human\n  parent mum\n  child kid\n");
    assert!(codes(&with_reasoning(&src, RDFS), DiagnosticCode::MISSING_REQUIRED_VALUE).is_empty());
}

#[test]
fn inverse_from_other_file_satisfies_field() {
    let src = "fact kid a Human\n";
    let other = format!("{PARENTS}fact mum a Human\n  parent mum\n  child kid\n");
    assert!(s010(src, &other).is_empty(), "{:?}", s010(src, &other));
}

#[test]
fn symmetric_link_on_another_fact_does_not_count() {
    // `tete link pied` only gives `pied link tete`, nothing on `x`.
    let src = format!("{TRUC}\nfact x a Truc\n");
    assert_eq!(
        codes(&with_reasoning(&src, None), DiagnosticCode::MISSING_REQUIRED_VALUE),
        ["missing required field `link` in fact `x` (type `Truc`)"]
    );
}
