use super::*;

// ── temporal literal validation (S005) ─────────────────────────────────

fn temporal_diags(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::INVALID_TEMPORAL)
        .collect()
}

#[test]
fn valid_temporal_no_diagnostic() {
    let src = "\
concept Person
fact bob a Person
  birthDate date(June 1st 2026)
";
    assert!(temporal_diags(src).is_empty());
}

#[test]
fn kind_mismatch_flagged() {
    // date(7d) parses as a duration → mismatch.
    let src = "\
concept Person
fact bob a Person
  birthDate date(7d)
";
    let diags = temporal_diags(src);
    assert_eq!(diags.len(), 1, "expected one S005, got: {diags:?}");
}

#[test]
fn ambiguous_numeric_date_flagged_without_locale() {
    let src = "\
concept Person
fact bob a Person
  birthDate date(01/06/2026)
";
    assert_eq!(temporal_diags(src).len(), 1);
}

#[test]
fn locale_directive_resolves_numeric_date() {
    let src = "\
@locale d/m/y
concept Person
fact bob a Person
  birthDate date(01/06/2026)
";
    assert!(temporal_diags(src).is_empty());
}

#[test]
fn bad_locale_directive_flagged() {
    let src = "\
@locale nonsense
concept Person
fact bob a Person
  birthDate date(June 1st 2026)
";
    let diags = temporal_diags(src);
    assert!(!diags.is_empty(), "expected a directive diagnostic");
}

#[test]
fn unknown_timezone_directive_flagged() {
    let src = "\
@timezone Mars/Base
concept Person
fact bob a Person
  seenAt time(14:30)
";
    assert!(!temporal_diags(src).is_empty());
}

#[test]
fn iana_timezone_accepted_and_bad_timezone_keeps_locale() {
    // BUGS.md #5: IANA names resolve; a bad @timezone is reported on its
    // own line and does not switch @locale off.
    let ok = "\
@locale d/m/y
@timezone Europe/Paris
concept Person
fact bob a Person
  birthDate date(15/03/2025)
";
    assert!(temporal_diags(ok).is_empty(), "{:?}", temporal_diags(ok));
    let bad = ok.replace("Europe/Paris", "Mars/Base");
    let diags = temporal_diags(&bad);
    assert_eq!(diags.len(), 1, "only the directive is flagged: {diags:?}");
    assert_eq!(diags[0].span.as_ref().map(|s| s.start.line), Some(2));
}

// ── quantity literal validation (S007) ─────────────────────────────────

fn quantity_diags(src: &str) -> Vec<Diagnostic> {
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::INVALID_QUANTITY)
        .collect()
}

#[test]
fn valid_quantity_no_diagnostic() {
    let src = "\
concept Vehicle
fact car a Vehicle
  topSpeed quantity(42 km/h)
";
    assert!(quantity_diags(src).is_empty());
}

#[test]
fn unknown_unit_flagged() {
    let src = "\
concept Vehicle
fact car a Vehicle
  topSpeed quantity(42 zonks)
";
    let diags = quantity_diags(src);
    assert_eq!(diags.len(), 1, "expected one S007, got: {diags:?}");
    assert!(diags[0].message.contains("quantity"));
}

#[test]
fn package_unitdef_resolves_across_files() {
    // `USD` is declared in one file and used in another.
    let units = parse("unitdef USD: scale 0.92 EUR\n");
    let facts = parse(
        "concept Account\nfact acct a Account\n  total quantity(1200 USD)\n  other quantity(3 zonks)\n",
    );
    let mut index = SymbolIndex::default();
    index.add_file("units.dlf", &units);
    index.add_file("facts.dlf", &facts);
    let resolved = make_resolved(&facts, &index);
    let diags: Vec<_> = validate(&facts, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::INVALID_QUANTITY)
        .collect();
    assert_eq!(diags.len(), 1, "only `zonks` should be unknown, got: {diags:?}");
    assert!(diags[0].message.contains("zonks"));
}

#[test]
fn incompatible_as_conversion_flagged() {
    // Converting a length to a time is dimensionally impossible.
    let src = "\
concept Vehicle
fact car a Vehicle
  odo quantity(5 km as s)
";
    assert_eq!(quantity_diags(src).len(), 1);
}

#[test]
fn valid_as_conversion_no_diagnostic() {
    let src = "\
concept Vehicle
fact car a Vehicle
  topSpeed quantity(42 km/h as m/s)
";
    assert!(quantity_diags(src).is_empty());
}

#[test]
fn query_unknown_unit_flagged_with_hint() {
    let src = "\
concept Reading:
  has imported: quantity

query q:
  ?r a Reading
    imported [ > quantity(10 kWh) ]
  return
    ?r
";
    let diags = quantity_diags(src);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].span.is_some());
    assert!(diags[0].message.contains("kWh"), "{}", diags[0].message);
    let help = format!("{:?}", diags[0].help);
    assert!(help.contains("kW.h"), "{help}");
}

#[test]
fn suggest_unit_fallback_is_case_exact() {
    // Edit distance is case-sensitive: `mhz` -> `mHz`, `Mhz` -> `MHz`
    // (nucleo ignores case and would rank both the same).
    for (tok, want) in [("mhz", "`mHz`"), ("Mhz", "`MHz`")] {
        let src = format!(
            "concept Reading:\n  has imported: quantity\n\nquery q:\n  ?r a Reading\n    imported [ > quantity(10 {tok}) ]\n  return\n    ?r\n"
        );
        let diags = quantity_diags(&src);
        assert_eq!(diags.len(), 1, "{diags:?}");
        let help = format!("{:?}", diags[0].help);
        assert!(help.contains(want), "{tok}: {help}");
    }
}

#[test]
fn query_valid_unit_no_diagnostic() {
    let src = "\
concept Reading:
  has imported: quantity

query q:
  ?r a Reading
    imported [ > quantity(10 kW.h) ]
  return
    ?r
";
    assert!(quantity_diags(src).is_empty());
}

#[test]
fn rule_unknown_unit_flagged() {
    let m = "\
concept Reading:
  has imported: quantity

concept Big

rule big:
  match:
    ?r a Reading
    ?r imported [ > quantity(10 kWh) ]
  then:
    ?r a Big
";
    assert_eq!(quantity_diags(m).len(), 1);
    let t = "\
concept Reading:
  has imported: quantity

rule r2:
  match:
    ?r a Reading
  then:
    ?r imported quantity(3 zonks)
";
    assert_eq!(quantity_diags(t).len(), 1);
}

#[test]
fn invalid_unitdef_emits_s053_at_declaration() {
    let file = parse("unitdef XYZ: scale 2 NOSUCHUNIT\n");
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    let diags: Vec<_> = validate(&file, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::INVALID_UNITDEF)
        .collect();
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("XYZ") && diags[0].message.contains("NOSUCHUNIT"));
    let u = file
        .declarations
        .iter()
        .find_map(|d| match d { Declaration::Unit(u) => Some(u), _ => None })
        .unwrap();
    let want: Option<_> = u.span.map(Into::into);
    assert!(want.is_some());
    assert_eq!(diags[0].span, want);
}

#[test]
fn invalid_unitdef_reported_only_in_owning_file() {
    let units = parse("unitdef XYZ: scale 2 NOSUCHUNIT\n");
    let q = parse("concept Account\n");
    let mut index = SymbolIndex::default();
    index.add_file("units.dlf", &units);
    index.add_file("q.dlf", &q);
    let s053 = |f: &OntologyFile| {
        let resolved = make_resolved(f, &index);
        validate(f, &index, &resolved)
            .into_iter()
            .filter(|d| d.code == DiagnosticCode::INVALID_UNITDEF)
            .count()
    };
    assert_eq!(s053(&units), 1);
    assert_eq!(s053(&q), 0);
}

#[test]
fn query_package_unitdef_resolves_across_files() {
    let units = parse("unitdef USD: scale 0.92 EUR\n");
    let q = parse(
        "concept Account:\n  has total: quantity\n  has other: quantity\n\nquery q:\n  ?a a Account\n    total [ > quantity(1200 USD) ]\n    other [ > quantity(3 zonks) ]\n  return\n    ?a\n",
    );
    let mut index = SymbolIndex::default();
    index.add_file("units.dlf", &units);
    index.add_file("q.dlf", &q);
    let resolved = make_resolved(&q, &index);
    let diags: Vec<_> = validate(&q, &index, &resolved)
        .into_iter()
        .filter(|d| d.code == DiagnosticCode::INVALID_QUANTITY)
        .collect();
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("zonks"));
}

#[test]
fn as_conversion_in_query_ok() {
    let src = "\
concept Vehicle:
  has speed: quantity

query q:
  ?v a Vehicle
    speed [ > quantity(42 km/h as m/s) ]
  return
    ?v
";
    assert!(quantity_diags(src).is_empty());
}

#[test]
fn unknown_unit_hint_only_on_unknown() {
    let src = "concept Vehicle\nfact car a Vehicle\n  odo quantity(5 km as s)\n";
    let d = quantity_diags(src);
    assert_eq!(d.len(), 1);
    assert!(d[0].help.is_none(), "{:?}", d[0].help);
}

#[test]
fn matching_dimension_no_diagnostic() {
    let src = "\
concept Mass
concept Animal:
  has weight: unit.Mass
fact rex a Animal
  weight quantity(45 kg)
";
    assert!(dimension_diags(src).is_empty());
}

#[test]
fn mismatched_dimension_flagged() {
    let src = "\
concept Mass
concept Animal:
  has weight: unit.Mass
fact rex a Animal
  weight quantity(3 m)
";
    let diags = dimension_diags(src);
    assert_eq!(diags.len(), 1, "expected exactly one S008, got: {:?}", diags);
    assert!(diags[0].message.contains("weight"));
}

#[test]
fn bare_number_on_dimension_typed_property_flagged() {
    let src = "\
concept Mass
concept Animal:
  has weight: unit.Mass
fact rex a Animal
  weight 45
";
    assert_eq!(dimension_diags(src).len(), 1);
}

// ── quantity datatypes (`has weight: mass`) ─────────────────────────────

fn dim(src: &str, prop: &str) -> Option<dolfin_units::Dimensions> {
    make_index(&parse(src)).get(prop).and_then(|s| s.dimension.clone())
}

#[test]
fn quantity_type_and_legacy_name_give_same_dimension() {
    let mass = dolfin_units::builtin_dimension_type("mass");
    assert!(mass.is_some());
    assert_eq!(dim("concept A:\n  has weight: mass\n", "weight"), mass);
    assert_eq!(dim("concept A:\n  has weight: Mass\n", "weight"), mass);
    assert_eq!(dim("concept Mass\nconcept A:\n  has weight: unit.Mass\n", "weight"), mass);
    assert_eq!(dim("property weight: A -> mass\nconcept A\n", "weight"), mass);
    // A field named like its type.
    assert_eq!(dim("concept A:\n  has length: length\n", "length"), dolfin_units::builtin_dimension_type("length"));
}

#[test]
fn duration_type_is_t1_in_unit_algebra() {
    // `length / duration` = `speed`: `duration` is the T¹ dimension.
    let src = "concept A:\n  has l: length\n  has d: duration\n";
    let (l, d) = (dim(src, "l").unwrap(), dim(src, "d").unwrap());
    assert_eq!(l.divide(&d).ok(), dolfin_units::builtin_dimension_type("speed"));
}

#[test]
fn lowercase_quantity_types_resolve() {
    let src = "concept A:\n  has weight: mass\n  has length: length\n  has top: speed\n  has d: duration\n";
    let file = parse(src);
    let index = make_index(&file);
    let resolved = make_resolved(&file, &index);
    let diags = validate(&file, &index, &resolved);
    assert!(diags.is_empty(), "expected no diagnostic, got: {diags:?}");
    assert!(resolved.unresolved().next().is_none());
}

const MASS_FIELD: &str = "concept A:\n  has weight: mass\nfact x a A\n  weight ";

#[test]
fn quantity_type_field_checks_dimension() {
    assert!(dimension_diags(&format!("{MASS_FIELD}quantity(3 kg)\n")).is_empty());
    assert_eq!(dimension_diags(&format!("{MASS_FIELD}quantity(3 m)\n")).len(), 1);
    assert_eq!(dimension_diags(&format!("{MASS_FIELD}3\n")).len(), 1);
    assert_eq!(dimension_diags(&format!("{MASS_FIELD}duration(20 min)\n")).len(), 1);
}

#[test]
fn duration_field_accepts_time_quantities() {
    let d = |v: &str| dimension_diags(&format!("concept A:\n  has d: duration\nfact x a A\n  d {v}\n"));
    assert!(d("duration(20 min)").is_empty());
    assert!(d("quantity(20 min)").is_empty());
    let diags = d("quantity(5 kg)");
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(diags[0].message.contains("`d` expects a duration quantity"), "{}", diags[0].message);
}

#[test]
fn legacy_time_field_accepts_duration_literal() {
    let src = "concept A:\n  has d: Time\nfact x a A\n  d duration(20 min)\n";
    assert!(dimension_diags(src).is_empty());
}

#[test]
fn untyped_float_property_not_checked() {
    let src = "\
concept Animal:
  has weight: optional float
fact rex a Animal
  weight quantity(3 m)
";
    assert!(dimension_diags(src).is_empty());
}
