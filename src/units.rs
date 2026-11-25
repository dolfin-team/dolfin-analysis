//! Builds a project-scoped [`dolfin_units::UnitRegistry`] from `unitdef`
//! declarations (`unitdef USD: scale 0.92 EUR`, `unitdef family vegetables`,
//! ...) found across a set of ontology files.
//!
//! `unitdef` declarations are project-wide, not per-file (matching how
//! multi-file dolfin projects already merge `concept`/`property`
//! declarations) — pass every currently-loaded [`OntologyFile`] in the
//! project, not just one.

use std::collections::{HashMap, HashSet};

use dolfin_units::{UnitError, UnitRegistry};
use rowl::error::Span;
use rowl::{Declaration, OntologyFile, UnitDef, UnitKind};

/// A `unitdef … scale <f> <ref>` that never resolves (reported as S053 by
/// [`crate::validate::validate`]).
#[derive(Debug, Clone, PartialEq)]
pub struct UnitDefError {
    pub name: String,
    /// `UnitDef.span`, else `name.span`.
    pub span: Option<Span>,
    pub kind: UnitDefErrorKind,
}

#[derive(Debug, Clone, PartialEq)]
pub enum UnitDefErrorKind {
    /// Last `add_scaled` error for this unit (`UnknownUnit`, `CalendarUnit`, ...).
    Unit(UnitError),
    /// The reference is itself a unitdef that never resolves, and this unit
    /// is not on a cycle.
    BrokenReference(String),
    /// `A → B → … → A`: the path starts and ends at `name`.
    Cycle(Vec<String>),
}

impl std::fmt::Display for UnitDefError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "unit `{}` could not be resolved: ", self.name)?;
        match &self.kind {
            UnitDefErrorKind::Unit(UnitError::UnknownUnit(r)) => write!(f, "reference unit `{r}` is unknown"),
            UnitDefErrorKind::Unit(e) => write!(f, "{e}"),
            UnitDefErrorKind::BrokenReference(r) => {
                write!(f, "reference unit `{r}` could not be resolved either")
            }
            UnitDefErrorKind::Cycle(path) => write!(f, "reference cycle {}", path.join(" → ")),
        }
    }
}

/// The `unitdef` declarations of one file.
pub(crate) fn unit_defs(file: &OntologyFile) -> impl Iterator<Item = &UnitDef> {
    file.declarations.iter().filter_map(|decl| match decl {
        Declaration::Unit(u) => Some(u),
        _ => None,
    })
}

/// Build a [`UnitRegistry`] from every `unit` declaration across `files`.
///
/// Declaration order across files doesn't matter for `family`/`nominal`
/// declarations, but a `scale <factor> <reference>` derived unit needs its
/// `reference` already resolvable. This runs repeated passes over the
/// not-yet-resolved derived units until a pass makes no further progress, so
/// declaration order (even across files) never matters. Any derived unit
/// whose reference never resolves (a typo, a calendar unit, a reference to
/// another never-resolving unit, a cycle) is returned as a [`UnitDefError`]
/// carrying the declaration's span, one per such unit.
pub fn build_registry<'a>(files: impl IntoIterator<Item = &'a OntologyFile>) -> (UnitRegistry, Vec<UnitDefError>) {
    build_registry_from_units(files.into_iter().flat_map(unit_defs))
}

/// Same as [`build_registry`], from the `unitdef` declarations themselves
/// (e.g. the ones a [`crate::SymbolIndex`] collected across a package).
pub fn build_registry_from_units<'a>(
    units: impl IntoIterator<Item = &'a UnitDef>,
) -> (UnitRegistry, Vec<UnitDefError>) {
    let mut registry = UnitRegistry::with_defaults();
    let mut pending: Vec<(&UnitDef, f64, &str, Option<UnitError>)> = Vec::new();

    for u in units {
        match &u.kind {
            UnitKind::Family() => {
                registry.add_family(u.name.get());
            }
            UnitKind::Nominal { family, scale } => {
                registry.add_nominal(u.name.get(), &family.full(), *scale);
            }
            UnitKind::Derived { scale, reference } => {
                pending.push((u, *scale, reference, None));
            }
        }
    }

    loop {
        let mut made_progress = false;
        let mut still_pending = Vec::new();
        for (u, scale, reference, _) in pending {
            match registry.add_scaled(u.name.get(), scale, reference) {
                Ok(_) => made_progress = true,
                Err(e) => still_pending.push((u, scale, reference, Some(e))),
            }
        }
        pending = still_pending;
        if pending.is_empty() || !made_progress {
            break;
        }
    }

    // Stalled: classify each pending unit. A user unitdef that resolved always
    // wins in `resolve`, so an `UnknownUnit` naming a pending unit means that
    // local unit is broken too.
    // ponytail: chain-follow is O(n²) worst case, fine for a package's handful
    // of unitdefs; duplicate pending names collapse in `refs` (both broken anyway).
    let refs: HashMap<&str, &str> = pending.iter().map(|(u, _, r, _)| (u.name.get().as_str(), *r)).collect();
    let errors = pending
        .into_iter()
        .map(|(u, _, _, err)| {
            let name = u.name.get().as_str();
            let err = err.expect("pending entries carry their last add_scaled error");
            let kind = match &err {
                UnitError::UnknownUnit(r) if refs.contains_key(r.as_str()) => {
                    let mut path = vec![name.to_string(), r.clone()];
                    let mut seen: HashSet<&str> = HashSet::from([name, r.as_str()]);
                    let mut cur = r.as_str();
                    loop {
                        match refs.get(cur) {
                            Some(&next) if next == name => {
                                path.push(name.to_string());
                                break UnitDefErrorKind::Cycle(path);
                            }
                            Some(&next) if seen.insert(next) => {
                                path.push(next.to_string());
                                cur = next;
                            }
                            _ => break UnitDefErrorKind::BrokenReference(r.clone()),
                        }
                    }
                }
                _ => UnitDefErrorKind::Unit(err),
            };
            UnitDefError { name: name.to_string(), span: u.span.or(u.name.span), kind }
        })
        .collect();

    (registry, errors)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowl::parser::parse_ontology;

    fn parse(src: &str) -> OntologyFile {
        parse_ontology(src).ontology.expect("parse failed")
    }

    #[test]
    fn builds_currency_and_nominal_units_from_declarations() {
        let file = parse(
            "unitdef USD: scale 0.92 EUR\n\
             unitdef family vegetables\n\
             unitdef bunch_of_carrots: nominal of vegetables scale 2\n\
             unitdef cabbages: nominal of vegetables scale 1\n",
        );
        let (registry, errors) = build_registry([&file]);
        assert!(errors.is_empty(), "unexpected errors: {errors:?}");

        let q = dolfin_units::parse_quantity_with("100 USD", &registry).unwrap();
        assert!((q.si_value() - 92.0).abs() < 1e-9);

        let widened = dolfin_units::parse_quantity_with(
            "2 bunch_of_carrots + 3 cabbages as vegetables",
            &registry,
        )
        .unwrap();
        assert!((widened.qty - 7.0).abs() < 1e-9);
    }

    #[test]
    fn declaration_order_across_files_does_not_matter() {
        // `GBP` derived from `USD`, declared *before* `USD` exists.
        let a = parse("unitdef GBP: scale 1.08 USD\n");
        let b = parse("unitdef USD: scale 0.92 EUR\n");
        let (registry, errors) = build_registry([&a, &b]);
        assert!(errors.is_empty(), "unexpected errors: {errors:?}");
        let q = dolfin_units::parse_quantity_with("1 GBP", &registry).unwrap();
        assert!((q.si_value() - 1.08 * 0.92).abs() < 1e-9);
    }

    #[test]
    fn unresolvable_reference_is_reported() {
        let file = parse("unitdef XYZ: scale 2 NOSUCHUNIT\n");
        let (_registry, errors) = build_registry([&file]);
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].name, "XYZ");
        let span = errors[0].span.expect("span");
        assert_eq!(span.start.line, 1);
        assert!(matches!(
            &errors[0].kind,
            UnitDefErrorKind::Unit(UnitError::UnknownUnit(r)) if r == "NOSUCHUNIT"
        ));
        let msg = errors[0].to_string();
        assert!(msg.contains("XYZ") && msg.contains("is unknown"), "{msg}");
    }

    #[test]
    fn reference_cycle_is_reported() {
        let file = parse("unitdef ZORK: scale 2 BLIP\nunitdef BLIP: scale 2 ZORK\n");
        let (_r, errors) = build_registry([&file]);
        assert_eq!(errors.len(), 2, "{errors:?}");
        for e in &errors {
            assert!(matches!(e.kind, UnitDefErrorKind::Cycle(_)), "{e:?}");
            let m = e.to_string();
            assert!(m.contains("cycle") && m.contains(&e.name), "{m}");
        }
    }

    #[test]
    fn unit_depending_on_broken_unit_is_reported() {
        let file = parse(
            "unitdef glorp: scale 2 flubx\nunitdef flubx: scale 2 NOPE\nunitdef wumpy: scale 2 snarkle\nunitdef snarkle: scale 2 wumpy\nunitdef blargo: scale 2 wumpy\n",
        );
        let (_r, errors) = build_registry([&file]);
        let get = |n: &str| errors.iter().find(|e| e.name == n).unwrap_or_else(|| panic!("no error for {n}: {errors:?}"));
        assert!(matches!(&get("glorp").kind, UnitDefErrorKind::BrokenReference(r) if r == "flubx"));
        assert!(matches!(&get("flubx").kind, UnitDefErrorKind::Unit(UnitError::UnknownUnit(r)) if r == "NOPE"));
        assert!(matches!(get("wumpy").kind, UnitDefErrorKind::Cycle(_)));
        assert!(matches!(get("snarkle").kind, UnitDefErrorKind::Cycle(_)));
        assert!(matches!(&get("blargo").kind, UnitDefErrorKind::BrokenReference(r) if r == "wumpy"));
    }

    #[test]
    fn calendar_reference_reports_real_cause() {
        let file = parse("unitdef quarter: scale 3 month\n");
        let (_r, errors) = build_registry([&file]);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(matches!(&errors[0].kind, UnitDefErrorKind::Unit(UnitError::CalendarUnit { .. })));
        let m = errors[0].to_string();
        assert!(m.contains("quarter") && m.contains("variable length"), "{m}");
        assert!(!m.contains("is unknown"), "{m}");
    }
}
