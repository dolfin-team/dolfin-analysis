//! **S049**: concepts that can have no instance.
//!
//! A fixpoint over the merged constraints of [`TypeIndex`]. A class is empty
//! when (in this order, first hit wins):
//! 4. a superconcept is empty ([`Emptiness::Super`]), checked first so a
//!    subconcept of a bad parent gets no diagnostic of its own;
//! 1. a property's merged min is above its merged max ([`Emptiness::Bounds`]);
//! 5. a required property (min ≥ 1) has a range entry whose options are all
//!    empty concepts ([`Emptiness::RangeEmpty`]);
//! 2. a required property has no value that fits every range entry
//!    ([`Emptiness::NoValue`]);
//! 3. a required property ranges only over enums with fewer distinct members
//!    than its min ([`Emptiness::TooFewMembers`]).
//!
//! Only real disjointness counts (see [`TypeIndex::intersect`]): two plain
//! concepts are never disjoint (open world). Each miss is safe: a skipped
//! case only means a conflict is not reported, never a false one.
//!
//! Plain `HashMap` / `HashSet`: runs in the LSP wasm build too.

use std::collections::{HashMap, HashSet};

use rowl::{Collection, PrimitiveKind};

use super::node::primitive_fits;
use super::{ClassId, PropId, TypeIndex, ValueType};

/// Cap on the values an intersection fold keeps. Beyond it the property is
/// treated as satisfiable (cases 2 and 3 skipped).
// ponytail: state capped, treated as satisfiable beyond; raise only if a real file hits it
const MAX_RANGE_ALTERNATIVES: usize = 64;
/// Dimension a `duration(...)` literal has (S008 counts it as T¹).
const DURATION_DIMENSION: &str = "duration";

/// Why a class can have no instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Emptiness {
    /// Case 1: merged min > max.
    Bounds { prop: PropId, min: usize, max: usize, min_from: ClassId, max_from: ClassId },
    /// Case 2: required, no value fits every range entry.
    NoValue { prop: PropId },
    /// Case 3: required, only enum values, min above their distinct members.
    TooFewMembers { prop: PropId, min: usize, members: usize, enums: Vec<ClassId> },
    /// Case 4: a superconcept is empty.
    Super(ClassId),
    /// Case 5: required, every option of one range entry is an empty concept.
    RangeEmpty { prop: PropId, min: usize, via: ClassId },
}

impl TypeIndex {
    /// Every class that can have no instance, with its first-found reason.
    /// Deterministic: classes run parents first, then by name; properties by name.
    pub fn empty_classes(&self) -> HashMap<ClassId, Emptiness> {
        let mut order: Vec<ClassId> = (0..self.classes.full.len() as ClassId).collect();
        order.sort_by_key(|&c| (self.superclasses(c).len(), self.class_name(c)));
        let props: Vec<Vec<PropId>> = order
            .iter()
            .map(|&c| {
                let mut ps: Vec<PropId> = self.applicable_props(c).iter().copied().collect();
                ps.sort_by_key(|&p| self.prop_name(p));
                ps
            })
            .collect();
        let mut empty: HashMap<ClassId, Emptiness> = HashMap::new();
        // Only adds: at most one round per class, plus the last one.
        loop {
            let mut changed = false;
            for (&c, ps) in order.iter().zip(&props) {
                if empty.contains_key(&c) {
                    continue;
                }
                if let Some(r) = self.why_empty(c, ps, &empty) {
                    empty.insert(c, r);
                    changed = true;
                }
            }
            if !changed {
                return empty;
            }
        }
    }

    fn why_empty(&self, c: ClassId, props: &[PropId], empty: &HashMap<ClassId, Emptiness>) -> Option<Emptiness> {
        let sup = self.superclasses(c).iter().copied().filter(|s| empty.contains_key(s)).min_by_key(|&s| self.class_name(s));
        if let Some(s) = sup {
            return Some(Emptiness::Super(s));
        }
        for &p in props {
            let Some(k) = self.constraint(c, p) else { continue };
            if let Some(max) = k.max.filter(|&max| k.min > max) {
                let (min_from, max_from) = self.bound_from(c, p).map_or((c, c), |(lo, hi)| (lo, hi.unwrap_or(c)));
                return Some(Emptiness::Bounds { prop: p, min: k.min, max, min_from, max_from });
            }
            // `optional` / `any`: an instance may leave it out.
            if k.min == 0 || k.ranges.is_empty() {
                continue;
            }
            let all_empty = |e: &Vec<ValueType>| {
                let mut vs: Vec<ClassId> = Vec::new();
                for v in e {
                    match v {
                        ValueType::Class(v) if empty.contains_key(v) => vs.push(*v),
                        _ => return None,
                    }
                }
                vs.into_iter().min_by_key(|&v| self.class_name(v))
            };
            if let Some(via) = k.ranges.iter().find_map(all_empty) {
                return Some(Emptiness::RangeEmpty { prop: p, min: k.min, via });
            }
            let live: Vec<Vec<ValueType>> = k
                .ranges
                .iter()
                .map(|e| e.iter().copied().filter(|v| !matches!(v, ValueType::Class(x) if empty.contains_key(x))).collect())
                .collect();
            let (state, truncated) = self.fold_ranges(&live);
            if truncated {
                continue;
            }
            if state.is_empty() {
                return Some(Emptiness::NoValue { prop: p });
            }
            if self.collection(p) == Some(Collection::List) {
                continue; // a list may repeat a member
            }
            let enums: Option<Vec<ClassId>> = state
                .iter()
                .map(|v| match v {
                    ValueType::Class(e) if self.enum_size(*e).is_some() => Some(*e),
                    _ => None,
                })
                .collect();
            let Some(mut enums) = enums else { continue };
            // A sub-enum's members are its parent's too: summing would double count.
            if enums.iter().any(|a| enums.iter().any(|b| self.superclasses(*a).contains(b))) {
                continue;
            }
            let members: usize = enums.iter().filter_map(|&e| self.enum_size(e)).sum();
            if k.min > members {
                enums.sort_by_key(|&e| self.class_name(e));
                return Some(Emptiness::TooFewMembers { prop: p, min: k.min, members, enums });
            }
        }
        None
    }

    /// "`C` can have no instance: …; `D` can have no instance: …", following
    /// [`Emptiness::Super`] / [`Emptiness::RangeEmpty`] down to the root cause.
    pub fn explain_empty(&self, c: ClassId, empty: &HashMap<ClassId, Emptiness>) -> String {
        let mut steps = Vec::new();
        let mut seen = HashSet::new();
        let mut cur = Some(c);
        while let Some(c) = cur.filter(|c| seen.insert(*c)) {
            let Some(r) = empty.get(&c) else { break };
            let q = |c: ClassId| format!("`{}`", self.display_name(c));
            let prop = |p: PropId| format!("`{}`", self.prop_last_name(p));
            let (step, next) = match r {
                Emptiness::Bounds { prop: p, min, max, min_from, max_from } => {
                    let mut s = format!(
                        "{} needs at least {min} {} but at most {max} {} allowed",
                        prop(*p),
                        if *min == 1 { "value" } else { "values" },
                        if *max == 1 { "is" } else { "are" }
                    );
                    if min_from != max_from {
                        s += &format!(" (at least {min} in {}, at most {max} in {})", q(*min_from), q(*max_from));
                    }
                    (s, None)
                }
                Emptiness::NoValue { prop: p } => {
                    let k = self.constraint(c, *p);
                    // `ranges` follows declaration (HashMap) order: sort for a stable text.
                    let mut entries: Vec<String> = k
                        .into_iter()
                        .flat_map(|k| &k.ranges)
                        .map(|e| e.iter().map(|v| self.value_label(*v)).collect::<Vec<_>>().join(" or "))
                        .collect();
                    entries.sort();
                    let all = if entries.len() > 2 { "all of them" } else { "both" };
                    (format!("{} needs a value that is a {}, and no value is {all}", prop(*p), entries.join(" and a ")), None)
                }
                Emptiness::TooFewMembers { prop: p, min, members, enums } => {
                    let names = enums.iter().map(|&e| q(e)).collect::<Vec<_>>().join(" and ");
                    let has = if enums.len() == 1 { "has" } else { "have" };
                    (format!("{} needs at least {min} values but {names} {has} only {members} members", prop(*p)), None)
                }
                Emptiness::Super(s) => (format!("its superconcept {} can have no instance", q(*s)), Some(*s)),
                Emptiness::RangeEmpty { prop: p, min, via } => {
                    let n = if *min == 1 { "one".to_owned() } else { format!("at least {min}") };
                    (format!("{} needs {n} {}", prop(*p), q(*via)), Some(*via))
                }
            };
            steps.push(format!("{} can have no instance: {step}", q(c)));
            cur = next;
        }
        steps.join("; ")
    }

    /// How a value type reads in a message: `` `Color` ``, `` `int` ``, `` `mass` ``.
    fn value_label(&self, v: ValueType) -> String {
        match v {
            ValueType::Class(c) => format!("`{}`", self.display_name(c)),
            ValueType::Primitive(k) => format!("`{}`", k.name()),
            ValueType::Quantity(q) => format!("`{}`", q.to_ascii_lowercase()),
        }
    }

    /// Values both `a` and `b` admit, as one value type; `None` when no value
    /// is both. Real disjointness only: two unrelated enums, a literal and a
    /// resource, two datatypes (`int` fits `float`), two quantity dimensions.
    /// Two plain concepts are never disjoint (open world).
    ///
    /// Known limitation: a range name is a `Quantity` only when no concept
    /// has that name (`Scope::values`), so a package concept `Mass` and the
    /// datatype `mass` read as resource vs literal.
    pub(crate) fn intersect(&self, a: ValueType, b: ValueType) -> Option<ValueType> {
        use ValueType::*;
        let duration = || dolfin_units::named_dimension(DURATION_DIMENSION);
        match (a, b) {
            (Class(x), Class(y)) if x == y => Some(a),
            (Class(x), Class(y)) => match (self.enum_size(x).is_some(), self.enum_size(y).is_some()) {
                (true, true) if self.superclasses(x).contains(&y) => Some(a),
                (true, true) if self.superclasses(y).contains(&x) => Some(b),
                (true, true) => None,
                (false, true) => Some(b),
                _ => Some(a),
            },
            (Primitive(x), Primitive(y)) if primitive_fits(x, y) => Some(a),
            (Primitive(x), Primitive(y)) if primitive_fits(y, x) => Some(b),
            (Primitive(_), Primitive(_)) => None,
            (Quantity(x), Quantity(y)) => {
                let same = match (dolfin_units::named_dimension(x), dolfin_units::named_dimension(y)) {
                    (Some(dx), Some(dy)) => dx == dy,
                    _ => x.eq_ignore_ascii_case(y),
                };
                same.then_some(a)
            }
            (Quantity(q), Primitive(PrimitiveKind::Duration)) | (Primitive(PrimitiveKind::Duration), Quantity(q)) => {
                (dolfin_units::named_dimension(q).is_some() && dolfin_units::named_dimension(q) == duration())
                    .then_some(Primitive(PrimitiveKind::Duration))
            }
            // A quantity is a literal, a class value a resource.
            (Quantity(_), Class(_)) | (Class(_), Quantity(_)) => None,
            (Class(_), Primitive(_)) | (Primitive(_), Class(_)) => None,
            (Quantity(_), Primitive(_)) | (Primitive(_), Quantity(_)) => None,
        }
    }

    /// Intersect every entry (a union each) into the values that fit them
    /// all; `[]` = no value fits. `true` = cut at [`MAX_RANGE_ALTERNATIVES`].
    fn fold_ranges(&self, ranges: &[Vec<ValueType>]) -> (Vec<ValueType>, bool) {
        let mut state: Vec<ValueType> = Vec::new();
        for (i, entry) in ranges.iter().enumerate() {
            let next: Vec<ValueType> = if i == 0 {
                entry.clone()
            } else {
                state.iter().flat_map(|&s| entry.iter().filter_map(move |&o| self.intersect(s, o))).collect()
            };
            state.clear();
            for v in next {
                if !state.contains(&v) {
                    state.push(v);
                    if state.len() > MAX_RANGE_ALTERNATIVES {
                        return (state, true);
                    }
                }
            }
            if state.is_empty() {
                break;
            }
        }
        (state, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowl::parser::parse_ontology;
    use rowl::QualifiedName;

    fn build(src: &str) -> TypeIndex {
        let file = parse_ontology(src).ontology.expect("parse failed");
        let ns = QualifiedName::default();
        TypeIndex::build([(&ns, &file)])
    }

    fn id(t: &TypeIndex, n: &str) -> ClassId {
        t.class_id(n).unwrap()
    }

    #[test]
    fn intersect_rules() {
        let t = build("concept E1:\n  one of:\n    v1\nconcept E2:\n  one of:\n    v2\nconcept E3:\n  one of:\n    v3\nconcept Plain\n");
        let c = |n| ValueType::Class(id(&t, n));
        let (int, float, dur) =
            (ValueType::Primitive(PrimitiveKind::Int), ValueType::Primitive(PrimitiveKind::Float), ValueType::Primitive(PrimitiveKind::Duration));
        // 3-way enum conflict: every pair is disjoint.
        assert_eq!(t.fold_ranges(&[vec![c("E1"), c("E2")], vec![c("E2"), c("E3")], vec![c("E1"), c("E3")]]), (vec![], false));
        assert_eq!(t.intersect(int, float), Some(int));
        assert_eq!(t.intersect(float, int), Some(int));
        assert_eq!(t.intersect(ValueType::Quantity("mass"), c("Plain")), None);
        assert_eq!(t.intersect(ValueType::Quantity("Time"), dur), Some(dur));
        assert_eq!(t.intersect(ValueType::Quantity("mass"), dur), None);
        assert_eq!(t.intersect(ValueType::Quantity("Mass"), ValueType::Quantity("mass")), Some(ValueType::Quantity("Mass")));
        assert_eq!(t.intersect(c("Plain"), c("E1")), Some(c("E1")));
    }

    #[test]
    fn fold_truncates_at_cap() {
        let mut src = String::new();
        for i in 0..=MAX_RANGE_ALTERNATIVES {
            src += &format!("concept E{i}:\n  one of:\n    a{i}\n");
        }
        let t = build(&src);
        let all: Vec<ValueType> = (0..=MAX_RANGE_ALTERNATIVES).map(|i| ValueType::Class(id(&t, &format!("E{i}")))).collect();
        assert!(t.fold_ranges(&[all.clone(), all]).1);
    }

    const CHAIN: &str = "concept Person:\n  has age: one int\nconcept Customer:\n  sub Person\n  has age: at most 0 int\nconcept Order:\n  has customer: one Customer\n";

    #[test]
    fn deterministic_across_builds() {
        let explain = || {
            let t = build(CHAIN);
            let e = t.empty_classes();
            let mut v: Vec<String> = e.keys().map(|&c| t.explain_empty(c, &e)).collect();
            v.sort();
            v
        };
        let first = explain();
        assert_eq!(first.len(), 2, "{first:?}");
        for _ in 0..5 {
            assert_eq!(explain(), first);
        }
    }

    #[test]
    fn sub_cycle_terminates() {
        let t = build("concept A:\n  sub B\n  has x: at least 2 int\n  has x: at most 1 int\nconcept B:\n  sub A\n");
        let e = t.empty_classes();
        assert_eq!(e.len(), 2, "{e:?}");
        assert_eq!(e.values().filter(|r| !matches!(r, Emptiness::Super(_))).count(), 1, "{e:?}");
        assert!(t.explain_empty(id(&t, "B"), &e).contains("can have no instance"));
    }
}
