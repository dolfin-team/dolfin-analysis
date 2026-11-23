//! Type-inference index for editor-time completion.
//!
//! A closed-world, advisory view of the ontology: the transitive `sub`
//! hierarchy, which properties apply to each concept (own + inherited), and
//! the cardinality / value-type constraints on each (concept, property) pair.
//! It is derived from the same declarations the Turtle compiler reads. Some
//! validation reads it too: S010 (missing required field) and S049 (a
//! concept that can have no instance, [`empty`]).
//!
//! Sources, in priority order:
//! 1. `has` declarations inside a concept (the closed-world shape),
//! 2. top-level `property p: Domain -> Range` declarations (RDFS-like fallback).
//!
//! Concepts and properties are identified by their fully qualified name
//! (`<file namespace>.<Name>`, the same identity the Turtle output gives them)
//! and interned to `u32` ids, so the per-keystroke queries built on top of
//! this never compare strings. `a.Foo` and `b.Foo` are distinct classes;
//! [`TypeIndex::classes_named`] lists every candidate for a bare `Foo`, which
//! is what inference later chooses between.

use rowl::package::namespace_key;
use std::collections::{HashMap, HashSet};

pub mod node;
pub mod empty;
pub mod facts;
pub mod suggest;
pub mod rules;

use rowl::{Cardinality, Collection, Declaration, HasDeclaration, OntologyFile, PrimitiveKind, PropertyAxiom, QualifiedName, TypeRef};

pub type ClassId = u32;
pub type PropId = u32;

/// What a property value may be.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueType {
    Class(ClassId),
    Primitive(PrimitiveKind),
    /// A `quantity(...)` literal: a range naming a well-known dimension
    /// (`unit.Length`, `Mass`, …) that no concept in the package declares;
    /// holds that dimension's name: `dolfin_units::dimension_names` (`Mass`)
    /// for a legacy range, the lowercase built-in (`mass`) for a quantity
    /// datatype. Compare it case-insensitively (`named_dimension` does).
    Quantity(&'static str),
}

/// Constraint on how a concept's instances use one property, merged over the
/// concept and all its ancestors (a subclass can only narrow).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PropConstraint {
    /// Bounds on the number of values per subject.
    pub min: usize,
    pub max: Option<usize>,
    /// Conjunction of unions: a value must match at least one member of
    /// *every* entry (`has pet: Animal` on a parent + `has pet: Dog` on the
    /// child gives `[[Animal], [Dog]]`).
    pub ranges: Vec<Vec<ValueType>>,
}

/// Qualified-name interner with a reverse index on the last segment.
#[derive(Debug, Default, Clone)]
struct Names {
    full: Vec<String>,
    ids: HashMap<String, u32>,
    by_last: HashMap<String, Vec<u32>>,
}

impl Names {
    fn intern(&mut self, ns: &str, name: &str) -> u32 {
        let full = if ns.is_empty() { name.to_owned() } else { format!("{ns}.{name}") };
        if let Some(&id) = self.ids.get(&full) {
            return id;
        }
        let id = self.full.len() as u32;
        self.full.push(full.clone());
        self.ids.insert(full, id);
        self.by_last.entry(name.to_owned()).or_default().push(id);
        id
    }

    fn named(&self, last: &str) -> &[u32] {
        self.by_last.get(last).map_or(&[], Vec::as_slice)
    }
}

#[derive(Debug, Default, Clone)]
pub struct TypeIndex {
    classes: Names,
    props: Names,
    /// Strict ancestors / descendants, transitive. Indexed by `ClassId`.
    superclasses: Vec<HashSet<ClassId>>,
    subclasses: Vec<HashSet<ClassId>>,
    /// Own + inherited properties. Indexed by `ClassId`.
    applicable: Vec<HashSet<PropId>>,
    /// For every `(c, p)` with `p ∈ applicable[c]`.
    constraints: HashMap<(ClassId, PropId), PropConstraint>,
    /// Union of the classes that declare the property. Indexed by `PropId`.
    domain: Vec<Vec<ClassId>>,
    /// Union of every declared range. Indexed by `PropId`.
    range: Vec<Vec<ValueType>>,
    /// `inverse of` pairs, recorded both ways.
    inverses: HashMap<PropId, HashSet<PropId>>,
    /// Properties with a `symmetric` axiom.
    symmetric: HashSet<PropId>,
    /// Properties with a `transitive` axiom.
    transitive: HashSet<PropId>,
    /// `set of T` / `list of T` fields.
    collections: HashMap<PropId, rowl::Collection>,
    /// Reified standalone properties (`has` lines / `via`).
    reified: HashMap<PropId, Reified>,
    /// `sub r` targets of each property, in declared order.
    supers: HashMap<PropId, Vec<PropId>>,
    /// `with p: = X` values of each class's own `sub` / `equivalent to`
    /// (forward p, last name segment): every instance has a `p` (OWL hasValue).
    implied: HashMap<ClassId, HashSet<String>>,
    /// `one of` classes → number of distinct member names (the grammar keeps
    /// duplicates; members are `Owner_Member`, so distinct names are distinct
    /// individuals).
    enum_sizes: HashMap<ClassId, usize>,
    /// For every `(c, p)` of `constraints`: the class whose declaration gave
    /// the merged min, and the one that gave the merged max (`None`: unbounded).
    /// Ties go to the smaller class name, so labels are stable.
    bound_from: HashMap<(ClassId, PropId), (ClassId, Option<ClassId>)>,
}

/// What the checks need to know of a reified property (see `validate::check_reified_properties`).
#[derive(Debug, Clone)]
pub struct Reified {
    /// It has `has` annotation lines (not only a `via`).
    pub has_lines: bool,
    /// Name of its first required annotation ([`rowl::PropertyDef::required_annotation`]).
    pub required_annotation: Option<String>,
    /// The `via Name` link class, when it resolves to one class.
    pub via: Option<ClassId>,
    /// Its annotations ([`rowl::PropertyDef::annotations`]), in source order.
    pub annotations: Vec<EdgeAnnotation>,
}

/// One `has q: c3 R` annotation of a reified property. `prop` is the
/// namespace-wide `q` (the IRI irukame emits): a concept field `q` in the same
/// namespace shares it, and its range.
#[derive(Debug, Clone)]
pub struct EdgeAnnotation {
    pub prop: PropId,
    pub name: String,
    pub min: usize,
    pub max: Option<usize>,
}

impl TypeIndex {
    /// Build the index from every `(namespace, file)` of the workspace. The
    /// namespace is the file's package namespace (`Package::iter_ontologies`,
    /// or the LSP document's derived namespace); an empty one is allowed.
    pub fn build<'a>(files: impl IntoIterator<Item = (&'a QualifiedName, &'a OntologyFile)>) -> Self {
        let files: Vec<(String, &OntologyFile)> = files.into_iter().map(|(ns, f)| (ns.full(), f)).collect();
        let mut idx = TypeIndex::default();

        // Pass 1: every declared concept, so references can resolve across files.
        for (ns, file) in &files {
            for decl in &file.declarations {
                if let Declaration::Concept(c) = decl {
                    idx.classes.intern(ns, c.name.get());
                }
            }
        }

        let n = idx.classes.full.len();
        let mut parents: Vec<Vec<ClassId>> = vec![Vec::new(); n];
        // Constraints as declared on each class, before inheritance.
        let mut own: HashMap<(ClassId, PropId), PropConstraint> = HashMap::new();

        // Pass 2: hierarchy and properties.
        for (ns, file) in &files {
            let scope = Scope::new(ns, file);
            for decl in &file.declarations {
                match decl {
                    Declaration::Concept(c) => {
                        let id = idx.classes.intern(ns, c.name.get());
                        if let Some(vs) = &c.one_of {
                            idx.enum_sizes.insert(id, vs.iter().map(|v| v.name.as_str()).collect::<HashSet<_>>().len());
                        }
                        // `^p: = X` gives X a `p`, not the instance: left out.
                        for v in c.implied_values().into_iter().filter(|v| !v.inverse) {
                            idx.implied.entry(id).or_default().insert(v.property.last());
                        }
                        for p in c.all_parents() {
                            // ponytail: an ambiguous `sub Foo` is dropped, not
                            // guessed; surface it once disambiguation UX exists.
                            if let [parent] = scope.classes(&idx.classes, p)[..] {
                                parents[id as usize].push(parent);
                            }
                        }
                        for has in &c.has_declarations {
                            let pid = idx.intern_prop(ns, &has.name);
                            let (min, max) = has_bounds(has);
                            let values = scope.values(&idx.classes, &has.type_ref);
                            if let Some(c) = has.collection {
                                idx.collections.insert(pid, c);
                            }
                            idx.add_domain_range(pid, &[id], &values);
                            merge(&mut own, (id, pid), min, max, values);
                        }
                    }
                    Declaration::Property(p) => {
                        let pid = idx.intern_prop(ns, p.name.get());
                        if p.is_reified() {
                            let required_annotation = p.required_annotation().map(|h| h.name.clone());
                            let via = p.via.as_ref().and_then(|v| match scope.resolve(&idx.classes, &QualifiedName::from_single(v.get().clone()))[..] {
                                [c] => Some(c),
                                _ => None,
                            });
                            let annotations = p
                                .annotations()
                                .map(|has| {
                                    let prop = idx.intern_prop(ns, &has.name);
                                    let values = scope.values(&idx.classes, &has.type_ref);
                                    idx.add_domain_range(prop, &[], &values);
                                    let (min, max) = has_bounds(has);
                                    EdgeAnnotation { prop, name: has.name.clone(), min, max }
                                })
                                .collect();
                            idx.reified.insert(
                                pid,
                                Reified { has_lines: !p.has.is_empty(), required_annotation, via, annotations },
                            );
                        }
                        // An absent side constrains nothing.
                        let domain = p.domains().next().map_or_else(Vec::new, |d| scope.classes(&idx.classes, d));
                        let values = p.ranges().next().map_or_else(Vec::new, |r| scope.values(&idx.classes, r));
                        // The range cardinality bounds values per subject
                        // (`mother: Human -> one Human`: one mother each). The
                        // domain cardinality bounds the inverse direction.
                        let (min, max) = side_bounds(p.range_cardinality.as_ref());
                        idx.add_domain_range(pid, &domain, &values);
                        for c in domain {
                            merge(&mut own, (c, pid), min, max, values.clone());
                        }
                    }
                    _ => {}
                }
            }
        }

        // Pass 3: `inverse of` / `symmetric` / `transitive`, once every property is interned
        // (an `inverse of` may name a property declared later).
        for (ns, file) in &files {
            let scope = Scope::new(ns, file);
            let mut axioms: Vec<(&str, &[PropertyAxiom])> = Vec::new();
            for decl in &file.declarations {
                match decl {
                    Declaration::Concept(c) => {
                        axioms.extend(c.has_declarations.iter().map(|h| (h.name.as_str(), &h.axioms[..])));
                    }
                    Declaration::Property(p) => axioms.push((p.name.get().as_str(), &p.axioms[..])),
                    _ => {}
                }
            }
            for (name, axs) in axioms {
                let Some(pid) = idx.prop_id(&if ns.is_empty() { name.to_owned() } else { format!("{ns}.{name}") }) else {
                    continue;
                };
                for a in axs {
                    match a {
                        PropertyAxiom::Symmetric { .. } => {
                            idx.symmetric.insert(pid);
                        }
                        PropertyAxiom::Transitive { .. } => {
                            idx.transitive.insert(pid);
                        }
                        PropertyAxiom::InverseOf { property, .. } => {
                            for q in scope.resolve(&idx.props, property) {
                                idx.inverses.entry(pid).or_default().insert(q);
                                idx.inverses.entry(q).or_default().insert(pid);
                            }
                        }
                        PropertyAxiom::Sub { property, .. } => {
                            let supers = idx.supers.entry(pid).or_default();
                            for r in scope.resolve(&idx.props, property) {
                                if !supers.contains(&r) {
                                    supers.push(r);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        idx.superclasses = (0..n).map(|c| ancestors(c as ClassId, &parents)).collect();
        idx.subclasses = vec![HashSet::new(); n];
        for (c, sups) in idx.superclasses.iter().enumerate() {
            for &s in sups {
                idx.subclasses[s as usize].insert(c as ClassId);
            }
        }

        idx.applicable = vec![HashSet::new(); n];
        for (&(declaring, pid), decl) in &own {
            let heirs = idx.subclasses[declaring as usize].iter().copied();
            for c in std::iter::once(declaring).chain(heirs) {
                idx.applicable[c as usize].insert(pid);
                let prev = idx.constraints.get(&(c, pid)).map(|k| (k.min, k.max));
                let name = |x: ClassId| idx.classes.full[x as usize].as_str();
                let from = match (prev, idx.bound_from.get(&(c, pid))) {
                    (Some((pmin, pmax)), Some(&(lo, hi))) => {
                        let lo = if decl.min > pmin || (decl.min == pmin && name(declaring) < name(lo)) { declaring } else { lo };
                        let hi = match (decl.max, pmax) {
                            (Some(b), Some(a)) if b < a || (b == a && hi.is_none_or(|h| name(declaring) < name(h))) => Some(declaring),
                            (Some(_), None) => Some(declaring),
                            _ => hi,
                        };
                        (lo, hi)
                    }
                    _ => (declaring, decl.max.map(|_| declaring)),
                };
                idx.bound_from.insert((c, pid), from);
                merge(&mut idx.constraints, (c, pid), decl.min, decl.max, Vec::new());
                let merged = idx.constraints.get_mut(&(c, pid)).unwrap();
                for r in &decl.ranges {
                    if !merged.ranges.contains(r) {
                        merged.ranges.push(r.clone());
                    }
                }
            }
        }
        idx
    }

    // ── Queries ──────────────────────────────────────────────────────────────

    /// Id of a class by fully qualified name (`hr.Manager`).
    pub fn class_id(&self, full_name: &str) -> Option<ClassId> {
        self.classes.ids.get(full_name).copied()
    }

    /// Id of a property by fully qualified name (`hr.employer`).
    pub fn prop_id(&self, full_name: &str) -> Option<PropId> {
        self.props.ids.get(full_name).copied()
    }

    /// Every class whose last name segment is `name`, across namespaces.
    pub fn classes_named(&self, name: &str) -> &[ClassId] {
        self.classes.named(name)
    }

    /// Every property whose last name segment is `name`, across namespaces.
    pub fn props_named(&self, name: &str) -> &[PropId] {
        self.props.named(name)
    }

    /// Every property `name`, written in `file` (namespace `ns`), may denote:
    /// the one declared in `file`, else through a prefix alias, else any
    /// property whose qualified name ends with the written segments.
    pub fn props_for(&self, ns: &QualifiedName, file: &OntologyFile, name: &QualifiedName) -> Vec<PropId> {
        Scope::new(&ns.full(), file).resolve(&self.props, name)
    }

    /// Every class `name`, written in `file` (namespace `ns`), may denote;
    /// same resolution order as [`TypeIndex::props_for`].
    pub fn classes_for(&self, ns: &QualifiedName, file: &OntologyFile, name: &QualifiedName) -> Vec<ClassId> {
        Scope::new(&ns.full(), file).resolve(&self.classes, name)
    }

    /// Value types a type written in `file` (namespace `ns`) may denote; same
    /// resolution as [`TypeIndex::classes_for`]. Empty: unresolved, or no
    /// positive type (`not T`, restrictions).
    pub fn values_for(&self, ns: &QualifiedName, file: &OntologyFile, t: &TypeRef) -> Vec<ValueType> {
        Scope::new(&ns.full(), file).values(&self.classes, t)
    }

    /// Fully qualified name of a class.
    pub fn class_name(&self, id: ClassId) -> &str {
        &self.classes.full[id as usize]
    }

    /// Fully qualified name of a property.
    /// The reified info of a standalone property with `has` lines or a `via`.
    pub fn reified(&self, p: PropId) -> Option<&Reified> {
        self.reified.get(&p)
    }

    pub fn prop_name(&self, id: PropId) -> &str {
        &self.props.full[id as usize]
    }

    /// The properties declared `inverse of` `p`, or that `p` is declared
    /// `inverse of`.
    pub fn inverses(&self, p: PropId) -> impl Iterator<Item = PropId> + '_ {
        self.inverses.get(&p).into_iter().flatten().copied()
    }

    /// The `sub r` targets of `p`, in declared order.
    pub fn supers(&self, p: PropId) -> &[PropId] {
        self.supers.get(&p).map_or(&[], Vec::as_slice)
    }

    /// The reified property whose link `p`'s edges have: `p` itself, or the
    /// reified property `p` is `inverse of` (the pair shares one link; the
    /// first by name if several). `None` for a property without links.
    /// Follows `inverse of` only. Fact edges use [`Self::edge_link`] (follows `sub`).
    pub fn link_owner(&self, p: PropId) -> Option<PropId> {
        if self.reified.contains_key(&p) {
            return Some(p);
        }
        self.inverses(p).filter(|q| self.reified.contains_key(q)).min_by_key(|&q| self.prop_name(q))
    }

    /// `p`'s `sub` ancestors: depth first, declared order, cycle-safe, `p`
    /// excluded. No `inverse of`.
    fn sub_ancestors(&self, p: PropId) -> Vec<PropId> {
        let mut out = Vec::new();
        let mut seen = HashSet::from([p]);
        let mut stack: Vec<PropId> = self.supers(p).iter().rev().copied().collect();
        while let Some(q) = stack.pop() {
            if seen.insert(q) {
                out.push(q);
                stack.extend(self.supers(q).iter().rev().copied());
            }
        }
        out
    }

    /// The reified property whose link `p`'s fact edges use: `p` if reified,
    /// else its first reified `sub` ancestor (declared order, depth first,
    /// cycles stop). Does not follow `inverse of`: that is [`Self::link_owner`],
    /// used by S034/S035 and query brackets. Two rules on purpose; see clarification.md.
    // ponytail: first reified ancestor gives the 1.1 roles; several reified parents share one link node
    pub fn edge_link(&self, p: PropId) -> Option<PropId> {
        if self.reified.contains_key(&p) {
            return Some(p);
        }
        self.sub_ancestors(p).into_iter().find(|a| self.reified.contains_key(a))
    }

    /// The annotations a fact edge of `p` may / must carry, with the property
    /// declaring each: `p`'s own, then each `sub` ancestor's (see
    /// [`Self::sub_ancestors`]). Unlike [`Self::effective_annotations`],
    /// `inverse of` partners are left out: an edge `s p o` does not carry the
    /// annotations of a partner's `o q s`.
    pub fn edge_annotations(&self, p: PropId) -> Vec<(PropId, &EdgeAnnotation)> {
        std::iter::once(p)
            .chain(self.sub_ancestors(p))
            .filter_map(|q| self.reified.get(&q).map(|r| (q, r)))
            .flat_map(|(q, r)| r.annotations.iter().map(move |a| (q, a)))
            .collect()
    }

    /// The annotations `p`'s links carry, with the reified property declaring
    /// each: its own, then (recursively) those of its inverse partners (the
    /// same link) and of its `sub` parents, which hold on its links too.
    /// Partners sorted by name, parents in declared order; cycles stop.
    pub fn effective_annotations(&self, p: PropId) -> Vec<(PropId, &EdgeAnnotation)> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let mut stack = vec![p];
        while let Some(q) = stack.pop() {
            if !seen.insert(q) {
                continue;
            }
            if let Some(r) = self.reified.get(&q) {
                out.extend(r.annotations.iter().map(|a| (q, a)));
            }
            let mut partners: Vec<PropId> = self.inverses(q).collect();
            partners.sort_by_key(|&x| self.prop_name(x));
            // Popped last-in first: push parents, then partners, reversed.
            stack.extend(self.supers(q).iter().rev().copied());
            stack.extend(partners.into_iter().rev());
        }
        out
    }

    /// The first required annotation (min ≥ 1) of `p`'s links, with its origin
    /// (see [`TypeIndex::effective_annotations`]).
    pub fn effective_required(&self, p: PropId) -> Option<(PropId, &EdgeAnnotation)> {
        self.effective_annotations(p).into_iter().find(|(_, a)| a.min >= 1)
    }

    /// True when `p` has a `symmetric` axiom.
    pub fn is_symmetric(&self, p: PropId) -> bool {
        self.symmetric.contains(&p)
    }

    /// True when `p` has a `transitive` axiom.
    pub fn is_transitive(&self, p: PropId) -> bool {
        self.transitive.contains(&p)
    }

    /// Strict, transitive ancestors.
    pub fn superclasses(&self, c: ClassId) -> &HashSet<ClassId> {
        &self.superclasses[c as usize]
    }

    /// Whether every `c` has a value for `p` (last name): a `with p: = X` of
    /// `c` or of an ancestor.
    pub fn implied_value(&self, c: ClassId, p: &str) -> bool {
        std::iter::once(c)
            .chain(self.superclasses(c).iter().copied())
            .any(|k| self.implied.get(&k).is_some_and(|s| s.contains(p)))
    }

    /// Strict, transitive descendants.
    pub fn subclasses(&self, c: ClassId) -> &HashSet<ClassId> {
        &self.subclasses[c as usize]
    }

    /// Own and inherited properties of `c`.
    pub fn applicable_props(&self, c: ClassId) -> &HashSet<PropId> {
        &self.applicable[c as usize]
    }

    pub fn constraint(&self, c: ClassId, p: PropId) -> Option<&PropConstraint> {
        self.constraints.get(&(c, p))
    }

    /// Number of distinct members of a `one of` class; `None` for any other class.
    pub fn enum_size(&self, c: ClassId) -> Option<usize> {
        self.enum_sizes.get(&c).copied()
    }

    /// The classes whose declarations gave the merged min and max of
    /// [`Self::constraint`]`(c, p)` (max `None`: unbounded).
    pub fn bound_from(&self, c: ClassId, p: PropId) -> Option<(ClassId, Option<ClassId>)> {
        self.bound_from.get(&(c, p)).copied()
    }

    /// Last `.` segment of a class name (`Manager` for `hr.Manager`).
    pub fn last_name(&self, c: ClassId) -> &str {
        let full = self.class_name(c);
        full.rsplit('.').next().unwrap_or(full)
    }

    /// Name of a class for messages: [`Self::last_name`], or the full name
    /// when another namespace has a class of that name.
    pub fn display_name(&self, c: ClassId) -> String {
        let last = self.last_name(c);
        if self.classes_named(last).len() > 1 { self.class_name(c).to_owned() } else { last.to_owned() }
    }

    /// Last `.` segment of a property name.
    pub fn prop_last_name(&self, p: PropId) -> &str {
        let full = self.prop_name(p);
        full.rsplit('.').next().unwrap_or(full)
    }

    /// Classes that declare `p` (a subject of `p` is one of them, or a subclass).
    pub fn domain(&self, p: PropId) -> &[ClassId] {
        &self.domain[p as usize]
    }

    /// Every value type `p` was declared with, across all declarations.
    pub fn range(&self, p: PropId) -> &[ValueType] {
        &self.range[p as usize]
    }

    /// Classes `p` takes values in: the `Class` entries of its range, or for
    /// an inverse use (`with ^p`) the classes declaring it (its domain).
    pub fn value_classes(&self, p: PropId, inverse: bool) -> Vec<ClassId> {
        if inverse {
            return self.domain(p).to_vec();
        }
        self.range(p)
            .iter()
            .filter_map(|t| match t {
                ValueType::Class(c) => Some(*c),
                _ => None,
            })
            .collect()
    }

    /// First value-side class of `p` ([`Self::value_classes`]) whose `one of`
    /// declares `member`. `concept` maps a full class name to its definition
    /// (each caller has its own AST source).
    pub fn value_owner<'a>(
        &self,
        p: PropId,
        inverse: bool,
        member: &str,
        concept: impl Fn(&str) -> Option<&'a rowl::ConceptDef>,
    ) -> Option<ClassId> {
        self.value_classes(p, inverse).into_iter().find(|c| {
            concept(self.class_name(*c))
                .and_then(|d| d.one_of.as_ref())
                .is_some_and(|vs| vs.iter().any(|v| v.name == member))
        })
    }

    /// The field's `set of` / `list of` collection, if any.
    pub fn collection(&self, p: PropId) -> Option<rowl::Collection> {
        self.collections.get(&p).copied()
    }

    /// Whether a fact literal fits `p`'s range (int widens to float), the
    /// test the graph uses on asserted values. An empty range accepts all.
    pub fn literal_fits(&self, p: PropId, lit: &rowl::Literal) -> bool {
        let range = self.range(p);
        range.is_empty() || node::value_fits(node::AssertedValue::Literal(facts::primitive(lit)), range)
    }

    /// Greatest lower bound of `a` and `b`: the most general classes that are
    /// both an `a` and a `b` (`a` itself when `a ⊑ b`). More than one = the
    /// hierarchy does not decide yet (e.g. two classes both `sub A, B`); empty =
    /// no declared class is both, which the caller reports as a conflict.
    /// Sorted by id. Costs O(size of the smaller subtree).
    pub fn meet(&self, a: ClassId, b: ClassId) -> Vec<ClassId> {
        let below = |c: ClassId| std::iter::once(c).chain(self.subclasses[c as usize].iter().copied());
        let (small, big) = if self.subclasses[a as usize].len() <= self.subclasses[b as usize].len() { (a, b) } else { (b, a) };
        let common: HashSet<ClassId> = below(small)
            .filter(|&c| c == big || self.superclasses[c as usize].contains(&big))
            .collect();
        // Keep a class unless another common one sits strictly above it
        // (strictly: members of a `sub` cycle are equivalent, keep them all).
        let mut out: Vec<ClassId> = common
            .iter()
            .copied()
            .filter(|&c| {
                !self.superclasses[c as usize]
                    .iter()
                    .any(|d| common.contains(d) && !self.superclasses[*d as usize].contains(&c))
            })
            .collect();
        out.sort_unstable();
        out
    }

    // ── Build helpers ────────────────────────────────────────────────────────

    fn intern_prop(&mut self, ns: &str, name: &str) -> PropId {
        let id = self.props.intern(ns, name);
        if id as usize == self.domain.len() {
            self.domain.push(Vec::new());
            self.range.push(Vec::new());
        }
        id
    }

    fn add_domain_range(&mut self, p: PropId, domain: &[ClassId], values: &[ValueType]) {
        let (d, r) = (&mut self.domain[p as usize], &mut self.range[p as usize]);
        d.extend(domain.iter().filter(|c| !d.contains(c)).copied().collect::<Vec<_>>());
        r.extend(values.iter().filter(|v| !r.contains(v)).copied().collect::<Vec<_>>());
    }
}

/// How one file sees class names.
struct Scope<'a> {
    ns: &'a str,
    /// Keyed by [`rowl::ast::PrefixDecl::key`].
    prefixes: HashMap<String, &'a QualifiedName>,
}

impl<'a> Scope<'a> {
    fn new(ns: &'a str, file: &'a OntologyFile) -> Self {
        Scope { ns, prefixes: file.prefixes.iter().map(|p| (p.key(), &p.path)).collect() }
    }

    /// Every class a reference may denote. More than one = ambiguous, none =
    /// undeclared or external. Order: a bare name declared in this file, then
    /// a prefix alias on the first segment, then any class whose qualified
    /// name ends with the written segments.
    fn classes(&self, classes: &Names, t: &TypeRef) -> Vec<ClassId> {
        self.values(classes, t)
            .into_iter()
            .filter_map(|v| match v {
                ValueType::Class(c) => Some(c),
                ValueType::Primitive(_) | ValueType::Quantity(_) => None,
            })
            .collect()
    }

    fn values(&self, classes: &Names, t: &TypeRef) -> Vec<ValueType> {
        match t {
            TypeRef::Named { name, .. } => {
                let ids = self.resolve(classes, name);
                let last = name.last();
                if let Some(dim) = dolfin_units::dimension_names().find(|d| ids.is_empty() && d.eq_ignore_ascii_case(&last)) {
                    return vec![ValueType::Quantity(dim)];
                }
                ids.into_iter().map(ValueType::Class).collect()
            }
            TypeRef::Primitive { kind: PrimitiveKind::Quantity(q), .. } => vec![ValueType::Quantity(q.name())],
            TypeRef::Primitive { kind, .. } => vec![ValueType::Primitive(*kind)],
            // ponytail: an intersection flattens to its members' union — an
            // over-approximation, fine for advisory completion.
            TypeRef::Union { members, .. } | TypeRef::Intersection { members, .. } => {
                members.iter().flat_map(|m| self.values(classes, m)).collect()
            }
            // `not T` gives no positive value type; empty means "unconstrained".
            TypeRef::Complement { .. } => Vec::new(),
            // ponytail: a bare `with p: C` restricts nothing about the value's
            // own class; unconstrained until completion learns restrictions.
            TypeRef::Restriction { .. } => Vec::new(),
        }
    }

    /// Every id of `names` (classes or properties) a written name may denote.
    fn resolve(&self, names: &Names, name: &QualifiedName) -> Vec<u32> {
        let mut parts = name.parts.clone();
        if let [single] = &parts[..] {
            let local = if self.ns.is_empty() { single.clone() } else { format!("{}.{single}", self.ns) };
            if let Some(&id) = names.ids.get(&local) {
                return vec![id];
            }
        }
        if let Some(prefix) = parts.first().and_then(|p| self.prefixes.get(&namespace_key(p))) {
            parts.splice(0..1, prefix.parts.iter().cloned());
        }
        // Namespace segments are lookup keys; the last (the class) stays as written.
        if let Some((_, ns)) = parts.split_last_mut() {
            ns.iter_mut().for_each(|p| *p = namespace_key(p));
        }
        let key = parts.join(".");
        let suffix = format!(".{key}");
        let Some(last) = parts.last() else { return Vec::new() };
        names
            .named(last)
            .iter()
            .copied()
            .filter(|&c| {
                let full = &names.full[c as usize];
                *full == key || full.ends_with(&suffix)
            })
            .collect()
    }
}

/// `(min, max)` of a **property side** only (`property p: D -> R`).
/// `None -> (0, None)`, pending user decision (todo 1062). Never use it for a
/// `has` field: use `HasDeclaration::bounds`.
pub(crate) fn side_bounds(card: Option<&Cardinality>) -> (usize, Option<usize>) {
    match card {
        None => (0, None),
        Some(c) => (c.min_bound(), c.max_bound()),
    }
}

/// `has.bounds()` for fact checking. Infer counts every list MEMBER
/// (`infer/facts.rs` flattens `list(a, b, c)`; `infer/node.rs` compares the
/// count with max), not list nodes. So a `list of` field has no max here.
pub(crate) fn has_bounds(has: &HasDeclaration) -> (usize, Option<usize>) {
    let (min, max) = has.bounds();
    if has.collection == Some(Collection::List) { (min, None) } else { (min, max) }
}

/// Intersect a new declaration into the constraint at `key`.
fn merge(
    map: &mut HashMap<(ClassId, PropId), PropConstraint>,
    key: (ClassId, PropId),
    min: usize,
    max: Option<usize>,
    values: Vec<ValueType>,
) {
    let c = map.entry(key).or_insert(PropConstraint { min: 0, max: None, ranges: Vec::new() });
    c.min = c.min.max(min);
    c.max = match (c.max, max) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
    if !values.is_empty() && !c.ranges.contains(&values) {
        c.ranges.push(values);
    }
}

/// Nodes reachable from `start` over at least one edge, in any order. Contains
/// `start` iff `start` lies on a cycle. Visits each node once: O(V+E).
pub(crate) fn reachable<'a, T: Copy + Eq + std::hash::Hash + 'a>(
    start: T,
    next: impl Fn(T) -> &'a [T],
) -> HashSet<T> {
    let mut seen = HashSet::new();
    let mut stack = next(start).to_vec();
    while let Some(p) = stack.pop() {
        if seen.insert(p) {
            stack.extend_from_slice(next(p));
        }
    }
    seen
}

/// Transitive parents of `c`, excluding `c` itself (cycle-safe).
fn ancestors(c: ClassId, parents: &[Vec<ClassId>]) -> HashSet<ClassId> {
    let mut s = reachable(c, |n| parents[n as usize].as_slice());
    s.remove(&c);
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowl::parser::parse_ontology;

    fn build(files: &[(&str, &str)]) -> TypeIndex {
        let parsed: Vec<(QualifiedName, OntologyFile)> = files
            .iter()
            .map(|(ns, src)| {
                let parts = ns.split('.').filter(|s| !s.is_empty()).map(str::to_owned).collect();
                let file = parse_ontology(src).ontology.expect("parse failed");
                (QualifiedName::new(parts, None), file)
            })
            .collect();
        TypeIndex::build(parsed.iter().map(|(ns, f)| (ns, f)))
    }

    #[test]
    fn value_owner_inverse_and_forward() {
        let src = "\
concept Species:
  one of:
    Bird
    Cat

concept Other:
  one of:
    Bird
    Fish

concept Keeper:
  one of:
    Farm

concept Animal:
  has species: one Species

property keeps: Keeper -> Animal
";
        let file = parse_ontology(src).ontology.expect("parse failed");
        let idx = build(&[("", src)]);
        let concept = |full: &str| file.concepts_as_ref().into_iter().find(|c| *c.name.get() == full);
        let prop = |n: &str| idx.props_named(n)[0];
        let owner = |p: &str, inv: bool, m: &str| idx.value_owner(prop(p), inv, m, concept).map(|c| idx.class_name(c).to_owned());
        assert_eq!(owner("species", false, "Bird").as_deref(), Some("Species"));
        assert_eq!(owner("species", false, "Fish"), None);
        assert_eq!(owner("keeps", true, "Farm").as_deref(), Some("Keeper"));
        assert_eq!(owner("keeps", false, "Farm"), None);
    }

    const FIXTURE: &str = "\
concept Agent:
  has name: one string

concept Company:
  has name: string

concept Employee:
  sub Agent
  has employer: Company
  has salary: optional float

concept Leader:
  sub Agent
  has team: some Employee

concept Manager:
  sub Employee, Leader
  has employer: one Company

concept Human:
  sub Agent

property mother: Human -> one Human
property badge: at most 2 Employee -> string
";

    fn names(idx: &TypeIndex, ids: impl IntoIterator<Item = ClassId>) -> HashSet<String> {
        ids.into_iter().map(|c| idx.class_name(c).to_owned()).collect()
    }

    fn set(xs: &[&str]) -> HashSet<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn hierarchy_is_transitive_with_multiple_inheritance() {
        let idx = build(&[("hr", FIXTURE)]);
        let c = |n| idx.class_id(n).unwrap();

        assert_eq!(names(&idx, idx.superclasses(c("hr.Manager")).iter().copied()), set(&["hr.Employee", "hr.Leader", "hr.Agent"]));
        assert_eq!(
            names(&idx, idx.subclasses(c("hr.Agent")).iter().copied()),
            set(&["hr.Employee", "hr.Leader", "hr.Manager", "hr.Human"])
        );
        assert!(idx.superclasses(c("hr.Company")).is_empty());
    }

    #[test]
    fn applicable_props_include_inherited_and_standalone() {
        let idx = build(&[("hr", FIXTURE)]);
        let props = |n| -> HashSet<String> {
            idx.applicable_props(idx.class_id(n).unwrap())
                .iter()
                .map(|&p| idx.prop_name(p).to_owned())
                .collect()
        };

        assert_eq!(props("hr.Manager"), set(&["hr.name", "hr.employer", "hr.salary", "hr.team", "hr.badge"]));
        assert_eq!(props("hr.Leader"), set(&["hr.name", "hr.team"]));
        assert_eq!(props("hr.Company"), set(&["hr.name"]));
    }

    #[test]
    fn bare_field_and_bare_key_bounds() {
        let idx = build(&[("t", "concept A:\n  has key code: string\n  has n: string\n  has path: list of int\n")]);
        let a = idx.class_id("t.A").unwrap();
        let k = |p| idx.constraint(a, idx.prop_id(p).unwrap()).map(|k| (k.min, k.max)).unwrap();
        assert_eq!(k("t.n"), (1, None));
        assert_eq!(k("t.code"), (1, Some(1)));
        // Infer counts list members: a `list of` field has no max.
        assert_eq!(k("t.path"), (0, None));
    }

    #[test]
    fn subclass_narrows_inherited_constraint() {
        let idx = build(&[("hr", FIXTURE)]);
        let c = |n| idx.class_id(n).unwrap();
        let employer = idx.prop_id("hr.employer").unwrap();

        // No modifier = required (1..*).
        let on_employee = idx.constraint(c("hr.Employee"), employer).unwrap();
        assert_eq!((on_employee.min, on_employee.max), (1, None));
        // Manager adds `one`.
        let on_manager = idx.constraint(c("hr.Manager"), employer).unwrap();
        assert_eq!((on_manager.min, on_manager.max), (1, Some(1)));
        assert_eq!(on_manager.ranges, vec![vec![ValueType::Class(c("hr.Company"))]]);
        assert!(idx.constraint(c("hr.Leader"), employer).is_none());
    }

    #[test]
    fn standalone_range_cardinality_bounds_values_per_subject() {
        let idx = build(&[("hr", FIXTURE)]);
        let c = |n| idx.class_id(n).unwrap();

        // `Human -> one Human`: exactly one mother each.
        let mother = idx.constraint(c("hr.Human"), idx.prop_id("hr.mother").unwrap()).unwrap();
        assert_eq!((mother.min, mother.max), (1, Some(1)));
        // `at most 2 Employee -> string`: the domain side bounds the inverse, not badges per employee.
        let badge = idx.constraint(c("hr.Manager"), idx.prop_id("hr.badge").unwrap()).unwrap();
        assert_eq!((badge.min, badge.max), (0, None));
    }

    #[test]
    fn same_name_in_two_namespaces_are_distinct() {
        let idx = build(&[("hr", FIXTURE), ("crm", "concept Company:\n  has vat: string\n")]);
        let hr_name = idx.prop_id("hr.name").unwrap();

        assert_eq!(names(&idx, idx.classes_named("Company").iter().copied()), set(&["hr.Company", "crm.Company"]));
        assert_eq!(names(&idx, idx.domain(hr_name).iter().copied()), set(&["hr.Agent", "hr.Company"]));
        assert_eq!(idx.range(hr_name), &[ValueType::Primitive(PrimitiveKind::String)]);
        assert!(!idx.applicable_props(idx.class_id("crm.Company").unwrap()).contains(&hr_name));
    }

    #[test]
    fn quantity_type_range_is_a_quantity_value() {
        let idx = build(&[("t", "concept A:\n  has weight: mass\n  has old: Mass\n")]);
        assert_eq!(idx.range(idx.prop_id("t.weight").unwrap()), &[ValueType::Quantity("mass")]);
        assert!(matches!(idx.range(idx.prop_id("t.old").unwrap()), [ValueType::Quantity(n)] if n.eq_ignore_ascii_case("mass")));
    }

    #[test]
    fn references_resolve_local_then_prefix_then_suffix() {
        let idx = build(&[
            ("lib.alpha", "concept Foo\nconcept OnlyA\n"),
            ("lib.beta", "concept Foo\n"),
            (
                "lib.c",
                "prefix lib.beta as bee\n\
                 concept Local:\n  has x: Foo\n  has y: alpha.Foo\n  has z: bee:Foo\n  has w: OnlyA\n\
                 concept Ambiguous:\n  sub Foo\n\
                 concept Picked:\n  sub alpha.Foo\n",
            ),
            ("lib.d", "concept Foo\nconcept Near:\n  has x: Foo\n"),
        ]);
        let c = |n| idx.class_id(n).unwrap();
        let range = |p| names(&idx, idx.range(idx.prop_id(p).unwrap()).iter().map(|v| match v {
            ValueType::Class(c) => *c,
            _ => unreachable!(),
        }));

        // Bare, not local: every `Foo` is a candidate.
        assert_eq!(range("lib.c.x"), set(&["lib.alpha.Foo", "lib.beta.Foo", "lib.d.Foo"]));
        assert_eq!(range("lib.c.y"), set(&["lib.alpha.Foo"]));
        assert_eq!(range("lib.c.z"), set(&["lib.beta.Foo"]));
        assert_eq!(range("lib.c.w"), set(&["lib.alpha.OnlyA"]));
        // Bare and local: the local one wins.
        assert_eq!(range("lib.d.x"), set(&["lib.d.Foo"]));
        // An ambiguous parent is not guessed.
        assert!(idx.superclasses(c("lib.c.Ambiguous")).is_empty());
        assert_eq!(idx.superclasses(c("lib.c.Picked")), &HashSet::from([c("lib.alpha.Foo")]));
    }

    const LATTICE: &str = "\
concept Agent
concept Company
concept Employee:
  sub Agent
concept Leader:
  sub Agent
concept Manager:
  sub Employee, Leader
concept Senior:
  sub Manager
concept Director:
  sub Employee, Leader
concept Intern:
  sub Employee
";

    #[test]
    fn meet_of_related_classes_is_the_more_specific() {
        let idx = build(&[("", LATTICE)]);
        let c = |n| idx.class_id(n).unwrap();

        assert_eq!(idx.meet(c("Manager"), c("Manager")), vec![c("Manager")]);
        assert_eq!(idx.meet(c("Agent"), c("Manager")), vec![c("Manager")]);
        assert_eq!(idx.meet(c("Senior"), c("Employee")), vec![c("Senior")]);
    }

    #[test]
    fn meet_keeps_most_general_common_subclasses() {
        let idx = build(&[("", LATTICE)]);
        let c = |n| idx.class_id(n).unwrap();

        // Manager and Director are both `sub Employee, Leader`; Senior is below Manager.
        let mut expected = vec![c("Manager"), c("Director")];
        expected.sort_unstable();
        assert_eq!(idx.meet(c("Employee"), c("Leader")), expected);
        assert!(idx.meet(c("Intern"), c("Leader")).is_empty());
    }

    #[test]
    fn meet_of_unrelated_classes_is_empty() {
        let idx = build(&[("", LATTICE)]);
        let c = |n| idx.class_id(n).unwrap();
        assert!(idx.meet(c("Company"), c("Agent")).is_empty());
    }

    #[test]
    fn meet_inside_a_sub_cycle_keeps_equivalents() {
        let idx = build(&[("", "concept A:\n  sub B\n\nconcept B:\n  sub A\n")]);
        let (a, b) = (idx.class_id("A").unwrap(), idx.class_id("B").unwrap());
        assert_eq!(idx.meet(a, b), vec![a.min(b), a.max(b)]);
    }

    #[test]
    fn sub_cycle_terminates() {
        let idx = build(&[("", "concept A:\n  sub B\n\nconcept B:\n  sub A\n")]);
        let (a, b) = (idx.class_id("A").unwrap(), idx.class_id("B").unwrap());
        assert_eq!(idx.superclasses(a), &HashSet::from([b]));
        assert_eq!(idx.subclasses(a), &HashSet::from([b]));
    }
}
