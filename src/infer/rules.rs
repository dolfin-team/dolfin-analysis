//! Types the nodes of one rule or query (variables, constants, `[ … ]`
//! blocks, subject-less patterns) from its patterns, so a bare property name
//! there resolves the way it does in a fact (see [`super::node::pick_prop`]).

use std::collections::HashMap;

use dolfin_units::{classify_dimension, Dimensions, QuantityClass};
use rowl::{
    BinaryOp, Constraint, ConstraintBlock, Expr, Literal, Object, OntologyFile, Pattern, PrimitiveKind, PropertyPattern,
    QualifiedName, QueryClause, QueryDef, Subject, SubjectPattern, ThenItem,
};

use super::facts::{FactGraph, primitive};
use super::node::{AssertedValue, NodeId, TypeGraph};
use super::{Scope, TypeIndex, ValueType};

#[derive(Debug, Default, Clone)]
pub struct RuleGraph {
    pub graph: TypeGraph,
    vars: HashMap<String, NodeId>,
    constants: HashMap<String, NodeId>,
    /// Start offset of an anonymous node's source (constraint block, query
    /// subject block or subject-less pattern) → node.
    blocks: HashMap<usize, NodeId>,
    /// `?m = <expr>` lines: variable → its expression.
    binds: HashMap<String, Expr>,
}

impl RuleGraph {
    /// One flattened rule (`match` patterns + `then` items) of the file `file`
    /// with namespace `ns`. A constant naming a fact starts with that fact's
    /// settled type from `facts`.
    pub fn build(
        idx: &TypeIndex,
        facts: &FactGraph,
        ns: &QualifiedName,
        file: &OntologyFile,
        patterns: &[Pattern],
        then: &[ThenItem],
    ) -> Self {
        let ns_full = ns.full();
        let mut b = Builder::new(idx, facts, ns, file, &ns_full);
        for p in patterns {
            b.pattern(p);
        }
        for t in then {
            match t {
                ThenItem::AssertionTriple { assertion: a, .. } => b.triple(&a.subject, &a.property, &a.object),
                ThenItem::AssertionTyping { subject, typing, .. } => {
                    let s = b.subject(subject);
                    let classes = b.scope.resolve(&idx.classes, typing);
                    b.rg.graph.assert_type(idx, s, &classes);
                }
                ThenItem::NestedRule { .. } => {}
            }
        }
        b.rg
    }

    /// A query's nodes, same inputs as [`Self::build`]. Composed queries are
    /// not followed.
    pub fn build_query(idx: &TypeIndex, facts: &FactGraph, ns: &QualifiedName, file: &OntologyFile, query: &QueryDef) -> Self {
        let ns_full = ns.full();
        let mut b = Builder::new(idx, facts, ns, file, &ns_full);
        let mut primary = None;
        b.clauses(&query.body.clauses, &mut primary);
        b.rg
    }

    /// The node of variable `name` (`?x`).
    pub fn var_node(&self, name: &str) -> Option<NodeId> {
        self.vars.get(name).copied()
    }

    /// The anonymous node whose source starts at `offset`.
    pub fn node_at(&self, offset: usize) -> Option<NodeId> {
        self.blocks.get(&offset).copied()
    }

    pub fn subject_node(&self, s: &Subject) -> Option<NodeId> {
        match s {
            Subject::Variable { name, .. } => self.vars.get(name).copied(),
            Subject::Constant { name, .. } => self.constants.get(&name.full()).copied(),
            Subject::Constraint { block, .. } => self.block_node(block),
        }
    }

    pub fn object_node(&self, o: &Object) -> Option<NodeId> {
        match o {
            Object::Variable { name, .. } => self.vars.get(name).copied(),
            Object::Constant { value, .. } => self.constants.get(&value.full()).copied(),
            Object::Constraint { block } => self.block_node(block),
            Object::Literal { .. } => None,
        }
    }

    pub fn block_node(&self, block: &ConstraintBlock) -> Option<NodeId> {
        self.blocks.get(&block.span.as_ref()?.start.offset).copied()
    }

    /// The declared ranges of every property `var` is the value of.
    pub fn value_ranges<'i>(&self, idx: &'i TypeIndex, var: &str) -> Vec<&'i ValueType> {
        let Some(n) = self.var_node(var) else { return Vec::new() };
        self.graph
            .nodes()
            .iter()
            .flat_map(|s| &s.assertions)
            .filter(|a| a.value == AssertedValue::Node(n))
            .flat_map(|a| a.props.iter().flat_map(|&p| idx.range(p)))
            .collect()
    }

    /// The dimension of the quantities `var` holds, from the ranges of the
    /// properties it is the value of: a dimension (`has d: Length`, `mass`)
    /// settles it, `Ok(None)` when it holds no quantities, `Err` for two
    /// dimensions. Any other range is not a quantity.
    pub fn quantity_dimension(&self, idx: &TypeIndex, var: &str) -> Result<Option<Dimensions>, String> {
        let mut dims = Vec::new();
        for v in self.value_ranges(idx, var) {
            match v {
                ValueType::Class(c) => {
                    let name = idx.class_name(*c);
                    dims.extend(dolfin_units::named_dimension(name.rsplit('.').next().unwrap_or(name)));
                }
                ValueType::Quantity(name) => dims.extend(dolfin_units::named_dimension(name)),
                ValueType::Primitive(_) => {}
            }
        }
        let first = dims.first().cloned();
        dims.retain(|d| Some(d) != first.as_ref());
        match (first, dims.is_empty()) {
            (None, _) => Ok(None),
            (Some(d), true) => Ok(Some(d)),
            _ => Err(format!("`{var}` holds quantities of different dimensions: they cannot be aggregated")),
        }
    }

    /// The expression of `var` when a `?var = …` line binds it.
    pub fn bind_expr(&self, var: &str) -> Option<&Expr> {
        self.binds.get(var)
    }

    /// The value type of `var`: computed from its `?var = …` line, else the
    /// one non-class range every property it is the value of agrees on.
    /// Durations and dimensionless quantities read as `duration` / `float`.
    pub fn value_type(&self, idx: &TypeIndex, var: &str) -> Option<ValueType> {
        self.value_type_within(idx, var, self.binds.len())
    }

    /// The value type of node `n` when a `?var = …` line binds it.
    pub fn bound_node_type(&self, idx: &TypeIndex, n: NodeId) -> Option<ValueType> {
        let var = self.binds.keys().find(|v| self.var_node(v) == Some(n))?;
        self.value_type(idx, var)
    }

    /// The value type of `e` (an arithmetic object); `None` when an operand's is unknown.
    pub fn expr_value_type(&self, idx: &TypeIndex, e: &Expr) -> Option<ValueType> {
        self.expr_type(idx, e, self.binds.len())
    }

    /// `depth`: binds still to follow. A chain without a cycle follows each
    /// bind at most once; a cyclic one (`?n = ?n + 1`, an S006 error) stops.
    fn value_type_within(&self, idx: &TypeIndex, var: &str, depth: usize) -> Option<ValueType> {
        if let Some(e) = self.binds.get(var) {
            return self.expr_type(idx, e, depth.checked_sub(1)?);
        }
        let mut ranges = self.value_ranges(idx, var).into_iter().filter(|v| !matches!(v, ValueType::Class(_)));
        let first = *ranges.next()?;
        ranges.all(|v| *v == first).then(|| normalize(first))
    }

    fn expr_type(&self, idx: &TypeIndex, e: &Expr, depth: usize) -> Option<ValueType> {
        use PrimitiveKind::{Date, DateTime, Duration, Float, Int};
        use ValueType::{Primitive as P, Quantity as Q};
        match e {
            Expr::Literal { value: lit @ Literal::Quantity { .. }, .. } => {
                let q = lit.resolve_quantity()?.ok()?;
                Some(of_class(classify_dimension(q.dimensions))?)
            }
            Expr::Literal { value, .. } => primitive(value).map(P),
            Expr::Variable { name, .. } => self.value_type_within(idx, name, depth),
            Expr::UnaryOp { operand, .. } => self.expr_type(idx, operand, depth),
            Expr::BinaryOp { op, left, right, .. } => {
                let (a, b) = (self.expr_type(idx, left, depth)?, self.expr_type(idx, right, depth)?);
                let num = |v: ValueType| matches!(v, P(Int | Float));
                let same_dim = |x: &str, y: &str| dolfin_units::named_dimension(x) == dolfin_units::named_dimension(y);
                match (op, a, b) {
                    (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul, P(Int), P(Int)) => Some(P(Int)),
                    (_, a, b) if num(a) && num(b) => Some(P(Float)),
                    (BinaryOp::Add | BinaryOp::Sub, Q(x), Q(y)) if same_dim(x, y) => Some(a),
                    (BinaryOp::Mul | BinaryOp::Div, Q(_) | P(Duration), n) if num(n) => Some(a),
                    (BinaryOp::Mul, n, Q(_) | P(Duration)) if num(n) => Some(b),
                    (BinaryOp::Sub, P(Date), P(Date)) | (BinaryOp::Sub, P(DateTime), P(DateTime)) => Some(P(Duration)),
                    (BinaryOp::Add | BinaryOp::Sub, P(Date | DateTime | Duration), P(Duration)) => Some(a),
                    (BinaryOp::Add, P(Duration), P(Date | DateTime)) => Some(b),
                    _ => None,
                }
            }
            // In arithmetic `now()` is the instant.
            Expr::Now { .. } => Some(P(DateTime)),
            Expr::Focus { .. } => None,
        }
    }
}

/// Why `a <op> b` can never compute, when one side is a date, date_time,
/// time or duration (what retox's temporal `math:sum` / `math:difference`
/// refuse): `None` when the pair works or neither side is temporal.
pub fn temporal_mismatch(op: BinaryOp, a: ValueType, b: ValueType) -> Option<String> {
    use PrimitiveKind::{Date, DateTime, Duration, Float, Int, Time};
    use ValueType::Primitive as P;
    let instant = |v| matches!(v, P(Date | DateTime | Time));
    let temporal = |v| instant(v) || v == P(Duration);
    if !temporal(a) && !temporal(b) {
        return None;
    }
    let name = |v: ValueType| if let P(k) = v { k.name() } else { "?" };
    let (la, lb) = (name(a), name(b));
    Some(match (op, a, b) {
        (BinaryOp::Mul | BinaryOp::Div, ..) => "`*` and `/` do not apply to dates, times or durations".to_owned(),
        (_, P(Int | Float), _) | (_, _, P(Int | Float)) => {
            "a date, time or duration does not combine with a plain number: write a `duration(…)`".to_owned()
        }
        (_, x, y) if instant(x) && instant(y) && x != y => format!("`{la}` and `{lb}` do not combine"),
        (BinaryOp::Add, x, y) if instant(x) && instant(y) => {
            format!("two `{la}` values cannot be added: subtract them for a duration")
        }
        (BinaryOp::Sub, P(Duration), y) if instant(y) => format!("a `{lb}` cannot be subtracted from a duration"),
        _ => return None,
    })
}

/// A duration quantity reads as `duration`, a dimensionless one as `float`.
fn normalize(v: ValueType) -> ValueType {
    match v {
        ValueType::Quantity(name) => dolfin_units::named_dimension(name)
            .and_then(|d| of_class(classify_dimension(d)))
            .unwrap_or(v),
        v => v,
    }
}

fn of_class(c: QuantityClass) -> Option<ValueType> {
    Some(match c {
        QuantityClass::Duration => ValueType::Primitive(PrimitiveKind::Duration),
        QuantityClass::Dimensionless => ValueType::Primitive(PrimitiveKind::Float),
        QuantityClass::Unit(d) => ValueType::Quantity(dolfin_units::dimension_label(&d)?),
    })
}

/// How a value type reads in hover and diagnostics (`float`, `mass`, `Person`).
pub fn value_type_label(vt: &ValueType, idx: &TypeIndex) -> String {
    match vt {
        ValueType::Primitive(k) => k.name().to_owned(),
        ValueType::Quantity(name) => name.to_lowercase(),
        ValueType::Class(c) => idx.class_name(*c).to_owned(),
    }
}

struct Builder<'a> {
    idx: &'a TypeIndex,
    facts: &'a FactGraph,
    ns: &'a QualifiedName,
    file: &'a OntologyFile,
    scope: Scope<'a>,
    rg: RuleGraph,
}

impl<'a> Builder<'a> {
    fn new(idx: &'a TypeIndex, facts: &'a FactGraph, ns: &'a QualifiedName, file: &'a OntologyFile, ns_full: &'a str) -> Self {
        Builder { idx, facts, ns, file, scope: Scope::new(ns_full, file), rg: RuleGraph::default() }
    }

    /// `primary` = the first named subject, which a top-level `is p of ?o`
    /// is about (as in `dolfin_query`).
    fn clauses(&mut self, clauses: &[QueryClause], primary: &mut Option<NodeId>) {
        for c in clauses {
            match c {
                QueryClause::SubjectPattern(sp) => self.subject_pattern(sp, primary),
                QueryClause::InverseTriple(it) => {
                    if let (Some(s), AssertedValue::Node(o)) = (*primary, self.object(&it.object)) {
                        self.prop(o, &it.property, AssertedValue::Node(s));
                    }
                }
                QueryClause::ExistenceBlock(eb) => self.clauses(&eb.clauses, primary),
                QueryClause::AggregationQuery(aq) => self.clauses(&aq.sub_clauses, primary),
                QueryClause::Bind(b) => self.bind(&b.variable, &b.expr),
                QueryClause::Composition(_) | QueryClause::BooleanFilter(_) => {}
            }
        }
    }

    fn subject_pattern(&mut self, sp: &SubjectPattern, primary: &mut Option<NodeId>) {
        let n = match &sp.subject {
            Some(v) => {
                let n = self.var(v);
                if primary.is_none() && !v.starts_with("?_") {
                    *primary = Some(n);
                }
                n
            }
            None => self.anonymous(sp.span.as_ref().map(|s| s.start.offset)),
        };
        if let Some(t) = &sp.type_ref {
            let classes = self.scope.classes(&self.idx.classes, t);
            self.rg.graph.assert_type(self.idx, n, &classes);
        }
        self.property_patterns(n, &sp.properties);
    }

    fn property_patterns(&mut self, n: NodeId, patterns: &[PropertyPattern]) {
        for pp in patterns {
            match pp {
                PropertyPattern::Value { property, object, .. } | PropertyPattern::Optional { property, object, .. } => {
                    let v = self.object(object);
                    self.prop(n, property, v);
                }
                // The bracket's node is the link: typed by its annotations,
                // never joined to the edge's ends.
                PropertyPattern::AnnotatedValue { property, object, annotations, .. } => {
                    let v = self.object(object);
                    self.prop(n, property, v);
                    self.block(annotations);
                }
                PropertyPattern::Constrained { property, block, .. } => {
                    let m = self.block(block);
                    self.prop(n, property, AssertedValue::Node(m));
                }
                PropertyPattern::Inverse { property, outer_var, .. } => {
                    let m = self.var(outer_var);
                    self.prop(m, property, AssertedValue::Node(n));
                }
                PropertyPattern::InverseNested { property, block, .. } => {
                    let m = self.block(block);
                    self.prop(m, property, AssertedValue::Node(n));
                }
                PropertyPattern::Nested { property, block, .. } => {
                    let m = self.anonymous(block.span.as_ref().map(|s| s.start.offset));
                    self.property_patterns(m, &block.properties);
                    self.prop(n, property, AssertedValue::Node(m));
                }
                // ponytail: a branch does not narrow the subject (it is one
                // of several); its block is still typed from its own content.
                PropertyPattern::Disjunction { either_branch, or_branches, .. } => {
                    for b in std::iter::once(either_branch).chain(or_branches) {
                        self.block(&b.block);
                    }
                }
            }
        }
    }

    fn anonymous(&mut self, offset: Option<usize>) -> NodeId {
        let n = self.rg.graph.add_node();
        if let Some(o) = offset {
            self.rg.blocks.insert(o, n);
        }
        n
    }

    fn pattern(&mut self, p: &Pattern) {
        match p {
            Pattern::Triple { subject, property, object, .. } => self.triple(subject, property, object),
            Pattern::AnnotatedTriple { subject, property, object, annotations, .. } => {
                self.triple(subject, property, object);
                self.block(annotations);
            }
            Pattern::Type { subject, type_ref, .. } => {
                let s = self.subject(subject);
                let classes = self.scope.classes(&self.idx.classes, type_ref);
                self.rg.graph.assert_type(self.idx, s, &classes);
            }
            // `s is p of o` = `o p s`.
            Pattern::Inverse { subject, property, object, .. } => {
                let s = self.subject(subject);
                if let AssertedValue::Node(o) = self.object(object) {
                    self.prop(o, property, AssertedValue::Node(s));
                }
            }
            // A path says nothing about the ends' types; only their nodes.
            Pattern::PathTriple { subject, object, .. } => {
                self.subject(subject);
                self.object(object);
            }
            // The block's nodes are typed like any match line; the result is
            // a plain value node, typed by where later lines and `then:` use it.
            Pattern::Aggregate { patterns, .. } => {
                for p in patterns {
                    self.pattern(p);
                }
            }
            // `?v [ … ]` constrains the node of `?v` like a `[ … ]` object.
            // Its block is the variable's node, so a comparison picks its kind
            // (`log:` / `dq:` / `now()` part) as in the `?s p [ … ]` form.
            Pattern::Filter { variable, block, .. } => {
                let v = self.var(variable);
                if let Some(s) = &block.span {
                    self.rg.blocks.insert(s.start.offset, v);
                }
                self.constrain(v, block);
            }
            Pattern::Bind { variable, expr, .. } => self.bind(variable, expr),
            // Not rendered in N3 either.
            Pattern::Quantified { .. } | Pattern::QueryCall { .. } => {}
        }
    }

    /// `?m = <expr>`: `?m` is a plain value node, typed by its expression.
    fn bind(&mut self, variable: &str, expr: &Expr) {
        self.var(variable);
        self.rg.binds.insert(variable.to_owned(), expr.clone());
    }

    fn triple(&mut self, subject: &Subject, property: &QualifiedName, object: &Object) {
        let s = self.subject(subject);
        let o = self.object(object);
        self.prop(s, property, o);
    }

    fn prop(&mut self, n: NodeId, property: &QualifiedName, value: AssertedValue) {
        let props = self.scope.resolve(&self.idx.props, property);
        self.rg.graph.assert_prop(self.idx, n, &props, value);
    }

    fn subject(&mut self, s: &Subject) -> NodeId {
        match s {
            Subject::Variable { name, .. } => self.var(name),
            Subject::Constant { name, .. } => self.constant(name),
            Subject::Constraint { block, .. } => self.block(block),
        }
    }

    fn object(&mut self, o: &Object) -> AssertedValue {
        match o {
            Object::Variable { name, .. } => AssertedValue::Node(self.var(name)),
            Object::Constant { value, .. } => AssertedValue::Node(self.constant(value)),
            Object::Constraint { block } => AssertedValue::Node(self.block(block)),
            Object::Literal { value: Expr::Literal { value, .. }, .. } => AssertedValue::Literal(primitive(value)),
            Object::Literal { .. } => AssertedValue::Literal(None),
        }
    }

    fn var(&mut self, name: &str) -> NodeId {
        if let Some(&n) = self.rg.vars.get(name) {
            return n;
        }
        let n = self.rg.graph.add_node();
        self.rg.vars.insert(name.to_owned(), n);
        n
    }

    fn constant(&mut self, name: &QualifiedName) -> NodeId {
        if let Some(&n) = self.rg.constants.get(&name.full()) {
            return n;
        }
        let n = self.rg.graph.add_node();
        self.rg.constants.insert(name.full(), n);
        if let Some(f) = self.facts.fact_named(self.ns, self.file, name)
            && let [typing] = self.facts.graph.node(f).alternatives.as_slice() {
                for &c in typing {
                    self.rg.graph.assert_type(self.idx, n, &[c]);
                }
            }
        n
    }

    fn block(&mut self, block: &ConstraintBlock) -> NodeId {
        let n = self.anonymous(block.span.as_ref().map(|s| s.start.offset));
        self.constrain(n, block);
        n
    }

    /// Asserts `block`'s constraints on node `n`.
    fn constrain(&mut self, n: NodeId, block: &ConstraintBlock) {
        for c in &block.constraints {
            match c {
                Constraint::TypeIs { type_ref, .. } => {
                    let classes = self.scope.classes(&self.idx.classes, type_ref);
                    self.rg.graph.assert_type(self.idx, n, &classes);
                }
                Constraint::Comparison { .. } => {}
                Constraint::PropertyValue { property, value, .. } => {
                    let v = self.object(value);
                    self.prop(n, property, v);
                }
                Constraint::PropertyConstraint { property, block, .. } => {
                    let m = self.block(block);
                    self.prop(n, property, AssertedValue::Node(m));
                }
                Constraint::Inverse { property, value, .. } => {
                    if let AssertedValue::Node(m) = self.object(value) {
                        self.prop(m, property, AssertedValue::Node(n));
                    }
                }
                Constraint::InverseNested { property, block, .. } => {
                    let m = self.block(block);
                    self.prop(m, property, AssertedValue::Node(n));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::infer::node::pick_prop;
    use rowl::Declaration;
    use rowl::parser::parse_ontology;

    #[test]
    fn rule_nodes_pick_properties_by_type() {
        let files: Vec<(QualifiedName, OntologyFile)> = [
            ("person", "concept Person:\n  has name: string\n  has pet: Animal\n"),
            ("animal", "concept Animal:\n  has name: string\n"),
            (
                "ex",
                "rule r:\n  match:\n    ?x a person.Person\n    ?x name ?n\n    ?x pet [ name ?m ]\n  then:\n    ?x name ?m\n",
            ),
        ]
        .into_iter()
        .map(|(ns, src)| {
            let r = parse_ontology(src);
            (QualifiedName::from_single(ns.to_owned()), r.ontology.clone().unwrap_or_else(|| panic!("{:?}", r.errors())))
        })
        .collect();
        let idx = TypeIndex::build(files.iter().map(|(ns, f)| (ns, f)));
        let facts = FactGraph::build(&idx, files.iter().map(|(ns, f)| (ns, f)));
        let (ex, file) = (&files[2].0, &files[2].1);
        let Declaration::Rule(rule) = &file.declarations[0] else { unreachable!() };
        let rg = RuleGraph::build(&idx, &facts, ex, file, &rule.match_block.patterns, &rule.then_block.items);

        let name = idx.props_for(ex, file, &QualifiedName::from_single("name".to_owned()));
        let pick = |n: Option<NodeId>| pick_prop(&idx, n.map(|n| rg.graph.node(n)), &name).map(|p| idx.prop_name(p));
        let x = Subject::Variable { name: "?x".to_owned(), span: None };
        assert_eq!(pick(rg.subject_node(&x)), Some("person.name"));

        // `pet [ name ?m ]`: the block is typed Animal by `pet`'s range.
        let Pattern::Triple { object: Object::Constraint { block }, .. } = &rule.match_block.patterns[2] else {
            unreachable!()
        };
        assert_eq!(pick(rg.block_node(block)), Some("animal.name"));
    }

    /// Aggregate block lines are typed like any match line, and `then:`
    /// may write the result as a value (`?o pet_count ?n`).
    #[test]
    fn aggregate_rule_nodes_are_typed() {
        let files: Vec<(QualifiedName, OntologyFile)> = [
            ("person", "concept Owner:\n  has pet_count: int\n  has name: string\n"),
            ("animal", "concept Pet:\n  has owner: person.Owner\n  has name: string\n"),
            (
                "ex",
                "rule r:\n  match:\n    ?o a person.Owner\n    count ?p as ?n\n      ?p a animal.Pet\n      ?p owner ?o\n    ?n [ > 1 ]\n  then:\n    ?o pet_count ?n\n",
            ),
        ]
        .into_iter()
        .map(|(ns, src)| {
            let r = parse_ontology(src);
            (QualifiedName::from_single(ns.to_owned()), r.ontology.clone().unwrap_or_else(|| panic!("{:?}", r.errors())))
        })
        .collect();
        let idx = TypeIndex::build(files.iter().map(|(ns, f)| (ns, f)));
        let facts = FactGraph::build(&idx, files.iter().map(|(ns, f)| (ns, f)));
        let (ex, file) = (&files[2].0, &files[2].1);
        let Declaration::Rule(rule) = &file.declarations[0] else { unreachable!() };
        let rg = RuleGraph::build(&idx, &facts, ex, file, &rule.match_block.patterns, &rule.then_block.items);

        let name = idx.props_for(ex, file, &QualifiedName::from_single("name".to_owned()));
        let pick = |n: Option<NodeId>| pick_prop(&idx, n.map(|n| rg.graph.node(n)), &name).map(|p| idx.prop_name(p));
        assert_eq!(pick(rg.var_node("?p")), Some("animal.name"));
        assert_eq!(pick(rg.var_node("?o")), Some("person.name"));
        assert!(rg.var_node("?n").is_some());
    }

    /// `?m = <expr>` lines are typed from their operands.
    #[test]
    fn bind_value_types() {
        use rowl::PrimitiveKind::{Date, Duration, Float, Int};
        let src = "concept Order:\n  has price: float\n  has cost: float\n  has n: int\n  has k: int\n  \
                   has gross: mass\n  has tare: mass\n  has start: date\n  has stop: date\n  has wait: duration\n\
                   rule r:\n  match:\n    ?o price ?p\n    ?o cost ?c\n    ?o n ?n\n    ?o k ?k\n    ?o gross ?g\n    \
                   ?o tare ?t\n    ?o start ?s\n    ?o stop ?e\n    ?o wait ?w\n    \
                   ?a = ?p - ?c\n    ?b = ?n + ?k\n    ?d = ?n / ?k\n    ?f = ?g - ?t\n    ?h = ?e - ?s\n    \
                   ?i = ?s + duration(30d)\n    ?j = ?w + ?w\n    ?l = -?a\n  then:\n    ?o a Order\n";
        let r = parse_ontology(src);
        let file = r.ontology.clone().unwrap_or_else(|| panic!("{:?}", r.errors()));
        let ns = QualifiedName::default();
        let idx = TypeIndex::build([(&ns, &file)]);
        let Declaration::Rule(rule) = &file.declarations[1] else { unreachable!() };
        let rg = RuleGraph::build(&idx, &FactGraph::default(), &ns, &file, &rule.match_block.patterns, &[]);
        let ty = |v: &str| rg.value_type(&idx, v);
        assert_eq!(ty("?a"), Some(ValueType::Primitive(Float)));
        assert_eq!(ty("?b"), Some(ValueType::Primitive(Int)));
        assert_eq!(ty("?d"), Some(ValueType::Primitive(Float)));
        assert_eq!(ty("?f").map(|v| value_type_label(&v, &idx)), Some("mass".to_owned()));
        assert_eq!(ty("?h"), Some(ValueType::Primitive(Duration)));
        assert_eq!(ty("?i"), Some(ValueType::Primitive(Date)));
        assert_eq!(ty("?j"), Some(ValueType::Primitive(Duration)));
        assert_eq!(ty("?l"), Some(ValueType::Primitive(Float)));
    }

    #[test]
    fn query_nodes_pick_properties_by_type() {
        let files: Vec<(QualifiedName, OntologyFile)> = [
            ("person", "concept Person:\n  has name: string\n  has pet: Animal\n"),
            ("animal", "concept Animal:\n  has name: string\n"),
            ("ex", "query q:\n  ?x a person.Person\n    name ?n\n    pet [ name ?m ]\n"),
        ]
        .into_iter()
        .map(|(ns, src)| {
            let r = parse_ontology(src);
            (QualifiedName::from_single(ns.to_owned()), r.ontology.clone().unwrap_or_else(|| panic!("{:?}", r.errors())))
        })
        .collect();
        let idx = TypeIndex::build(files.iter().map(|(ns, f)| (ns, f)));
        let facts = FactGraph::build(&idx, files.iter().map(|(ns, f)| (ns, f)));
        let (ex, file) = (&files[2].0, &files[2].1);
        let query = file.queries().remove(0);
        let rg = RuleGraph::build_query(&idx, &facts, ex, file, &query);

        let name = idx.props_for(ex, file, &QualifiedName::from_single("name".to_owned()));
        let pick = |n: Option<NodeId>| pick_prop(&idx, n.map(|n| rg.graph.node(n)), &name).map(|p| idx.prop_name(p));
        assert_eq!(pick(rg.var_node("?x")), Some("person.name"));
        let QueryClause::SubjectPattern(sp) = &query.body.clauses[0] else { unreachable!() };
        let PropertyPattern::Constrained { block, .. } = &sp.properties[1] else { unreachable!() };
        assert_eq!(pick(rg.block_node(block)), Some("animal.name"));
    }
}
