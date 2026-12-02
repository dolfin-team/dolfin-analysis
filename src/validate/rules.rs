//! Rule declarations: S004, S006 / S020 aggregates and `?v [ … ]` lines, S031
//! rule restating an axiom.
//!
//! [`filter_n3_encodable`] is codegen policy kept here on purpose: irukame
//! already depends on this crate, and one shared predicate keeps the S020
//! warning and the N3 emission in agreement.

use std::collections::HashSet;

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode, FixSuggestion};
use dolfin_units::UnitRegistry;
use rowl::{Constraint, ConstraintBlock, Expr, Object, OntologyFile, Pattern, QualifiedName, Subject, ThenItem};

use crate::index::SymbolIndex;
use crate::infer::{facts::FactGraph, rules::{temporal_mismatch, value_type_label, RuleGraph}, TypeIndex, ValueType};
use rowl::error::Span;
use super::{
    check_property_qname, patterns::check_pattern_annotations, prop_last,
    rule_vars::{
        check_bind, check_then_object, check_then_subject, collect_filter_read_vars, collect_pattern_reads,
        collect_pattern_vars, report_unbound_reads, Read,
    },
    Ctx,
};

/// **S031** — a rule whose whole body is one of
/// - `?a p ?b` ⇒ `?b p ?a` with `p` symmetric,
/// - `?a p ?b`, `?b p ?c` ⇒ `?a p ?c` with `p` transitive,
/// - `?a p ?b` ⇒ `?b q ?a` with `q` `inverse of` `p` (either side),
///
/// variables renamed freely, nothing else in `match` or `then`. The reasoning
/// already entails it: a warning with a fix deleting the rule. With OWL off
/// (explicit `reasoning` line without `owl`) the first two are not entailed:
/// a hint to enable OWL instead, no fix. Inverses are always inferred.
pub(super) fn check_restates_axiom(r: &rowl::ast::RuleDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    let (types, owl, file) = (cx.types(), cx.owl, cx.file);
    let ns = QualifiedName::default();
    // A variable-to-variable triple whose property resolves to one property.
    let triple = |s, p, o| var_triple(types, &ns, file, s, p, o);
    let [ThenItem::AssertionTriple { assertion: h, .. }] = &r.then_block.items[..] else { return };
    let Some((hs, hp, ho)) = triple(&h.subject, &h.property, &h.object) else { return };
    let body: Option<Vec<_>> = r
        .match_block
        .patterns
        .iter()
        .map(|p| match p {
            Pattern::Triple { subject, property, object, .. } => triple(subject, property, object),
            _ => None,
        })
        .collect();
    let name = |p| prop_last(types, p);
    let found = match body.as_deref() {
        Some(&[(a, p, b)]) if a != b && (hs, ho) == (b, a) => {
            if hp == p && types.is_symmetric(p) {
                Some((format!("`{}` is declared symmetric", name(p)), false))
            } else if types.inverses(p).any(|q| q == hp) {
                Some((format!("`{}` is declared inverse of `{}`", name(hp), name(p)), true))
            } else {
                None
            }
        }
        Some(&[m1, m2]) if m1.1 == hp && m2.1 == hp && types.is_transitive(hp) => {
            let chain = |(a, _, b): (&str, _, &str), (b2, _, c): (&str, _, &str)| {
                b == b2 && a != b && b != c && a != c && (hs, ho) == (a, c)
            };
            (chain(m1, m2) || chain(m2, m1))
                .then(|| (format!("`{}` is declared transitive", name(hp)), false))
        }
        _ => None,
    };
    let Some((why, always)) = found else { return };
    // The rule span runs to the next declaration: its trailing newline
    // and blank lines go with it.
    let span = r.span;
    if !always && !owl {
        diags.push(
            DiagnosticBuilder::hint(
                DiagnosticCode::RULE_RESTATES_AXIOM,
                format!("enable OWL reasoning instead of rule `{}`: {why}", r.name),
            )
            .help("add `owl` to the `reasoning` line of package.dlf")
            .span_opt(span)
            .build(),
        );
        return;
    }
    let mut b = DiagnosticBuilder::warning(
        DiagnosticCode::RULE_RESTATES_AXIOM,
        format!("rule `{}` is redundant: {why}", r.name),
    )
    .span_opt(span);
    if let Some(span) = span {
        b = b.fix(FixSuggestion::single(format!("Delete rule `{}`", r.name), span, ""));
    }
    diags.push(b.build());
}

fn var_triple<'a>(
    types: &crate::infer::TypeIndex,
    ns: &QualifiedName,
    file: &OntologyFile,
    s: &'a Subject,
    p: &QualifiedName,
    o: &'a Object,
) -> Option<(&'a str, crate::infer::PropId, &'a str)> {
    let (Subject::Variable { name: s, .. }, Object::Variable { name: o, .. }) = (s, o) else { return None };
    match types.props_for(ns, file, p)[..] {
        [p] => Some((s.as_str(), p, o.as_str())),
        _ => None,
    }
}

// ── `?v [ … ]` lines: which ones N3 can express ───────────────────────────────

/// The reason (S020 tail, `skipped_rules` entry, `# rule r: …` comment) of a
/// rule whose `?v [ … ]` line N3 cannot express.
pub const FILTER_SHACL_ONLY: &str = "condition on a variable has no N3 encoding: the rule runs as SHACL-AF only";

/// Variables a `?v [ … ]` line may read in N3, over a rule's flattened match
/// list (enclosing rules' patterns first, as irukame's `flatten_rule` builds
/// it): those of every line that is not an aggregate, quantifier or filter,
/// plus every aggregate result. A variable bound only inside a quantifier or
/// aggregate block is not in it.
pub fn filter_bound_vars(patterns: &[Pattern]) -> HashSet<String> {
    let mut bound = HashSet::new();
    for p in patterns {
        match p {
            Pattern::Aggregate { result_var, .. } => {
                bound.insert(result_var.clone());
            }
            Pattern::Quantified { .. } | Pattern::Filter { .. } => {}
            _ => collect_pattern_vars(p, &mut bound),
        }
    }
    bound
}

/// True when `?variable [ … ]` can be written as N3: every constraint is a
/// comparison without a `?x > …` binding (N3 has no capture for it), and every
/// variable it reads is in `bound`. All or nothing: never a partial condition.
pub fn filter_n3_encodable(variable: &str, block: &ConstraintBlock, bound: &HashSet<String>) -> bool {
    let comparisons = block
        .constraints
        .iter()
        .all(|c| matches!(c, Constraint::Comparison { binding: None, .. }));
    let mut reads = HashSet::new();
    collect_filter_read_vars(variable, block, &mut reads);
    comparisons && reads.is_subset(bound)
}

/// S020 for `?v [ … ]` lines, in quantifier and aggregate blocks too, against
/// the rule's [`filter_bound_vars`].
fn check_filters(patterns: &[Pattern], bound: &HashSet<String>, ctx: &str, diags: &mut Vec<Diagnostic>) {
    for p in patterns {
        match p {
            Pattern::Filter { variable, block, span } if !filter_n3_encodable(variable, block, bound) => {
                diags.push(
                    DiagnosticBuilder::warning(
                        DiagnosticCode::N3_NOT_EMITTED,
                        format!("`{variable} [ … ]` in {ctx}: {FILTER_SHACL_ONLY} (validation)"),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
            Pattern::Quantified { patterns, .. } | Pattern::Aggregate { patterns, .. } => {
                check_filters(patterns, bound, ctx, diags)
            }
            _ => {}
        }
    }
}

/// S006 for a comparison operand no `match:` line binds (`?two value [ = ?val2 ]`
/// with `?val2` nowhere else): N3 cannot evaluate it, retox refuses the rule.
/// One report per variable, at its first use. `bound` is the whole block's
/// (enclosing rules' included); arithmetic values are also order-checked in
/// [`collect_ordered_arith_reads`].
/// ponytail: one flat `bound` per rule; a variable bound only inside a `none` /
/// `all` block and read outside it is not flagged (same as the `then:` check).
fn check_comparison_reads(patterns: &[Pattern], bound: &HashSet<String>, ctx: &str, diags: &mut Vec<Diagnostic>) {
    let mut reads = Vec::new();
    for p in patterns {
        collect_pattern_reads(p, &mut reads, true);
    }
    report_unbound_reads(
        reads,
        |n| bound.contains(n),
        |name| format!(
            "variable `{name}` in {ctx} is only read (compared or computed), never bound: bind it with another `match:` line (e.g. `?x value {name}`)"
        ),
        diags,
    );
}

/// Arithmetic-value reads (`?c total ?n + 1`) of `patterns` whose variable is
/// bound somewhere in the rule (`all`, plus this scope's lines) but not by an
/// earlier line (`strict`): pushed to `bad`. The same line does not count. A
/// `none:` / `all:` / aggregate body is walked in order too, with the outer
/// earlier lines (and the quantifier's variable) as its start.
fn collect_ordered_arith_reads(
    patterns: &[Pattern],
    strict: &HashSet<String>,
    all: &HashSet<String>,
    bad: &mut Vec<Read>,
) {
    let mut all = all.clone();
    for p in patterns {
        collect_pattern_vars(p, &mut all);
    }
    let mut strict = strict.clone();
    for p in patterns {
        let mut reads = Vec::new();
        collect_pattern_reads(p, &mut reads, false);
        bad.extend(reads.into_iter().filter(|(n, _)| all.contains(n) && !strict.contains(n)));
        match p {
            Pattern::Quantified { variable, patterns: body, .. } => {
                let mut inner = strict.clone();
                inner.insert(variable.clone());
                collect_ordered_arith_reads(body, &inner, &all, bad);
            }
            Pattern::Aggregate { patterns: body, .. } => collect_ordered_arith_reads(body, &strict, &all, bad),
            _ => {}
        }
        if !matches!(p, Pattern::Quantified { .. }) {
            collect_pattern_vars(p, &mut strict);
        }
    }
}

// ── Rule property validation (S004) ──────────────────────────────────────────

pub(super) fn check_rule_decl(r: &rowl::ast::RuleDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    let ctx = format!("rule `{}`", r.name);
    check_rule(r, cx.index, cx.file, cx.units, &ctx, &HashSet::new(), &[], diags);
    check_rule_binds(r, cx, &ctx, &HashSet::new(), &[], diags);
}

// ── `?m = <expr>` lines ──────────────────────────────────────────────────────

/// Per `?m = <expr>` line of `r` and its nested rules (`outer`: what the
/// enclosing rules bind, `parents`: their patterns): S006 for an operand no
/// earlier line binds (a quantifier's inner variables do not count) and for
/// rebinding a variable any earlier line introduced; S020 for unit-quantity
/// arithmetic (`?m = …` lines and `then:` values); S008 when a `then:` value takes a computed value outside the
/// property's range.
fn check_rule_binds(
    r: &rowl::ast::RuleDef,
    cx: &Ctx,
    ctx: &str,
    outer: &HashSet<String>,
    parents: &[Pattern],
    diags: &mut Vec<Diagnostic>,
) {
    let patterns = &r.match_block.patterns;
    let (mut seen, mut strict) = (outer.clone(), outer.clone());
    for p in patterns {
        if let Pattern::Bind { variable, expr, span } = p {
            check_bind(variable, expr, *span, &seen, &strict, ctx, diags);
        }
        collect_pattern_vars(p, &mut seen);
        if !matches!(p, Pattern::Quantified { .. }) {
            collect_pattern_vars(p, &mut strict);
        }
    }
    let mut bad = Vec::new();
    collect_ordered_arith_reads(patterns, outer, outer, &mut bad);
    report_unbound_reads(
        bad,
        |_| false,
        |n| format!("variable `{n}` in {ctx} is read by an arithmetic value before any line binds it: bind it on an earlier line"),
        diags,
    );
    check_is_p_of_expr(patterns, ctx, diags);
    let flat = [parents, &patterns[..]].concat();
    let mut targets = Vec::new();
    for p in patterns {
        if let Pattern::Triple { subject, property, object, .. }
        | Pattern::AnnotatedTriple { subject, property, object, .. } = p
        {
            triple_targets(subject, property, object, &mut targets);
        }
    }
    let mut then_targets = Vec::new();
    for item in &r.then_block.items {
        if let ThenItem::AssertionTriple { assertion: a, .. } = item {
            triple_targets(&a.subject, &a.property, &a.object, &mut then_targets);
        }
    }
    targets.extend(then_targets.iter().copied());
    if !targets.is_empty() || patterns.iter().any(|p| matches!(p, Pattern::Bind { .. })) {
        let types = cx.types();
        let ns = QualifiedName::default();
        let rg = RuleGraph::build(types, &FactGraph::default(), &ns, cx.file, &flat, &r.then_block.items);
        for p in patterns {
            if let Pattern::Bind { variable, expr, span } = p {
                check_bind_arith(&format!("`{variable} = …`"), expr, *span, &rg, types, ctx, diags);
            }
        }
        // A computed `then:` value over unit quantities: N3 refuses the rule
        // in `render_object` with the same verdict.
        for &(_, e, span) in &then_targets {
            check_bind_arith(&format!("`{e}`"), e, span, &rg, types, ctx, diags);
        }
        check_expr_ranges(r, &targets, &rg, types, cx.file, &ns, diags);
    }
    for item in &r.then_block.items {
        if let ThenItem::NestedRule { rule } = item {
            check_rule_binds(rule, cx, ctx, &seen, &flat, diags);
        }
    }
}

/// Checks one arithmetic value (`what`: the line, e.g. `` `?m = …` `` or a
/// `then:` value): S020 for arithmetic over unit quantities, the same verdict
/// as the N3 / SPARQL refusal ([`dolfin_query::quantity_operand`]); S008 for
/// a temporal pair that never computes ([`check_temporal_arith`]).
pub(super) fn check_bind_arith(
    what: &str,
    expr: &Expr,
    span: Option<rowl::error::Span>,
    rg: &RuleGraph,
    types: &TypeIndex,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    check_temporal_arith(what, expr, span, rg, types, ctx, diags);
    if dolfin_query::quantity_operand(expr, &|v| rg.quantity_dimension(types, v)) == Ok(true) {
        diags.push(
            DiagnosticBuilder::warning(
                DiagnosticCode::N3_NOT_EMITTED,
                format!("{what} in {ctx}: {}", dolfin_query::QUANTITY_ARITH),
            )
            .span_opt(span)
            .build(),
        );
    }
}

/// S008 for the first operator of `expr` whose operand types are known and
/// never combine ([`temporal_mismatch`]: `date + date`, `duration - date`,
/// `date` with `date_time`, a date with a plain number, `*` / `/` on dates).
/// Unknown operand types stay silent; the rule then binds nothing at run time.
fn check_temporal_arith(
    what: &str,
    expr: &Expr,
    span: Option<Span>,
    rg: &RuleGraph,
    types: &TypeIndex,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    let mut stack = vec![expr];
    while let Some(e) = stack.pop() {
        match e {
            Expr::BinaryOp { op, left, right, span: own, .. } => {
                let pair = rg.expr_value_type(types, left).zip(rg.expr_value_type(types, right));
                if let Some(why) = pair.and_then(|(a, b)| temporal_mismatch(*op, a, b)) {
                    let msg = format!("{what} in {ctx}: `{e}` never computes: {why}");
                    diags.push(
                        DiagnosticBuilder::warning(DiagnosticCode::DIMENSION_MISMATCH, msg).span_opt(own.or(span)).build(),
                    );
                    return;
                }
                stack.extend([&**left, &**right]);
            }
            Expr::UnaryOp { operand, .. } => stack.push(operand),
            _ => {}
        }
    }
}

/// An arithmetic value (`?n + 1`) written as `property`'s object: its type is
/// range-checked by [`range_mismatch`].
pub(super) type ExprTarget<'a> = (&'a QualifiedName, &'a Expr, Option<Span>);

/// `object` of `property` when it is arithmetic, or the arithmetic values in
/// its `[ … ]` block. Inline literals are left to the literal checks.
pub(super) fn object_targets<'a>(property: &'a QualifiedName, object: &'a Object, out: &mut Vec<ExprTarget<'a>>) {
    match object {
        Object::Literal { value, span } if !dolfin_query::is_inline_literal(value) => out.push((property, value, *span)),
        Object::Constraint { block } => expr_targets_in_block(block, out),
        _ => {}
    }
}

/// The arithmetic `PropertyValue`s of `block` and its nested blocks.
/// `is p of <expr>` is skipped: `p`'s range is not the subject's.
pub(super) fn expr_targets_in_block<'a>(block: &'a ConstraintBlock, out: &mut Vec<ExprTarget<'a>>) {
    rowl::ast::walk::walk_block(block, &mut |c| {
        if let Constraint::PropertyValue { property, value: value @ Object::Literal { .. }, .. } = c {
            object_targets(property, value, out);
        }
    });
}

fn triple_targets<'a>(subject: &'a Subject, property: &'a QualifiedName, object: &'a Object, out: &mut Vec<ExprTarget<'a>>) {
    if let Subject::Constraint { block, .. } = subject {
        expr_targets_in_block(block, out);
    }
    object_targets(property, object, out);
}

/// S008 error for `?c is p of <expr>` (top level, in a block, in a body): a
/// computed value is never the subject of a triple, so the line matches
/// nothing. A plain literal is left as it was (todo 1555).
fn check_is_p_of_expr(patterns: &[Pattern], ctx: &str, diags: &mut Vec<Diagnostic>) {
    let mut found = Vec::new();
    is_p_of_exprs(patterns, &mut found);
    for (property, value, span) in found {
        diags.push(
            DiagnosticBuilder::error(
                DiagnosticCode::DIMENSION_MISMATCH,
                format!(
                    "`is {property} of {value}` in {ctx}: a computed value is never the subject of `{property}`, this line matches nothing; write `?x {property} ?v` and compare `?v`"
                ),
            )
            .span_opt(span)
            .build(),
        );
    }
}

/// The `is p of <expr>` lines and block constraints of `patterns`, bodies included.
fn is_p_of_exprs<'a>(patterns: &'a [Pattern], out: &mut Vec<ExprTarget<'a>>) {
    let push = |property: &'a QualifiedName, value: &'a Object, out: &mut Vec<ExprTarget<'a>>| {
        if let Object::Literal { value, span } = value {
            if !dolfin_query::is_inline_literal(value) {
                out.push((property, value, *span));
            }
        }
    };
    let in_block = |b: &'a ConstraintBlock, out: &mut Vec<ExprTarget<'a>>| {
        rowl::ast::walk::walk_block(b, &mut |c| {
            if let Constraint::Inverse { property, value, .. } = c {
                push(property, value, out);
            }
        })
    };
    for p in patterns {
        match p {
            Pattern::Inverse { subject, property, object, .. } => {
                push(property, object, out);
                if let Subject::Constraint { block, .. } = subject {
                    in_block(block, out);
                }
            }
            Pattern::Triple { subject, object, .. } | Pattern::AnnotatedTriple { subject, object, .. } => {
                if let Subject::Constraint { block, .. } = subject {
                    in_block(block, out);
                }
                if let Object::Constraint { block } = object {
                    in_block(block, out);
                }
            }
            Pattern::Quantified { patterns, .. } | Pattern::Aggregate { patterns, .. } => is_p_of_exprs(patterns, out),
            _ => {}
        }
    }
}

/// S008 when `vt` fits no declared range of `property`. Primitive into
/// primitive is directional (`int` into `float` fits, `float` into `int` does
/// not); any other pair must intersect. An empty range fits.
#[allow(clippy::too_many_arguments)]
pub(super) fn range_mismatch(
    types: &TypeIndex,
    file: &OntologyFile,
    ns: &QualifiedName,
    property: &QualifiedName,
    vt: ValueType,
    what: &str,
    span: Option<Span>,
    diags: &mut Vec<Diagnostic>,
) {
    let fits = |t: &ValueType| match (vt, *t) {
        (ValueType::Primitive(a), ValueType::Primitive(b)) => crate::infer::node::primitive_fits(a, b),
        (_, t) => types.intersect(vt, t).is_some(),
    };
    for p in types.props_for(ns, file, property) {
        let range = types.range(p);
        if !range.is_empty() && !range.iter().any(fits) {
            let shown: Vec<String> = range.iter().map(|t| value_type_label(t, types)).collect();
            diags.push(
                DiagnosticBuilder::warning(
                    DiagnosticCode::DIMENSION_MISMATCH,
                    format!("`{property}` holds {}, {what} computes {}", shown.join(" or "), value_type_label(&vt, types)),
                )
                .span_opt(span)
                .build(),
            );
        }
    }
}

/// S008 for a computed value whose type fits no declared range of its
/// property: `then: ?s p ?m` with `?m` from a `?m = …` line, and arithmetic
/// objects (`targets`) of `match:` and `then:`. An unknown type is silent.
fn check_expr_ranges(
    r: &rowl::ast::RuleDef,
    targets: &[ExprTarget],
    rg: &RuleGraph,
    types: &TypeIndex,
    file: &OntologyFile,
    ns: &QualifiedName,
    diags: &mut Vec<Diagnostic>,
) {
    for item in &r.then_block.items {
        let ThenItem::AssertionTriple { assertion: a, .. } = item else { continue };
        let Object::Variable { name, span } = &a.object else { continue };
        if rg.bind_expr(name).is_none() {
            continue;
        }
        let Some(vt) = rg.value_type(types, name) else { continue };
        range_mismatch(types, file, ns, &a.property, vt, &format!("`{name} = …`"), *span, diags);
    }
    for &(property, e, span) in targets {
        if let Some(vt) = rg.expr_value_type(types, e) {
            range_mismatch(types, file, ns, property, vt, &format!("`{e}`"), span, diags);
        }
    }
}

fn check_rule(
    r: &rowl::ast::RuleDef,
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    outer_bound: &HashSet<String>,
    parents: &[Pattern],
    diags: &mut Vec<Diagnostic>,
) {
    // Variables a `then` assertion may reference are those introduced by this
    // rule's `match` block plus any inherited from an enclosing rule. We
    // over-collect every variable in a binding position anywhere in `match`
    // (subjects, objects, constraint bindings, quantified variables,
    // query-call args) rather than distinguishing binding from reference
    // positions — a conservative set that avoids false positives on valid rules.
    let mut bound = outer_bound.clone();
    for pattern in &r.match_block.patterns {
        collect_pattern_vars(pattern, &mut bound);
    }
    check_comparison_reads(&r.match_block.patterns, &bound, ctx, diags);

    for pattern in &r.match_block.patterns {
        check_rule_pattern(pattern, index, file, units, ctx, diags);
    }
    check_rule_aggregates(&r.match_block.patterns, outer_bound, ctx, diags);
    // Enclosing rules' patterns first, as the N3 output flattens a nested rule.
    let flat = [parents, &r.match_block.patterns[..]].concat();
    check_filters(&r.match_block.patterns, &filter_bound_vars(&flat), ctx, diags);
    for item in &r.then_block.items {
        match item {
            ThenItem::AssertionTriple { assertion, .. } => {
                check_property_qname(&assertion.property, index, file, ctx, diags);
                check_then_subject(&assertion.subject, &bound, ctx, diags);
                check_then_object(&assertion.object, &bound, ctx, diags);
            }
            ThenItem::AssertionTyping { subject, .. } => {
                check_then_subject(subject, &bound, ctx, diags);
            }
            ThenItem::NestedRule { rule } => {
                check_rule(rule, index, file, units, ctx, &bound, &flat, diags);
            }
        }
    }
}

// ── Rule aggregates: the aggregated variable and the result's binding order ───

/// S006 / S020 per aggregate in `patterns` (top level, where the grammar allows them;
/// S020 for `?v [ … ]` lines is [`check_filters`]):
/// its aggregated variable is bound inside its block, and its result is
/// not used by an earlier line, inside its own block, or by an enclosing
/// rule (`outer`).
fn check_rule_aggregates(
    patterns: &[Pattern],
    outer: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    let mut before = outer.clone();
    // What the N3 output binds outside every aggregate (irukame's
    // `rule_outer_vars`): a `count` there is retox's distinct count only when
    // its variable is the block's one local variable.
    let mut top = outer.clone();
    for p in patterns.iter().filter(|p| !matches!(p, Pattern::Aggregate { .. } | Pattern::Quantified { .. } | Pattern::Filter { .. })) {
        collect_pattern_vars(p, &mut top);
    }
    for pattern in patterns {
        if let Pattern::Aggregate { kind, input_var, result_var, patterns: inner, span, .. } = pattern {
            let mut inside = HashSet::new();
            for p in inner {
                collect_pattern_vars(p, &mut inside);
            }
            let err = |msg: String| {
                DiagnosticBuilder::error(DiagnosticCode::UNBOUND_VARIABLE, msg).span_opt(span.map(Into::into)).build()
            };
            if !inside.contains(input_var) {
                diags.push(err(format!(
                    "aggregated variable `{input_var}` in {ctx} is not bound inside its aggregate block"
                )));
            }
            if before.contains(result_var) || inside.contains(result_var) {
                diags.push(err(format!(
                    "aggregate result `{result_var}` in {ctx} is used before the aggregate line binds it; use it only on later lines and in `then:`"
                )));
            }
            // ponytail: a `[ … ]` inside the block is a local node too (the N3
            // output refuses it); only plain triple/type lines are read here.
            let local = inside.iter().any(|v| v != input_var && !top.contains(v))
                || inner.iter().any(|p| match p {
                    Pattern::Triple { subject, object, .. } => {
                        matches!(subject, Subject::Constraint { .. }) || matches!(object, Object::Constraint { .. })
                    }
                    Pattern::Type { subject, .. } => matches!(subject, Subject::Constraint { .. }),
                    // Anything else, the link node of a `?s p ?o [ … ]` included, is local.
                    _ => true,
                });
            if kind.n3_reader(local).is_none() {
                diags.push(
                    DiagnosticBuilder::warning(
                        DiagnosticCode::N3_NOT_EMITTED,
                        format!(
                            "`{} {input_var}` in {ctx} has no N3 encoding: the rule runs as SHACL-AF only (validation), not in N3/retox reasoning or Agrafe SPARQL queries",
                            kind.keyword()
                        ),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
        }
        collect_pattern_vars(pattern, &mut before);
    }
}

fn check_rule_pattern(
    pattern: &Pattern,
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match pattern {
        Pattern::Triple { property, .. } => {
            check_property_qname(property, index, file, ctx, diags);
        }
        Pattern::AnnotatedTriple { property, annotations, .. } => {
            check_property_qname(property, index, file, ctx, diags);
            check_pattern_annotations(property, annotations, index, file, units, diags);
        }
        Pattern::Quantified { constraint, patterns, .. } => {
            if let Some(block) = constraint {
                check_constraint_block(block, index, file, ctx, diags);
            }
            for p in patterns {
                check_rule_pattern(p, index, file, units, ctx, diags);
            }
        }
        Pattern::Inverse { property, object, .. } => {
            check_property_qname(property, index, file, ctx, diags);
            if let Object::Constraint { block } = object {
                check_constraint_block(block, index, file, ctx, diags);
            }
        }
        Pattern::PathTriple { path, .. } => {
            for property in path.names() {
                check_property_qname(property, index, file, ctx, diags);
            }
        }
        Pattern::Aggregate { patterns, .. } => {
            for p in patterns {
                check_rule_pattern(p, index, file, units, ctx, diags);
            }
        }
        Pattern::Filter { block, .. } => check_constraint_block(block, index, file, ctx, diags),
        Pattern::Type { .. } | Pattern::QueryCall { .. } | Pattern::Bind { .. } => {}
    }
}

fn check_constraint_block(
    block: &ConstraintBlock,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for constraint in &block.constraints {
        match constraint {
            Constraint::PropertyValue { property, .. } => {
                check_property_qname(property, index, file, ctx, diags);
            }
            Constraint::PropertyConstraint { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_constraint_block(block, index, file, ctx, diags);
            }
            Constraint::Inverse { property, .. } => {
                check_property_qname(property, index, file, ctx, diags);
            }
            Constraint::InverseNested { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_constraint_block(block, index, file, ctx, diags);
            }
            Constraint::TypeIs { .. } | Constraint::Comparison { .. } => {}
        }
    }
}
