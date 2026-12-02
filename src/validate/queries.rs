//! Query declarations: S004 property references, S008 / S038 through
//! [`super::patterns`], S006 for arithmetic-object variables nothing binds.

use std::collections::HashSet;

use dolfin_diagnostic::Diagnostic;
use dolfin_units::UnitRegistry;
use rowl::{OntologyFile, PropertyPattern, QualifiedName, QueryClause};

use crate::index::SymbolIndex;
use crate::infer::{facts::FactGraph, rules::RuleGraph};
use super::{
    check_property_qname,
    patterns::{check_comparison_dimensions, check_pattern_annotations},
    rule_vars::{check_bind, collect_query_vars_and_arith_reads, expr_reads, report_unbound_reads, unbound_diag},
    rules::{check_bind_arith, expr_targets_in_block, object_targets, range_mismatch},
    Ctx,
};

// ── Query property validation (S004, S008) ──────────────────────────────────

pub(super) fn check_query(q: &rowl::ast::QueryDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    let ctx = format!("query `{}`", q.name);
    check_query_clauses(&q.body.clauses, cx.index, cx.file, cx.units, &ctx, diags);
    check_arith_reads(&q.body.clauses, &ctx, diags);
    check_query_binds(q, cx, &ctx, diags);
}

/// Per top-level `?m = <expr>` clause: S006 for an operand no earlier clause
/// binds and for rebinding, S020 for unit-quantity arithmetic. A variable
/// bound in an earlier `some:` / `none:` / aggregation block counts as bound
/// (as in `collect_query_vars_and_arith_reads`).
fn check_query_binds(q: &rowl::ast::QueryDef, cx: &Ctx, ctx: &str, diags: &mut Vec<Diagnostic>) {
    use rowl::ast::walk::{walk_clause_positions, Pos};
    let clauses = &q.body.clauses;
    let mut targets = Vec::new();
    walk_clause_positions(clauses, &mut |p| match p {
        Pos::Object(o, Some(property)) => object_targets(property, o, &mut targets),
        Pos::Block(b) => expr_targets_in_block(b, &mut targets),
        Pos::Object(_, None) | Pos::Bound(_) => {}
    });
    let return_exprs = q.body.return_block.iter().flat_map(|rb| &rb.columns).any(|c| c.expr.is_some());
    if targets.is_empty() && !return_exprs && !clauses.iter().any(|c| matches!(c, QueryClause::Bind(_))) {
        return;
    }
    let types = cx.types();
    let ns = QualifiedName::default();
    let rg = RuleGraph::build_query(types, &FactGraph::default(), &ns, cx.file, q);
    for (property, e, span) in targets {
        if let Some(vt) = rg.expr_value_type(types, e) {
            range_mismatch(types, cx.file, &ns, property, vt, &format!("`{e}`"), span, diags);
        }
    }
    let mut before = HashSet::new();
    for c in clauses {
        if let QueryClause::Bind(b) = c {
            check_bind(&b.variable, &b.expr, b.span, &before, &before, ctx, diags);
            check_bind_arith(&format!("`{} = …`", b.variable), &b.expr, b.span, &rg, types, ctx, diags);
        }
        collect_query_vars_and_arith_reads(std::slice::from_ref(c), &mut before, &mut Vec::new());
    }
    if let Some(rb) = &q.body.return_block {
        check_return_exprs(q, rb, &before, &rg, cx, ctx, diags);
    }
}

/// `return` expression columns (`margin ?p - ?c`): S006 for an operand the
/// body does not bind and for a [`dolfin_query::return_::ReturnClash`], S020
/// for unit-quantity arithmetic.
/// ponytail: `bound` also holds variables bound only inside `none:` /
/// aggregation blocks, which the SPARQL scope drops: such an operand passes
/// here and compiles unbound, and the two `BodyBound` verdicts can differ.
/// Upgrade: a top-level-only bound set (walk_clause_positions, block depth 0).
fn check_return_exprs(
    q: &rowl::ast::QueryDef,
    rb: &rowl::ast::ReturnBlock,
    bound: &HashSet<String>,
    rg: &RuleGraph,
    cx: &Ctx,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    let aggs: HashSet<&str> = q.body.group_by.iter().flat_map(|g| g.result_vars()).collect();
    let mut reads = Vec::new();
    for col in &rb.columns {
        let Some(e) = &col.expr else { continue };
        expr_reads(e, col.span, &mut reads);
        check_bind_arith(&format!("`{} = …`", col.var), e, col.span, rg, cx.types(), ctx, diags);
    }
    report_unbound_reads(
        reads,
        |n| bound.contains(n) || aggs.contains(n),
        |name| format!("variable `{name}` in {ctx} is read by a return column but no line binds it: bind it in the query body"),
        diags,
    );
    for clash in dolfin_query::return_::return_clash(&q.body, bound) {
        let span = rb.columns.iter().find(|c| c.expr.is_some() && c.var == clash.name()).and_then(|c| c.span);
        diags.push(unbound_diag(clash.to_string(), span));
    }
}

/// S006 for a variable an arithmetic object (`?c total ?n + 1`) reads and no
/// other line binds: the generated `FILTER (?_v = (?n + 1))` would never hold.
/// One report per variable, at its first use.
fn check_arith_reads(clauses: &[QueryClause], ctx: &str, diags: &mut Vec<Diagnostic>) {
    let (mut bound, mut reads) = (HashSet::new(), Vec::new());
    collect_query_vars_and_arith_reads(clauses, &mut bound, &mut reads);
    report_unbound_reads(
        reads,
        |n| bound.contains(n),
        |name| format!(
            "variable `{name}` in {ctx} is only used in an arithmetic value, never bound: bind it with another line (e.g. `?c step {name}`)"
        ),
        diags,
    );
}

fn check_query_clauses(
    clauses: &[QueryClause],
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for clause in clauses {
        match clause {
            QueryClause::SubjectPattern(sp) => {
                check_property_patterns(&sp.properties, index, file, units, ctx, diags);
            }
            QueryClause::InverseTriple(it) => {
                check_property_qname(&it.property, index, file, ctx, diags);
            }
            QueryClause::ExistenceBlock(eb) => {
                check_query_clauses(&eb.clauses, index, file, units, ctx, diags);
            }
            QueryClause::AggregationQuery(aq) => {
                check_query_clauses(&aq.sub_clauses, index, file, units, ctx, diags);
            }
            QueryClause::Composition(_) | QueryClause::BooleanFilter(_) | QueryClause::Bind(_) => {}
        }
    }
}

fn check_property_patterns(
    patterns: &[PropertyPattern],
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    for pattern in patterns {
        match pattern {
            PropertyPattern::Value { property, .. }
            | PropertyPattern::Optional { property, .. }
            | PropertyPattern::Inverse { property, .. } => {
                check_property_qname(property, index, file, ctx, diags);
            }
            PropertyPattern::AnnotatedValue { property, annotations, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_pattern_annotations(property, annotations, index, file, units, diags);
            }
            PropertyPattern::Constrained { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_comparison_dimensions(Some(property), block, index, units, diags);
            }
            PropertyPattern::InverseNested { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_comparison_dimensions(None, block, index, units, diags);
            }
            PropertyPattern::Nested { property, block, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_property_patterns(&block.properties, index, file, units, ctx, diags);
            }
            PropertyPattern::Disjunction { either_branch, or_branches, .. } => {
                for branch in std::iter::once(either_branch).chain(or_branches) {
                    check_property_qname(&branch.property, index, file, ctx, diags);
                    check_comparison_dimensions(
                        Some(&branch.property),
                        &branch.block,
                        index,
                        units,
                        diags,
                    );
                }
            }
        }
    }
}
