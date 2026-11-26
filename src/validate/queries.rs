//! Query declarations: S004 property references, S008 / S038 through [`super::patterns`].

use dolfin_diagnostic::Diagnostic;
use dolfin_units::UnitRegistry;
use rowl::{OntologyFile, PropertyPattern, QueryClause};

use crate::index::SymbolIndex;
use super::{check_property_qname, patterns::{check_comparison_dimensions, check_pattern_annotations}, Ctx};

// ── Query property validation (S004, S008) ──────────────────────────────────

pub(super) fn check_query(q: &rowl::ast::QueryDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    let ctx = format!("query `{}`", q.name);
    check_query_clauses(&q.body.clauses, cx.index, cx.file, cx.units, &ctx, diags);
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
            QueryClause::Composition(_) | QueryClause::BooleanFilter(_) => {}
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
