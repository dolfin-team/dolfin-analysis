//! Query / rule `match:` patterns: S038 annotation brackets, S008 comparison warning.

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use dolfin_units::UnitRegistry;
use rowl::{Constraint, ConstraintBlock, Expr, Object, OntologyFile, QualifiedName};

use crate::index::SymbolIndex;
use super::temporal_units::{dimension_label, quantity_mismatch};

/// **S038** on `p o [ … ]` in a query or rule `match:`: `p` must own links
/// (reified, or the `inverse of` partner of one), and each item be
/// `name value` / `name [ … ]` with `name` one of the links' annotations
/// (own, `sub` parents', partners') and a literal value fitting its range.
/// `min` / `max` are not checked: a pattern reads, it does not assert.
pub(super) fn check_pattern_annotations(
    property: &QualifiedName,
    block: &ConstraintBlock,
    index: &SymbolIndex,
    file: &OntologyFile,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    // ponytail: one TypeIndex per bracket; share one per file if brackets get common.
    let types = index.type_index();
    let props = types.props_for(&QualifiedName::default(), file, property);
    // `link_owner` (follows `inverse of`), not `edge_link` (follows `sub`):
    // a plain `p sub r` bracket stays "not reified". Known gap, see clarification.md.
    let owners: Vec<_> = props.iter().filter(|&&p| types.link_owner(p).is_some()).copied().collect();
    let p = property.full();
    let pid = match owners[..] {
        // Unknown property: S004 reports it.
        [] if props.is_empty() => return,
        [] => return diags.push(edge_annotation_error(dolfin_query::not_reified_msg(&p), block.span)),
        [pid] => pid,
        _ => return diags.push(edge_annotation_error(dolfin_query::ambiguous_reified_msg(&p), property.span.or(block.span))),
    };
    let anns = types.effective_annotations(pid);
    let declared = || anns.iter().map(|(_, a)| a.name.as_str()).collect::<Vec<_>>().join(", ");
    for c in &block.constraints {
        let (name, value, inner, span) = match c {
            Constraint::PropertyValue { property, value, span } => (property, Some(value), None, span),
            Constraint::PropertyConstraint { property, block, span } => (property, None, Some(block), span),
            _ => {
                diags.push(edge_annotation_error(dolfin_query::bracket_item_msg(&p), block.span));
                continue;
            }
        };
        let n = name.last();
        let Some((_, ann)) = anns.iter().find(|(_, a)| a.name == n) else {
            diags.push(edge_annotation_error(dolfin_query::unknown_annotation_msg(&n, &p, &declared()), name.span.or(*span)));
            continue;
        };
        let literals = value.into_iter().filter_map(|v| match v {
            Object::Literal { value: Expr::Literal { value, span }, .. } => Some((value, span)),
            _ => None,
        });
        let compared = inner.into_iter().flat_map(|b| &b.constraints).filter_map(|c| match c {
            Constraint::Comparison { value: Expr::Literal { value, span }, .. } => Some((value, span)),
            _ => None,
        });
        for (lit, at) in literals.chain(compared) {
            if !types.literal_fits(ann.prop, lit) {
                diags.push(edge_annotation_error(dolfin_query::literal_misfit_msg(&n), at.or(*span)));
            }
        }
        if let Some(b) = inner {
            check_comparison_dimensions(Some(name), b, index, units, diags);
        }
    }
}

pub(super) fn edge_annotation_error(msg: String, span: Option<rowl::error::Span>) -> Diagnostic {
    DiagnosticBuilder::error(DiagnosticCode::EDGE_ANNOTATION, msg).span_opt(span).build()
}

/// **S008** (warning) — in a query, `weight [ > quantity(40 m) ]` on a
/// dimension-typed property (`has weight: unit.Mass`) can never match: the
/// generated SPARQL guards on `dq:dimension`. `property` is the property whose
/// values `block` constrains (`None` for an inverse block, whose node is the
/// subject). Properties with no known dimension (a plain `float`) are silent.
pub(super) fn check_comparison_dimensions(
    property: Option<&QualifiedName>,
    block: &ConstraintBlock,
    index: &SymbolIndex,
    units: &UnitRegistry,
    diags: &mut Vec<Diagnostic>,
) {
    let expected = property
        .and_then(|p| index.property_or_symbol(p))
        .and_then(|s| s.dimension.as_ref());
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { value: Expr::Literal { value: lit, .. }, span, .. } => {
                let (Some(expected), Some(property)) = (expected, property) else { continue };
                let Some(found) = quantity_mismatch(lit, expected, units) else { continue };
                diags.push(
                    DiagnosticBuilder::warning(
                        DiagnosticCode::DIMENSION_MISMATCH,
                        format!(
                            "dimension mismatch: `{}` is a {} but is compared with a {} quantity, this query matches nothing",
                            property.last(),
                            dimension_label(expected),
                            dimension_label(&found),
                        ),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
            Constraint::PropertyConstraint { property, block, .. } => {
                check_comparison_dimensions(Some(property), block, index, units, diags);
            }
            Constraint::InverseNested { block, .. } => {
                check_comparison_dimensions(None, block, index, units, diags);
            }
            Constraint::Comparison { .. }
            | Constraint::TypeIs { .. }
            | Constraint::PropertyValue { .. }
            | Constraint::Inverse { .. } => {}
        }
    }
}
