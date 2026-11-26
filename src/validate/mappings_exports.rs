//! Mapping `to:` templates (S001, S004) and `export` blocks (S021–S028).

use std::collections::{HashMap, HashSet};

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use rowl::{FactValue, OntologyFile};

use crate::index::{SymbolIndex, SymbolKind};
use super::{check_property_qname, suggest_query, with_name_suggestion, Ctx};

// ── Mapping validation (spec §5) ──────────────────────────────────────────────

/// A mapping's `to:` templates are fact bodies with holes in them, so they get
/// the same treatment hand-written facts get: every type must name a known
/// concept, every property must name a known property (spec benefit #2 — "property
/// names in the `to:` block are validated against `has` declarations exactly
/// like a hand-written fact, catching typos in mapping authoring").
///
/// The `?var` holes are not validated here: the grammar already rejects a
/// reference to an unbound variable at parse time (spec §4), and an unused
/// *binding* is a warning, which is `dolfin-lint`'s `unused/variable` rule, not
/// an error for this pass.
pub(super) fn check_mapping(m: &rowl::ast::MappingDef, cx: &Ctx, diags: &mut Vec<Diagnostic>) {
    for template in &m.templates {
        let subject = template.subject.to_string();
        let ctx = format!("mapping template `{}`", subject);

        // Template types: S001 / S012 come from check_unresolved
        // (resolve::resolve_mapping). A `:name` value inside a mapping may
        // reference any fact in the file, the same set hand-written facts
        // resolve against.
        check_mapping_assertions(&template.assertions, &cx.fact_ids, cx.index, cx.file, &ctx, diags);
    }
}

// ── Export validation (Export-Plan §2) ───────────────────────────────────────

/// The `export` checks the grammar cannot make (`header row` and `from:`
/// without `map:` are parse errors). Duplicate targets are compared within
/// the file: the validator sees one file at a time.
/// `targets`: the (path, sheet) every earlier export of the file writes (S026).
pub(super) fn check_export(
    e: &rowl::ast::ExportDef,
    cx: &Ctx,
    targets: &mut HashMap<(String, Option<String>), ()>,
    diags: &mut Vec<Diagnostic>,
) {
    use rowl::ast::ExportSource;
    let (file, index) = (cx.file, cx.index);
    let err = |code: DiagnosticCode, msg: String, span: Option<rowl::error::Span>| {
        DiagnosticBuilder::error(code, msg).span_opt(span.or(e.span)).build()
    };
    let fmt = e.format.to_ascii_lowercase();
    let is_sheet = fmt == "xlsx" || fmt == "ods";

    // S021 / S022 / S023: the source and the columns it feeds
    let returned: Option<Vec<String>> = match &e.source {
        ExportSource::Named(q) => {
            if let Some(c) = e.columns.iter().find(|c| c.order.is_some() || c.distinct) {
                diags.push(err(
                    DiagnosticCode::EXPORT_MODIFIER_ON_NAMED,
                    format!("`order` / `distinct` on `{}` belong to the `return` of query `{}`", c.header, q.full()),
                    c.span,
                ));
            }
            if e.limit.is_some() {
                diags.push(err(
                    DiagnosticCode::EXPORT_MODIFIER_ON_NAMED,
                    format!("`limit` belongs to the `return` of query `{}`", q.full()),
                    e.map_span,
                ));
            }
            if q.is_prefixed || crate::resolve::decided_by_alias_or_import(q, file, index) {
                None // an imported query: its return columns are not known here
            } else {
                match index.get(&q.full()).or_else(|| index.get(&q.last())) {
                    Some(sym) if sym.kind == SymbolKind::Query => index.query_def(sym).and_then(|def| match &def.body.return_block {
                        // the returned variables, not their labels
                        Some(ret) => Some(ret.columns.iter().map(|c| c.var.clone()).collect()),
                        None => dolfin_query::result_columns(def, &index.query_defs().collect::<Vec<_>>()).ok(),
                    }),
                    _ => {
                        let b = DiagnosticBuilder::error(
                            DiagnosticCode::EXPORT_UNKNOWN_QUERY,
                            format!("`{}` is not a query of this package or its imports", q.full()),
                        )
                        .span_opt(q.span.or(e.source_span).or(e.span));
                        // fix on the name only: `source_span` covers the whole `from …` line
                        diags.push(with_name_suggestion(b, q.span, suggest_query(&q.last(), index)).build());
                        None
                    }
                }
            }
        }
        ExportSource::Inline { clauses, group_by } => {
            let def = rowl::ast::QueryDef {
                name: String::new(),
                body: rowl::ast::QueryBody { clauses: clauses.clone(), group_by: group_by.clone(), return_block: None, span: None },
                span: None,
                name_span: None,
            };
            dolfin_query::result_columns(&def, &index.query_defs().collect::<Vec<_>>()).ok()
        }
    };
    if let Some(returned) = returned {
        for c in &e.columns {
            if !returned.iter().any(|v| v.strip_prefix('?') == Some(c.var.as_str())) {
                let what = match &e.source {
                    ExportSource::Named(q) => format!("not returned by query `{}`", q.full()),
                    ExportSource::Inline { .. } => "not bound in `from:`".to_string(),
                };
                diags.push(err(DiagnosticCode::EXPORT_UNBOUND_COLUMN, format!("?{} is {what}", c.var), c.span));
            }
        }
    }

    // S024: header lines the format does not take
    if !is_sheet && e.sheet.is_some() {
        diags.push(err(DiagnosticCode::EXPORT_HEADER_LINE, format!("`sheet` does not apply to {} exports", e.format), e.sheet_span));
    }
    if (is_sheet || fmt == "csv") && e.iterator.is_some() {
        diags.push(err(DiagnosticCode::EXPORT_HEADER_LINE, format!("`for each` does not apply to {} exports", e.format), e.iterator_span));
    }

    // S027: JSON keys must be plain `$.a.b`, the iterator `$.a.b[*]`
    if fmt == "jsonpath" {
        for c in &e.columns {
            if !rowl::mapping::writable_json_path(&c.header, false) {
                diags.push(err(
                    DiagnosticCode::EXPORT_PATH_NOT_WRITABLE,
                    format!("\"{}\" is not writable: a JSON export key is a dotted path like \"$.a.b\"", c.header),
                    c.span,
                ));
            }
        }
        if let Some(it) = &e.iterator {
            if !rowl::mapping::writable_json_path(it, true) {
                diags.push(err(
                    DiagnosticCode::EXPORT_PATH_NOT_WRITABLE,
                    format!("\"{it}\" is not writable: `for each` takes a dotted path ending in [*], like \"$.a[*]\""),
                    e.iterator_span,
                ));
            }
        }
    }

    // S025 / S026 / S028: the target file
    let Some(path) = e.target.strip_prefix("export://") else {
        diags.push(err(
            DiagnosticCode::EXPORT_BAD_TARGET,
            format!("an export writes to an `export://` file, not <{}>", e.target),
            e.target_span,
        ));
        return;
    };
    if path.is_empty()
        || path.starts_with(['/', '\\'])
        || path.as_bytes().get(1) == Some(&b':')
        || path.split(['/', '\\']).any(|seg| seg == "..")
    {
        diags.push(err(
            DiagnosticCode::EXPORT_BAD_TARGET,
            format!("export path `{path}` must be relative and stay inside the export folder (no `..`, no absolute path)"),
            e.target_span,
        ));
        return;
    }
    let key = (path.to_string(), if is_sheet { Some(e.sheet.clone().unwrap_or_default()) } else { None });
    if targets.insert(key, ()).is_some() {
        let msg = match &e.sheet {
            Some(sheet) if is_sheet => format!("another export already writes sheet \"{sheet}\" of `{path}`"),
            _ if is_sheet => format!("another export already writes the default sheet of `{path}`: give each a `sheet`"),
            _ => format!("another export already writes `{path}`"),
        };
        diags.push(err(DiagnosticCode::EXPORT_DUPLICATE_TARGET, msg, e.target_span));
    }
    let want = match fmt.as_str() {
        "csv" => Some("csv"),
        "xlsx" => Some("xlsx"),
        "ods" => Some("ods"),
        "jsonpath" => Some("json"),
        _ => None,
    };
    let ext = path.rsplit_once('.').map(|(_, x)| x.to_ascii_lowercase());
    if let Some(want) = want.filter(|w| ext.as_deref() != Some(*w)) {
        diags.push(
            DiagnosticBuilder::warning(
                DiagnosticCode::EXPORT_EXTENSION_MISMATCH,
                format!("`{path}` is written as {}: its extension should be `.{want}`", e.format),
            )
            .span_opt(e.target_span.or(e.span))
            .build(),
        );
    }
}

fn check_mapping_assertions(
    assertions: &[rowl::ast::MappingAssertion],
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    use rowl::ast::MappingAssertion;
    for assertion in assertions {
        match assertion {
            MappingAssertion::Property { property, values, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                for v in values {
                    check_mapping_value(v, known_ids, index, file, ctx, diags);
                }
            }
            MappingAssertion::Inverse { property, value, .. } => {
                check_property_qname(property, index, file, ctx, diags);
                check_mapping_value(value, known_ids, index, file, ctx, diags);
            }
            MappingAssertion::TypeHint { .. } => {}
        }
    }
}

fn check_mapping_value(
    value: &rowl::ast::MappingValue,
    known_ids: &HashSet<&str>,
    index: &SymbolIndex,
    file: &OntologyFile,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    use rowl::ast::MappingValue;
    match value {
        // An unqualified `:name` names a fact in this file, exactly as in a
        // hand-written fact body.
        MappingValue::Static {
            value: FactValue::Reference { qualifier: None, name, span },
            ..
        } => {
            if !known_ids.contains(name.as_str()) {
                diags.push(
                    DiagnosticBuilder::error(
                        DiagnosticCode::UNRESOLVED_TYPE,
                        format!("unresolved fact reference `:{}` in {}", name, ctx),
                    )
                    .span_opt(span.map(Into::into))
                    .build(),
                );
            }
        }
        MappingValue::Block { assertions, .. } => {
            check_mapping_assertions(assertions, known_ids, index, file, ctx, diags)
        }
        // A `{?var}` hole is filled from the CSV at translation time; there is
        // no name here to resolve.
        _ => {}
    }
}
