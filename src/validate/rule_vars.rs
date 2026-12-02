//! S006: variables a rule `match:` binds, `then:` variables it does not, and
//! `match:` comparison operands (`[ = ?x ]`) nothing binds.

use std::collections::HashSet;

use dolfin_diagnostic::{Diagnostic, DiagnosticBuilder, DiagnosticCode};
use rowl::{Constraint, ConstraintBlock, Expr, Object, Pattern, QueryArg, Subject};

// ── Rule variable binding: collect every variable a `match` block introduces ───

pub(super) fn collect_pattern_vars(pattern: &Pattern, out: &mut HashSet<String>) {
    match pattern {
        Pattern::Triple { subject, object, .. }
        | Pattern::Inverse { subject, object, .. }
        | Pattern::PathTriple { subject, object, .. } => {
            collect_subject_vars(subject, out);
            collect_object_vars(object, out);
        }
        Pattern::AnnotatedTriple { subject, object, annotations, .. } => {
            collect_subject_vars(subject, out);
            collect_object_vars(object, out);
            collect_block_vars(annotations, out);
        }
        Pattern::Type { subject, .. } => collect_subject_vars(subject, out),
        Pattern::Quantified { variable, constraint, patterns, .. } => {
            out.insert(variable.clone());
            if let Some(block) = constraint {
                collect_block_vars(block, out);
            }
            for nested in patterns {
                collect_pattern_vars(nested, out);
            }
        }
        Pattern::QueryCall { args, .. } => {
            for arg in args {
                collect_query_arg_vars(arg, out);
            }
        }
        // Only the computed value leaves the block: an inner-only variable
        // has no single value per row (shared ones are bound above it).
        Pattern::Aggregate { result_var, .. } => {
            out.insert(result_var.clone());
        }
        Pattern::Filter { variable, block, .. } => {
            out.insert(variable.clone());
            collect_block_vars(block, out);
        }
        // Its operands are read (`check_bind`), never bound.
        Pattern::Bind { variable, .. } => {
            out.insert(variable.clone());
        }
    }
}

fn collect_subject_vars(subject: &Subject, out: &mut HashSet<String>) {
    match subject {
        Subject::Variable { name, .. } => {
            out.insert(name.clone());
        }
        Subject::Constraint { block, .. } => collect_block_vars(block, out),
        Subject::Constant { .. } => {}
    }
}

fn collect_object_vars(object: &Object, out: &mut HashSet<String>) {
    match object {
        Object::Variable { name, .. } => {
            out.insert(name.clone());
        }
        // An arithmetic value (`?n + 1`) reads its variables, never binds
        // them: `object_reads` reports them.
        Object::Literal { .. } => {}
        Object::Constraint { block } => collect_block_vars(block, out),
        Object::Constant { .. } => {}
    }
}

/// Variables a `?variable [ … ]` line reads: the variable itself plus every
/// variable on the right-hand side of a comparison. Never a comparison's
/// `binding` (a name the line introduces, not one it reads).
pub(super) fn collect_filter_read_vars(variable: &str, block: &ConstraintBlock, out: &mut HashSet<String>) {
    out.insert(variable.to_string());
    for c in &block.constraints {
        if let Constraint::Comparison { value, .. } = c {
            collect_expr_vars(value, out);
        }
    }
}

fn collect_expr_vars(expr: &Expr, out: &mut HashSet<String>) {
    rowl::ast::walk::walk_expr(expr, &mut |l| {
        if let rowl::ast::walk::Leaf::Expr(Expr::Variable { name, .. }) = l {
            out.insert(name.clone());
        }
    });
}

fn collect_block_vars(block: &ConstraintBlock, out: &mut HashSet<String>) {
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { binding, .. } => {
                // `value` is read, not bound: see `collect_pattern_reads`.
                if let Some(b) = binding {
                    out.insert(b.clone());
                }
            }
            Constraint::PropertyValue { value, .. } | Constraint::Inverse { value, .. } => {
                collect_object_vars(value, out);
            }
            Constraint::PropertyConstraint { block, .. }
            | Constraint::InverseNested { block, .. } => collect_block_vars(block, out),
            Constraint::TypeIs { .. } => {}
        }
    }
}

/// A variable a `match:` line reads, with the span of that use.
pub(super) type Read = (String, Option<rowl::error::Span>);

/// Variables a rule `match:` line reads, with the span of each use, in source
/// order. With `comparisons`: comparison operands (`[ > ?x ]`) and arithmetic
/// values, nested bodies included; reads that an `Aggregate` block binds in its
/// own inner patterns are dropped (they are local to it). Without: arithmetic
/// values (`?n + 1`) of this line only; a `none:` / `all:` / aggregate body is
/// not entered (its caller walks it in order, `check_rule_binds`).
/// `?v [ … ]` filter lines are not walked (S020 / `filter_n3_encodable` own them).
pub(super) fn collect_pattern_reads(pattern: &Pattern, out: &mut Vec<Read>, comparisons: bool) {
    match pattern {
        Pattern::Triple { subject, object, .. }
        | Pattern::Inverse { subject, object, .. }
        | Pattern::PathTriple { subject, object, .. } => {
            subject_reads(subject, out, comparisons);
            object_reads(object, out, comparisons);
        }
        Pattern::AnnotatedTriple { subject, object, annotations, .. } => {
            subject_reads(subject, out, comparisons);
            object_reads(object, out, comparisons);
            block_reads(annotations, out, comparisons);
        }
        Pattern::Type { subject, .. } => subject_reads(subject, out, comparisons),
        Pattern::Quantified { constraint, patterns, .. } => {
            if let Some(block) = constraint {
                block_reads(block, out, comparisons);
            }
            if !comparisons {
                return;
            }
            for nested in patterns {
                collect_pattern_reads(nested, out, true);
            }
        }
        Pattern::QueryCall { args, .. } => {
            for arg in args {
                if let QueryArg::Binding { value, .. } = arg {
                    object_reads(value, out, comparisons);
                }
            }
        }
        Pattern::Aggregate { .. } if !comparisons => {}
        Pattern::Aggregate { patterns, .. } => {
            let (mut inner, mut inner_bound) = (Vec::new(), HashSet::new());
            for p in patterns {
                collect_pattern_reads(p, &mut inner, true);
                collect_pattern_vars(p, &mut inner_bound);
            }
            out.extend(inner.into_iter().filter(|(name, _)| !inner_bound.contains(name)));
        }
        // Read in order by `check_bind`.
        Pattern::Filter { .. } | Pattern::Bind { .. } => {}
    }
}

fn subject_reads(subject: &Subject, out: &mut Vec<Read>, comparisons: bool) {
    if let Subject::Constraint { block, .. } = subject {
        block_reads(block, out, comparisons);
    }
}

/// Variables `object` reads: those of an arithmetic value (`?n + 1`), and,
/// with `comparisons`, comparison operands in its blocks.
fn object_reads(object: &Object, out: &mut Vec<Read>, comparisons: bool) {
    match object {
        Object::Constraint { block } => block_reads(block, out, comparisons),
        Object::Literal { value, .. } => expr_reads(value, None, out),
        Object::Variable { .. } | Object::Constant { .. } => {}
    }
}

/// The variables of `expr`, each at its own span (else `fallback`).
pub(super) fn expr_reads(expr: &Expr, fallback: Option<rowl::error::Span>, out: &mut Vec<Read>) {
    rowl::ast::walk::walk_expr(expr, &mut |l| {
        if let rowl::ast::walk::Leaf::Expr(Expr::Variable { name, span }) = l {
            out.push((name.clone(), span.or(fallback)));
        }
    });
}

fn block_reads(block: &ConstraintBlock, out: &mut Vec<Read>, comparisons: bool) {
    rowl::ast::walk::walk_block(block, &mut |c| match c {
        Constraint::Comparison { value, span, .. } if comparisons => expr_reads(value, *span, out),
        Constraint::PropertyValue { value: Object::Literal { value, .. }, .. }
        | Constraint::Inverse { value: Object::Literal { value, .. }, .. } => expr_reads(value, None, out),
        _ => {}
    });
}

/// Query-side counterpart of `collect_pattern_vars` + `collect_pattern_reads`:
/// the variables `clauses` bind, and the arithmetic-object reads (comparison
/// operands excluded: queries never reported those).
/// ponytail: one flat `bound`, as for rules; a variable bound only inside a
/// `some:` / aggregation block and read outside it is not flagged.
pub(super) fn collect_query_vars_and_arith_reads(
    clauses: &[rowl::QueryClause],
    bound: &mut HashSet<String>,
    reads: &mut Vec<Read>,
) {
    use rowl::ast::walk::{walk_clause_positions, Pos};
    walk_clause_positions(clauses, &mut |p| match p {
        Pos::Object(o, _) => {
            collect_object_vars(o, bound);
            object_reads(o, reads, false);
        }
        Pos::Block(b) => {
            collect_block_vars(b, bound);
            block_reads(b, reads, false);
        }
        Pos::Bound(v) => {
            bound.insert(v.to_string());
        }
    });
}

fn collect_query_arg_vars(arg: &QueryArg, out: &mut HashSet<String>) {
    match arg {
        // `?var` shorthand binds `?var` into the rule scope.
        QueryArg::Var { name, .. } => {
            out.insert(name.clone());
        }
        // `?param = <value>`: `param` names the query's own parameter, not a
        // rule variable; only the value expression carries rule-scope bindings.
        QueryArg::Binding { value, .. } => collect_object_vars(value, out),
    }
}

// ── Rule variable binding: flag `then`-side variables not bound by `match` ─────

pub(super) fn check_then_subject(
    subject: &Subject,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match subject {
        Subject::Variable { name, span } => report_if_unbound(name, *span, bound, ctx, diags),
        Subject::Constraint { block, .. } => check_then_block(block, bound, ctx, diags),
        Subject::Constant { .. } => {}
    }
}

pub(super) fn check_then_object(
    object: &Object,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match object {
        Object::Variable { name, span } => report_if_unbound(name, *span, bound, ctx, diags),
        Object::Literal { value, .. } => check_then_expr(value, bound, ctx, diags),
        Object::Constraint { block } => check_then_block(block, bound, ctx, diags),
        Object::Constant { .. } => {}
    }
}

fn check_then_expr(expr: &Expr, bound: &HashSet<String>, ctx: &str, diags: &mut Vec<Diagnostic>) {
    match expr {
        Expr::Variable { name, span } => report_if_unbound(name, *span, bound, ctx, diags),
        Expr::BinaryOp { left, right, .. } => {
            check_then_expr(left, bound, ctx, diags);
            check_then_expr(right, bound, ctx, diags);
        }
        Expr::UnaryOp { operand, .. } => check_then_expr(operand, bound, ctx, diags),
        Expr::Literal { .. } | Expr::Now { .. } | Expr::Focus { .. } => {}
    }
}

fn check_then_block(
    block: &ConstraintBlock,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    rowl::ast::walk::walk_block(block, &mut |c| match c {
        Constraint::Comparison { binding, value, span, .. } => {
            if let Some(b) = binding {
                report_if_unbound(b, *span, bound, ctx, diags);
            }
            check_then_expr(value, bound, ctx, diags);
        }
        // A `[ … ]` value is walked into by `walk_block`.
        Constraint::PropertyValue { value, .. } | Constraint::Inverse { value, .. }
            if !matches!(value, Object::Constraint { .. }) =>
        {
            check_then_object(value, bound, ctx, diags)
        }
        _ => {}
    });
}

fn report_if_unbound(
    name: &str,
    span: Option<rowl::error::Span>,
    bound: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    if bound.contains(name) {
        return;
    }
    diags.push(unbound_diag(
        format!("unbound variable `{}` in the `then` block of {} — it is not bound by the `match` block", name, ctx),
        span,
    ));
}

/// S006 for a `?variable = <expr>` line: an operand not in `strict` (bound
/// by an earlier line), one report per name at its first use, and
/// `variable` already in `seen` (no rebinding).
pub(super) fn check_bind(
    variable: &str,
    expr: &Expr,
    span: Option<rowl::error::Span>,
    seen: &HashSet<String>,
    strict: &HashSet<String>,
    ctx: &str,
    diags: &mut Vec<Diagnostic>,
) {
    let mut reads = Vec::new();
    expr_reads(expr, span, &mut reads);
    report_unbound_reads(
        reads,
        |n| strict.contains(n),
        |name| format!("variable `{name}` in {ctx} is read by `{variable} = …` before any line binds it: bind it on an earlier line"),
        diags,
    );
    if seen.contains(variable) {
        diags.push(unbound_diag(
            format!(
                "`{variable}` in {ctx} is already bound by an earlier line; `{variable} = …` cannot rebind it (compare with `{variable} [ = … ]`)"
            ),
            span,
        ));
    }
}

/// One S006 per variable not `is_bound`, at its first use (`reads` in source order).
pub(super) fn report_unbound_reads(
    reads: Vec<Read>,
    is_bound: impl Fn(&str) -> bool,
    msg: impl Fn(&str) -> String,
    diags: &mut Vec<Diagnostic>,
) {
    let mut reported = HashSet::new();
    for (name, span) in reads {
        if !is_bound(&name) && reported.insert(name.clone()) {
            diags.push(unbound_diag(msg(&name), span));
        }
    }
}

/// The S006 error at `span`.
pub(super) fn unbound_diag(message: String, span: Option<rowl::error::Span>) -> Diagnostic {
    DiagnosticBuilder::error(DiagnosticCode::UNBOUND_VARIABLE, message).span_opt(span).build()
}
