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
        Object::Literal { value, .. } => collect_expr_vars(value, out),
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
                // `value` is read, not bound: see `collect_comparison_reads`.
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

/// Variables a rule `match:` line reads in a comparison (`[ > ?x ]`, `[ = ?x ]`),
/// with the span of each use, in source order. Reads that an `Aggregate` block
/// binds in its own inner patterns are dropped (they are local to it).
/// `?v [ … ]` filter lines are not walked (S020 / `filter_n3_encodable` own them).
pub(super) fn collect_comparison_reads(pattern: &Pattern, out: &mut Vec<Read>) {
    match pattern {
        Pattern::Triple { subject, object, .. }
        | Pattern::Inverse { subject, object, .. }
        | Pattern::PathTriple { subject, object, .. } => {
            subject_reads(subject, out);
            object_reads(object, out);
        }
        Pattern::AnnotatedTriple { subject, object, annotations, .. } => {
            subject_reads(subject, out);
            object_reads(object, out);
            block_reads(annotations, out);
        }
        Pattern::Type { subject, .. } => subject_reads(subject, out),
        Pattern::Quantified { constraint, patterns, .. } => {
            if let Some(block) = constraint {
                block_reads(block, out);
            }
            for nested in patterns {
                collect_comparison_reads(nested, out);
            }
        }
        Pattern::QueryCall { args, .. } => {
            for arg in args {
                if let QueryArg::Binding { value, .. } = arg {
                    object_reads(value, out);
                }
            }
        }
        Pattern::Aggregate { patterns, .. } => {
            let (mut inner, mut inner_bound) = (Vec::new(), HashSet::new());
            for p in patterns {
                collect_comparison_reads(p, &mut inner);
                collect_pattern_vars(p, &mut inner_bound);
            }
            out.extend(inner.into_iter().filter(|(name, _)| !inner_bound.contains(name)));
        }
        Pattern::Filter { .. } => {}
    }
}

fn subject_reads(subject: &Subject, out: &mut Vec<Read>) {
    if let Subject::Constraint { block, .. } = subject {
        block_reads(block, out);
    }
}

fn object_reads(object: &Object, out: &mut Vec<Read>) {
    if let Object::Constraint { block } = object {
        block_reads(block, out);
    }
}

fn block_reads(block: &ConstraintBlock, out: &mut Vec<Read>) {
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { value, span, .. } => {
                rowl::ast::walk::walk_expr(value, &mut |l| {
                    if let rowl::ast::walk::Leaf::Expr(Expr::Variable { name, span: var_span }) = l {
                        out.push((name.clone(), var_span.or(*span)));
                    }
                });
            }
            Constraint::PropertyValue { value, .. } | Constraint::Inverse { value, .. } => object_reads(value, out),
            Constraint::PropertyConstraint { block, .. }
            | Constraint::InverseNested { block, .. } => block_reads(block, out),
            Constraint::TypeIs { .. } => {}
        }
    }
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
    for constraint in &block.constraints {
        match constraint {
            Constraint::Comparison { binding, value, span, .. } => {
                if let Some(b) = binding {
                    report_if_unbound(b, *span, bound, ctx, diags);
                }
                check_then_expr(value, bound, ctx, diags);
            }
            Constraint::PropertyValue { value, .. } | Constraint::Inverse { value, .. } => {
                check_then_object(value, bound, ctx, diags);
            }
            Constraint::PropertyConstraint { block, .. }
            | Constraint::InverseNested { block, .. } => check_then_block(block, bound, ctx, diags),
            Constraint::TypeIs { .. } => {}
        }
    }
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

/// The S006 error at `span`.
pub(super) fn unbound_diag(message: String, span: Option<rowl::error::Span>) -> Diagnostic {
    DiagnosticBuilder::error(DiagnosticCode::UNBOUND_VARIABLE, message).span_opt(span).build()
}
