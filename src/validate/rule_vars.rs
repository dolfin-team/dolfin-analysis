//! S006: variables a rule `match:` binds, and `then:` variables it does not.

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
            Constraint::Comparison { binding, value, .. } => {
                if let Some(b) = binding {
                    out.insert(b.clone());
                }
                collect_expr_vars(value, out);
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
    diags.push(
        DiagnosticBuilder::error(
            DiagnosticCode::UNBOUND_VARIABLE,
            format!(
                "unbound variable `{}` in the `then` block of {} — it is not bound by the `match` block",
                name, ctx
            ),
        )
        .span_opt(span)
        .build(),
    );
}
