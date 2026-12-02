//! Pattern destructuring and Maranget decision-tree lowering to JS `switch` / `if` chains.

use yuzu_analysis::{AccessPath, DecisionTree};
use yuzu_ty::{
    TirExpr, TirExprKind, TirMatchArm, TirPat, TirStmt, TirVisitor, walk_expr, walk_stmt,
};

use crate::ast::{JsExpr, JsPat, JsStmt};

use super::FnLowerer;
use super::expr::EmitTarget;

pub(super) struct DecisionLowerCtx<'a> {
    pub(super) scrut_var: &'a str,
    pub(super) arms: &'a [TirMatchArm],
    pub(super) target: &'a EmitTarget,
    pub(super) allow_switch: bool,
    pub(super) on_fail_rethrow: Option<&'a str>,
}

impl FnLowerer<'_, '_, '_> {
    pub(super) fn lower_access_path(&self, scrut_var: &str, path: &AccessPath) -> JsExpr {
        match path {
            AccessPath::Root => JsExpr::Ident(scrut_var.to_owned()),
            AccessPath::Field(base, field) => JsExpr::Member {
                object: Box::new(self.lower_access_path(scrut_var, base)),
                property: self.m.interner.resolve(*field).to_owned(),
            },
            AccessPath::TupleIndex(base, idx) => JsExpr::Index {
                object: Box::new(self.lower_access_path(scrut_var, base)),
                index: Box::new(JsExpr::Number(idx.to_string())),
            },
            AccessPath::VariantValue(base) => JsExpr::Member {
                object: Box::new(self.lower_access_path(scrut_var, base)),
                property: "value".to_owned(),
            },
        }
    }

    pub(super) fn lower_decision_tree(
        &mut self,
        tree: &DecisionTree,
        ctx: &DecisionLowerCtx<'_>,
        out: &mut Vec<JsStmt>,
    ) {
        match tree {
            DecisionTree::Fail => {
                if let Some(err_var) = ctx.on_fail_rethrow {
                    out.push(JsStmt::Throw(JsExpr::Ident(err_var.to_owned())));
                }
            }
            DecisionTree::Leaf {
                arm_index,
                bindings,
                has_guard,
                fallback,
            } => {
                let arm = &ctx.arms[*arm_index];
                let saved_locals = self.hygiene.snapshot_locals();
                let mut leaf_stmts = Vec::new();
                for (lid, sym, path) in bindings {
                    let rhs = self.lower_access_path(ctx.scrut_var, path);
                    let js_name = self.hygiene.bind_local(*lid, self.m.interner.resolve(*sym));
                    leaf_stmts.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(js_name),
                        init: Some(rhs),
                    });
                }

                if *has_guard && let Some(guard_expr) = &arm.guard {
                    let cond = self.lower_expr_to_value(guard_expr, &mut leaf_stmts);
                    let mut then_body = Vec::new();
                    self.lower_expr_into(&arm.body, ctx.target, &mut then_body);
                    self.hygiene.restore_locals(saved_locals);

                    let else_body = if let Some(fb) = fallback.as_deref() {
                        let mut fb_stmts = Vec::new();
                        self.lower_decision_tree(fb, ctx, &mut fb_stmts);
                        Some(fb_stmts)
                    } else {
                        ctx.on_fail_rethrow
                            .map(|ev| vec![JsStmt::Throw(JsExpr::Ident(ev.to_owned()))])
                    };
                    leaf_stmts.push(JsStmt::If {
                        cond,
                        then_body,
                        else_body,
                    });
                    out.extend(leaf_stmts);
                } else {
                    self.lower_expr_into(&arm.body, ctx.target, &mut leaf_stmts);
                    self.hygiene.restore_locals(saved_locals);
                    out.extend(leaf_stmts);
                }
            }
            DecisionTree::SwitchTag {
                path,
                cases,
                default,
            } => {
                let discr = JsExpr::Member {
                    object: Box::new(self.lower_access_path(ctx.scrut_var, path)),
                    property: "type".to_owned(),
                };
                if ctx.allow_switch && cases.len() >= 3 {
                    let mut js_cases = Vec::with_capacity(
                        cases.len()
                            + usize::from(default.is_some() || ctx.on_fail_rethrow.is_some()),
                    );
                    for (tag, subtree) in cases {
                        let mut body = Vec::new();
                        self.lower_decision_tree(subtree, ctx, &mut body);
                        if !matches!(body.last(), Some(JsStmt::Return(_) | JsStmt::Throw(_))) {
                            body.push(JsStmt::Break(None));
                        }
                        js_cases.push((
                            Some(JsExpr::String(self.m.interner.resolve(*tag).to_owned())),
                            body,
                        ));
                    }
                    if let Some(def_tree) = default {
                        let mut body = Vec::new();
                        self.lower_decision_tree(def_tree, ctx, &mut body);
                        if !matches!(body.last(), Some(JsStmt::Return(_) | JsStmt::Throw(_))) {
                            body.push(JsStmt::Break(None));
                        }
                        js_cases.push((None, body));
                    } else if let Some(err_var) = ctx.on_fail_rethrow {
                        js_cases
                            .push((None, vec![JsStmt::Throw(JsExpr::Ident(err_var.to_owned()))]));
                    }
                    out.push(JsStmt::Switch {
                        discr,
                        cases: js_cases,
                    });
                } else {
                    let mut current_else: Option<Vec<JsStmt>> =
                        if let Some(def_tree) = default.as_deref() {
                            let mut body = Vec::new();
                            self.lower_decision_tree(def_tree, ctx, &mut body);
                            Some(body)
                        } else {
                            ctx.on_fail_rethrow
                                .map(|ev| vec![JsStmt::Throw(JsExpr::Ident(ev.to_owned()))])
                        };
                    for (tag, subtree) in cases.iter().rev() {
                        let cond = JsExpr::Binary {
                            op: "===",
                            lhs: Box::new(discr.clone()),
                            rhs: Box::new(JsExpr::String(self.m.interner.resolve(*tag).to_owned())),
                        };
                        let mut then_body = Vec::new();
                        self.lower_decision_tree(subtree, ctx, &mut then_body);
                        let if_stmt = JsStmt::If {
                            cond,
                            then_body,
                            else_body: current_else,
                        };
                        current_else = Some(vec![if_stmt]);
                    }
                    if let Some(chain) = current_else {
                        out.extend(chain);
                    }
                }
            }
            DecisionTree::SwitchLiteral {
                path,
                cases,
                default,
            } => {
                let target_expr = self.lower_access_path(ctx.scrut_var, path);
                let mut current_else: Option<Vec<JsStmt>> =
                    if let Some(def_tree) = default.as_deref() {
                        let mut body = Vec::new();
                        self.lower_decision_tree(def_tree, ctx, &mut body);
                        Some(body)
                    } else {
                        ctx.on_fail_rethrow
                            .map(|ev| vec![JsStmt::Throw(JsExpr::Ident(ev.to_owned()))])
                    };
                for (lit, subtree) in cases.iter().rev() {
                    let cond = JsExpr::Binary {
                        op: "===",
                        lhs: Box::new(target_expr.clone()),
                        rhs: Box::new(self.lower_literal(lit)),
                    };
                    let mut then_body = Vec::new();
                    self.lower_decision_tree(subtree, ctx, &mut then_body);
                    let if_stmt = JsStmt::If {
                        cond,
                        then_body,
                        else_body: current_else,
                    };
                    current_else = Some(vec![if_stmt]);
                }
                if let Some(chain) = current_else {
                    out.extend(chain);
                }
            }
        }
    }

    pub(super) fn lower_pat(&mut self, pat: &TirPat) -> JsPat {
        match pat {
            TirPat::Wildcard | TirPat::Literal(_) | TirPat::Variant { .. } | TirPat::Or(_) => {
                JsPat::Ident(self.hygiene.fresh_temp())
            }
            TirPat::Ident(lid, sym) => {
                JsPat::Ident(self.hygiene.bind_local(*lid, self.m.interner.resolve(*sym)))
            }
            TirPat::Tuple(elems) => JsPat::Array(elems.iter().map(|p| self.lower_pat(p)).collect()),
            TirPat::Record { fields, .. } => JsPat::Object(
                fields
                    .iter()
                    .map(|(k, p)| (self.m.interner.resolve(*k).to_owned(), self.lower_pat(p)))
                    .collect(),
            ),
        }
    }
}

/// Detect whether `expr` contains a `break` targeting an enclosing loop (outside any inner loop
/// or closure). When true, JS `switch` cannot be used because `break` exits `switch`, not the loop.
pub(super) fn expr_contains_outer_break(expr: &TirExpr) -> bool {
    let mut finder = OuterBreakFinder { found: false };
    finder.visit_expr(expr);
    finder.found
}

struct OuterBreakFinder {
    found: bool,
}

impl TirVisitor for OuterBreakFinder {
    fn visit_expr(&mut self, expr: &TirExpr) {
        if self.found || matches!(expr.kind, TirExprKind::Closure { .. }) {
            return;
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TirStmt) {
        if self.found {
            return;
        }
        match stmt {
            TirStmt::Break => self.found = true,
            TirStmt::For { iter, .. } => self.visit_expr(iter),
            TirStmt::While { cond, .. } => self.visit_expr(cond),
            _ => walk_stmt(self, stmt),
        }
    }
}
