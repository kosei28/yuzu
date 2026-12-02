//! Statement lowering (`let`, assignment, `for`, `while`, `return`, `throw`, `break`, `continue`).

use yuzu_ty::{TirExprKind, TirPat, TirStmt};

use crate::ast::{JsExpr, JsPat, JsStmt};

use super::expr::EmitTarget;
use super::{FnLowerer, LoopTarget};

impl FnLowerer<'_, '_, '_> {
    pub(super) fn lower_stmt(&mut self, stmt: &TirStmt, out: &mut Vec<JsStmt>) {
        match stmt {
            TirStmt::Let { is_mut, pat, value } => {
                if let TirPat::Ident(lid, sym) = pat
                    && matches!(
                        value.kind,
                        TirExprKind::If { .. }
                            | TirExprKind::Block { .. }
                            | TirExprKind::Match { .. }
                            | TirExprKind::Try { .. }
                            | TirExprKind::Provide { .. }
                    )
                {
                    let name = self.hygiene.bind_local(*lid, self.m.interner.resolve(*sym));
                    out.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: false,
                        pat: JsPat::Ident(name.clone()),
                        init: None,
                    });
                    self.lower_expr_into(value, &EmitTarget::Assign(name), out);
                    return;
                }
                // Direct record destructuring reads only the named keys from `$ctx`.
                let val = if matches!(pat, TirPat::Record { .. })
                    && matches!(value.kind, TirExprKind::PerformAsk)
                {
                    self.active_ctx
                        .last()
                        .map_or_else(|| JsExpr::Object(Vec::new()), |c| JsExpr::Ident(c.clone()))
                } else {
                    self.lower_expr_to_value(value, out)
                };
                let js_pat = self.lower_pat(pat);
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: !is_mut,
                    pat: js_pat,
                    init: Some(val),
                });
            }
            TirStmt::Assign { target, value } => {
                let val = self.lower_expr_to_value(value, out);
                let name = self.hygiene.get_local(*target);
                out.push(JsStmt::Assign {
                    target: name,
                    value: val,
                });
            }
            TirStmt::For { pat, iter, body } => {
                let iter_js = self.lower_expr_to_value(iter, out);
                let pat_js = self.lower_pat(pat);
                let label = format!("$L{}", self.loop_label_counter);
                self.loop_label_counter += 1;
                self.loop_stack.push(LoopTarget { label, used: false });
                let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                self.in_while_cond = prev_in_cond;
                let target_label = self
                    .loop_stack
                    .pop()
                    .and_then(|t| t.used.then_some(t.label));
                out.push(JsStmt::ForOf {
                    label: target_label,
                    pat: pat_js,
                    iter: iter_js,
                    body: body_stmts,
                });
            }
            TirStmt::While { cond, body } => {
                let mut cond_prelude = Vec::new();
                self.in_while_cond += 1;
                let cond_js = self.lower_expr_to_value(cond, &mut cond_prelude);
                self.in_while_cond -= 1;

                let label = format!("$L{}", self.loop_label_counter);
                self.loop_label_counter += 1;
                self.loop_stack.push(LoopTarget { label, used: false });
                let prev_in_cond = std::mem::replace(&mut self.in_while_cond, 0);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                self.in_while_cond = prev_in_cond;
                let target_label = self
                    .loop_stack
                    .pop()
                    .and_then(|t| t.used.then_some(t.label));

                if cond_prelude.is_empty() {
                    out.push(JsStmt::While {
                        label: target_label,
                        cond: cond_js,
                        body: body_stmts,
                    });
                } else {
                    let mut loop_body = cond_prelude;
                    loop_body.push(JsStmt::If {
                        cond: JsExpr::Unary {
                            op: "!",
                            expr: Box::new(cond_js),
                        },
                        then_body: vec![JsStmt::Break(None)],
                        else_body: None,
                    });
                    loop_body.extend(body_stmts);
                    out.push(JsStmt::While {
                        label: target_label,
                        cond: JsExpr::Bool(true),
                        body: loop_body,
                    });
                }
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr {
                    self.lower_expr_into(e, &EmitTarget::Return, out);
                } else {
                    self.emit_return(None, out);
                }
            }
            TirStmt::Throw(expr) => {
                let thrown = self.lower_throw_payload(expr, out);
                out.push(JsStmt::Throw(thrown));
            }
            TirStmt::Break => {
                let label = if self.in_while_cond > 0
                    && let Some(outer) = self.loop_stack.last_mut()
                {
                    outer.used = true;
                    Some(outer.label.clone())
                } else {
                    None
                };
                out.push(JsStmt::Break(label));
            }
            TirStmt::Continue => {
                let label = if self.in_while_cond > 0
                    && let Some(outer) = self.loop_stack.last_mut()
                {
                    outer.used = true;
                    Some(outer.label.clone())
                } else {
                    None
                };
                out.push(JsStmt::Continue(label));
            }
            TirStmt::Expr(e) => self.lower_expr_into(e, &EmitTarget::Discard, out),
        }
    }
}
