//! Destination-driven expression lowering (`lower_expr_into` and `lower_expr_to_value`) with
//! strict left-to-right evaluation order preservation.

use yuzu_analysis::build_decision_tree;
use yuzu_hir::Literal;
use yuzu_ty::{EffectAbi, ResolvedBinOp, ResolvedUnaryOp, RowTail, TirExpr, TirExprKind, TyKind};

use crate::ast::{JsArrayElem, JsExpr, JsObjProp, JsPat, JsStmt};

use super::FnLowerer;
use super::async_abi::EffectAdaptSpec;
use super::pattern::{DecisionLowerCtx, expr_contains_outer_break};

#[derive(Clone, Debug)]
pub(super) enum EmitTarget {
    Return,
    Assign(String),
    Discard,
}

impl FnLowerer<'_, '_, '_> {
    pub(super) fn emit_return(&mut self, val: Option<JsExpr>, out: &mut Vec<JsStmt>) {
        if self.in_async_fn {
            self.m.imports.use_runtime("$yuzuBox");
            let boxed = JsExpr::Call {
                callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                args: vec![val.unwrap_or(JsExpr::Undefined)],
            };
            out.push(JsStmt::Return(Some(boxed)));
        } else {
            out.push(JsStmt::Return(val));
        }
    }

    pub(super) fn lower_throw_payload(&mut self, inner: &TirExpr, out: &mut Vec<JsStmt>) -> JsExpr {
        self.m.imports.use_runtime("$yuzuThrow");
        let val = self.lower_expr_to_value(inner, out);
        JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuThrow".to_owned())),
            args: vec![val],
        }
    }

    pub(super) fn lower_literal(&self, lit: &Literal) -> JsExpr {
        match lit {
            Literal::Unit => JsExpr::Undefined,
            Literal::Bool(b) => JsExpr::Bool(*b),
            Literal::Int(n) => JsExpr::Number(n.to_string()),
            Literal::Float(f) => {
                if f.is_nan() {
                    JsExpr::Ident("NaN".to_owned())
                } else if *f == f64::INFINITY {
                    JsExpr::Ident("Infinity".to_owned())
                } else if *f == f64::NEG_INFINITY {
                    JsExpr::Unary {
                        op: "-",
                        expr: Box::new(JsExpr::Ident("Infinity".to_owned())),
                    }
                } else if *f == 0.0 && f.is_sign_negative() {
                    JsExpr::Number("-0".to_owned())
                } else {
                    JsExpr::Number(f.to_string())
                }
            }
            Literal::BigInt(raw) => JsExpr::BigInt(raw.clone()),
            Literal::String(s) => JsExpr::String(s.clone()),
        }
    }

    pub(super) fn lower_expr_into(
        &mut self,
        expr: &TirExpr,
        target: &EmitTarget,
        out: &mut Vec<JsStmt>,
    ) {
        match &expr.kind {
            TirExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    self.lower_stmt(stmt, out);
                }
                if let Some(t) = tail {
                    self.lower_expr_into(t, target, out);
                } else {
                    match target {
                        EmitTarget::Return => self.emit_return(None, out),
                        EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                            target: var.clone(),
                            value: JsExpr::Undefined,
                        }),
                        EmitTarget::Discard => {}
                    }
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_js = self.lower_expr_to_value(cond, out);
                if let Some(eb) = else_branch {
                    let mut then_body = Vec::new();
                    self.lower_expr_into(then_branch, target, &mut then_body);
                    let mut eb_stmts = Vec::new();
                    self.lower_expr_into(eb, target, &mut eb_stmts);
                    out.push(JsStmt::If {
                        cond: cond_js,
                        then_body,
                        else_body: Some(eb_stmts),
                    });
                } else {
                    let mut then_body = Vec::new();
                    self.lower_expr_into(then_branch, &EmitTarget::Discard, &mut then_body);
                    out.push(JsStmt::If {
                        cond: cond_js,
                        then_body,
                        else_body: None,
                    });
                    match target {
                        EmitTarget::Return => self.emit_return(None, out),
                        EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                            target: var.clone(),
                            value: JsExpr::Undefined,
                        }),
                        EmitTarget::Discard => {}
                    }
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                let scrut_val = self.lower_expr_to_value(scrutinee, out);
                let scrut_var = self.hygiene.fresh_temp();
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(scrut_var.clone()),
                    init: Some(scrut_val),
                });
                let tree = build_decision_tree(arms);
                let allow_switch = !arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_contains_outer_break)
                        || expr_contains_outer_break(&a.body)
                });
                let dctx = DecisionLowerCtx {
                    scrut_var: &scrut_var,
                    arms,
                    target,
                    allow_switch,
                    on_fail_rethrow: None,
                };
                self.lower_decision_tree(&tree, &dctx, out);
            }
            TirExprKind::Try {
                body,
                catch_binder,
                arms,
                ..
            } => {
                let mut try_body = Vec::new();
                self.lower_expr_into(body, target, &mut try_body);

                let err_var = self.hygiene.fresh_temp();
                let mut catch_body = Vec::new();
                // Re-throw non-Yuzu JS exceptions (TypeError, RangeError, etc.) immediately.
                let not_yuzu = JsExpr::Binary {
                    op: "||",
                    lhs: Box::new(JsExpr::Unary {
                        op: "!",
                        expr: Box::new(JsExpr::Ident(err_var.clone())),
                    }),
                    rhs: Box::new(JsExpr::Binary {
                        op: "!==",
                        lhs: Box::new(JsExpr::Member {
                            object: Box::new(JsExpr::Ident(err_var.clone())),
                            property: "$yuzuThrow".to_owned(),
                        }),
                        rhs: Box::new(JsExpr::Bool(true)),
                    }),
                };
                catch_body.push(JsStmt::If {
                    cond: not_yuzu,
                    then_body: vec![JsStmt::Throw(JsExpr::Ident(err_var.clone()))],
                    else_body: None,
                });

                let saved_locals = self.hygiene.snapshot_locals();
                if let Some((lid, sym)) = catch_binder {
                    let binder_name = self.hygiene.bind_local(*lid, self.m.interner.resolve(*sym));
                    catch_body.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(binder_name),
                        init: Some(JsExpr::Ident(err_var.clone())),
                    });
                }

                if arms.is_empty() {
                    catch_body.push(JsStmt::Throw(JsExpr::Ident(err_var.clone())));
                } else {
                    let tree = build_decision_tree(arms);
                    let allow_switch = !arms.iter().any(|a| {
                        a.guard.as_ref().is_some_and(expr_contains_outer_break)
                            || expr_contains_outer_break(&a.body)
                    });
                    let dctx = DecisionLowerCtx {
                        scrut_var: &err_var,
                        arms,
                        target,
                        allow_switch,
                        // Always rethrow unmatched `$yuzuThrow` payloads at runtime so unexpected
                        // FFI throws are never silently swallowed as `undefined`.
                        on_fail_rethrow: Some(&err_var),
                    };
                    self.lower_decision_tree(&tree, &dctx, &mut catch_body);
                }
                self.hygiene.restore_locals(saved_locals);

                out.push(JsStmt::TryCatch {
                    try_body,
                    catch_param: err_var,
                    catch_body,
                });
            }
            TirExprKind::Provide {
                env,
                body,
                has_outer_ctx,
            } => {
                let env_js = self.lower_expr_to_value(env, out);
                let new_ctx = self.hygiene.fresh_temp();
                let ctx_init = if *has_outer_ctx && let Some(outer) = self.active_ctx.last() {
                    JsExpr::Object(vec![
                        JsObjProp::Spread(JsExpr::Ident(outer.clone())),
                        JsObjProp::Spread(env_js),
                    ])
                } else {
                    env_js
                };
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(new_ctx.clone()),
                    init: Some(ctx_init),
                });
                self.active_ctx.push(new_ctx);
                self.lower_expr_into(body, target, out);
                self.active_ctx.pop();
            }
            TirExprKind::Throw(inner) => {
                let thrown = self.lower_throw_payload(inner, out);
                out.push(JsStmt::Throw(thrown));
            }
            _ => {
                let val = self.lower_expr_to_value(expr, out);
                match target {
                    EmitTarget::Return => self.emit_return(Some(val), out),
                    EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                        target: var.clone(),
                        value: val,
                    }),
                    EmitTarget::Discard => {
                        if !matches!(val, JsExpr::Undefined) {
                            out.push(JsStmt::Expr(val));
                        }
                    }
                }
            }
        }
    }

    pub(super) fn lower_expr_to_value(
        &mut self,
        expr: &TirExpr,
        stmts: &mut Vec<JsStmt>,
    ) -> JsExpr {
        match &expr.kind {
            TirExprKind::Literal(lit) => self.lower_literal(lit),
            TirExprKind::Local(lid) => JsExpr::Ident(self.hygiene.get_local(*lid)),
            TirExprKind::DefRef(did) => self.m.lower_def_ref_expr(*did),
            TirExprKind::StdBuiltin(builtin) => JsExpr::Ident(self.m.imports.use_builtin(*builtin)),
            TirExprKind::PerformAsk => {
                // Project only the closed fields statically required by this `perform Ask()` so
                // extra outer `provide` fields in `$ctx` are never exposed in value position.
                let Some(ctx_var) = self.active_ctx.last().cloned() else {
                    return JsExpr::Object(Vec::new());
                };
                match self.m.tys.get(expr.ty) {
                    TyKind::Record(row) if row.tail == RowTail::Closed => {
                        let props = row
                            .fields
                            .keys()
                            .map(|&field| {
                                let key = self.m.interner.resolve(field).to_owned();
                                JsObjProp::KeyValue(
                                    key.clone(),
                                    JsExpr::Member {
                                        object: Box::new(JsExpr::Ident(ctx_var.clone())),
                                        property: key,
                                    },
                                )
                            })
                            .collect();
                        JsExpr::Object(props)
                    }
                    _ => JsExpr::Object(Vec::new()),
                }
            }
            TirExprKind::Await(inner) => {
                let inner_js = self.lower_expr_to_value(inner, stmts);
                self.m.emit_await_task(inner_js)
            }
            TirExprKind::EffectAdapt {
                inner,
                is_async,
                outer_abi,
                inner_abi,
                param_adapts,
                ret_adapt,
            } => self.lower_effect_adapt(
                EffectAdaptSpec {
                    inner,
                    is_async: *is_async,
                    outer_abi: *outer_abi,
                    inner_abi: *inner_abi,
                    param_adapts,
                    ret_adapt: ret_adapt.as_deref(),
                },
                stmts,
            ),
            TirExprKind::Throw(inner) => {
                let thrown = self.lower_throw_payload(inner, stmts);
                stmts.push(JsStmt::Throw(thrown));
                JsExpr::Undefined
            }
            TirExprKind::Variant { tag, payload } => {
                let mut props = vec![JsObjProp::KeyValue(
                    "type".to_owned(),
                    JsExpr::String(self.m.interner.resolve(*tag).to_owned()),
                )];
                if let Some(p) = payload {
                    let val = self.lower_expr_to_value(p, stmts);
                    props.push(JsObjProp::KeyValue("value".to_owned(), val));
                }
                JsExpr::Object(props)
            }
            TirExprKind::Tuple(elems) | TirExprKind::Array(elems) => {
                let refs: Vec<&TirExpr> = elems.iter().collect();
                let vals = self.lower_exprs_left_to_right(&refs, stmts);
                let items = vals.into_iter().map(JsArrayElem::Expr).collect();
                JsExpr::Array(items)
            }
            TirExprKind::Record { spread, fields } => {
                let mut refs: Vec<&TirExpr> =
                    Vec::with_capacity(fields.len() + usize::from(spread.is_some()));
                if let Some(sp) = spread {
                    refs.push(sp);
                }
                for (_, val) in fields {
                    refs.push(val);
                }
                let mut vals = self.lower_exprs_left_to_right(&refs, stmts).into_iter();
                let mut props = Vec::with_capacity(refs.len());
                if spread.is_some()
                    && let Some(sp_js) = vals.next()
                {
                    props.push(JsObjProp::Spread(sp_js));
                }
                for ((name, _), v) in fields.iter().zip(vals) {
                    let key = self.m.interner.resolve(*name).to_owned();
                    props.push(JsObjProp::KeyValue(key, v));
                }
                JsExpr::Object(props)
            }
            TirExprKind::Field { base, field } => {
                let obj = if matches!(base.kind, TirExprKind::PerformAsk) {
                    self.active_ctx
                        .last()
                        .map_or_else(|| JsExpr::Object(Vec::new()), |c| JsExpr::Ident(c.clone()))
                } else {
                    self.lower_expr_to_value(base, stmts)
                };
                JsExpr::Member {
                    object: Box::new(obj),
                    property: self.m.interner.resolve(*field).to_owned(),
                }
            }
            TirExprKind::Unary { op, expr } => {
                let inner = self.lower_expr_to_value(expr, stmts);
                if *op == ResolvedUnaryOp::IntNeg {
                    // Normalize IEEE 754 `-0` to `+0` without truncating 53-bit safe integers.
                    return JsExpr::Binary {
                        op: "+",
                        lhs: Box::new(JsExpr::Unary {
                            op: "-",
                            expr: Box::new(inner),
                        }),
                        rhs: Box::new(JsExpr::Number("0".to_owned())),
                    };
                }
                let js_op = match op {
                    ResolvedUnaryOp::BoolNot => "!",
                    ResolvedUnaryOp::IntNeg
                    | ResolvedUnaryOp::FloatNeg
                    | ResolvedUnaryOp::BigIntNeg => "-",
                };
                JsExpr::Unary {
                    op: js_op,
                    expr: Box::new(inner),
                }
            }
            TirExprKind::Binary { op, lhs, rhs } => {
                if matches!(op, ResolvedBinOp::BoolAnd | ResolvedBinOp::BoolOr) {
                    let l = self.lower_expr_to_value(lhs, stmts);
                    let mut rhs_stmts = Vec::new();
                    let r = self.lower_expr_to_value(rhs, &mut rhs_stmts);
                    if rhs_stmts.is_empty() {
                        let js_op = if *op == ResolvedBinOp::BoolAnd {
                            "&&"
                        } else {
                            "||"
                        };
                        return JsExpr::Binary {
                            op: js_op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        };
                    }
                    let tmp = self.hygiene.fresh_temp();
                    stmts.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: false,
                        pat: JsPat::Ident(tmp.clone()),
                        init: Some(l),
                    });
                    let cond = if *op == ResolvedBinOp::BoolAnd {
                        JsExpr::Ident(tmp.clone())
                    } else {
                        JsExpr::Unary {
                            op: "!",
                            expr: Box::new(JsExpr::Ident(tmp.clone())),
                        }
                    };
                    rhs_stmts.push(JsStmt::Assign {
                        target: tmp.clone(),
                        value: r,
                    });
                    stmts.push(JsStmt::If {
                        cond,
                        then_body: rhs_stmts,
                        else_body: None,
                    });
                    return JsExpr::Ident(tmp);
                }
                let mut lr = self
                    .lower_exprs_left_to_right(&[lhs.as_ref(), rhs.as_ref()], stmts)
                    .into_iter();
                let l = lr.next().unwrap_or(JsExpr::Undefined);
                let r = lr.next().unwrap_or(JsExpr::Undefined);
                match op {
                    ResolvedBinOp::IntMul => JsExpr::Binary {
                        op: "+",
                        lhs: Box::new(JsExpr::Binary {
                            op: "*",
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        }),
                        rhs: Box::new(JsExpr::Number("0".to_owned())),
                    },
                    ResolvedBinOp::IntDiv => {
                        self.m.imports.use_runtime("$yuzuIntDiv");
                        JsExpr::Call {
                            callee: Box::new(JsExpr::Ident("$yuzuIntDiv".to_owned())),
                            args: vec![l, r],
                        }
                    }
                    ResolvedBinOp::ArrayConcat => {
                        JsExpr::Array(vec![JsArrayElem::Spread(l), JsArrayElem::Spread(r)])
                    }
                    ResolvedBinOp::StructEq => {
                        self.m.imports.use_runtime("$yuzuEq");
                        JsExpr::Call {
                            callee: Box::new(JsExpr::Ident("$yuzuEq".to_owned())),
                            args: vec![l, r],
                        }
                    }
                    ResolvedBinOp::StructNeq => {
                        self.m.imports.use_runtime("$yuzuEq");
                        JsExpr::Unary {
                            op: "!",
                            expr: Box::new(JsExpr::Call {
                                callee: Box::new(JsExpr::Ident("$yuzuEq".to_owned())),
                                args: vec![l, r],
                            }),
                        }
                    }
                    _ => {
                        let js_op = match op {
                            ResolvedBinOp::IntAdd
                            | ResolvedBinOp::FloatAdd
                            | ResolvedBinOp::BigIntAdd
                            | ResolvedBinOp::StrConcat => "+",
                            ResolvedBinOp::IntSub
                            | ResolvedBinOp::FloatSub
                            | ResolvedBinOp::BigIntSub => "-",
                            ResolvedBinOp::IntMul
                            | ResolvedBinOp::FloatMul
                            | ResolvedBinOp::BigIntMul => "*",
                            ResolvedBinOp::FloatDiv => "/",
                            ResolvedBinOp::PrimEq => "===",
                            ResolvedBinOp::PrimNeq => "!==",
                            ResolvedBinOp::Lt => "<",
                            ResolvedBinOp::LtEq => "<=",
                            ResolvedBinOp::Gt => ">",
                            ResolvedBinOp::GtEq => ">=",
                            ResolvedBinOp::BoolAnd => "&&",
                            ResolvedBinOp::BoolOr => "||",
                            ResolvedBinOp::IntDiv
                            | ResolvedBinOp::ArrayConcat
                            | ResolvedBinOp::StructEq
                            | ResolvedBinOp::StructNeq => "===",
                        };
                        JsExpr::Binary {
                            op: js_op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        }
                    }
                }
            }
            TirExprKind::Call {
                callee,
                callee_abi,
                is_async_call,
                immediate_await,
                args,
            } => {
                let mut refs: Vec<&TirExpr> = Vec::with_capacity(1 + args.len());
                refs.push(callee);
                for a in args {
                    refs.push(a);
                }
                let mut vals = self.lower_exprs_left_to_right(&refs, stmts).into_iter();
                let c = vals.next().unwrap_or(JsExpr::Undefined);
                let mut js_args =
                    Vec::with_capacity(args.len() + usize::from(*callee_abi == EffectAbi::WithCtx));
                if *callee_abi == EffectAbi::WithCtx {
                    js_args.push(self.active_ctx.last().map_or_else(
                        || JsExpr::Object(Vec::new()),
                        |ctx_var| JsExpr::Ident(ctx_var.clone()),
                    ));
                }
                js_args.extend(vals);
                let call = JsExpr::Call {
                    callee: Box::new(c),
                    args: js_args,
                };
                if *is_async_call && !*immediate_await {
                    self.m.imports.use_runtime("$yuzuSpawn");
                    JsExpr::Call {
                        callee: Box::new(JsExpr::Ident("$yuzuSpawn".to_owned())),
                        args: vec![call],
                    }
                } else {
                    call
                }
            }
            TirExprKind::Closure {
                is_async,
                abi,
                params,
                body,
            } => {
                let saved_locals = self.hygiene.snapshot_locals();
                let mut js_params =
                    Vec::with_capacity(params.len() + usize::from(*abi == EffectAbi::WithCtx));
                let mut js_body = Vec::new();
                {
                    let mut child = FnLowerer::new(self.m, self.hygiene, *is_async);
                    if *abi == EffectAbi::WithCtx {
                        js_params.push("$ctx".to_owned());
                        child.active_ctx.push("$ctx".to_owned());
                    }
                    for &(lid, sym, _) in params {
                        let raw = child.m.interner.resolve(sym);
                        js_params.push(child.hygiene.bind_local(lid, raw));
                    }
                    child.lower_expr_into(body, &EmitTarget::Return, &mut js_body);
                }
                self.hygiene.restore_locals(saved_locals);
                let final_body = if *is_async {
                    self.m.wrap_async_task_body(js_body)
                } else {
                    js_body
                };
                JsExpr::Arrow {
                    is_async: false,
                    params: js_params,
                    body: final_body,
                }
            }
            TirExprKind::Block {
                stmts: block_stmts,
                tail: Some(t),
            } if block_stmts.is_empty() => self.lower_expr_to_value(t, stmts),
            TirExprKind::Block { .. }
            | TirExprKind::If { .. }
            | TirExprKind::Match { .. }
            | TirExprKind::Try { .. }
            | TirExprKind::Provide { .. } => {
                let tmp = self.hygiene.fresh_temp();
                stmts.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: false,
                    pat: JsPat::Ident(tmp.clone()),
                    init: None,
                });
                self.lower_expr_into(expr, &EmitTarget::Assign(tmp.clone()), stmts);
                JsExpr::Ident(tmp)
            }
            TirExprKind::Error => JsExpr::Undefined,
        }
    }

    fn is_eval_order_pure(tir: &TirExpr, js: &JsExpr) -> bool {
        matches!(
            (&tir.kind, js),
            (TirExprKind::Literal(_), _)
                | (
                    TirExprKind::DefRef(_) | TirExprKind::StdBuiltin(_),
                    JsExpr::Ident(_)
                )
                | (
                    _,
                    JsExpr::Undefined
                        | JsExpr::Bool(_)
                        | JsExpr::Number(_)
                        | JsExpr::BigInt(_)
                        | JsExpr::String(_)
                )
        )
    }

    /// Evaluates `exprs` in strict left-to-right order: whenever a later operand emits prelude
    /// statements, every earlier non-pure operand is spilled into a `const $tmp` before those
    /// prelude statements execute.
    fn lower_exprs_left_to_right(
        &mut self,
        exprs: &[&TirExpr],
        stmts: &mut Vec<JsStmt>,
    ) -> Vec<JsExpr> {
        if exprs.is_empty() {
            return Vec::new();
        }
        let mut lowered: Vec<(Vec<JsStmt>, JsExpr)> = Vec::with_capacity(exprs.len());
        for &e in exprs {
            let mut prelude = Vec::new();
            let val = self.lower_expr_to_value(e, &mut prelude);
            lowered.push((prelude, val));
        }
        let last_with_prelude = lowered.iter().rposition(|(p, _)| !p.is_empty());
        let mut results = Vec::with_capacity(exprs.len());
        for (idx, (prelude, val)) in lowered.into_iter().enumerate() {
            stmts.extend(prelude);
            let needs_spill = last_with_prelude.is_some_and(|last| idx < last)
                && !Self::is_eval_order_pure(exprs[idx], &val);
            if needs_spill {
                let tmp = self.hygiene.fresh_temp();
                stmts.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: true,
                    pat: JsPat::Ident(tmp.clone()),
                    init: Some(val),
                });
                results.push(JsExpr::Ident(tmp));
            } else {
                results.push(val);
            }
        }
        results
    }
}
