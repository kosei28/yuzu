//! JS wrapper emission for `extern` blocks: callback adaptation, `#JsError` catching, and
//! `$yuzuFromPromise` Task boxing (immune to user-space `Promise` shadowing).

use yuzu_hir::Visibility;
use yuzu_ty::{EffectAbi, TirExternBlock};

use crate::ast::{JsExpr, JsObjProp, JsStmt};
use crate::extern_abi::{ExternThrowPassThrough, plan_extern_fn};

use super::ModuleLowerer;

impl ModuleLowerer<'_> {
    pub(super) fn build_js_error_catch_body(
        &mut self,
        pass_through: &ExternThrowPassThrough,
    ) -> Vec<JsStmt> {
        self.imports.use_runtime("$yuzuThrow");
        let is_yuzu_throw = JsExpr::Binary {
            op: "&&",
            lhs: Box::new(JsExpr::Ident("$e".to_owned())),
            rhs: Box::new(JsExpr::Binary {
                op: "===",
                lhs: Box::new(JsExpr::Member {
                    object: Box::new(JsExpr::Ident("$e".to_owned())),
                    property: "$yuzuThrow".to_owned(),
                }),
                rhs: Box::new(JsExpr::Bool(true)),
            }),
        };
        let pass_through_cond: Option<JsExpr> = match pass_through {
            ExternThrowPassThrough::AnyYuzuThrow => Some(is_yuzu_throw),
            ExternThrowPassThrough::DeclaredTags(tags) => {
                let mut tag_check: Option<JsExpr> = None;
                for &tag in tags {
                    let eq = JsExpr::Binary {
                        op: "===",
                        lhs: Box::new(JsExpr::Member {
                            object: Box::new(JsExpr::Ident("$e".to_owned())),
                            property: "type".to_owned(),
                        }),
                        rhs: Box::new(JsExpr::String(self.interner.resolve(tag).to_owned())),
                    };
                    tag_check = Some(match tag_check {
                        None => eq,
                        Some(prev) => JsExpr::Binary {
                            op: "||",
                            lhs: Box::new(prev),
                            rhs: Box::new(eq),
                        },
                    });
                }
                tag_check.map(|tc| JsExpr::Binary {
                    op: "&&",
                    lhs: Box::new(is_yuzu_throw),
                    rhs: Box::new(tc),
                })
            }
        };
        let throw_js_err = JsStmt::Throw(JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuThrow".to_owned())),
            args: vec![JsExpr::Object(vec![
                JsObjProp::KeyValue("type".to_owned(), JsExpr::String("JsError".to_owned())),
                JsObjProp::KeyValue("value".to_owned(), JsExpr::Ident("$e".to_owned())),
            ])],
        });
        let mut catch_body = Vec::new();
        if let Some(cond) = pass_through_cond {
            catch_body.push(JsStmt::If {
                cond,
                then_body: vec![JsStmt::Throw(JsExpr::Ident("$e".to_owned()))],
                else_body: None,
            });
        }
        catch_body.push(throw_js_err);
        catch_body
    }

    pub(super) fn emit_extern_block(
        &mut self,
        eb: &TirExternBlock,
        out: &mut Vec<JsStmt>,
        is_root: bool,
    ) {
        let js_spec = eb.from.strip_prefix("npm:").unwrap_or(&eb.from);
        for ef in &eb.fns {
            let raw_name = self.interner.resolve(ef.name).to_owned();
            let imported = self.imports.ensure_named_import(js_spec, &raw_name);
            let fn_name = self.def_name(ef.def_id);

            let plan = plan_extern_fn(ef, self.tys, self.interner);
            let mut params = Vec::new();
            if ef.abi == EffectAbi::WithCtx {
                params.push("$ctx".to_owned());
            }
            let mut call_args = Vec::with_capacity(ef.params.len());
            for i in 0..ef.params.len() {
                let p = format!("$a{i}");
                params.push(p.clone());
                let arg_expr = if let Some(cb) = plan.param_callbacks.get(i).and_then(|c| *c) {
                    let mut cb_params = Vec::with_capacity(cb.param_count);
                    let mut cb_fwd = Vec::with_capacity(
                        cb.param_count + usize::from(cb.abi == EffectAbi::WithCtx),
                    );
                    if cb.abi == EffectAbi::WithCtx {
                        cb_fwd.push(if ef.abi == EffectAbi::WithCtx {
                            JsExpr::Ident("$ctx".to_owned())
                        } else {
                            JsExpr::Object(Vec::new())
                        });
                    }
                    for j in 0..cb.param_count {
                        let bp = format!("$b{j}");
                        cb_params.push(bp.clone());
                        cb_fwd.push(JsExpr::Ident(bp));
                    }
                    let cb_call = JsExpr::Call {
                        callee: Box::new(JsExpr::Ident(p)),
                        args: cb_fwd,
                    };
                    let cb_ret = if cb.is_async {
                        self.emit_await_task(cb_call)
                    } else {
                        cb_call
                    };
                    JsExpr::Arrow {
                        is_async: cb.is_async,
                        params: cb_params,
                        body: vec![JsStmt::Return(Some(cb_ret))],
                    }
                } else {
                    JsExpr::Ident(p)
                };
                call_args.push(arg_expr);
            }
            let raw_call = JsExpr::Call {
                callee: Box::new(JsExpr::Ident(imported)),
                args: call_args,
            };

            let body = if ef.is_async {
                self.imports.use_runtime("$yuzuBox");
                let boxed_await = JsExpr::Call {
                    callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                    args: vec![JsExpr::Await(Box::new(raw_call))],
                };
                let inner_body = if plan.wraps_js_error {
                    let catch_body = self.build_js_error_catch_body(&plan.throw_pass_through);
                    vec![JsStmt::TryCatch {
                        try_body: vec![JsStmt::Return(Some(boxed_await))],
                        catch_param: "$e".to_owned(),
                        catch_body,
                    }]
                } else {
                    vec![JsStmt::Return(Some(boxed_await))]
                };
                self.wrap_async_task_body(inner_body)
            } else if plan.returns_task {
                // Delegate Promise.resolve + $yuzuBox + $yuzuTask to `_std/runtime.mjs` so
                // user declarations like `const Promise = 1` cannot shadow the global Promise.
                self.imports.use_runtime("$yuzuFromPromise");
                let mut from_args = vec![raw_call];
                if plan.task_wraps_js_error {
                    let reject_body = self.build_js_error_catch_body(&plan.task_throw_pass_through);
                    from_args.push(JsExpr::Arrow {
                        is_async: false,
                        params: vec!["$e".to_owned()],
                        body: reject_body,
                    });
                }
                let task_ret = JsExpr::Call {
                    callee: Box::new(JsExpr::Ident("$yuzuFromPromise".to_owned())),
                    args: from_args,
                };
                if plan.wraps_js_error {
                    let catch_body = self.build_js_error_catch_body(&plan.throw_pass_through);
                    vec![JsStmt::TryCatch {
                        try_body: vec![JsStmt::Return(Some(task_ret))],
                        catch_param: "$e".to_owned(),
                        catch_body,
                    }]
                } else {
                    vec![JsStmt::Return(Some(task_ret))]
                }
            } else if plan.wraps_js_error {
                let catch_body = self.build_js_error_catch_body(&plan.throw_pass_through);
                vec![JsStmt::TryCatch {
                    try_body: vec![JsStmt::Return(Some(raw_call))],
                    catch_param: "$e".to_owned(),
                    catch_body,
                }]
            } else {
                vec![JsStmt::Return(Some(raw_call))]
            };

            if is_root && ef.visibility == Visibility::Public && (ef.is_async || plan.returns_task)
            {
                self.exported_async_internals.insert(ef.def_id);
                out.push(JsStmt::FnDecl {
                    is_export: true,
                    is_async: false,
                    name: fn_name.clone(),
                    params: params.clone(),
                    body,
                });
                self.emit_public_js_async_wrapper(
                    ef.def_id,
                    raw_name,
                    JsExpr::Ident(fn_name),
                    params,
                    out,
                );
            } else {
                let direct_export =
                    is_root && ef.visibility == Visibility::Public && raw_name == fn_name;
                out.push(JsStmt::FnDecl {
                    is_export: direct_export,
                    is_async: false,
                    name: fn_name.clone(),
                    params,
                    body,
                });
                if is_root && ef.visibility == Visibility::Public && raw_name != fn_name {
                    out.push(JsStmt::ExportAlias {
                        local: fn_name,
                        exported: raw_name,
                    });
                }
            }
        }
    }
}
