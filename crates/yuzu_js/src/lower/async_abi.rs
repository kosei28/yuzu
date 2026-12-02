//! Async Task/Promise ABI wrappers (`$yuzuTask` / `$yuzuBox` / `$yuzuPromise` / `$yuzuUnbox`)
//! and effect-ABI adaptation thunks (`TirExprKind::EffectAdapt`).

use yuzu_ty::{DefId, EffectAbi, FnParamAdapt, FnReturnAdapt, TirExpr, TirExprKind};

use crate::ast::{JsExpr, JsPat, JsStmt};
use crate::hygiene::sanitize_ident;

use super::{FnLowerer, ModuleLowerer};

pub(super) struct EffectAdaptSpec<'a> {
    pub(super) inner: &'a TirExpr,
    pub(super) is_async: bool,
    pub(super) outer_abi: EffectAbi,
    pub(super) inner_abi: EffectAbi,
    pub(super) param_adapts: &'a [FnParamAdapt],
    pub(super) ret_adapt: Option<&'a FnReturnAdapt>,
}

impl ModuleLowerer<'_> {
    pub(super) fn wrap_async_task_body(&mut self, body: Vec<JsStmt>) -> Vec<JsStmt> {
        self.imports.use_runtime("$yuzuTask");
        let iife = JsExpr::Call {
            callee: Box::new(JsExpr::Arrow {
                is_async: true,
                params: Vec::new(),
                body,
            }),
            args: Vec::new(),
        };
        vec![JsStmt::Return(Some(JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuTask".to_owned())),
            args: vec![iife],
        }))]
    }

    pub(super) fn emit_await_task(&mut self, task_expr: JsExpr) -> JsExpr {
        self.imports.use_runtime("$yuzuPromise");
        self.imports.use_runtime("$yuzuUnbox");
        JsExpr::Call {
            callee: Box::new(JsExpr::Ident("$yuzuUnbox".to_owned())),
            args: vec![JsExpr::Await(Box::new(JsExpr::Call {
                callee: Box::new(JsExpr::Ident("$yuzuPromise".to_owned())),
                args: vec![task_expr],
            }))],
        }
    }

    /// Build a standard JS `async` arrow wrapper around an internal `$yuzuTask`-returning callee
    /// for public inline `mod` namespace properties.
    pub(super) fn build_public_js_async_arrow(&mut self, callee: JsExpr, arity: usize) -> JsExpr {
        let params: Vec<String> = (0..arity).map(|i| format!("$a{i}")).collect();
        let forward_args: Vec<JsExpr> = params.iter().cloned().map(JsExpr::Ident).collect();
        let awaited = self.emit_await_task(JsExpr::Call {
            callee: Box::new(callee),
            args: forward_args,
        });
        JsExpr::Arrow {
            is_async: true,
            params,
            body: vec![JsStmt::Return(Some(awaited))],
        }
    }

    /// Emit a standard JS `export async function` wrapper around an internal `$yuzuTask`-returning
    /// callee so external JS callers receive a normal unboxed Promise.
    pub(super) fn emit_public_js_async_wrapper(
        &mut self,
        def_id: DefId,
        raw_name: String,
        callee: JsExpr,
        params: Vec<String>,
        out: &mut Vec<JsStmt>,
    ) {
        let forward_args: Vec<JsExpr> = params.iter().cloned().map(JsExpr::Ident).collect();
        let awaited = self.emit_await_task(JsExpr::Call {
            callee: Box::new(callee),
            args: forward_args,
        });
        let wrapper_body = vec![JsStmt::Return(Some(awaited))];
        let safe_raw = sanitize_ident(&raw_name);
        if safe_raw == raw_name {
            out.push(JsStmt::FnDecl {
                is_export: true,
                is_async: true,
                name: raw_name,
                params,
                body: wrapper_body,
            });
        } else {
            let local_wrap = self.names.alloc_unique(format!("$js_exp_{}", def_id.0));
            out.push(JsStmt::FnDecl {
                is_export: false,
                is_async: true,
                name: local_wrap.clone(),
                params,
                body: wrapper_body,
            });
            out.push(JsStmt::ExportAlias {
                local: local_wrap,
                exported: raw_name,
            });
        }
    }
}

impl FnLowerer<'_, '_, '_> {
    pub(super) fn build_simple_abi_wrapper(
        inner: JsExpr,
        outer_abi: EffectAbi,
        inner_abi: EffectAbi,
        param_count: usize,
        prefix: &str,
    ) -> JsExpr {
        let mut params =
            Vec::with_capacity(param_count + usize::from(outer_abi == EffectAbi::WithCtx));
        if outer_abi == EffectAbi::WithCtx {
            params.push("$ctx".to_owned());
        }
        let mut args =
            Vec::with_capacity(param_count + usize::from(inner_abi == EffectAbi::WithCtx));
        if inner_abi == EffectAbi::WithCtx {
            args.push(if outer_abi == EffectAbi::WithCtx {
                JsExpr::Ident("$ctx".to_owned())
            } else {
                JsExpr::Object(Vec::new())
            });
        }
        for i in 0..param_count {
            let p = format!("{prefix}{i}");
            params.push(p.clone());
            args.push(JsExpr::Ident(p));
        }
        JsExpr::Arrow {
            is_async: false,
            params,
            body: vec![JsStmt::Return(Some(JsExpr::Call {
                callee: Box::new(inner),
                args,
            }))],
        }
    }

    pub(super) fn lower_effect_adapt(
        &mut self,
        spec: EffectAdaptSpec<'_>,
        stmts: &mut Vec<JsStmt>,
    ) -> JsExpr {
        let EffectAdaptSpec {
            inner,
            is_async,
            outer_abi,
            inner_abi,
            param_adapts,
            ret_adapt,
        } = spec;
        let inner_js = self.lower_expr_to_value(inner, stmts);
        // Only skip eager hoisting for immutable top-level `DefRef`/`StdBuiltin` idents.
        // Everything else (`Local` which may be `let mut`, `Field`, `Await`, `Call`, `Closure`,
        // etc.) MUST be bound into `const $tmp` so it evaluates once in the outer scope.
        let is_immutable_ident = matches!(
            inner.kind,
            TirExprKind::DefRef(_) | TirExprKind::StdBuiltin(_)
        ) && matches!(inner_js, JsExpr::Ident(_));
        let callee = if is_immutable_ident {
            inner_js
        } else {
            let tmp = self.hygiene.fresh_temp();
            stmts.push(JsStmt::VarDecl {
                is_export: false,
                is_const: true,
                pat: JsPat::Ident(tmp.clone()),
                init: Some(inner_js),
            });
            JsExpr::Ident(tmp)
        };

        let mut params =
            Vec::with_capacity(param_adapts.len() + usize::from(outer_abi == EffectAbi::WithCtx));
        if outer_abi == EffectAbi::WithCtx {
            params.push("$ctx".to_owned());
        }
        let mut forward_args =
            Vec::with_capacity(param_adapts.len() + usize::from(inner_abi == EffectAbi::WithCtx));
        if inner_abi == EffectAbi::WithCtx {
            forward_args.push(if outer_abi == EffectAbi::WithCtx {
                JsExpr::Ident("$ctx".to_owned())
            } else {
                JsExpr::Object(Vec::new())
            });
        }
        for (i, pa) in param_adapts.iter().enumerate() {
            let p = format!("$a{i}");
            params.push(p.clone());
            let arg_expr = match pa {
                FnParamAdapt::Pass => JsExpr::Ident(p),
                FnParamAdapt::AdaptFn {
                    outer_abi: caller_passes,
                    inner_abi: callee_expects,
                    param_count,
                } => Self::build_simple_abi_wrapper(
                    JsExpr::Ident(p),
                    *callee_expects,
                    *caller_passes,
                    *param_count,
                    "$b",
                ),
            };
            forward_args.push(arg_expr);
        }

        let call = JsExpr::Call {
            callee: Box::new(callee),
            args: forward_args,
        };
        let body = if let Some(FnReturnAdapt {
            outer_abi: ret_out,
            inner_abi: ret_in,
            param_count,
        }) = ret_adapt
        {
            let res_tmp = self.hygiene.fresh_temp();
            let wrapped = Self::build_simple_abi_wrapper(
                JsExpr::Ident(res_tmp.clone()),
                *ret_out,
                *ret_in,
                *param_count,
                "$r",
            );
            if is_async {
                self.m.imports.use_runtime("$yuzuBox");
                let awaited = self.m.emit_await_task(call);
                let inner_body = vec![
                    JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(res_tmp),
                        init: Some(awaited),
                    },
                    JsStmt::Return(Some(JsExpr::Call {
                        callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                        args: vec![wrapped],
                    })),
                ];
                self.m.wrap_async_task_body(inner_body)
            } else {
                vec![
                    JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(res_tmp),
                        init: Some(call),
                    },
                    JsStmt::Return(Some(wrapped)),
                ]
            }
        } else {
            vec![JsStmt::Return(Some(call))]
        };
        JsExpr::Arrow {
            is_async: false,
            params,
            body,
        }
    }
}
