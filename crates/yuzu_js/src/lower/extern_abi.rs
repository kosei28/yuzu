//! JS wrapper emission for `extern` blocks: symmetric `Task` <-> JS `Promise` coercion,
//! higher-order callback / returned-function adapters, and `#JsError` catching.

use yuzu_hir::Visibility;
use yuzu_ty::{EffectAbi, TirExternBlock};

use crate::ast::{JsArrayElem, JsExpr, JsObjProp, JsPat, JsStmt};
use crate::extern_abi::{ExternFnBoundary, ExternThrowPassThrough, JsCoercion, plan_extern_fn};
use crate::naming::is_dual_exported_extern;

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

    fn build_extern_fn_wrapper(
        &mut self,
        boundary: &ExternFnBoundary,
        callee: JsExpr,
        depth: usize,
    ) -> (Vec<String>, Vec<JsStmt>) {
        let has_ctx = boundary.abi == EffectAbi::WithCtx;
        let mut params = Vec::with_capacity(boundary.param_coercions.len() + usize::from(has_ctx));
        if has_ctx {
            params.push("$ctx".to_owned());
        }
        let mut call_args = Vec::with_capacity(boundary.param_coercions.len());
        for (i, coercion) in boundary.param_coercions.iter().enumerate() {
            let p = if depth == 0 {
                format!("$a{i}")
            } else {
                format!("$a{depth}_{i}")
            };
            params.push(p.clone());
            let arg_expr = self.emit_coerce_expr(JsExpr::Ident(p), coercion, has_ctx, depth + 1);
            call_args.push(arg_expr);
        }
        let raw_call = JsExpr::Call {
            callee: Box::new(callee),
            args: call_args,
        };

        let body = if boundary.is_async {
            self.imports.use_runtime("$yuzuBox");
            let awaited = JsExpr::Await(Box::new(raw_call));
            let coerced =
                self.emit_coerce_expr(awaited, &boundary.ret_coercion, has_ctx, depth + 1);
            let boxed = JsExpr::Call {
                callee: Box::new(JsExpr::Ident("$yuzuBox".to_owned())),
                args: vec![coerced],
            };
            let inner_body = if boundary.wraps_js_error {
                let catch_body = self.build_js_error_catch_body(&boundary.throw_pass_through);
                vec![JsStmt::TryCatch {
                    try_body: vec![JsStmt::Return(Some(boxed))],
                    catch_param: "$e".to_owned(),
                    catch_body,
                }]
            } else {
                vec![JsStmt::Return(Some(boxed))]
            };
            self.wrap_async_task_body(inner_body)
        } else {
            let ret_stmts = if let JsCoercion::FnFromJs(inner) = &boundary.ret_coercion {
                // Evaluate `raw_call` once into a temporary before returning the adapted closure.
                let fn_tmp = format!("$r{depth}");
                let (inner_params, inner_body) =
                    self.build_extern_fn_wrapper(inner, JsExpr::Ident(fn_tmp.clone()), depth + 1);
                vec![
                    JsStmt::VarDecl {
                        is_export: false,
                        is_const: true,
                        pat: JsPat::Ident(fn_tmp),
                        init: Some(raw_call),
                    },
                    JsStmt::Return(Some(JsExpr::Arrow {
                        is_async: false,
                        params: inner_params,
                        body: inner_body,
                    })),
                ]
            } else {
                let ret_expr =
                    self.emit_coerce_expr(raw_call, &boundary.ret_coercion, has_ctx, depth + 1);
                vec![JsStmt::Return(Some(ret_expr))]
            };
            if boundary.wraps_js_error {
                let catch_body = self.build_js_error_catch_body(&boundary.throw_pass_through);
                vec![JsStmt::TryCatch {
                    try_body: ret_stmts,
                    catch_param: "$e".to_owned(),
                    catch_body,
                }]
            } else {
                ret_stmts
            }
        };

        (params, body)
    }

    fn emit_coerce_expr(
        &mut self,
        val: JsExpr,
        coercion: &JsCoercion,
        has_ctx: bool,
        depth: usize,
    ) -> JsExpr {
        match coercion {
            JsCoercion::Identity => val,
            JsCoercion::TaskToJsPromise { ok } => {
                // Delegate Promise.resolve + $yuzuUnbox to `_std/runtime.mjs` so user
                // declarations like `const Promise = 1` cannot shadow the global Promise.
                self.imports.use_runtime("$yuzuToPromise");
                let mut args = vec![val];
                if !ok.is_identity() {
                    let v = format!("$v{depth}");
                    let mapped =
                        self.emit_coerce_expr(JsExpr::Ident(v.clone()), ok, has_ctx, depth + 1);
                    args.push(JsExpr::Arrow {
                        is_async: false,
                        params: vec![v],
                        body: vec![JsStmt::Return(Some(mapped))],
                    });
                }
                JsExpr::Call {
                    callee: Box::new(JsExpr::Ident("$yuzuToPromise".to_owned())),
                    args,
                }
            }
            JsCoercion::JsPromiseToTask {
                ok,
                wraps_js_error,
                throw_pass_through,
            } => {
                self.imports.use_runtime("$yuzuFromPromise");
                let mut args = vec![val];
                if *wraps_js_error {
                    let reject_body = self.build_js_error_catch_body(throw_pass_through);
                    args.push(JsExpr::Arrow {
                        is_async: false,
                        params: vec!["$e".to_owned()],
                        body: reject_body,
                    });
                } else if !ok.is_identity() {
                    args.push(JsExpr::Undefined);
                }
                if !ok.is_identity() {
                    let v = format!("$v{depth}");
                    let mapped =
                        self.emit_coerce_expr(JsExpr::Ident(v.clone()), ok, has_ctx, depth + 1);
                    args.push(JsExpr::Arrow {
                        is_async: false,
                        params: vec![v],
                        body: vec![JsStmt::Return(Some(mapped))],
                    });
                }
                JsExpr::Call {
                    callee: Box::new(JsExpr::Ident("$yuzuFromPromise".to_owned())),
                    args,
                }
            }
            JsCoercion::FnToJs {
                is_async,
                abi,
                params,
                ret,
            } => {
                let build_arrow = |this: &mut Self, callee_expr: JsExpr| {
                    let mut cb_params = Vec::with_capacity(params.len());
                    let mut cb_fwd =
                        Vec::with_capacity(params.len() + usize::from(*abi == EffectAbi::WithCtx));
                    if *abi == EffectAbi::WithCtx {
                        cb_fwd.push(if has_ctx {
                            JsExpr::Ident("$ctx".to_owned())
                        } else {
                            JsExpr::Object(Vec::new())
                        });
                    }
                    for (j, p_coercion) in params.iter().enumerate() {
                        let bp = format!("$b{depth}_{j}");
                        cb_params.push(bp.clone());
                        let fwd = this.emit_coerce_expr(
                            JsExpr::Ident(bp),
                            p_coercion,
                            has_ctx,
                            depth + 1,
                        );
                        cb_fwd.push(fwd);
                    }
                    let cb_call = JsExpr::Call {
                        callee: Box::new(callee_expr),
                        args: cb_fwd,
                    };
                    let cb_val = if *is_async {
                        this.emit_await_task(cb_call)
                    } else {
                        cb_call
                    };
                    let cb_ret = this.emit_coerce_expr(cb_val, ret, has_ctx, depth + 1);
                    JsExpr::Arrow {
                        is_async: *is_async,
                        params: cb_params,
                        body: vec![JsStmt::Return(Some(cb_ret))],
                    }
                };
                if matches!(val, JsExpr::Ident(_)) {
                    build_arrow(self, val)
                } else {
                    let fn_tmp = format!("$f{depth}");
                    let arrow = build_arrow(self, JsExpr::Ident(fn_tmp.clone()));
                    JsExpr::Call {
                        callee: Box::new(JsExpr::Arrow {
                            is_async: false,
                            params: vec![fn_tmp],
                            body: vec![JsStmt::Return(Some(arrow))],
                        }),
                        args: vec![val],
                    }
                }
            }
            JsCoercion::FnFromJs(inner) => {
                if matches!(val, JsExpr::Ident(_)) {
                    let (inner_params, inner_body) =
                        self.build_extern_fn_wrapper(inner, val, depth + 1);
                    JsExpr::Arrow {
                        is_async: false,
                        params: inner_params,
                        body: inner_body,
                    }
                } else {
                    let fn_tmp = format!("$f{depth}");
                    let (inner_params, inner_body) = self.build_extern_fn_wrapper(
                        inner,
                        JsExpr::Ident(fn_tmp.clone()),
                        depth + 1,
                    );
                    let arrow = JsExpr::Arrow {
                        is_async: false,
                        params: inner_params,
                        body: inner_body,
                    };
                    JsExpr::Call {
                        callee: Box::new(JsExpr::Arrow {
                            is_async: false,
                            params: vec![fn_tmp],
                            body: vec![JsStmt::Return(Some(arrow))],
                        }),
                        args: vec![val],
                    }
                }
            }
            JsCoercion::Record(fields) => {
                let build_obj = |this: &mut Self, rec_var: &str| {
                    let mut props = Vec::with_capacity(fields.len() + 1);
                    props.push(JsObjProp::Spread(JsExpr::Ident(rec_var.to_owned())));
                    for (sym, c) in fields {
                        let key = this.interner.resolve(*sym).to_owned();
                        let field_expr = JsExpr::Member {
                            object: Box::new(JsExpr::Ident(rec_var.to_owned())),
                            property: key.clone(),
                        };
                        let coerced = if let JsCoercion::FnFromJs(inner) = c {
                            // Invoke JS object methods as `$o.method(...)` to preserve `this`.
                            let (inner_params, inner_body) =
                                this.build_extern_fn_wrapper(inner, field_expr, depth + 1);
                            JsExpr::Arrow {
                                is_async: false,
                                params: inner_params,
                                body: inner_body,
                            }
                        } else {
                            this.emit_coerce_expr(field_expr, c, has_ctx, depth + 1)
                        };
                        props.push(JsObjProp::KeyValue(key, coerced));
                    }
                    JsExpr::Object(props)
                };
                if let JsExpr::Ident(ref name) = val {
                    build_obj(self, name)
                } else {
                    let rec_tmp = format!("$o{depth}");
                    let obj = build_obj(self, &rec_tmp);
                    JsExpr::Call {
                        callee: Box::new(JsExpr::Arrow {
                            is_async: false,
                            params: vec![rec_tmp],
                            body: vec![JsStmt::Return(Some(obj))],
                        }),
                        args: vec![val],
                    }
                }
            }
            JsCoercion::Array(elem) => {
                let el_var = format!("$m{depth}");
                let mapped =
                    self.emit_coerce_expr(JsExpr::Ident(el_var.clone()), elem, has_ctx, depth + 1);
                JsExpr::Call {
                    callee: Box::new(JsExpr::Member {
                        object: Box::new(val),
                        property: "map".to_owned(),
                    }),
                    args: vec![JsExpr::Arrow {
                        is_async: false,
                        params: vec![el_var],
                        body: vec![JsStmt::Return(Some(mapped))],
                    }],
                }
            }
            JsCoercion::Tuple(elems) => {
                let build_tuple = |this: &mut Self, tup_var: &str| {
                    let mut items = Vec::with_capacity(elems.len());
                    for (idx, c) in elems.iter().enumerate() {
                        let elem_expr = JsExpr::Index {
                            object: Box::new(JsExpr::Ident(tup_var.to_owned())),
                            index: Box::new(JsExpr::Number(idx.to_string())),
                        };
                        let coerced = this.emit_coerce_expr(elem_expr, c, has_ctx, depth + 1);
                        items.push(JsArrayElem::Expr(coerced));
                    }
                    JsExpr::Array(items)
                };
                if let JsExpr::Ident(ref name) = val {
                    build_tuple(self, name)
                } else {
                    let tup_tmp = format!("$t{depth}");
                    let arr = build_tuple(self, &tup_tmp);
                    JsExpr::Call {
                        callee: Box::new(JsExpr::Arrow {
                            is_async: false,
                            params: vec![tup_tmp],
                            body: vec![JsStmt::Return(Some(arr))],
                        }),
                        args: vec![val],
                    }
                }
            }
            JsCoercion::Variant(cases) => {
                let v_tmp = format!("$u{depth}");
                let body = if cases.len() == 1 {
                    let (tag_sym, payload_c) = &cases[0];
                    let tag = self.interner.resolve(*tag_sym).to_owned();
                    let payload_expr = JsExpr::Member {
                        object: Box::new(JsExpr::Ident(v_tmp.clone())),
                        property: "value".to_owned(),
                    };
                    let coerced =
                        self.emit_coerce_expr(payload_expr, payload_c, has_ctx, depth + 1);
                    vec![
                        JsStmt::If {
                            cond: JsExpr::Binary {
                                op: "===",
                                lhs: Box::new(JsExpr::Member {
                                    object: Box::new(JsExpr::Ident(v_tmp.clone())),
                                    property: "type".to_owned(),
                                }),
                                rhs: Box::new(JsExpr::String(tag.clone())),
                            },
                            then_body: vec![JsStmt::Return(Some(JsExpr::Object(vec![
                                JsObjProp::KeyValue("type".to_owned(), JsExpr::String(tag)),
                                JsObjProp::KeyValue("value".to_owned(), coerced),
                            ])))],
                            else_body: None,
                        },
                        JsStmt::Return(Some(JsExpr::Ident(v_tmp.clone()))),
                    ]
                } else {
                    let mut sw_cases = Vec::with_capacity(cases.len() + 1);
                    for (tag_sym, payload_c) in cases {
                        let tag = self.interner.resolve(*tag_sym).to_owned();
                        let payload_expr = JsExpr::Member {
                            object: Box::new(JsExpr::Ident(v_tmp.clone())),
                            property: "value".to_owned(),
                        };
                        let coerced =
                            self.emit_coerce_expr(payload_expr, payload_c, has_ctx, depth + 1);
                        sw_cases.push((
                            Some(JsExpr::String(tag.clone())),
                            vec![JsStmt::Return(Some(JsExpr::Object(vec![
                                JsObjProp::KeyValue("type".to_owned(), JsExpr::String(tag)),
                                JsObjProp::KeyValue("value".to_owned(), coerced),
                            ])))],
                        ));
                    }
                    sw_cases.push((
                        None,
                        vec![JsStmt::Return(Some(JsExpr::Ident(v_tmp.clone())))],
                    ));
                    vec![JsStmt::Switch {
                        discr: JsExpr::Member {
                            object: Box::new(JsExpr::Ident(v_tmp.clone())),
                            property: "type".to_owned(),
                        },
                        cases: sw_cases,
                    }]
                };
                JsExpr::Call {
                    callee: Box::new(JsExpr::Arrow {
                        is_async: false,
                        params: vec![v_tmp],
                        body,
                    }),
                    args: vec![val],
                }
            }
        }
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
            let (params, body) = self.build_extern_fn_wrapper(&plan, JsExpr::Ident(imported), 0);

            if is_root && is_dual_exported_extern(ef, self.tys) {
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
