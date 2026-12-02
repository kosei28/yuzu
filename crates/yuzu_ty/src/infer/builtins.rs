//! Standard library builtin type signatures and compile-time builtin call synthesis.

use yuzu_base::{Span, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::StdBuiltinFn;

use crate::comptime_api::ComptimeValue;
use crate::tir::*;
use crate::ty::{EffectRow, EffectTail, TyId, TyKind, VariantRow};

use super::Checker;

impl Checker<'_> {
    pub(crate) fn std_builtin_ty(&mut self, builtin: StdBuiltinFn) -> TyId {
        match builtin {
            StdBuiltinFn::IntDiv | StdBuiltinFn::IntRem => {
                let ret = self.state.tys.option_of(self.state.tys.int, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![self.state.tys.int, self.state.tys.int],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::StringLen => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.string],
                ret: self.state.tys.int,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::StringContains => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.string, self.state.tys.string],
                ret: self.state.tys.bool,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::ArrayGet => {
                let elem = self.unify.fresh_var(&mut self.state.tys);
                let arr = self.state.tys.alloc(TyKind::Array(elem));
                let ret = self.state.tys.option_of(elem, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr, self.state.tys.int],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::ArrayLen => {
                let elem = self.unify.fresh_var(&mut self.state.tys);
                let arr = self.state.tys.alloc(TyKind::Array(elem));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr],
                    ret: self.state.tys.int,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictEmpty => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictGet => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                let ret = self.state.tys.option_of(v, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictSet => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::AsyncAll => {
                let ok = self.unify.fresh_var(&mut self.state.tys);
                let err = self.unify.fresh_var(&mut self.state.tys);
                let task = self.state.tys.alloc(TyKind::Task { ok, err });
                let arr_tasks = self.state.tys.alloc(TyKind::Array(task));
                let arr_ok = self.state.tys.alloc(TyKind::Array(ok));
                let ret = self.state.tys.alloc(TyKind::Task { ok: arr_ok, err });
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr_tasks],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonGetStr => {
                let jv = self.state.tys.json_value_ty(self.interner);
                let ret = self
                    .state
                    .tys
                    .option_of(self.state.tys.string, self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![jv, self.state.tys.string],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonParseRaw => {
                let jv = self.state.tys.json_value_ty(self.interner);
                let inv_sym = self.interner.intern("InvalidJson");
                let mut cases = fx_index_map();
                cases.insert(inv_sym, None);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![self.state.tys.string],
                    ret: jv,
                    effects: EffectRow::new(
                        None,
                        Some(VariantRow::closed(cases)),
                        EffectTail::Closed,
                    ),
                })
            }
            StdBuiltinFn::JsonStringifyRaw => {
                let jv = self.state.tys.json_value_ty(self.interner);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![jv],
                    ret: self.state.tys.string,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonIsSafeInt => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.float],
                ret: self.state.tys.bool,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::JsonDictEntries => {
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(self.state.tys.string, v));
                let pair = self
                    .state
                    .tys
                    .alloc(TyKind::Tuple(vec![self.state.tys.string, v]));
                let ret = self.state.tys.alloc(TyKind::Array(pair));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonArrPush => {
                let t = self.unify.fresh_var(&mut self.state.tys);
                let arr = self.state.tys.alloc(TyKind::Array(t));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr, t],
                    ret: self.state.tys.unit,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonDictPut => {
                let k = self.unify.fresh_var(&mut self.state.tys);
                let v = self.unify.fresh_var(&mut self.state.tys);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: self.state.tys.unit,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::CompileError => self.state.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.state.tys.string],
                ret: self.state.tys.never,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::JsonDecode
            | StdBuiltinFn::JsonEncode
            | StdBuiltinFn::TypeIsRecord
            | StdBuiltinFn::TypeFields
            | StdBuiltinFn::TypeIsVariant
            | StdBuiltinFn::TypeVariants
            | StdBuiltinFn::TypeIsOpaque
            | StdBuiltinFn::TypeIsOption
            | StdBuiltinFn::TypeInner
            | StdBuiltinFn::TypeIsArray
            | StdBuiltinFn::TypeIsTuple
            | StdBuiltinFn::TypeIsDict
            | StdBuiltinFn::TypeIsPrimitive
            | StdBuiltinFn::TypeHasDecl
            | StdBuiltinFn::TypeCallDecl => self.state.tys.error,
        }
    }

    #[inline(never)]
    pub(super) fn synth_comptime_builtin_call(
        &mut self,
        expr_id: ExprId,
        builtin: StdBuiltinFn,
        args: &[ExprId],
        span: Span,
    ) -> TirExpr {
        match builtin {
            StdBuiltinFn::CompileError => {
                if self.body.in_comptime_fn_def {
                    // Inside a `comptime fn` definition, statically typecheck the message
                    // argument without triggering `E0502` until the function is invoked.
                    if args.len() != 1 {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0301,
                                format!(
                                    "`Compile::error` expects 1 argument, found {}",
                                    args.len()
                                ),
                            )
                            .with_primary_label(span, "argument count mismatch"),
                        );
                    } else {
                        let _ = self.check_expr(args[0], self.state.tys.string);
                    }
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if args.len() != 1 {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!("`Compile::error` expects 1 argument, found {}", args.len()),
                        )
                        .with_primary_label(span, "argument count mismatch"),
                    );
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let arg0 = args[0];
                if self
                    .check_pure_comptime_expr(
                        arg0,
                        self.state.tys.string,
                        "`Compile::error` message",
                    )
                    .is_none()
                {
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let msg = match self.eval_comptime_expr(arg0, span) {
                    Some(ComptimeValue::String(s)) => s,
                    Some(_) => "compile error (non-string message)".to_owned(),
                    None => {
                        return TirExpr {
                            ty: self.state.tys.never,
                            span,
                            kind: TirExprKind::Error,
                        };
                    }
                };
                self.state.diagnostics.push(
                    Diagnostic::error(ErrorCode::E0502, msg)
                        .with_primary_label(span, "`Compile::error` triggered here"),
                );
                TirExpr {
                    ty: self.state.tys.never,
                    span,
                    kind: TirExprKind::Error,
                }
            }
            StdBuiltinFn::TypeCallDecl => {
                if args.len() < 2 {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            "`Type::callDecl` expects at least 2 arguments: (type, declName, ...args)",
                        )
                        .with_primary_label(span, "missing arguments"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if !self.validate_comptime_type_arg(args[0], span) {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(ComptimeValue::TypeVal(target_ty)) =
                    self.eval_comptime_expr(args[0], span)
                else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0510,
                            "`Type::callDecl` first argument must be a compile-time `type`",
                        )
                        .with_primary_label(span, "expected compile-time type"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                if self
                    .check_pure_comptime_expr(
                        args[1],
                        self.state.tys.string,
                        "`Type::callDecl` declaration name",
                    )
                    .is_none()
                {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(ComptimeValue::String(decl_name)) = self.eval_comptime_expr(args[1], span)
                else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0511,
                            "`Type::callDecl` second argument must be a compile-time `String`",
                        )
                        .with_primary_label(span, "expected compile-time declaration name"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let resolved_decl = self.with_comptime(|comptime, host| {
                    comptime.resolve_type_decl(host, target_ty, &decl_name, span, true)
                });
                let Some(decl_def_id) = resolved_decl else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let forwarded_args = &args[2..];
                if self.body.in_comptime_fn_def {
                    self.ensure_ctfe_deps_checked_for_def(decl_def_id);
                }
                if !self.body.in_comptime_fn_def && self.state.comptime_fns.contains(&decl_def_id) {
                    return self.eval_comptime_fn_call(
                        decl_def_id,
                        expr_id,
                        &[],
                        forwarded_args,
                        span,
                    );
                }
                if self.state.comptime_type_fns.contains_key(&decl_def_id) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0511,
                            "`Type::callDecl` cannot invoke a `fn<comptime T: type>` template directly",
                        )
                        .with_primary_label(
                            span,
                            "comptime-type template not callable via `Type::callDecl`",
                        ),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let ty = self.instantiate_fn(decl_def_id, None, span);
                let callee_expr = TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::DefRef(decl_def_id),
                };
                self.finish_call_expr(callee_expr, forwarded_args, span)
            }
            b => {
                let expected_arity = match b {
                    StdBuiltinFn::TypeHasDecl => 2,
                    StdBuiltinFn::TypeIsRecord
                    | StdBuiltinFn::TypeFields
                    | StdBuiltinFn::TypeIsVariant
                    | StdBuiltinFn::TypeVariants
                    | StdBuiltinFn::TypeIsOpaque
                    | StdBuiltinFn::TypeIsOption
                    | StdBuiltinFn::TypeInner
                    | StdBuiltinFn::TypeIsArray
                    | StdBuiltinFn::TypeIsTuple
                    | StdBuiltinFn::TypeIsDict
                    | StdBuiltinFn::TypeIsPrimitive => 1,
                    _ => args.len(),
                };
                if args.len() != expected_arity {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!(
                                "expected {expected_arity} argument(s), found {}",
                                args.len()
                            ),
                        )
                        .with_primary_label(span, "argument count mismatch"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if matches!(
                    b,
                    StdBuiltinFn::TypeInner | StdBuiltinFn::TypeFields | StdBuiltinFn::TypeVariants
                ) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "compile-time reflection metadata or `type` builtin cannot be used as a runtime value",
                        )
                        .with_primary_label(span, "comptime-only reflection builtin"),
                    );
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if matches!(
                    b,
                    StdBuiltinFn::TypeIsRecord
                        | StdBuiltinFn::TypeIsVariant
                        | StdBuiltinFn::TypeIsOpaque
                        | StdBuiltinFn::TypeIsOption
                        | StdBuiltinFn::TypeIsArray
                        | StdBuiltinFn::TypeIsTuple
                        | StdBuiltinFn::TypeIsDict
                        | StdBuiltinFn::TypeIsPrimitive
                        | StdBuiltinFn::TypeHasDecl
                ) && !self.validate_comptime_type_arg(args[0], span)
                {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                if b == StdBuiltinFn::TypeHasDecl
                    && self
                        .check_pure_comptime_expr(
                            args[1],
                            self.state.tys.string,
                            "`Type::hasDecl` declaration name",
                        )
                        .is_none()
                {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(val) = self.eval_comptime_expr(expr_id, span) else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let ty = self.comptime_value_ty(&val);
                self.comptime_value_to_tir(val, ty, span)
            }
        }
    }
}
