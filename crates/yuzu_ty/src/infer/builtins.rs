//! Standard library builtin type signatures and compile-time builtin call synthesis.

use yuzu_base::{Span, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::StdBuiltinFn;

use crate::comptime_api::ComptimeValue;
use crate::reflect::eval_type_predicate;
use crate::tir::*;
use crate::ty::{EffectRow, EffectTail, TyId, TyKind, VariantRow};

use super::Checker;

impl Checker<'_> {
    pub(crate) fn std_builtin_display_name(builtin: StdBuiltinFn) -> &'static str {
        match builtin {
            StdBuiltinFn::IntDiv => "Int::div",
            StdBuiltinFn::IntRem => "Int::rem",
            StdBuiltinFn::StringLen => "String::len",
            StdBuiltinFn::StringContains => "String::contains",
            StdBuiltinFn::ArrayGet => "Array::get",
            StdBuiltinFn::ArrayLen => "Array::len",
            StdBuiltinFn::DictEmpty => "Dict::empty",
            StdBuiltinFn::DictGet => "Dict::get",
            StdBuiltinFn::DictSet => "Dict::set",
            StdBuiltinFn::AsyncAll => "Async::all",
            StdBuiltinFn::JsonDecode => "Json::decode",
            StdBuiltinFn::JsonEncode => "Json::encode",
            StdBuiltinFn::JsonGetStr => "Json::getStr",
            StdBuiltinFn::JsonParseRaw => "Json::parseRaw",
            StdBuiltinFn::JsonStringifyRaw => "Json::stringifyRaw",
            StdBuiltinFn::JsonIsSafeInt => "Json::isSafeInt",
            StdBuiltinFn::JsonDictEntries => "Json::dictEntries",
            StdBuiltinFn::JsonArrPush => "Json::arrPush",
            StdBuiltinFn::JsonDictPut => "Json::dictPut",
            StdBuiltinFn::CompileError => "Compile::error",
            StdBuiltinFn::TypeIsRecord => "Type::isRecord",
            StdBuiltinFn::TypeFields => "Type::fields",
            StdBuiltinFn::TypeIsVariant => "Type::isVariant",
            StdBuiltinFn::TypeVariants => "Type::variants",
            StdBuiltinFn::TypeIsOpaque => "Type::isOpaque",
            StdBuiltinFn::TypeIsOption => "Type::isOption",
            StdBuiltinFn::TypeInner => "Type::inner",
            StdBuiltinFn::TypeIsArray => "Type::isArray",
            StdBuiltinFn::TypeIsTuple => "Type::isTuple",
            StdBuiltinFn::TypeIsDict => "Type::isDict",
            StdBuiltinFn::TypeIsPrimitive => "Type::isPrimitive",
            StdBuiltinFn::TypeHasDecl => "Type::hasDecl",
            StdBuiltinFn::TypeCallDecl => "Type::callDecl",
        }
    }

    pub(crate) fn instantiate_std_builtin(
        &mut self,
        builtin: StdBuiltinFn,
        type_args: &[TypeArg],
        span: Span,
    ) -> TyId {
        if type_args.is_empty() {
            return self.std_builtin_ty(builtin);
        }
        let name = Self::std_builtin_display_name(builtin);
        match builtin {
            StdBuiltinFn::ArrayGet => {
                self.check_type_arg_count(type_args, name, 1, span);
                let elem = self.require_type_arg(type_args, 0, name, 1, span);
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
                self.check_type_arg_count(type_args, name, 1, span);
                let elem = self.require_type_arg(type_args, 0, name, 1, span);
                let arr = self.state.tys.alloc(TyKind::Array(elem));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr],
                    ret: self.state.tys.int,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictEmpty => {
                self.check_type_arg_count(type_args, name, 2, span);
                let k = self.require_type_arg(type_args, 0, name, 2, span);
                let v = self.require_type_arg(type_args, 1, name, 2, span);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictGet => {
                self.check_type_arg_count(type_args, name, 2, span);
                let k = self.require_type_arg(type_args, 0, name, 2, span);
                let v = self.require_type_arg(type_args, 1, name, 2, span);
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
                self.check_type_arg_count(type_args, name, 2, span);
                let k = self.require_type_arg(type_args, 0, name, 2, span);
                let v = self.require_type_arg(type_args, 1, name, 2, span);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::AsyncAll => {
                self.check_type_arg_count(type_args, name, 2, span);
                let ok = self.require_type_arg(type_args, 0, name, 2, span);
                let err = self.require_type_arg(type_args, 1, name, 2, span);
                let err_span = match type_args.get(1) {
                    Some(TypeArg::Type(t)) => self.hir.source_map.type_span(*t),
                    _ => span,
                };
                let checked_err = if self.validate_task_err_ty(err, err_span) {
                    err
                } else {
                    self.state.tys.error
                };
                let task = self.state.tys.alloc(TyKind::Task {
                    ok,
                    err: checked_err,
                });
                let arr_tasks = self.state.tys.alloc(TyKind::Array(task));
                let arr_ok = self.state.tys.alloc(TyKind::Array(ok));
                let ret = self.state.tys.alloc(TyKind::Task {
                    ok: arr_ok,
                    err: checked_err,
                });
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr_tasks],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonDictEntries => {
                self.check_type_arg_count(type_args, name, 1, span);
                let v = self.require_type_arg(type_args, 0, name, 1, span);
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
                self.check_type_arg_count(type_args, name, 1, span);
                let t = self.require_type_arg(type_args, 0, name, 1, span);
                let arr = self.state.tys.alloc(TyKind::Array(t));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr, t],
                    ret: self.state.tys.unit,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::JsonDictPut => {
                self.check_type_arg_count(type_args, name, 2, span);
                let k = self.require_type_arg(type_args, 0, name, 2, span);
                let v = self.require_type_arg(type_args, 1, name, 2, span);
                let dict = self.state.tys.alloc(TyKind::Dict(k, v));
                self.state.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: self.state.tys.unit,
                    effects: EffectRow::pure(),
                })
            }
            _ => {
                self.check_type_arg_count(type_args, name, 0, span);
                self.std_builtin_ty(builtin)
            }
        }
    }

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
                    // Inside a `comptime fn` definition, preserve the checked call in TIR so CTFE
                    // triggers `E0502` only when this branch actually executes.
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
                        return TirExpr {
                            ty: self.state.tys.never,
                            span,
                            kind: TirExprKind::Error,
                        };
                    }
                    let msg_expr = self.check_expr(args[0], self.state.tys.string);
                    let builtin_ty = self.std_builtin_ty(StdBuiltinFn::CompileError);
                    let b = TirBuilder::new(span);
                    return b.call_pure(
                        self.state.tys.never,
                        b.builtin(builtin_ty, StdBuiltinFn::CompileError),
                        vec![msg_expr],
                    );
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
                let Some(tir_arg0) = self.check_pure_comptime_expr(
                    arg0,
                    self.state.tys.string,
                    "`Compile::error` message",
                ) else {
                    return TirExpr {
                        ty: self.state.tys.never,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let msg = match self.eval_comptime_tir(&tir_arg0, span) {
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
                let Some(target_ty) = self.eval_comptime_type_arg(args[0], span) else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let Some(tir_name) = self.check_pure_comptime_expr(
                    args[1],
                    self.state.tys.string,
                    "`Type::callDecl` declaration name",
                ) else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let Some(ComptimeValue::String(decl_name)) =
                    self.eval_comptime_tir(&tir_name, span)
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
                let Some(decl_def_id) = self.resolve_type_decl(target_ty, &decl_name, span, true)
                else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let forwarded_args = &args[2..];
                if self.body.in_comptime_fn_def {
                    self.ensure_def_tir_checked(decl_def_id);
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
                if b == StdBuiltinFn::TypeHasDecl {
                    let Some(target_ty) = self.eval_comptime_type_arg(args[0], span) else {
                        return TirExpr {
                            ty: self.state.tys.error,
                            span,
                            kind: TirExprKind::Error,
                        };
                    };
                    let Some(tir_name) = self.check_pure_comptime_expr(
                        args[1],
                        self.state.tys.string,
                        "`Type::hasDecl` declaration name",
                    ) else {
                        return TirExpr {
                            ty: self.state.tys.error,
                            span,
                            kind: TirExprKind::Error,
                        };
                    };
                    let Some(ComptimeValue::String(decl_name)) =
                        self.eval_comptime_tir(&tir_name, span)
                    else {
                        return TirExpr {
                            ty: self.state.tys.error,
                            span,
                            kind: TirExprKind::Error,
                        };
                    };
                    let found = self
                        .resolve_type_decl(target_ty, &decl_name, span, false)
                        .is_some();
                    return TirExpr {
                        ty: self.state.tys.bool,
                        span,
                        kind: TirExprKind::Literal(Literal::Bool(found)),
                    };
                }
                let Some(target_ty) = self.eval_comptime_type_arg(args[0], span) else {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                if let Some(pred) =
                    eval_type_predicate(&mut self.state.tys, self.interner, b, target_ty)
                {
                    return TirExpr {
                        ty: self.state.tys.bool,
                        span,
                        kind: TirExprKind::Literal(Literal::Bool(pred)),
                    };
                }
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "compile-time builtin cannot be evaluated here",
                    )
                    .with_primary_label(span, "unsupported compile-time builtin"),
                );
                TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                }
            }
        }
    }
}
