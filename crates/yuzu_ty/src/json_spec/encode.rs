//! `Json::encode<T>` specialization and TIR body synthesis.

use yuzu_base::Span;
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::{Literal, Visibility};
use yuzu_resolve::{LocalId, ScopeOwner, StdBuiltinFn};

use crate::comptime_api::{SpecializeKey, SpecializeReserve, SpecializedFnInfo};
use crate::infer::Checker;
use crate::tir::{TirBuilder, TirExpr, TirExprKind, TirFn, TirMatchArm, TirPat, TirStmt};
use crate::ty::{EffectAbi, EffectRow, EffectTail, JSON_VALUE_DEF_ID, RowTail, TyId, TyKind};

impl Checker<'_> {
    pub(crate) fn check_json_encode_call(
        &mut self,
        type_args: &[yuzu_hir::TypeArg],
        args: &[yuzu_hir::ExprId],
        span: Span,
    ) -> TirExpr {
        if args.len() != 1 {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!("`Json::encode` expects 1 argument, found {}", args.len()),
                )
                .with_primary_label(span, "argument count mismatch"),
            );
            return TirExpr {
                ty: self.state.tys.string,
                span,
                kind: TirExprKind::Error,
            };
        }
        let (target_ty, val_expr) = if type_args.is_empty() {
            let ve = self.synth_expr(args[0]);
            let t = self.unify.normalize(&mut self.state.tys, ve.ty);
            (t, ve)
        } else {
            if !self.check_type_arg_count(type_args, "Json::encode", 1, span) {
                return TirExpr {
                    ty: self.state.tys.string,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            let t = self.require_type_arg(type_args, 0, "Json::encode", 1, span);
            let ve = self.check_expr(args[0], t);
            let tn = self.unify.normalize(&mut self.state.tys, t);
            (tn, ve)
        };

        if !self.is_concrete_ty(target_ty) {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "`Json::encode<T>` requires a concrete type `T` at compile time",
                )
                .with_primary_label(span, "unresolved type in `Json::encode`"),
            );
            return TirExpr {
                ty: self.state.tys.string,
                span,
                kind: TirExprKind::Error,
            };
        }

        let Some(entry_info) = self.specialize_json_encode_entry(target_ty, span) else {
            return TirExpr {
                ty: self.state.tys.string,
                span,
                kind: TirExprKind::Error,
            };
        };

        self.merge_effect_row_into_ambient(&entry_info.effects, true, true, span);

        let fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async: false,
            params: entry_info.params,
            ret: entry_info.ret,
            effects: entry_info.effects,
        });
        TirExpr {
            ty: self.state.tys.string,
            span,
            kind: TirExprKind::Call {
                callee: Box::new(TirExpr {
                    ty: fn_ty,
                    span,
                    kind: TirExprKind::DefRef(entry_info.spec_def_id),
                }),
                callee_abi: entry_info.abi,
                is_async_call: false,
                immediate_await: false,
                args: vec![val_expr],
            },
        }
    }

    fn specialize_json_encode_entry(
        &mut self,
        target_ty: TyId,
        span: Span,
    ) -> Option<SpecializedFnInfo> {
        let canon = self.require_exact_canon_ty(target_ty, span)?;
        let key = SpecializeKey::JsonEncodeEntry(
            self.output_file,
            self.sorted_transparent_scopes(),
            canon,
        );
        let reserved = self.with_comptime(|comptime, host| {
            comptime.reserve_specialization(host, key.clone(), span)
        });
        match reserved {
            SpecializeReserve::Hit(hit) => return Some(hit),
            SpecializeReserve::LimitExceeded => return None,
            SpecializeReserve::Reserved => {}
        }

        self.push_scc_frame();
        if !self.enter_specialization(span) {
            self.pop_and_finalize_scc_frame(span);
            return None;
        }
        let Some(worker) = self.specialize_json_encode_value(target_ty, span) else {
            self.exit_specialization();
            self.pop_and_finalize_scc_frame(span);
            return None;
        };
        let spec_def_id = self.alloc_spec_def_id();
        let fn_name = self
            .interner
            .intern(&format!("$yuzu_json_encode_{}", spec_def_id.0));
        let val_lid = self.alloc_synth_local(target_ty);
        let val_sym = self.interner.intern("val");

        let encoded_val = self.call_specialized(&worker, val_lid, target_ty, span);
        let body = self.synth_std_call(
            StdBuiltinFn::JsonStringifyRaw,
            vec![encoded_val],
            self.state.tys.string,
            span,
        );
        let info = SpecializedFnInfo {
            spec_def_id,
            name: fn_name,
            params: vec![target_ty],
            ret: self.state.tys.string,
            effects: worker.effects.clone(),
            abi: worker.abi,
            in_progress: false,
            has_explicit_effects: false,
        };
        let fn_idx = self.spec.specialized_fns.len();
        let spec_scopes: Vec<ScopeOwner> = self.body.transparent_scopes.iter().copied().collect();
        self.spec.specialized_fns.push(TirFn {
            def_id: spec_def_id,
            name: fn_name,
            visibility: Visibility::Private,
            is_async: false,
            abi: worker.abi,
            params: vec![(val_lid, val_sym, target_ty)],
            ret_ty: self.state.tys.string,
            body,
            transparent_scopes: spec_scopes,
        });
        self.comptime
            .record_specialization(key.clone(), info.clone());
        self.record_completed_in_scc(key.clone(), spec_def_id, fn_idx);
        self.exit_specialization();
        self.pop_and_finalize_scc_frame(span);
        Some(self.comptime.get_specialization(&key).unwrap_or(info))
    }

    fn specialize_json_encode_value(
        &mut self,
        target_ty: TyId,
        span: Span,
    ) -> Option<SpecializedFnInfo> {
        let target_ty = self.unify.normalize(&mut self.state.tys, target_ty);
        let canon = self.require_exact_canon_ty(target_ty, span)?;
        let key = SpecializeKey::JsonEncodeValue(
            self.output_file,
            self.sorted_transparent_scopes(),
            canon,
        );
        let reserved = self.with_comptime(|comptime, host| {
            comptime.reserve_specialization(host, key.clone(), span)
        });
        match reserved {
            SpecializeReserve::Hit(hit) => return Some(hit),
            SpecializeReserve::LimitExceeded => return None,
            SpecializeReserve::Reserved => {}
        }

        if !self.enter_specialization(span) {
            return None;
        }
        let json_val_ty = self.state.tys.json_value_ty(self.interner);
        let spec_def_id = self.alloc_spec_def_id();
        let fn_name = self
            .interner
            .intern(&format!("$yuzu_json_enc_val_{}", spec_def_id.0));

        let stub = SpecializedFnInfo {
            spec_def_id,
            name: fn_name,
            params: vec![target_ty],
            ret: json_val_ty,
            effects: EffectRow::pure(),
            abi: EffectAbi::Pure,
            in_progress: true,
            has_explicit_effects: false,
        };
        self.comptime.record_specialization(key.clone(), stub);

        let val_lid = self.alloc_synth_local(target_ty);
        let val_sym = self.interner.intern("val");
        let mut acc_effects = EffectRow::pure();

        let Some(body) = self.build_encode_value_body(target_ty, val_lid, span, &mut acc_effects)
        else {
            self.comptime.remove_specialization(&key);
            self.exit_specialization();
            self.finalize_scc_if_root(span);
            return None;
        };
        let abi = acc_effects.abi();
        let final_info = SpecializedFnInfo {
            spec_def_id,
            name: fn_name,
            params: vec![target_ty],
            ret: json_val_ty,
            effects: acc_effects,
            abi,
            in_progress: false,
            has_explicit_effects: false,
        };
        let fn_idx = self.spec.specialized_fns.len();
        let spec_scopes: Vec<ScopeOwner> = self.body.transparent_scopes.iter().copied().collect();
        self.spec.specialized_fns.push(TirFn {
            def_id: spec_def_id,
            name: fn_name,
            visibility: Visibility::Private,
            is_async: false,
            abi,
            params: vec![(val_lid, val_sym, target_ty)],
            ret_ty: json_val_ty,
            body,
            transparent_scopes: spec_scopes,
        });
        self.comptime
            .record_specialization(key.clone(), final_info.clone());
        self.record_completed_in_scc(key.clone(), spec_def_id, fn_idx);
        self.exit_specialization();
        self.finalize_scc_if_root(span);
        Some(self.comptime.get_specialization(&key).unwrap_or(final_info))
    }

    fn build_encode_value_body(
        &mut self,
        target_ty: TyId,
        val_lid: LocalId,
        span: Span,
        acc_effects: &mut EffectRow,
    ) -> Option<TirExpr> {
        let json_val_ty = self.state.tys.json_value_ty(self.interner);
        let val_expr = TirExpr {
            ty: target_ty,
            span,
            kind: TirExprKind::Local(val_lid),
        };

        if matches!(
            self.state.tys.get(target_ty),
            TyKind::Alias { def_id, .. } if *def_id == JSON_VALUE_DEF_ID
        ) {
            return Some(val_expr);
        }

        if let TyKind::Alias { def_id, args } = self.state.tys.get(target_ty).clone()
            && let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned()
        {
            let expanded = self
                .state
                .tys
                .substitute(info.target, &info.type_params, &args);
            return self.build_encode_value_body(expanded, val_lid, span, acc_effects);
        }

        if let TyKind::Opaque { def_id, .. } = self.state.tys.get(target_ty).clone() {
            let to_json_def = self.with_comptime(|comptime, host| {
                comptime.resolve_type_decl(host, target_ty, "toJson", span, false)
            });
            let Some(to_json_id) = to_json_def else {
                let oname = self
                    .state
                    .tys
                    .opaque_defs
                    .get(&def_id)
                    .map(|i| self.interner.resolve(i.name).to_owned())
                    .unwrap_or_else(|| "Opaque".to_owned());
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        format!(
                            "opaque type `{oname}` does not define `pub fn toJson(v: {oname}) -> Json::Value`"
                        ),
                    )
                    .with_primary_label(span, "missing `toJson` for opaque type"),
                );
                return None;
            };
            if self.state.comptime_fns.contains(&to_json_id)
                || self.state.comptime_type_fns.contains_key(&to_json_id)
            {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        "`toJson` must be a runtime `pub fn`, not a `comptime` function",
                    )
                    .with_primary_label(
                        span,
                        "erased `comptime` function cannot be used as `toJson`",
                    ),
                );
                return None;
            }
            let fn_ty = self.instantiate_fn(to_json_id, None, span);
            let (abi, eff) = match self.state.tys.get(fn_ty).clone() {
                TyKind::Fn {
                    is_async: false,
                    params,
                    ret,
                    effects,
                } if params.len() == 1 => {
                    // Enforce nominal opaque identity: `toJson` must accept `target_ty`
                    // itself, never a distinct opaque sharing the same underlying representation.
                    self.with_cleared_transparent_scopes(|this| {
                        this.unify(params[0], target_ty, span);
                        this.unify(json_val_ty, ret, span);
                    });
                    let norm_eff = self.unify.normalize_effect_row(&effects);
                    let has_open_tail = norm_eff.tail != EffectTail::Closed
                        || norm_eff.ask.as_ref().is_some_and(|r| {
                            self.unify.normalize_record_row(r).tail != RowTail::Closed
                        })
                        || norm_eff.throw.as_ref().is_some_and(|v| {
                            self.unify.normalize_variant_row(v).tail != RowTail::Closed
                        });
                    if has_open_tail || !self.is_concrete_ty(fn_ty) {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0502,
                                "`toJson` cannot have unconstrained generic parameters or open effect/row tails",
                            )
                            .with_primary_label(span, "non-concrete signature/effects on `toJson`"),
                        );
                        return None;
                    }
                    let abi = self
                        .state
                        .fn_schemes
                        .get(&to_json_id)
                        .map_or_else(|| norm_eff.abi(), |s| s.runtime_abi.abi);
                    (abi, norm_eff)
                }
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`toJson` must have signature `(T) -> Json::Value`",
                        )
                        .with_primary_label(span, "invalid `toJson` signature"),
                    );
                    return None;
                }
            };
            self.merge_into_effect_row(acc_effects, &eff, span);
            return Some(TirExpr {
                ty: json_val_ty,
                span,
                kind: TirExprKind::Call {
                    callee: Box::new(TirExpr {
                        ty: fn_ty,
                        span,
                        kind: TirExprKind::DefRef(to_json_id),
                    }),
                    callee_abi: abi,
                    is_async_call: false,
                    immediate_await: false,
                    args: vec![val_expr],
                },
            });
        }

        if let Some(inner_ty) = self.extract_option_inner(target_ty) {
            let iw = self.specialize_json_encode_value(inner_ty, span)?;
            self.merge_into_effect_row(acc_effects, &iw.effects, span);
            let some_sym = self.interner.intern("Some");
            let none_sym = self.interner.intern("None");
            let null_sym = self.interner.intern("Null");
            let inner_lid = self.alloc_synth_local(inner_ty);
            let inner_sym = self.interner.intern("inner");
            let enc_inner = self.call_specialized(&iw, inner_lid, inner_ty, span);
            return Some(TirExpr {
                ty: json_val_ty,
                span,
                kind: TirExprKind::Match {
                    scrutinee: Box::new(val_expr),
                    scrutinee_ty: target_ty,
                    arms: vec![
                        TirMatchArm {
                            pat: TirPat::Variant {
                                tag: none_sym,
                                payload: None,
                            },
                            guard: None,
                            body: TirExpr {
                                ty: json_val_ty,
                                span,
                                kind: TirExprKind::Variant {
                                    tag: null_sym,
                                    payload: None,
                                },
                            },
                            span,
                        },
                        TirMatchArm {
                            pat: TirPat::Variant {
                                tag: some_sym,
                                payload: Some(Box::new(TirPat::Ident(inner_lid, inner_sym))),
                            },
                            guard: None,
                            body: enc_inner,
                            span,
                        },
                    ],
                },
            });
        }

        match self.state.tys.get(target_ty).clone() {
            TyKind::Bool => {
                let tag = self.interner.intern("Bool");
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Variant {
                        tag,
                        payload: Some(Box::new(val_expr)),
                    },
                })
            }
            TyKind::Int | TyKind::Float => {
                let tag = self.interner.intern("Num");
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Variant {
                        tag,
                        payload: Some(Box::new(val_expr)),
                    },
                })
            }
            TyKind::String => {
                let tag = self.interner.intern("Str");
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Variant {
                        tag,
                        payload: Some(Box::new(val_expr)),
                    },
                })
            }
            TyKind::Array(elem_ty) => {
                let ew = self.specialize_json_encode_value(elem_ty, span)?;
                self.merge_into_effect_row(acc_effects, &ew.effects, span);
                let arr_json_ty = self.state.tys.alloc(TyKind::Array(json_val_ty));
                let out_lid = self.alloc_synth_local(arr_json_ty);
                let out_sym = self.interner.intern("out");
                let x_lid = self.alloc_synth_local(elem_ty);
                let x_sym = self.interner.intern("x");
                let arr_tag = self.interner.intern("Arr");

                let enc_x = self.call_specialized(&ew, x_lid, elem_ty, span);
                let push_call = self.synth_std_call(
                    StdBuiltinFn::JsonArrPush,
                    vec![
                        TirExpr {
                            ty: arr_json_ty,
                            span,
                            kind: TirExprKind::Local(out_lid),
                        },
                        enc_x,
                    ],
                    self.state.tys.unit,
                    span,
                );
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![
                            TirStmt::Let {
                                is_mut: false,
                                pat: TirPat::Ident(out_lid, out_sym),
                                value: TirExpr {
                                    ty: arr_json_ty,
                                    span,
                                    kind: TirExprKind::Array(Vec::new()),
                                },
                            },
                            TirStmt::For {
                                pat: TirPat::Ident(x_lid, x_sym),
                                iter: val_expr,
                                body: TirExpr {
                                    ty: self.state.tys.unit,
                                    span,
                                    kind: TirExprKind::Block {
                                        stmts: vec![TirStmt::Expr(push_call)],
                                        tail: None,
                                    },
                                },
                            },
                        ],
                        tail: Some(Box::new(TirExpr {
                            ty: json_val_ty,
                            span,
                            kind: TirExprKind::Variant {
                                tag: arr_tag,
                                payload: Some(Box::new(TirExpr {
                                    ty: arr_json_ty,
                                    span,
                                    kind: TirExprKind::Local(out_lid),
                                })),
                            },
                        })),
                    },
                })
            }
            TyKind::Tuple(elems) => {
                let arr_json_ty = self.state.tys.alloc(TyKind::Array(json_val_ty));
                let arr_tag = self.interner.intern("Arr");
                let mut pats = Vec::with_capacity(elems.len());
                let mut encs = Vec::with_capacity(elems.len());
                for (i, &et) in elems.iter().enumerate() {
                    let ew = self.specialize_json_encode_value(et, span)?;
                    self.merge_into_effect_row(acc_effects, &ew.effects, span);
                    let lid = self.alloc_synth_local(et);
                    let sym = self.interner.intern(&format!("t{i}"));
                    pats.push(TirPat::Ident(lid, sym));
                    encs.push(self.call_specialized(&ew, lid, et, span));
                }
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![TirStmt::Let {
                            is_mut: false,
                            pat: TirPat::Tuple(pats),
                            value: val_expr,
                        }],
                        tail: Some(Box::new(TirExpr {
                            ty: json_val_ty,
                            span,
                            kind: TirExprKind::Variant {
                                tag: arr_tag,
                                payload: Some(Box::new(TirExpr {
                                    ty: arr_json_ty,
                                    span,
                                    kind: TirExprKind::Array(encs),
                                })),
                            },
                        })),
                    },
                })
            }
            TyKind::Dict(k_ty, v_ty) => {
                if !matches!(self.state.tys.get(k_ty), TyKind::String) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`Json::encode` only supports `Dict<String, V>`",
                        )
                        .with_primary_label(span, "non-String Dict key"),
                    );
                    return None;
                }
                let vw = self.specialize_json_encode_value(v_ty, span)?;
                self.merge_into_effect_row(acc_effects, &vw.effects, span);
                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let out_lid = self.alloc_synth_local(obj_map_ty);
                let out_sym = self.interner.intern("out");
                let pair_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Tuple(vec![self.state.tys.string, v_ty]));
                let entries_ty = self.state.tys.alloc(TyKind::Array(pair_ty));
                let k_lid = self.alloc_synth_local(self.state.tys.string);
                let k_sym = self.interner.intern("k");
                let fv_lid = self.alloc_synth_local(v_ty);
                let fv_sym = self.interner.intern("fv");
                let obj_tag = self.interner.intern("Obj");

                let entries_call = self.synth_std_call(
                    StdBuiltinFn::JsonDictEntries,
                    vec![val_expr],
                    entries_ty,
                    span,
                );
                let empty_call =
                    self.synth_std_call(StdBuiltinFn::DictEmpty, vec![], obj_map_ty, span);
                let enc_fv = self.call_specialized(&vw, fv_lid, v_ty, span);
                let put_call = self.synth_std_call(
                    StdBuiltinFn::JsonDictPut,
                    vec![
                        TirExpr {
                            ty: obj_map_ty,
                            span,
                            kind: TirExprKind::Local(out_lid),
                        },
                        TirExpr {
                            ty: self.state.tys.string,
                            span,
                            kind: TirExprKind::Local(k_lid),
                        },
                        enc_fv,
                    ],
                    self.state.tys.unit,
                    span,
                );
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![
                            TirStmt::Let {
                                is_mut: false,
                                pat: TirPat::Ident(out_lid, out_sym),
                                value: empty_call,
                            },
                            TirStmt::For {
                                pat: TirPat::Tuple(vec![
                                    TirPat::Ident(k_lid, k_sym),
                                    TirPat::Ident(fv_lid, fv_sym),
                                ]),
                                iter: entries_call,
                                body: TirExpr {
                                    ty: self.state.tys.unit,
                                    span,
                                    kind: TirExprKind::Block {
                                        stmts: vec![TirStmt::Expr(put_call)],
                                        tail: None,
                                    },
                                },
                            },
                        ],
                        tail: Some(Box::new(TirExpr {
                            ty: json_val_ty,
                            span,
                            kind: TirExprKind::Variant {
                                tag: obj_tag,
                                payload: Some(Box::new(TirExpr {
                                    ty: obj_map_ty,
                                    span,
                                    kind: TirExprKind::Local(out_lid),
                                })),
                            },
                        })),
                    },
                })
            }
            TyKind::Record(row) => {
                if row.tail != RowTail::Closed {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`Json::encode` requires a closed record type",
                        )
                        .with_primary_label(span, "open record type cannot be JSON-encoded"),
                    );
                    return None;
                }
                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let m_lid = self.alloc_synth_local(obj_map_ty);
                let m_sym = self.interner.intern("m");
                let obj_tag = self.interner.intern("Obj");
                let empty_call =
                    self.synth_std_call(StdBuiltinFn::DictEmpty, vec![], obj_map_ty, span);

                let mut stmts = vec![TirStmt::Let {
                    is_mut: false,
                    pat: TirPat::Ident(m_lid, m_sym),
                    value: empty_call,
                }];
                for (fname_sym, fty) in row.fields {
                    let fname_str = self.interner.resolve(fname_sym).to_owned();
                    let fw = self.specialize_json_encode_value(fty, span)?;
                    self.merge_into_effect_row(acc_effects, &fw.effects, span);
                    let f_lid = self.alloc_synth_local(fty);
                    stmts.push(TirStmt::Let {
                        is_mut: false,
                        pat: TirPat::Ident(f_lid, fname_sym),
                        value: TirExpr {
                            ty: fty,
                            span,
                            kind: TirExprKind::Field {
                                base: Box::new(TirExpr {
                                    ty: target_ty,
                                    span,
                                    kind: TirExprKind::Local(val_lid),
                                }),
                                field: fname_sym,
                            },
                        },
                    });
                    let enc_f = self.call_specialized(&fw, f_lid, fty, span);
                    let put_call = self.synth_std_call(
                        StdBuiltinFn::JsonDictPut,
                        vec![
                            TirExpr {
                                ty: obj_map_ty,
                                span,
                                kind: TirExprKind::Local(m_lid),
                            },
                            TirExpr {
                                ty: self.state.tys.string,
                                span,
                                kind: TirExprKind::Literal(Literal::String(fname_str)),
                            },
                            enc_f,
                        ],
                        self.state.tys.unit,
                        span,
                    );
                    stmts.push(TirStmt::Expr(put_call));
                }
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts,
                        tail: Some(Box::new(TirExpr {
                            ty: json_val_ty,
                            span,
                            kind: TirExprKind::Variant {
                                tag: obj_tag,
                                payload: Some(Box::new(TirExpr {
                                    ty: obj_map_ty,
                                    span,
                                    kind: TirExprKind::Local(m_lid),
                                })),
                            },
                        })),
                    },
                })
            }
            TyKind::Variant(row) => {
                if row.tail != RowTail::Closed {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`Json::encode` requires a closed variant type",
                        )
                        .with_primary_label(span, "open variant type cannot be JSON-encoded"),
                    );
                    return None;
                }
                let b = TirBuilder::new(span);
                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let obj_tag = self.interner.intern("Obj");
                let str_tag = self.interner.intern("Str");
                let m_sym = self.interner.intern("m");
                let mut arms = Vec::with_capacity(row.cases.len());

                for (tag_sym, payload_opt) in row.cases {
                    let tag_str = self.interner.resolve(tag_sym).to_owned();
                    let m_lid = self.alloc_synth_local(obj_map_ty);
                    let empty_call =
                        self.synth_std_call(StdBuiltinFn::DictEmpty, vec![], obj_map_ty, span);
                    let put_type = self.synth_std_call(
                        StdBuiltinFn::JsonDictPut,
                        vec![
                            b.local(obj_map_ty, m_lid),
                            b.str_lit(self.state.tys.string, "type"),
                            b.variant(
                                json_val_ty,
                                str_tag,
                                Some(b.str_lit(self.state.tys.string, tag_str)),
                            ),
                        ],
                        self.state.tys.unit,
                        span,
                    );
                    let mut stmts = vec![
                        TirStmt::Let {
                            is_mut: false,
                            pat: TirPat::Ident(m_lid, m_sym),
                            value: empty_call,
                        },
                        TirStmt::Expr(put_type),
                    ];
                    let pat = if let Some(pty) = payload_opt {
                        let pw = self.specialize_json_encode_value(pty, span)?;
                        self.merge_into_effect_row(acc_effects, &pw.effects, span);
                        let p_lid = self.alloc_synth_local(pty);
                        let p_sym = self.interner.intern("p");
                        let enc_p = self.call_specialized(&pw, p_lid, pty, span);
                        let put_val = self.synth_std_call(
                            StdBuiltinFn::JsonDictPut,
                            vec![
                                b.local(obj_map_ty, m_lid),
                                b.str_lit(self.state.tys.string, "value"),
                                enc_p,
                            ],
                            self.state.tys.unit,
                            span,
                        );
                        stmts.push(TirStmt::Expr(put_val));
                        TirPat::Variant {
                            tag: tag_sym,
                            payload: Some(Box::new(TirPat::Ident(p_lid, p_sym))),
                        }
                    } else {
                        TirPat::Variant {
                            tag: tag_sym,
                            payload: None,
                        }
                    };
                    let body = b.block(
                        json_val_ty,
                        stmts,
                        Some(b.variant(json_val_ty, obj_tag, Some(b.local(obj_map_ty, m_lid)))),
                    );
                    arms.push(TirMatchArm {
                        pat,
                        guard: None,
                        body,
                        span,
                    });
                }
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Match {
                        scrutinee: Box::new(val_expr),
                        scrutinee_ty: target_ty,
                        arms,
                    },
                })
            }
            _ => {
                let ty_str = self.state.tys.display(target_ty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        format!("type `{ty_str}` is not supported by `Json::encode`"),
                    )
                    .with_primary_label(span, "unsupported JSON encode type"),
                );
                None
            }
        }
    }
}
