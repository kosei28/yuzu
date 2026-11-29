//! On-demand `Json::decode<T>` and `Json::encode<T>` specialization generating clean TIR
//! functions via [`ComptimeEngine`] (spec §8.2, §9, §10; ADR-0004).

use yuzu_base::{Span, Symbol, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::{Literal, Visibility};
use yuzu_resolve::{DefId, LocalId, ScopeOwner, StdBuiltinFn};

use crate::comptime_api::{ComptimeHost, SpecializeKey, SpecializeReserve, SpecializedFnInfo};
use crate::infer::Checker;
use crate::tir::*;
use crate::ty::{
    EffectAbi, EffectRow, EffectTail, JSON_VALUE_DEF_ID, RecordRow, RowTail, TyId, TyKind,
    VariantRow,
};

impl Checker<'_> {
    pub(crate) fn check_json_decode_call(
        &mut self,
        type_args: &[yuzu_hir::TypeArg],
        args: &[yuzu_hir::ExprId],
        span: Span,
    ) -> TirExpr {
        if !self.check_type_arg_count(type_args, "Json::decode", 1, span) {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        }
        let target_ty = self.require_type_arg(type_args, 0, "Json::decode", 1, span);
        let target_norm = self.unify.normalize(&mut self.state.tys, target_ty);

        if args.len() != 1 {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!("`Json::decode` expects 1 argument, found {}", args.len()),
                )
                .with_primary_label(span, "argument count mismatch"),
            );
            return TirExpr {
                ty: target_norm,
                span,
                kind: TirExprKind::Error,
            };
        }
        let raw_expr = self.check_expr(args[0], self.state.tys.string);

        if !self.is_concrete_ty(target_norm) {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "`Json::decode<T>` requires a concrete type argument `T` at compile time",
                )
                .with_primary_label(span, "unresolved type argument in `Json::decode`"),
            );
            return TirExpr {
                ty: target_norm,
                span,
                kind: TirExprKind::Error,
            };
        }

        let Some(entry_info) = self.specialize_json_decode_entry(target_norm, span) else {
            return TirExpr {
                ty: target_norm,
                span,
                kind: TirExprKind::Error,
            };
        };

        // Merge the specialized decoder's exact Throw & Ask effects into caller's ambient!
        self.merge_effect_row_into_ambient(&entry_info.effects, true, true, span);

        let fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async: false,
            params: entry_info.params,
            ret: entry_info.ret,
            effects: entry_info.effects,
        });
        TirExpr {
            ty: target_norm,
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
                args: vec![raw_expr],
            },
        }
    }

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

    fn specialize_json_decode_entry(
        &mut self,
        target_ty: TyId,
        span: Span,
    ) -> Option<SpecializedFnInfo> {
        let canon = self.require_exact_canon_ty(target_ty, span)?;
        let key = SpecializeKey::JsonDecodeEntry(
            self.output_file,
            self.sorted_transparent_scopes(),
            canon,
        );
        let reserved = {
            let mut host = ComptimeHost {
                hirs: self.hirs,
                resolved: self.resolved,
                tys: &mut self.state.tys,
                interner: self.interner,
                transparent_scopes: &self.transparent_scopes,
                shorthand_record_exprs: &self.state.shorthand_record_exprs,
                checking_defs: &self.checking_defs,
                diagnostics: &mut self.state.diagnostics,
            };
            self.comptime
                .reserve_specialization(&mut host, key.clone(), span)
        };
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
        let worker = self.specialize_json_decode_value(target_ty, span);
        let Some(worker) = worker else {
            self.exit_specialization();
            self.pop_and_finalize_scc_frame(span);
            return None;
        };
        let spec_def_id = self.alloc_spec_def_id();
        let fn_name = self
            .interner
            .intern(&format!("$yuzu_json_decode_{}", spec_def_id.0));

        let raw_lid = self.alloc_synth_local(self.state.tys.string);
        let raw_sym = self.interner.intern("raw");
        let json_val_ty = self.state.tys.json_value_ty(self.interner);
        let parsed_lid = self.alloc_synth_local(json_val_ty);
        let parsed_sym = self.interner.intern("parsed");

        let parse_call = self.synth_std_call(
            StdBuiltinFn::JsonParseRaw,
            vec![TirExpr {
                ty: self.state.tys.string,
                span,
                kind: TirExprKind::Local(raw_lid),
            }],
            json_val_ty,
            span,
        );
        let worker_fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async: false,
            params: worker.params.clone(),
            ret: worker.ret,
            effects: worker.effects.clone(),
        });
        let worker_call = TirExpr {
            ty: target_ty,
            span,
            kind: TirExprKind::Call {
                callee: Box::new(TirExpr {
                    ty: worker_fn_ty,
                    span,
                    kind: TirExprKind::DefRef(worker.spec_def_id),
                }),
                callee_abi: worker.abi,
                is_async_call: false,
                immediate_await: false,
                args: vec![TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Local(parsed_lid),
                }],
            },
        };
        let body = TirExpr {
            ty: target_ty,
            span,
            kind: TirExprKind::Block {
                stmts: vec![TirStmt::Let {
                    is_mut: false,
                    pat: TirPat::Ident(parsed_lid, parsed_sym),
                    value: parse_call,
                }],
                tail: Some(Box::new(worker_call)),
            },
        };

        // Entry effects = `#InvalidJson` ∪ worker's effects
        let mut effects = worker.effects.clone();
        let invalid_json_sym = self.interner.intern("InvalidJson");
        match &mut effects.throw {
            Some(vrow) => {
                if let Some(&prev) = vrow.cases.get(&invalid_json_sym) {
                    if prev.is_some() {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0312,
                                "`#InvalidJson` cannot carry a payload in `Json::decode` (`parseJson` conflicts with built-in `#InvalidJson`)",
                            )
                            .with_primary_label(span, "conflicting `#InvalidJson` payload"),
                        );
                    }
                } else {
                    vrow.cases.insert(invalid_json_sym, None);
                }
            }
            None => {
                let mut cases = fx_index_map();
                cases.insert(invalid_json_sym, None);
                effects.throw = Some(VariantRow::closed(cases));
            }
        }
        let abi = effects.abi();
        let info = SpecializedFnInfo {
            spec_def_id,
            name: fn_name,
            params: vec![self.state.tys.string],
            ret: target_ty,
            effects,
            abi,
            in_progress: false,
            has_explicit_effects: false,
        };
        let fn_idx = self.specialized_fns.len();
        let spec_scopes: Vec<ScopeOwner> = self.transparent_scopes.iter().copied().collect();
        self.specialized_fns.push(TirFn {
            def_id: spec_def_id,
            name: fn_name,
            visibility: Visibility::Private,
            is_async: false,
            abi,
            params: vec![(raw_lid, raw_sym, self.state.tys.string)],
            ret_ty: target_ty,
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

    fn specialize_json_decode_value(
        &mut self,
        target_ty: TyId,
        span: Span,
    ) -> Option<SpecializedFnInfo> {
        let target_ty = self.unify.normalize(&mut self.state.tys, target_ty);
        let canon = self.require_exact_canon_ty(target_ty, span)?;
        let key = SpecializeKey::JsonDecodeValue(
            self.output_file,
            self.sorted_transparent_scopes(),
            canon,
        );
        let reserved = {
            let mut host = ComptimeHost {
                hirs: self.hirs,
                resolved: self.resolved,
                tys: &mut self.state.tys,
                interner: self.interner,
                transparent_scopes: &self.transparent_scopes,
                shorthand_record_exprs: &self.state.shorthand_record_exprs,
                checking_defs: &self.checking_defs,
                diagnostics: &mut self.state.diagnostics,
            };
            self.comptime
                .reserve_specialization(&mut host, key.clone(), span)
        };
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
            .intern(&format!("$yuzu_json_dec_val_{}", spec_def_id.0));

        // Pre-register Tie-the-knot stub before recursing into child/recursive fields!
        let mut init_throw = fx_index_map();
        let tm_sym = self.interner.intern("TypeMismatch");
        init_throw.insert(tm_sym, Some(self.state.tys.string));
        let stub = SpecializedFnInfo {
            spec_def_id,
            name: fn_name,
            params: vec![json_val_ty],
            ret: target_ty,
            effects: EffectRow {
                ask: None,
                throw: Some(VariantRow::closed(init_throw)),
                tail: EffectTail::Closed,
            },
            abi: EffectAbi::Pure,
            in_progress: true,
            has_explicit_effects: false,
        };
        self.comptime.record_specialization(key.clone(), stub);

        let v_lid = self.alloc_synth_local(json_val_ty);
        let v_sym = self.interner.intern("v");
        let mut acc_effects = EffectRow::pure();

        let Some(body) = self.build_decode_value_body(target_ty, v_lid, span, &mut acc_effects)
        else {
            // Evict poisoned stub so subsequent calls don't get a false cache hit!
            self.comptime.remove_specialization(&key);
            self.exit_specialization();
            self.finalize_scc_if_root(span);
            return None;
        };
        let abi = acc_effects.abi();
        let final_info = SpecializedFnInfo {
            spec_def_id,
            name: fn_name,
            params: vec![json_val_ty],
            ret: target_ty,
            effects: acc_effects,
            abi,
            in_progress: false,
            has_explicit_effects: false,
        };
        let fn_idx = self.specialized_fns.len();
        let spec_scopes: Vec<ScopeOwner> = self.transparent_scopes.iter().copied().collect();
        self.specialized_fns.push(TirFn {
            def_id: spec_def_id,
            name: fn_name,
            visibility: Visibility::Private,
            is_async: false,
            abi,
            params: vec![(v_lid, v_sym, json_val_ty)],
            ret_ty: target_ty,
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

    fn build_decode_value_body(
        &mut self,
        target_ty: TyId,
        v_lid: LocalId,
        span: Span,
        acc_effects: &mut EffectRow,
    ) -> Option<TirExpr> {
        let json_val_ty = self.state.tys.json_value_ty(self.interner);
        let v_expr = TirExpr {
            ty: json_val_ty,
            span,
            kind: TirExprKind::Local(v_lid),
        };

        // 1. `Json::Value` itself -> identity!
        if matches!(
            self.state.tys.get(target_ty),
            TyKind::Alias {
                def_id,
                ..
            } if *def_id == JSON_VALUE_DEF_ID
        ) {
            return Some(v_expr);
        }

        // 2. Non-`Json::Value` Alias -> expand and decode underlying structure
        if let TyKind::Alias { def_id, args } = self.state.tys.get(target_ty).clone()
            && let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned()
        {
            let expanded = self
                .state
                .tys
                .substitute(info.target, &info.type_params, &args);
            return self.build_decode_value_body(expanded, v_lid, span, acc_effects);
        }

        // 3. Opaque type -> MUST delegate to `pub fn parseJson(v: Json::Value) -> T` (Spec §8.2 & §9)
        if let TyKind::Opaque { def_id, .. } = self.state.tys.get(target_ty).clone() {
            let parse_def = {
                let mut host = ComptimeHost {
                    hirs: self.hirs,
                    resolved: self.resolved,
                    tys: &mut self.state.tys,
                    interner: self.interner,
                    transparent_scopes: &self.transparent_scopes,
                    shorthand_record_exprs: &self.state.shorthand_record_exprs,
                    checking_defs: &self.checking_defs,
                    diagnostics: &mut self.state.diagnostics,
                };
                self.comptime
                    .resolve_type_decl(&mut host, target_ty, "parseJson", span, false)
            };
            let Some(parse_def_id) = parse_def else {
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
                            "opaque type `{oname}` does not define `pub fn parseJson(v: Json::Value) -> {oname}`"
                        ),
                    )
                    .with_primary_label(span, "missing `parseJson` for opaque type"),
                );
                return None;
            };
            if self.state.comptime_fns.contains(&parse_def_id)
                || self.state.comptime_type_fns.contains_key(&parse_def_id)
            {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        "`parseJson` must be a runtime `pub fn`, not a `comptime` function",
                    )
                    .with_primary_label(
                        span,
                        "erased `comptime` function cannot be used as `parseJson`",
                    ),
                );
                return None;
            }
            let parse_ty = self.instantiate_fn(parse_def_id, None, span);
            let (p_abi, p_effects) = match self.state.tys.get(parse_ty).clone() {
                TyKind::Fn {
                    is_async: false,
                    params,
                    ret,
                    effects,
                } if params.len() == 1 => {
                    // Enforce nominal opaque identity: `parseJson` must return `target_ty`
                    // itself, never a distinct opaque sharing the same underlying representation.
                    let saved_scopes = std::mem::take(&mut self.transparent_scopes);
                    self.unify(params[0], json_val_ty, span);
                    self.unify(target_ty, ret, span);
                    self.transparent_scopes = saved_scopes;
                    let norm_eff = self.unify.normalize_effect_row(&effects);
                    let has_open_tail = norm_eff.tail != EffectTail::Closed
                        || norm_eff.ask.as_ref().is_some_and(|r| {
                            self.unify.normalize_record_row(r).tail != RowTail::Closed
                        })
                        || norm_eff.throw.as_ref().is_some_and(|v| {
                            self.unify.normalize_variant_row(v).tail != RowTail::Closed
                        });
                    if has_open_tail {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0502,
                                "`parseJson` cannot declare open polymorphic effect or row tails",
                            )
                            .with_primary_label(span, "open effect/row tail on `parseJson`"),
                        );
                        return None;
                    }
                    let abi = self
                        .state
                        .fn_schemes
                        .get(&parse_def_id)
                        .map_or_else(|| norm_eff.abi(), |s| s.runtime_abi.abi);
                    (abi, norm_eff)
                }
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`parseJson` must have signature `(Json::Value) -> T`",
                        )
                        .with_primary_label(span, "invalid `parseJson` signature"),
                    );
                    return None;
                }
            };
            self.merge_into_effect_row(acc_effects, &p_effects, span);
            return Some(TirExpr {
                ty: target_ty,
                span,
                kind: TirExprKind::Call {
                    callee: Box::new(TirExpr {
                        ty: parse_ty,
                        span,
                        kind: TirExprKind::DefRef(parse_def_id),
                    }),
                    callee_abi: p_abi,
                    is_async_call: false,
                    immediate_await: false,
                    args: vec![v_expr],
                },
            });
        }

        // 4. `Option<U>` -> null-collision check (Spec §8.2) + `#Null => #None | other => #Some(dec(other))`
        if let Some(inner_ty) = self.extract_option_inner(target_ty) {
            if self.is_json_null_colliding(inner_ty) {
                let ty_str = self.state.tys.display(target_ty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        format!(
                            "cannot directly `Json::decode` `{ty_str}`: inner type collides with JSON `null`"
                        ),
                    )
                    .with_primary_label(span, "ambiguous JSON `null` representation")
                    .with_note("use an explicit tagged variant or an opaque type with `parseJson`"),
                );
                return None;
            }
            let inner_worker = self.specialize_json_decode_value(inner_ty, span)?;
            self.merge_into_effect_row(acc_effects, &inner_worker.effects, span);

            let null_sym = self.interner.intern("Null");
            let none_sym = self.interner.intern("None");
            let some_sym = self.interner.intern("Some");
            let other_lid = self.alloc_synth_local(json_val_ty);
            let other_sym = self.interner.intern("other");

            let inner_call = self.call_specialized(&inner_worker, other_lid, json_val_ty, span);
            return Some(TirExpr {
                ty: target_ty,
                span,
                kind: TirExprKind::Match {
                    scrutinee: Box::new(v_expr),
                    scrutinee_ty: json_val_ty,
                    arms: vec![
                        TirMatchArm {
                            pat: TirPat::Variant {
                                tag: null_sym,
                                payload: None,
                            },
                            guard: None,
                            body: TirExpr {
                                ty: target_ty,
                                span,
                                kind: TirExprKind::Variant {
                                    tag: none_sym,
                                    payload: None,
                                },
                            },
                            span,
                        },
                        TirMatchArm {
                            pat: TirPat::Ident(other_lid, other_sym),
                            guard: None,
                            body: TirExpr {
                                ty: target_ty,
                                span,
                                kind: TirExprKind::Variant {
                                    tag: some_sym,
                                    payload: Some(Box::new(inner_call)),
                                },
                            },
                            span,
                        },
                    ],
                },
            });
        }

        // 5. Primitives & Structural containers
        match self.state.tys.get(target_ty).clone() {
            TyKind::Bool => {
                self.add_type_mismatch_throw(acc_effects, span);
                let b_lid = self.alloc_synth_local(self.state.tys.bool);
                let b_sym = self.interner.intern("b");
                let tag = self.interner.intern("Bool");
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    tag,
                    (b_lid, b_sym),
                    None,
                    TirExpr {
                        ty: self.state.tys.bool,
                        span,
                        kind: TirExprKind::Local(b_lid),
                    },
                    "expected Bool",
                    span,
                ))
            }
            TyKind::Float => {
                self.add_type_mismatch_throw(acc_effects, span);
                let n_lid = self.alloc_synth_local(self.state.tys.float);
                let n_sym = self.interner.intern("n");
                let tag = self.interner.intern("Num");
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    tag,
                    (n_lid, n_sym),
                    None,
                    TirExpr {
                        ty: self.state.tys.float,
                        span,
                        kind: TirExprKind::Local(n_lid),
                    },
                    "expected Float",
                    span,
                ))
            }
            TyKind::Int => {
                self.add_type_mismatch_throw(acc_effects, span);
                let n_lid = self.alloc_synth_local(self.state.tys.float);
                let n_sym = self.interner.intern("n");
                let tag = self.interner.intern("Num");
                let guard = self.synth_std_call(
                    StdBuiltinFn::JsonIsSafeInt,
                    vec![TirExpr {
                        ty: self.state.tys.float,
                        span,
                        kind: TirExprKind::Local(n_lid),
                    }],
                    self.state.tys.bool,
                    span,
                );
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    tag,
                    (n_lid, n_sym),
                    Some(guard),
                    TirExpr {
                        ty: self.state.tys.int,
                        span,
                        kind: TirExprKind::Local(n_lid),
                    },
                    "expected safe Int",
                    span,
                ))
            }
            TyKind::String => {
                self.add_type_mismatch_throw(acc_effects, span);
                let s_lid = self.alloc_synth_local(self.state.tys.string);
                let s_sym = self.interner.intern("s");
                let tag = self.interner.intern("Str");
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    tag,
                    (s_lid, s_sym),
                    None,
                    TirExpr {
                        ty: self.state.tys.string,
                        span,
                        kind: TirExprKind::Local(s_lid),
                    },
                    "expected String",
                    span,
                ))
            }
            TyKind::Array(elem_ty) => {
                self.add_type_mismatch_throw(acc_effects, span);
                let elem_worker = self.specialize_json_decode_value(elem_ty, span)?;
                self.merge_into_effect_row(acc_effects, &elem_worker.effects, span);

                let arr_json_ty = self.state.tys.alloc(TyKind::Array(json_val_ty));
                let xs_lid = self.alloc_synth_local(arr_json_ty);
                let xs_sym = self.interner.intern("xs");
                let out_lid = self.alloc_synth_local(target_ty);
                let out_sym = self.interner.intern("out");
                let x_lid = self.alloc_synth_local(json_val_ty);
                let x_sym = self.interner.intern("x");
                let arr_tag = self.interner.intern("Arr");

                let dec_x = self.call_specialized(&elem_worker, x_lid, json_val_ty, span);
                let loop_body = TirExpr {
                    ty: self.state.tys.unit,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![TirStmt::Assign {
                            target: out_lid,
                            value: TirExpr {
                                ty: target_ty,
                                span,
                                kind: TirExprKind::Binary {
                                    op: ResolvedBinOp::ArrayConcat,
                                    lhs: Box::new(TirExpr {
                                        ty: target_ty,
                                        span,
                                        kind: TirExprKind::Local(out_lid),
                                    }),
                                    rhs: Box::new(TirExpr {
                                        ty: target_ty,
                                        span,
                                        kind: TirExprKind::Array(vec![dec_x]),
                                    }),
                                },
                            },
                        }],
                        tail: None,
                    },
                };
                let ok_body = TirExpr {
                    ty: target_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![
                            TirStmt::Let {
                                is_mut: true,
                                pat: TirPat::Ident(out_lid, out_sym),
                                value: TirExpr {
                                    ty: target_ty,
                                    span,
                                    kind: TirExprKind::Array(Vec::new()),
                                },
                            },
                            TirStmt::For {
                                pat: TirPat::Ident(x_lid, x_sym),
                                iter: TirExpr {
                                    ty: arr_json_ty,
                                    span,
                                    kind: TirExprKind::Local(xs_lid),
                                },
                                body: loop_body,
                            },
                        ],
                        tail: Some(Box::new(TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Local(out_lid),
                        })),
                    },
                };
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    arr_tag,
                    (xs_lid, xs_sym),
                    None,
                    ok_body,
                    "expected Array",
                    span,
                ))
            }
            TyKind::Tuple(elems) => {
                self.add_type_mismatch_throw(acc_effects, span);
                let arr_json_ty = self.state.tys.alloc(TyKind::Array(json_val_ty));
                let xs_lid = self.alloc_synth_local(arr_json_ty);
                let xs_sym = self.interner.intern("xs");
                let arr_tag = self.interner.intern("Arr");
                let some_sym = self.interner.intern("Some");
                let none_sym = self.interner.intern("None");

                let mut elem_exprs = Vec::with_capacity(elems.len());
                for (idx, &et) in elems.iter().enumerate() {
                    let ew = self.specialize_json_decode_value(et, span)?;
                    self.merge_into_effect_row(acc_effects, &ew.effects, span);
                    let opt_ty = self.state.tys.option_of(json_val_ty, self.interner);
                    let get_call = self.synth_std_call(
                        StdBuiltinFn::ArrayGet,
                        vec![
                            TirExpr {
                                ty: arr_json_ty,
                                span,
                                kind: TirExprKind::Local(xs_lid),
                            },
                            TirExpr {
                                ty: self.state.tys.int,
                                span,
                                kind: TirExprKind::Literal(Literal::Int(
                                    i64::try_from(idx).unwrap_or(0),
                                )),
                            },
                        ],
                        opt_ty,
                        span,
                    );
                    let el_lid = self.alloc_synth_local(json_val_ty);
                    let el_sym = self.interner.intern(&format!("el{idx}"));
                    let dec_el = self.call_specialized(&ew, el_lid, json_val_ty, span);
                    elem_exprs.push(TirExpr {
                        ty: et,
                        span,
                        kind: TirExprKind::Match {
                            scrutinee: Box::new(get_call),
                            scrutinee_ty: opt_ty,
                            arms: vec![
                                TirMatchArm {
                                    pat: TirPat::Variant {
                                        tag: some_sym,
                                        payload: Some(Box::new(TirPat::Ident(el_lid, el_sym))),
                                    },
                                    guard: None,
                                    body: dec_el,
                                    span,
                                },
                                TirMatchArm {
                                    pat: TirPat::Variant {
                                        tag: none_sym,
                                        payload: None,
                                    },
                                    guard: None,
                                    body: self.throw_type_mismatch("tuple length mismatch", span),
                                    span,
                                },
                            ],
                        },
                    });
                }

                let len_call = self.synth_std_call(
                    StdBuiltinFn::ArrayLen,
                    vec![TirExpr {
                        ty: arr_json_ty,
                        span,
                        kind: TirExprKind::Local(xs_lid),
                    }],
                    self.state.tys.int,
                    span,
                );
                let len_ok = TirExpr {
                    ty: self.state.tys.bool,
                    span,
                    kind: TirExprKind::Binary {
                        op: ResolvedBinOp::PrimEq,
                        lhs: Box::new(len_call),
                        rhs: Box::new(TirExpr {
                            ty: self.state.tys.int,
                            span,
                            kind: TirExprKind::Literal(Literal::Int(
                                i64::try_from(elems.len()).unwrap_or(0),
                            )),
                        }),
                    },
                };
                let ok_body = TirExpr {
                    ty: target_ty,
                    span,
                    kind: TirExprKind::If {
                        cond: Box::new(len_ok),
                        then_branch: Box::new(TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Tuple(elem_exprs),
                        }),
                        else_branch: Some(Box::new(
                            self.throw_type_mismatch("tuple length mismatch", span),
                        )),
                    },
                };
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    arr_tag,
                    (xs_lid, xs_sym),
                    None,
                    ok_body,
                    "expected Tuple array",
                    span,
                ))
            }
            TyKind::Dict(k_ty, val_ty) => {
                if !matches!(self.state.tys.get(k_ty), TyKind::String) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`Json::decode` only supports `Dict<String, V>` (JSON object keys must be strings)",
                        )
                        .with_primary_label(span, "non-String Dict key"),
                    );
                    return None;
                }
                self.add_type_mismatch_throw(acc_effects, span);
                let vw = self.specialize_json_decode_value(val_ty, span)?;
                self.merge_into_effect_row(acc_effects, &vw.effects, span);

                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let m_lid = self.alloc_synth_local(obj_map_ty);
                let m_sym = self.interner.intern("m");
                let out_lid = self.alloc_synth_local(target_ty);
                let out_sym = self.interner.intern("out");
                let pair_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Tuple(vec![self.state.tys.string, json_val_ty]));
                let entries_ty = self.state.tys.alloc(TyKind::Array(pair_ty));
                let k_lid = self.alloc_synth_local(self.state.tys.string);
                let k_sym = self.interner.intern("k");
                let fv_lid = self.alloc_synth_local(json_val_ty);
                let fv_sym = self.interner.intern("fv");
                let obj_tag = self.interner.intern("Obj");

                let entries_call = self.synth_std_call(
                    StdBuiltinFn::JsonDictEntries,
                    vec![TirExpr {
                        ty: obj_map_ty,
                        span,
                        kind: TirExprKind::Local(m_lid),
                    }],
                    entries_ty,
                    span,
                );
                let empty_call =
                    self.synth_std_call(StdBuiltinFn::DictEmpty, vec![], target_ty, span);
                let dec_fv = self.call_specialized(&vw, fv_lid, json_val_ty, span);
                let set_call = self.synth_std_call(
                    StdBuiltinFn::DictSet,
                    vec![
                        TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Local(out_lid),
                        },
                        TirExpr {
                            ty: self.state.tys.string,
                            span,
                            kind: TirExprKind::Local(k_lid),
                        },
                        dec_fv,
                    ],
                    target_ty,
                    span,
                );
                let ok_body = TirExpr {
                    ty: target_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![
                            TirStmt::Let {
                                is_mut: true,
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
                                        stmts: vec![TirStmt::Assign {
                                            target: out_lid,
                                            value: set_call,
                                        }],
                                        tail: None,
                                    },
                                },
                            },
                        ],
                        tail: Some(Box::new(TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Local(out_lid),
                        })),
                    },
                };
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    obj_tag,
                    (m_lid, m_sym),
                    None,
                    ok_body,
                    "expected Object",
                    span,
                ))
            }
            TyKind::Record(row) => {
                if row.tail != RowTail::Closed {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`Json::decode` requires a closed record type",
                        )
                        .with_primary_label(span, "open record type cannot be JSON-decoded"),
                    );
                    return None;
                }
                self.add_type_mismatch_throw(acc_effects, span);
                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let m_lid = self.alloc_synth_local(obj_map_ty);
                let m_sym = self.interner.intern("m");
                let obj_tag = self.interner.intern("Obj");
                let some_sym = self.interner.intern("Some");
                let none_sym = self.interner.intern("None");

                let mut field_stmts = Vec::with_capacity(row.fields.len());
                let mut rec_fields = Vec::with_capacity(row.fields.len());

                for (fname_sym, fty) in row.fields {
                    let fname_str = self.interner.resolve(fname_sym).to_owned();
                    let fw = self.specialize_json_decode_value(fty, span)?;
                    self.merge_into_effect_row(acc_effects, &fw.effects, span);

                    let is_opt = self.extract_option_inner(fty).is_some();
                    let opt_json_ty = self.state.tys.option_of(json_val_ty, self.interner);
                    let get_call = self.synth_std_call(
                        StdBuiltinFn::DictGet,
                        vec![
                            TirExpr {
                                ty: obj_map_ty,
                                span,
                                kind: TirExprKind::Local(m_lid),
                            },
                            TirExpr {
                                ty: self.state.tys.string,
                                span,
                                kind: TirExprKind::Literal(Literal::String(fname_str.clone())),
                            },
                        ],
                        opt_json_ty,
                        span,
                    );
                    let raw_f_lid = self.alloc_synth_local(json_val_ty);
                    let raw_f_sym = self.interner.intern(&format!("raw_{fname_str}"));
                    let dec_f = self.call_specialized(&fw, raw_f_lid, json_val_ty, span);
                    let missing_body = if is_opt {
                        TirExpr {
                            ty: fty,
                            span,
                            kind: TirExprKind::Variant {
                                tag: none_sym,
                                payload: None,
                            },
                        }
                    } else {
                        self.throw_type_mismatch(&format!("missing field `{fname_str}`"), span)
                    };
                    let field_match = TirExpr {
                        ty: fty,
                        span,
                        kind: TirExprKind::Match {
                            scrutinee: Box::new(get_call),
                            scrutinee_ty: opt_json_ty,
                            arms: vec![
                                TirMatchArm {
                                    pat: TirPat::Variant {
                                        tag: some_sym,
                                        payload: Some(Box::new(TirPat::Ident(
                                            raw_f_lid, raw_f_sym,
                                        ))),
                                    },
                                    guard: None,
                                    body: dec_f,
                                    span,
                                },
                                TirMatchArm {
                                    pat: TirPat::Variant {
                                        tag: none_sym,
                                        payload: None,
                                    },
                                    guard: None,
                                    body: missing_body,
                                    span,
                                },
                            ],
                        },
                    };
                    let f_lid = self.alloc_synth_local(fty);
                    field_stmts.push(TirStmt::Let {
                        is_mut: false,
                        pat: TirPat::Ident(f_lid, fname_sym),
                        value: field_match,
                    });
                    rec_fields.push((
                        fname_sym,
                        TirExpr {
                            ty: fty,
                            span,
                            kind: TirExprKind::Local(f_lid),
                        },
                    ));
                }

                let ok_body = TirExpr {
                    ty: target_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: field_stmts,
                        tail: Some(Box::new(TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Record {
                                spread: None,
                                fields: rec_fields,
                            },
                        })),
                    },
                };
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    obj_tag,
                    (m_lid, m_sym),
                    None,
                    ok_body,
                    "expected Object",
                    span,
                ))
            }
            TyKind::Variant(row) => {
                if row.tail != RowTail::Closed {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0502,
                            "`Json::decode` requires a closed variant type",
                        )
                        .with_primary_label(span, "open variant type cannot be JSON-decoded"),
                    );
                    return None;
                }
                self.add_type_mismatch_throw(acc_effects, span);
                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let m_lid = self.alloc_synth_local(obj_map_ty);
                let m_sym = self.interner.intern("m");
                let obj_tag = self.interner.intern("Obj");
                let some_sym = self.interner.intern("Some");
                let none_sym = self.interner.intern("None");
                let opt_str_ty = self
                    .state
                    .tys
                    .option_of(self.state.tys.string, self.interner);
                let opt_json_ty = self.state.tys.option_of(json_val_ty, self.interner);

                let tag_call = self.synth_std_call(
                    StdBuiltinFn::JsonGetStr,
                    vec![
                        TirExpr {
                            ty: json_val_ty,
                            span,
                            kind: TirExprKind::Local(v_lid),
                        },
                        TirExpr {
                            ty: self.state.tys.string,
                            span,
                            kind: TirExprKind::Literal(Literal::String("type".to_owned())),
                        },
                    ],
                    opt_str_ty,
                    span,
                );

                let mut tag_arms = Vec::with_capacity(row.cases.len() + 1);
                for (tag_sym, payload_opt) in row.cases {
                    let tag_str = self.interner.resolve(tag_sym).to_owned();
                    let arm_body = if let Some(pty) = payload_opt {
                        let pw = self.specialize_json_decode_value(pty, span)?;
                        self.merge_into_effect_row(acc_effects, &pw.effects, span);
                        let get_val = self.synth_std_call(
                            StdBuiltinFn::DictGet,
                            vec![
                                TirExpr {
                                    ty: obj_map_ty,
                                    span,
                                    kind: TirExprKind::Local(m_lid),
                                },
                                TirExpr {
                                    ty: self.state.tys.string,
                                    span,
                                    kind: TirExprKind::Literal(Literal::String("value".to_owned())),
                                },
                            ],
                            opt_json_ty,
                            span,
                        );
                        let pv_lid = self.alloc_synth_local(json_val_ty);
                        let pv_sym = self.interner.intern("pv");
                        let dec_p = self.call_specialized(&pw, pv_lid, json_val_ty, span);
                        TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Match {
                                scrutinee: Box::new(get_val),
                                scrutinee_ty: opt_json_ty,
                                arms: vec![
                                    TirMatchArm {
                                        pat: TirPat::Variant {
                                            tag: some_sym,
                                            payload: Some(Box::new(TirPat::Ident(pv_lid, pv_sym))),
                                        },
                                        guard: None,
                                        body: TirExpr {
                                            ty: target_ty,
                                            span,
                                            kind: TirExprKind::Variant {
                                                tag: tag_sym,
                                                payload: Some(Box::new(dec_p)),
                                            },
                                        },
                                        span,
                                    },
                                    TirMatchArm {
                                        pat: TirPat::Variant {
                                            tag: none_sym,
                                            payload: None,
                                        },
                                        guard: None,
                                        body: self.throw_type_mismatch(
                                            &format!("missing `value` for variant `#{tag_str}`"),
                                            span,
                                        ),
                                        span,
                                    },
                                ],
                            },
                        }
                    } else {
                        TirExpr {
                            ty: target_ty,
                            span,
                            kind: TirExprKind::Variant {
                                tag: tag_sym,
                                payload: None,
                            },
                        }
                    };
                    tag_arms.push(TirMatchArm {
                        pat: TirPat::Variant {
                            tag: some_sym,
                            payload: Some(Box::new(TirPat::Literal(Literal::String(tag_str)))),
                        },
                        guard: None,
                        body: arm_body,
                        span,
                    });
                }
                tag_arms.push(TirMatchArm {
                    pat: TirPat::Wildcard,
                    guard: None,
                    body: self.throw_type_mismatch("unknown variant tag", span),
                    span,
                });

                let ok_body = TirExpr {
                    ty: target_ty,
                    span,
                    kind: TirExprKind::Match {
                        scrutinee: Box::new(tag_call),
                        scrutinee_ty: opt_str_ty,
                        arms: tag_arms,
                    },
                };
                Some(self.match_single_json_tag(
                    v_expr,
                    json_val_ty,
                    obj_tag,
                    (m_lid, m_sym),
                    None,
                    ok_body,
                    "expected Variant object",
                    span,
                ))
            }
            _ => {
                let ty_str = self.state.tys.display(target_ty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        format!("type `{ty_str}` is not supported by `Json::decode`"),
                    )
                    .with_primary_label(span, "unsupported JSON decode type"),
                );
                None
            }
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
        let reserved = {
            let mut host = ComptimeHost {
                hirs: self.hirs,
                resolved: self.resolved,
                tys: &mut self.state.tys,
                interner: self.interner,
                transparent_scopes: &self.transparent_scopes,
                shorthand_record_exprs: &self.state.shorthand_record_exprs,
                checking_defs: &self.checking_defs,
                diagnostics: &mut self.state.diagnostics,
            };
            self.comptime
                .reserve_specialization(&mut host, key.clone(), span)
        };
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
        let fn_idx = self.specialized_fns.len();
        let spec_scopes: Vec<ScopeOwner> = self.transparent_scopes.iter().copied().collect();
        self.specialized_fns.push(TirFn {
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
        let reserved = {
            let mut host = ComptimeHost {
                hirs: self.hirs,
                resolved: self.resolved,
                tys: &mut self.state.tys,
                interner: self.interner,
                transparent_scopes: &self.transparent_scopes,
                shorthand_record_exprs: &self.state.shorthand_record_exprs,
                checking_defs: &self.checking_defs,
                diagnostics: &mut self.state.diagnostics,
            };
            self.comptime
                .reserve_specialization(&mut host, key.clone(), span)
        };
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
        let fn_idx = self.specialized_fns.len();
        let spec_scopes: Vec<ScopeOwner> = self.transparent_scopes.iter().copied().collect();
        self.specialized_fns.push(TirFn {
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
            let to_json_def = {
                let mut host = ComptimeHost {
                    hirs: self.hirs,
                    resolved: self.resolved,
                    tys: &mut self.state.tys,
                    interner: self.interner,
                    transparent_scopes: &self.transparent_scopes,
                    shorthand_record_exprs: &self.state.shorthand_record_exprs,
                    checking_defs: &self.checking_defs,
                    diagnostics: &mut self.state.diagnostics,
                };
                self.comptime
                    .resolve_type_decl(&mut host, target_ty, "toJson", span, false)
            };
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
                    let saved_scopes = std::mem::take(&mut self.transparent_scopes);
                    self.unify(params[0], target_ty, span);
                    self.unify(json_val_ty, ret, span);
                    self.transparent_scopes = saved_scopes;
                    let norm_eff = self.unify.normalize_effect_row(&effects);
                    let has_open_tail = norm_eff.tail != EffectTail::Closed
                        || norm_eff.ask.as_ref().is_some_and(|r| {
                            self.unify.normalize_record_row(r).tail != RowTail::Closed
                        })
                        || norm_eff.throw.as_ref().is_some_and(|v| {
                            self.unify.normalize_variant_row(v).tail != RowTail::Closed
                        });
                    if has_open_tail {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0502,
                                "`toJson` cannot declare open polymorphic effect or row tails",
                            )
                            .with_primary_label(span, "open effect/row tail on `toJson`"),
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
            if self.is_json_null_colliding(inner_ty) {
                let ty_str = self.state.tys.display(target_ty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0502,
                        format!(
                            "cannot directly `Json::encode` `{ty_str}`: inner type collides with JSON `null`"
                        ),
                    )
                    .with_primary_label(span, "ambiguous JSON `null` representation"),
                );
                return None;
            }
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
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![
                            TirStmt::Let {
                                is_mut: true,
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
                                        stmts: vec![TirStmt::Assign {
                                            target: out_lid,
                                            value: TirExpr {
                                                ty: arr_json_ty,
                                                span,
                                                kind: TirExprKind::Binary {
                                                    op: ResolvedBinOp::ArrayConcat,
                                                    lhs: Box::new(TirExpr {
                                                        ty: arr_json_ty,
                                                        span,
                                                        kind: TirExprKind::Local(out_lid),
                                                    }),
                                                    rhs: Box::new(TirExpr {
                                                        ty: arr_json_ty,
                                                        span,
                                                        kind: TirExprKind::Array(vec![enc_x]),
                                                    }),
                                                },
                                            },
                                        }],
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
                let set_call = self.synth_std_call(
                    StdBuiltinFn::DictSet,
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
                    obj_map_ty,
                    span,
                );
                Some(TirExpr {
                    ty: json_val_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: vec![
                            TirStmt::Let {
                                is_mut: true,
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
                                        stmts: vec![TirStmt::Assign {
                                            target: out_lid,
                                            value: set_call,
                                        }],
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
                    is_mut: true,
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
                    let set_call = self.synth_std_call(
                        StdBuiltinFn::DictSet,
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
                        obj_map_ty,
                        span,
                    );
                    stmts.push(TirStmt::Assign {
                        target: m_lid,
                        value: set_call,
                    });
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
                let obj_map_ty = self
                    .state
                    .tys
                    .alloc(TyKind::Dict(self.state.tys.string, json_val_ty));
                let obj_tag = self.interner.intern("Obj");
                let str_tag = self.interner.intern("Str");
                let mut arms = Vec::with_capacity(row.cases.len());

                for (tag_sym, payload_opt) in row.cases {
                    let tag_str = self.interner.resolve(tag_sym).to_owned();
                    let empty_call =
                        self.synth_std_call(StdBuiltinFn::DictEmpty, vec![], obj_map_ty, span);
                    let with_type = self.synth_std_call(
                        StdBuiltinFn::DictSet,
                        vec![
                            empty_call,
                            TirExpr {
                                ty: self.state.tys.string,
                                span,
                                kind: TirExprKind::Literal(Literal::String("type".to_owned())),
                            },
                            TirExpr {
                                ty: json_val_ty,
                                span,
                                kind: TirExprKind::Variant {
                                    tag: str_tag,
                                    payload: Some(Box::new(TirExpr {
                                        ty: self.state.tys.string,
                                        span,
                                        kind: TirExprKind::Literal(Literal::String(tag_str)),
                                    })),
                                },
                            },
                        ],
                        obj_map_ty,
                        span,
                    );
                    if let Some(pty) = payload_opt {
                        let pw = self.specialize_json_encode_value(pty, span)?;
                        self.merge_into_effect_row(acc_effects, &pw.effects, span);
                        let p_lid = self.alloc_synth_local(pty);
                        let p_sym = self.interner.intern("p");
                        let enc_p = self.call_specialized(&pw, p_lid, pty, span);
                        let with_val = self.synth_std_call(
                            StdBuiltinFn::DictSet,
                            vec![
                                with_type,
                                TirExpr {
                                    ty: self.state.tys.string,
                                    span,
                                    kind: TirExprKind::Literal(Literal::String("value".to_owned())),
                                },
                                enc_p,
                            ],
                            obj_map_ty,
                            span,
                        );
                        arms.push(TirMatchArm {
                            pat: TirPat::Variant {
                                tag: tag_sym,
                                payload: Some(Box::new(TirPat::Ident(p_lid, p_sym))),
                            },
                            guard: None,
                            body: TirExpr {
                                ty: json_val_ty,
                                span,
                                kind: TirExprKind::Variant {
                                    tag: obj_tag,
                                    payload: Some(Box::new(with_val)),
                                },
                            },
                            span,
                        });
                    } else {
                        arms.push(TirMatchArm {
                            pat: TirPat::Variant {
                                tag: tag_sym,
                                payload: None,
                            },
                            guard: None,
                            body: TirExpr {
                                ty: json_val_ty,
                                span,
                                kind: TirExprKind::Variant {
                                    tag: obj_tag,
                                    payload: Some(Box::new(with_type)),
                                },
                            },
                            span,
                        });
                    }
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

    fn alloc_spec_def_id(&mut self) -> DefId {
        let id = DefId(self.state.next_spec_def_id);
        self.state.next_spec_def_id += 1;
        id
    }

    fn alloc_synth_local(&mut self, ty: TyId) -> LocalId {
        let id = LocalId(self.next_synth_local);
        self.next_synth_local += 1;
        self.local_tys.insert(id, ty);
        id
    }

    fn extract_option_inner(&mut self, mut ty: TyId) -> Option<TyId> {
        for _ in 0..64 {
            match self.state.tys.get(ty).clone() {
                TyKind::Alias { def_id, .. } if def_id == JSON_VALUE_DEF_ID => return None,
                TyKind::Alias { def_id, args } => {
                    let info = self.state.tys.alias_defs.get(&def_id).cloned()?;
                    ty = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                }
                _ => break,
            }
        }
        let TyKind::Variant(row) = self.state.tys.get(ty) else {
            return None;
        };
        if row.tail != RowTail::Closed || row.cases.len() != 2 {
            return None;
        }
        let some = self.interner.lookup("Some")?;
        let none = self.interner.lookup("None")?;
        if !matches!(row.cases.get(&none), Some(None)) {
            return None;
        }
        match row.cases.get(&some) {
            Some(Some(inner)) => Some(*inner),
            _ => None,
        }
    }

    fn is_json_null_colliding(&mut self, mut ty: TyId) -> bool {
        for _ in 0..64 {
            match self.state.tys.get(ty).clone() {
                TyKind::Alias { def_id, .. } if def_id == JSON_VALUE_DEF_ID => return true,
                TyKind::Alias { def_id, args } => {
                    if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                        ty = self
                            .state
                            .tys
                            .substitute(info.target, &info.type_params, &args);
                    } else {
                        return false;
                    }
                }
                TyKind::Unit => return true,
                _ => return self.extract_option_inner(ty).is_some(),
            }
        }
        false
    }

    fn add_type_mismatch_throw(&mut self, eff: &mut EffectRow, span: Span) {
        let tm_sym = self.interner.intern("TypeMismatch");
        let str_ty = self.state.tys.string;
        match &mut eff.throw {
            Some(vrow) => {
                if let Some(&prev) = vrow.cases.get(&tm_sym) {
                    match prev {
                        Some(prev_ty) => self.unify(prev_ty, str_ty, span),
                        None => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0312,
                                    "`#TypeMismatch` must carry a `String` payload in `Json::decode`",
                                )
                                .with_primary_label(span, "conflicting `#TypeMismatch` payload"),
                            );
                        }
                    }
                } else {
                    vrow.cases.insert(tm_sym, Some(str_ty));
                }
            }
            None => {
                let mut cases = fx_index_map();
                cases.insert(tm_sym, Some(str_ty));
                eff.throw = Some(VariantRow::closed(cases));
            }
        }
    }

    fn merge_into_effect_row(&mut self, dst: &mut EffectRow, src: &EffectRow, span: Span) {
        let norm = self.unify.normalize_effect_row(src);
        if let Some(ar) = norm.ask {
            let rec = self.unify.normalize_record_row(&ar);
            match &mut dst.ask {
                Some(cur) => {
                    for (k, v) in rec.fields {
                        if let Some(&prev) = cur.fields.get(&k) {
                            self.unify(prev, v, span);
                        } else {
                            cur.fields.insert(k, v);
                        }
                    }
                }
                None => dst.ask = Some(RecordRow::closed(rec.fields)),
            }
        }
        if let Some(vr) = norm.throw {
            let var = self.unify.normalize_variant_row(&vr);
            match &mut dst.throw {
                Some(cur) => {
                    for (tag, p) in var.cases {
                        if let Some(&prev) = cur.cases.get(&tag) {
                            match (prev, p) {
                                (Some(t1), Some(t2)) => self.unify(t1, t2, span),
                                (None, None) => {}
                                _ => {
                                    let tname = self.interner.resolve(tag).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{tname}` has inconsistent payload in `Json` specialization"
                                            ),
                                        )
                                        .with_primary_label(span, "payload mismatch"),
                                    );
                                }
                            }
                        } else {
                            cur.cases.insert(tag, p);
                        }
                    }
                }
                None => dst.throw = Some(VariantRow::closed(var.cases)),
            }
        }
    }

    fn synth_std_call(
        &mut self,
        builtin: StdBuiltinFn,
        args: Vec<TirExpr>,
        ret_ty: TyId,
        span: Span,
    ) -> TirExpr {
        let fn_ty = self.std_builtin_ty(builtin);
        TirExpr {
            ty: ret_ty,
            span,
            kind: TirExprKind::Call {
                callee: Box::new(TirExpr {
                    ty: fn_ty,
                    span,
                    kind: TirExprKind::StdBuiltin(builtin),
                }),
                callee_abi: EffectAbi::Pure,
                is_async_call: false,
                immediate_await: false,
                args,
            },
        }
    }

    fn call_specialized(
        &mut self,
        info: &SpecializedFnInfo,
        arg_lid: LocalId,
        arg_ty: TyId,
        span: Span,
    ) -> TirExpr {
        let fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async: false,
            params: info.params.clone(),
            ret: info.ret,
            effects: info.effects.clone(),
        });
        TirExpr {
            ty: info.ret,
            span,
            kind: TirExprKind::Call {
                callee: Box::new(TirExpr {
                    ty: fn_ty,
                    span,
                    kind: TirExprKind::DefRef(info.spec_def_id),
                }),
                callee_abi: info.abi,
                is_async_call: false,
                immediate_await: false,
                args: vec![TirExpr {
                    ty: arg_ty,
                    span,
                    kind: TirExprKind::Local(arg_lid),
                }],
            },
        }
    }

    fn throw_type_mismatch(&mut self, msg: &str, span: Span) -> TirExpr {
        let tm_sym = self.interner.intern("TypeMismatch");
        let mut cases = fx_index_map();
        cases.insert(tm_sym, Some(self.state.tys.string));
        let vty = self
            .state
            .tys
            .alloc(TyKind::Variant(VariantRow::closed(cases)));
        TirExpr {
            ty: self.state.tys.never,
            span,
            kind: TirExprKind::Throw(Box::new(TirExpr {
                ty: vty,
                span,
                kind: TirExprKind::Variant {
                    tag: tm_sym,
                    payload: Some(Box::new(TirExpr {
                        ty: self.state.tys.string,
                        span,
                        kind: TirExprKind::Literal(Literal::String(msg.to_owned())),
                    })),
                },
            })),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_single_json_tag(
        &mut self,
        scrutinee: TirExpr,
        scrutinee_ty: TyId,
        tag: Symbol,
        binder: (LocalId, Symbol),
        guard: Option<TirExpr>,
        ok_body: TirExpr,
        err_msg: &str,
        span: Span,
    ) -> TirExpr {
        let ty = ok_body.ty;
        let err_body = self.throw_type_mismatch(err_msg, span);
        TirExpr {
            ty,
            span,
            kind: TirExprKind::Match {
                scrutinee: Box::new(scrutinee),
                scrutinee_ty,
                arms: vec![
                    TirMatchArm {
                        pat: TirPat::Variant {
                            tag,
                            payload: Some(Box::new(TirPat::Ident(binder.0, binder.1))),
                        },
                        guard,
                        body: ok_body,
                        span,
                    },
                    TirMatchArm {
                        pat: TirPat::Wildcard,
                        guard: None,
                        body: err_body,
                        span,
                    },
                ],
            },
        }
    }
}
