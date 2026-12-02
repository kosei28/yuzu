//! User `fn<comptime T: type>` specialization and monotone SCC effect/ABI fixpoint.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, LocalId, ScopeOwner, TypeParamId};

use crate::abi::{FnRuntimeAbi, FnScheme};
use crate::comptime_api::{ComptimeEnv, SpecializeKey, SpecializeReserve, SpecializedFnInfo};
use crate::tir::*;
use crate::ty::{
    CanonTy, EffectAbi, EffectRow, RecordRow, RowKind, RowTail, TyId, TyKind, VariantRow,
};

use super::{AmbientEffects, BodyCtx, Checker, SpecSccEntry};

struct SpecSchemeSig<'a> {
    spec_def_id: DefId,
    is_async: bool,
    params: &'a [TyId],
    ret: TyId,
    effects: &'a EffectRow,
    runtime_tps: &'a [TypeParamId],
    span: Span,
}

struct SpecCallSite<'a> {
    def_id: DefId,
    call_expr_id: ExprId,
    spec_info: &'a SpecializedFnInfo,
    has_runtime_tps: bool,
    runtime_explicit_args: Option<&'a [TypeArg]>,
    pre_checked_args: Option<Vec<TirExpr>>,
    args: &'a [ExprId],
    span: Span,
}

impl Checker<'_> {
    pub(super) fn specialize_user_comptime_fn_call(
        &mut self,
        def_id: DefId,
        _call_expr_id: ExprId,
        type_args: &[TypeArg],
        args: &[ExprId],
        span: Span,
    ) -> TirExpr {
        let Some(&(def_file, item_id)) = self.state.comptime_type_fns.get(&def_id) else {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        };
        let tp_ids = self
            .resolved
            .item_type_params
            .get(&def_id)
            .cloned()
            .unwrap_or_default();
        let comptime_tps: Vec<TypeParamId> = tp_ids
            .iter()
            .copied()
            .filter(|tp| {
                self.resolved.type_params[tp.0 as usize].kind == TypeParamKind::ComptimeType
            })
            .collect();
        let runtime_tps: Vec<TypeParamId> = tp_ids
            .iter()
            .copied()
            .filter(|tp| {
                self.resolved.type_params[tp.0 as usize].kind != TypeParamKind::ComptimeType
            })
            .collect();
        let orig_name = self.resolved.defs[def_id.0 as usize]
            .name
            .display(self.interner)
            .into_owned();

        let mut tp_bindings: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut runtime_explicit_args: Option<Vec<TypeArg>> = None;
        let mut pre_checked_args: Option<Vec<TirExpr>> = None;

        let comptime_is_prefix = tp_ids
            .iter()
            .take(comptime_tps.len())
            .all(|tp| self.resolved.type_params[tp.0 as usize].kind == TypeParamKind::ComptimeType);
        if type_args.is_empty() && !tp_ids.is_empty() {
            let (inferred_bindings, synth_args) =
                self.infer_comptime_type_args(def_id, &tp_ids, &comptime_tps, args);
            tp_bindings = inferred_bindings;
            pre_checked_args = Some(synth_args);
        } else if comptime_is_prefix
            && type_args.len() == comptime_tps.len()
            && !runtime_tps.is_empty()
        {
            // Caller explicitly supplied only `comptime T: type` arguments; runtime type/row
            // parameters remain polymorphic and are inferred from value arguments.
            for (idx, &tp) in comptime_tps.iter().enumerate() {
                let t = self.require_type_arg(type_args, idx, &orig_name, comptime_tps.len(), span);
                let t_norm = self.unify.normalize(&mut self.state.tys, t);
                tp_bindings.insert(tp, t_norm);
            }
        } else {
            if !self.check_type_arg_count(type_args, &orig_name, tp_ids.len(), span) {
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            let mut forwarded_runtime = Vec::with_capacity(runtime_tps.len());
            for (idx, &tp) in tp_ids.iter().enumerate() {
                if self.resolved.type_params[tp.0 as usize].kind == TypeParamKind::ComptimeType {
                    let t = self.require_type_arg(type_args, idx, &orig_name, tp_ids.len(), span);
                    let t_norm = self.unify.normalize(&mut self.state.tys, t);
                    tp_bindings.insert(tp, t_norm);
                } else if let Some(arg) = type_args.get(idx) {
                    forwarded_runtime.push(arg.clone());
                }
            }
            if !forwarded_runtime.is_empty() {
                runtime_explicit_args = Some(forwarded_runtime);
            }
        }

        let mut canon_args = Vec::with_capacity(comptime_tps.len());
        for &tp in &comptime_tps {
            let t_norm = tp_bindings[&tp];
            if !self.is_concrete_ty(t_norm) {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        format!(
                            "`{orig_name}` requires concrete compile-time type arguments for specialization"
                        ),
                    )
                    .with_primary_label(span, "unresolved type argument"),
                );
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            let Some(c) = self.require_exact_canon_ty(t_norm, span) else {
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            };
            canon_args.push(c);
        }

        let key = SpecializeKey::UserFn(
            self.output_file,
            def_id,
            self.sorted_reflect_caller_scopes(),
            canon_args,
        );
        let reserved = self.reserve_specialization(&key, span);
        let target_is_async =
            self.state.def_tys.get(&def_id).is_some_and(|&ty| {
                matches!(self.state.tys.get(ty), TyKind::Fn { is_async: true, .. })
            });
        let spec_info = match reserved {
            SpecializeReserve::Hit(hit) => {
                if hit.in_progress && !hit.has_explicit_effects {
                    if target_is_async {
                        return self.emit_spec_e0503(
                            format!(
                                "recursive `async fn<comptime T: type>` `{orig_name}` requires an explicit effect signature"
                            ),
                            "recursive specialized `async` call without explicit effects",
                            Some(
                                "annotate the function with explicit effects (`! { ... }`) so the `Task` error type is known at recursive call sites",
                            ),
                            span,
                        );
                    }
                    let started_barrier = self
                        .spec
                        .barrier_depth_by_def
                        .get(&hit.spec_def_id)
                        .copied()
                        .unwrap_or(0);
                    if self.spec.effect_barrier_depth > started_barrier {
                        return self.emit_spec_e0503(
                            format!(
                                "recursive specialization of `{orig_name}` across a closure, `try`, or `provide` boundary requires an explicit effect signature"
                            ),
                            "recursive specialized call across effect boundary",
                            Some(
                                "annotate the function with explicit effects (`! { ... }`) or refactor the recursion outside the boundary",
                            ),
                            span,
                        );
                    }
                    self.spec.hit_unfinalized = true;
                }
                hit
            }
            SpecializeReserve::LimitExceeded => {
                return TirExpr {
                    ty: self.state.tys.error,
                    span,
                    kind: TirExprKind::Error,
                };
            }
            SpecializeReserve::Reserved => {
                if !self.enter_specialization(span) {
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                }
                let Some(&target_hir) = self.hirs.get(&def_file) else {
                    self.exit_specialization();
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let Some(target_rf) = self.resolved.files.get(&def_file) else {
                    self.exit_specialization();
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };
                let ItemKind::Fn(f) = &target_hir.items[item_id].kind else {
                    self.exit_specialization();
                    return TirExpr {
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    };
                };

                let spec_def_id = DefId(self.state.next_spec_def_id);
                self.state.next_spec_def_id += 1;
                let spec_name = self
                    .interner
                    .intern(&format!("$spec_{orig_name}_{}", spec_def_id.0));

                let def_scopes = self.collect_ancestor_scopes(def_id);
                let prev_hit_unfinalized = std::mem::replace(&mut self.spec.hit_unfinalized, false);
                let synth_start = self.spec.next_synth_local;

                let mut spec_ctx = BodyCtx::with_reflect_scopes(
                    def_scopes,
                    self.body.reflect_caller_scopes.clone(),
                );
                if let Some(scheme) = self.state.fn_schemes.get(&def_id) {
                    spec_ctx.current_param_lacks = scheme.param_lacks.clone();
                    spec_ctx.current_row_kinds = scheme.row_kinds.clone();
                    spec_ctx.current_effect_params = scheme.effect_params.clone();
                }
                spec_ctx.comptime_env = ComptimeEnv {
                    locals: fx_index_map(),
                    type_params: tp_bindings,
                };

                let (
                    (
                        param_tys,
                        ret_ty,
                        has_explicit_eff,
                        final_effects,
                        final_abi,
                        fresh_params,
                        body,
                    ),
                    inner_ctx,
                ) = self.with_isolated_frame(
                    target_hir,
                    target_rf,
                    spec_ctx,
                    super::IsolatedLocalRetention::SynthOutputFile(synth_start),
                    |this| {
                        let fn_span = target_hir.source_map.item_span(item_id);
                        let param_tys: Vec<TyId> = f
                            .sig
                            .params
                            .iter()
                            .map(|p| this.lower_type_expr(p.ty))
                            .collect();
                        let ret_ty = this.lower_type_expr(f.sig.ret_ty);
                        let has_explicit_eff = f.sig.effects.is_some();
                        let decl_effects = if let Some(effs) = &f.sig.effects {
                            this.lower_effects(effs, fn_span)
                        } else {
                            EffectRow::pure()
                        };

                        // Pre-register Tie-the-knot stub before checking body
                        let stub = SpecializedFnInfo {
                            spec_def_id,
                            name: spec_name,
                            params: param_tys.clone(),
                            ret: ret_ty,
                            effects: decl_effects.clone(),
                            abi: decl_effects.abi(),
                            in_progress: true,
                            has_explicit_effects: has_explicit_eff,
                        };
                        let started_barrier = this
                            .spec
                            .scc_stack
                            .last()
                            .map_or(this.spec.effect_barrier_depth, |&(_, b, _)| b);
                        this.spec
                            .barrier_depth_by_def
                            .insert(spec_def_id, started_barrier);
                        this.state.specializations.record(key.clone(), stub);
                        if !runtime_tps.is_empty() {
                            this.register_specialized_fn_scheme(SpecSchemeSig {
                                spec_def_id,
                                is_async: f.kind == FnKind::Async,
                                params: &param_tys,
                                ret: ret_ty,
                                effects: &decl_effects,
                                runtime_tps: &runtime_tps,
                                span: fn_span,
                            });
                        }

                        let mut param_remap = fx_index_map();
                        let mut fresh_params = Vec::with_capacity(f.sig.params.len());
                        for (idx, (p, &pty)) in f.sig.params.iter().zip(&param_tys).enumerate() {
                            if let Some(&orig_lid) = target_rf.param_locals.get(&(item_id, idx))
                                && let Some(pname) = p.name
                            {
                                this.local_tys.insert(orig_lid, pty);
                                if let Some(p_rabi) = this.fn_abi_from_ty(pty) {
                                    this.local_fn_abis.insert(orig_lid, p_rabi);
                                }
                                let fresh_lid = LocalId(this.spec.next_synth_local);
                                this.spec.next_synth_local += 1;
                                this.local_tys.insert(fresh_lid, pty);
                                param_remap.insert(orig_lid, fresh_lid);
                                fresh_params.push((fresh_lid, pname, pty));
                            }
                        }

                        this.body.current_ret_ty = Some(ret_ty);
                        let mut fn_init_ambient = AmbientEffects::new(
                            f.kind == FnKind::Async,
                            has_explicit_eff && decl_effects.abi() == EffectAbi::WithCtx,
                        );
                        if has_explicit_eff && let Some(ask_row) = &decl_effects.ask {
                            fn_init_ambient.known_ask_fields =
                                this.unify.normalize_record_row(ask_row).fields;
                        }
                        this.body.ambient = fn_init_ambient;
                        let mut body = this.check_expr(f.body, ret_ty);
                        let _ = this.flush_ask_captures(true);
                        this.flush_throw_captures(true);
                        this.flush_dict_key_checks();
                        let fn_ambient = std::mem::replace(
                            &mut this.body.ambient,
                            AmbientEffects::new(false, false),
                        );

                        let final_effects = if has_explicit_eff {
                            this.verify_fn_effects(
                                &fn_ambient,
                                &decl_effects,
                                &orig_name,
                                fn_span,
                                false,
                                false,
                            );
                            decl_effects
                        } else {
                            this.effect_row_from_ambient(&fn_ambient)
                        };
                        let final_abi = final_effects.abi();
                        this.remap_unrolled_tir_locals(&mut body, Some(&param_remap));
                        this.normalize_tir_expr(&mut body);
                        (
                            param_tys,
                            ret_ty,
                            has_explicit_eff,
                            final_effects,
                            final_abi,
                            fresh_params,
                            body,
                        )
                    },
                );
                let spec_transparent_scopes: Vec<ScopeOwner> =
                    inner_ctx.transparent_scopes.iter().copied().collect();

                let norm_params: Vec<TyId> = param_tys
                    .into_iter()
                    .map(|p| self.unify.normalize(&mut self.state.tys, p))
                    .collect();
                let norm_ret = self.unify.normalize(&mut self.state.tys, ret_ty);
                let info = SpecializedFnInfo {
                    spec_def_id,
                    name: spec_name,
                    params: norm_params,
                    ret: norm_ret,
                    effects: final_effects,
                    abi: final_abi,
                    // Keep `in_progress: true` until `finalize_scc_group` actually runs at the
                    // SCC frame root so mutually-recursive members cannot leak unfinalized effects
                    // across closure/`try`/`provide` barriers.
                    in_progress: true,
                    has_explicit_effects: has_explicit_eff,
                };
                let fn_idx = self.spec.specialized_fns.len();
                self.spec.specialized_fns.push(TirFn {
                    def_id: spec_def_id,
                    name: spec_name,
                    visibility: Visibility::Private,
                    is_async: f.kind == FnKind::Async,
                    abi: final_abi,
                    params: fresh_params,
                    ret_ty: norm_ret,
                    body,
                    transparent_scopes: spec_transparent_scopes,
                });
                self.state.specializations.record(key.clone(), info.clone());
                if !runtime_tps.is_empty() {
                    self.register_specialized_fn_scheme(SpecSchemeSig {
                        spec_def_id,
                        is_async: f.kind == FnKind::Async,
                        params: &info.params,
                        ret: info.ret,
                        effects: &info.effects,
                        runtime_tps: &runtime_tps,
                        span,
                    });
                }
                self.record_completed_in_scc(key.clone(), spec_def_id, fn_idx);
                self.exit_specialization();
                self.finalize_scc_if_root(span);
                let body_hit_unfinalized = self.spec.hit_unfinalized;
                let final_cached = self.state.specializations.get(&key).unwrap_or(info);
                self.spec.hit_unfinalized =
                    prev_hit_unfinalized || (final_cached.in_progress && body_hit_unfinalized);
                if target_is_async
                    && !has_explicit_eff
                    && final_cached.in_progress
                    && body_hit_unfinalized
                {
                    return self.emit_spec_e0503(
                        format!(
                            "mutually recursive `async fn<comptime T: type>` `{orig_name}` requires an explicit effect signature"
                        ),
                        "mutually recursive specialized `async` call without explicit effects",
                        Some(
                            "annotate the function with explicit effects (`! { ... }`) so the `Task` error type is known at call sites",
                        ),
                        span,
                    );
                }
                final_cached
            }
        };

        self.finish_specialized_call(SpecCallSite {
            def_id,
            call_expr_id: _call_expr_id,
            spec_info: &spec_info,
            has_runtime_tps: !runtime_tps.is_empty(),
            runtime_explicit_args: runtime_explicit_args.as_deref(),
            pre_checked_args,
            args,
            span,
        })
    }

    #[inline(never)]
    fn infer_comptime_type_args(
        &mut self,
        def_id: DefId,
        tp_ids: &[TypeParamId],
        comptime_tps: &[TypeParamId],
        args: &[ExprId],
    ) -> (FxIndexMap<TypeParamId, TyId>, Vec<TirExpr>) {
        // Argument-driven inference for `fn<comptime T: type, ...>`: instantiate all type,
        // row, and effect parameters from the template's `FnScheme` so mixed signatures
        // (e.g. `fn<comptime T: type, ..E>`) infer `comptime` type parameters cleanly.
        let scheme_opt = self.state.fn_schemes.get(&def_id).cloned();
        let mut ty_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut rec_map: FxIndexMap<TypeParamId, RecordRow> = fx_index_map();
        let mut var_map: FxIndexMap<TypeParamId, VariantRow> = fx_index_map();
        let mut eff_map: FxIndexMap<TypeParamId, EffectRow> = fx_index_map();
        for &tp in tp_ids {
            let kind = self.resolved.type_params[tp.0 as usize].kind;
            if kind == TypeParamKind::Row {
                if let Some(scheme) = &scheme_opt {
                    self.instantiate_fresh_row_param(
                        scheme,
                        tp,
                        false,
                        &mut rec_map,
                        &mut var_map,
                        &mut eff_map,
                    );
                } else {
                    let rv = self.unify.fresh_row_var(RowKind::Record, fx_index_set());
                    rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                }
            } else {
                let fv = self.unify.fresh_var(&mut self.state.tys);
                ty_map.insert(tp, fv);
            }
        }
        let template_ty = self
            .state
            .def_tys
            .get(&def_id)
            .copied()
            .unwrap_or(self.state.tys.error);
        let inst_ty =
            self.state
                .tys
                .substitute_maps(template_ty, &ty_map, &rec_map, &var_map, &eff_map);
        let inst_head = self.expand_head(inst_ty);
        let inst_params = match self.state.tys.get(inst_head).clone() {
            TyKind::Fn { params, .. } => params,
            _ => Vec::new(),
        };
        let mut synth_args = Vec::with_capacity(args.len());
        let mut arg_abis = Vec::with_capacity(args.len());
        self.unify.enter_effect_join(&self.state.tys, &inst_params);
        for (idx, &arg_id) in args.iter().enumerate() {
            let arg_expr = if let Some(&p_ty) = inst_params.get(idx) {
                self.check_expr(arg_id, p_ty)
            } else {
                self.synth_expr(arg_id)
            };
            let abi = self.expr_runtime_abi(&arg_expr);
            synth_args.push(arg_expr);
            arg_abis.push(abi);
        }
        self.unify.exit_effect_join();
        for ((arg_expr, actual_opt), &p_ty) in synth_args.iter_mut().zip(arg_abis).zip(&inst_params)
        {
            if let Some(actual) = actual_opt
                && let Some(target_rabi) = self.fn_abi_from_ty(p_ty)
            {
                let ahead = self.expand_head(arg_expr.ty);
                if !matches!(self.state.tys.get(ahead), TyKind::Never) {
                    let placeholder = TirExpr {
                        ty: arg_expr.ty,
                        span: arg_expr.span,
                        kind: TirExprKind::Error,
                    };
                    let moved = std::mem::replace(arg_expr, placeholder);
                    *arg_expr = self.adapt_fn_expr_from_abi(moved, &actual, &target_rabi);
                    arg_expr.ty = self.unify.normalize(&mut self.state.tys, p_ty);
                }
            }
        }
        let mut tp_bindings = fx_index_map();
        for &tp in comptime_tps {
            let resolved_ty = self.unify.normalize(&mut self.state.tys, ty_map[&tp]);
            tp_bindings.insert(tp, resolved_ty);
        }
        (tp_bindings, synth_args)
    }

    #[inline(never)]
    fn register_specialized_fn_scheme(&mut self, sig: SpecSchemeSig<'_>) {
        let fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async: sig.is_async,
            params: sig.params.to_vec(),
            ret: sig.ret,
            effects: sig.effects.clone(),
        });
        let rc = self.collect_row_constraints(fn_ty, sig.span);
        let runtime_abi =
            self.build_runtime_abi(sig.is_async, sig.effects.abi(), sig.params, sig.ret);
        self.state.fn_schemes.insert(
            sig.spec_def_id,
            FnScheme {
                ty: fn_ty,
                type_params: sig.runtime_tps.to_vec(),
                param_lacks: rc.param_lacks,
                row_kinds: rc.row_kinds,
                effect_params: rc.effect_params,
                container_effect_params: rc.container_effect_params,
                error_row_params: rc.error_row_params,
                runtime_abi,
            },
        );
    }

    #[inline(never)]
    fn finish_specialized_call(&mut self, site: SpecCallSite<'_>) -> TirExpr {
        let SpecCallSite {
            def_id,
            call_expr_id,
            spec_info,
            has_runtime_tps,
            runtime_explicit_args,
            pre_checked_args,
            args,
            span,
        } = site;
        let is_async =
            self.state.def_tys.get(&def_id).is_some_and(|&ty| {
                matches!(self.state.tys.get(ty), TyKind::Fn { is_async: true, .. })
            });
        let spec_fn_ty = if has_runtime_tps {
            let explicit = runtime_explicit_args.map(|a| (call_expr_id, a));
            self.instantiate_fn(spec_info.spec_def_id, explicit, span)
        } else {
            self.state.tys.alloc(TyKind::Fn {
                is_async,
                params: spec_info.params.clone(),
                ret: spec_info.ret,
                effects: spec_info.effects.clone(),
            })
        };
        let callee_expr = TirExpr {
            ty: spec_fn_ty,
            span,
            kind: TirExprKind::DefRef(spec_info.spec_def_id),
        };
        if let Some(mut tir_args) = pre_checked_args {
            let callee_rabi = self.expr_runtime_abi(&callee_expr);
            let callee_head = self.expand_head(callee_expr.ty);
            let (inst_params, inst_ret, inst_effects) =
                match self.state.tys.get(callee_head).clone() {
                    TyKind::Fn {
                        params,
                        ret,
                        effects,
                        ..
                    } => (params, ret, effects),
                    _ => (
                        spec_info.params.clone(),
                        spec_info.ret,
                        spec_info.effects.clone(),
                    ),
                };
            if inst_params.len() != tir_args.len() {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0301,
                        format!(
                            "expected {} argument(s), found {}",
                            inst_params.len(),
                            tir_args.len()
                        ),
                    )
                    .with_primary_label(span, "argument count mismatch"),
                );
            }
            let mut arg_abis = Vec::with_capacity(tir_args.len());
            self.unify.enter_effect_join(&self.state.tys, &inst_params);
            for (idx, (arg_expr, &exp_ty)) in tir_args.iter_mut().zip(&inst_params).enumerate() {
                if let Some((EffectAbi::WithCtx, _)) = callee_rabi
                    .as_ref()
                    .and_then(|s| s.param_abis.get(idx).copied().flatten())
                {
                    self.pin_arg_effect_var_for_with_ctx(arg_expr);
                }
                arg_abis.push(self.expr_runtime_abi(arg_expr));
                self.unify(exp_ty, arg_expr.ty, arg_expr.span);
            }
            self.unify.exit_effect_join();
            for (idx, ((arg_expr, actual_opt), &exp_ty)) in tir_args
                .iter_mut()
                .zip(arg_abis)
                .zip(&inst_params)
                .enumerate()
            {
                let target_rabi = if let Some((req_abi, pcount)) = callee_rabi
                    .as_ref()
                    .and_then(|s| s.param_abis.get(idx).copied().flatten())
                {
                    let mut target = self.fn_abi_from_ty(exp_ty).unwrap_or(FnRuntimeAbi {
                        is_async: false,
                        abi: req_abi,
                        param_abis: vec![None; pcount],
                        ret_abi: None,
                    });
                    target.abi = req_abi;
                    Some(target)
                } else {
                    self.fn_abi_from_ty(exp_ty)
                };
                if let Some(actual) = actual_opt
                    && let Some(target_rabi) = target_rabi
                {
                    let ahead = self.expand_head(arg_expr.ty);
                    if !matches!(self.state.tys.get(ahead), TyKind::Never) {
                        let placeholder = TirExpr {
                            ty: arg_expr.ty,
                            span: arg_expr.span,
                            kind: TirExprKind::Error,
                        };
                        let moved = std::mem::replace(arg_expr, placeholder);
                        *arg_expr = self.adapt_fn_expr_from_abi(moved, &actual, &target_rabi);
                        arg_expr.ty = self.unify.normalize(&mut self.state.tys, exp_ty);
                    }
                }
            }
            let norm_effects = self.normalize_and_validate_effect_row(&inst_effects, span);
            self.merge_effect_row_into_ambient(&norm_effects, true, !is_async, span);
            let ret_norm = self.unify.normalize(&mut self.state.tys, inst_ret);
            let call_ty = if is_async {
                let err_ty = self.async_task_err_ty(&norm_effects, span);
                self.state.tys.alloc(TyKind::Task {
                    ok: ret_norm,
                    err: err_ty,
                })
            } else {
                ret_norm
            };
            let call_expr = TirExpr {
                ty: call_ty,
                span,
                kind: TirExprKind::Call {
                    callee: Box::new(callee_expr),
                    callee_abi: spec_info.abi,
                    is_async_call: is_async,
                    immediate_await: false,
                    args: tir_args,
                },
            };
            if !is_async
                && let Some((actual_ret_abi, r_pcount)) =
                    callee_rabi.as_ref().and_then(|s| s.ret_abi)
            {
                let call_head = self.expand_head(call_ty);
                let ret_uncommitted = matches!(
                    self.state.tys.get(call_head).clone(),
                    TyKind::Fn { ref effects, .. }
                        if !self
                            .unify
                            .is_effect_row_abi_committed(&self.unify.normalize_effect_row(effects))
                );
                if actual_ret_abi == EffectAbi::WithCtx && ret_uncommitted {
                    self.pin_fn_uncommitted_eff_var(call_ty);
                    call_expr
                } else if let Some(expected_ret_rabi) = self.fn_abi_from_ty(call_ty)
                    && actual_ret_abi != expected_ret_rabi.abi
                {
                    TirExpr {
                        ty: call_ty,
                        span,
                        kind: TirExprKind::EffectAdapt {
                            inner: Box::new(call_expr),
                            is_async: expected_ret_rabi.is_async,
                            outer_abi: expected_ret_rabi.abi,
                            inner_abi: actual_ret_abi,
                            param_adapts: vec![FnParamAdapt::Pass; r_pcount],
                            ret_adapt: None,
                        },
                    }
                } else {
                    call_expr
                }
            } else {
                call_expr
            }
        } else {
            self.finish_call_expr(callee_expr, args, span)
        }
    }

    pub(super) fn collect_ancestor_scopes(&self, def_id: DefId) -> FxIndexSet<ScopeOwner> {
        let mut scopes = fx_index_set();
        let def_info = &self.resolved.defs[def_id.0 as usize];
        scopes.insert(ScopeOwner::File(def_info.file));
        let mut cur = def_info.owner;
        for _ in 0..64 {
            scopes.insert(cur);
            match cur {
                ScopeOwner::File(_) => break,
                ScopeOwner::InlineMod(mod_def) => {
                    cur = self.resolved.defs[mod_def.0 as usize].owner;
                }
            }
        }
        scopes
    }

    pub(crate) fn require_exact_canon_ty(&mut self, ty: TyId, span: Span) -> Option<CanonTy> {
        if let Some(canon) = self.unify.canonical_ty_exact(&self.state.tys, ty, 64) {
            Some(canon)
        } else {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0504,
                    "type structural depth limit exceeded during comptime specialization",
                )
                .with_primary_label(span, "type too deeply nested for specialization"),
            );
            None
        }
    }

    pub(crate) fn enter_specialization(&mut self, span: Span) -> bool {
        const MAX_SPEC_DEPTH: u32 = 32;
        if self.spec.depth >= MAX_SPEC_DEPTH {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0504,
                    format!(
                        "comptime specialization recursion depth limit ({MAX_SPEC_DEPTH}) exceeded (possible infinite generic expansion)"
                    ),
                )
                .with_primary_label(span, "specialization recursion limit exceeded"),
            );
            return false;
        }
        self.spec.depth += 1;
        true
    }

    pub(crate) fn exit_specialization(&mut self) {
        self.spec.depth = self.spec.depth.saturating_sub(1);
    }

    #[cold]
    #[inline(never)]
    pub(super) fn emit_spec_e0503(
        &mut self,
        msg: String,
        label: &str,
        note: Option<&str>,
        span: Span,
    ) -> TirExpr {
        let mut diag = Diagnostic::error(ErrorCode::E0503, msg).with_primary_label(span, label);
        if let Some(note) = note {
            diag = diag.with_note(note);
        }
        self.state.diagnostics.push(diag);
        TirExpr {
            ty: self.state.tys.error,
            span,
            kind: TirExprKind::Error,
        }
    }

    pub(crate) fn sorted_reflect_caller_scopes(&self) -> Vec<ScopeOwner> {
        let mut scopes: Vec<ScopeOwner> = self.body.reflect_caller_scopes.iter().copied().collect();
        scopes.sort();
        scopes
    }

    pub(crate) fn push_scc_frame(&mut self) {
        self.spec
            .scc_stack
            .push((self.spec.depth, self.spec.effect_barrier_depth, Vec::new()));
    }

    pub(crate) fn pop_and_finalize_scc_frame(&mut self, span: Span) {
        if let Some((_, _, group)) = self.spec.scc_stack.pop()
            && !group.is_empty()
        {
            self.finalize_scc_group(group, span);
        }
    }

    pub(crate) fn record_completed_in_scc(
        &mut self,
        key: SpecializeKey,
        def_id: DefId,
        fn_idx: usize,
    ) {
        if self.spec.scc_stack.is_empty() {
            self.spec
                .scc_stack
                .push((0, self.spec.effect_barrier_depth, Vec::new()));
        }
        if let Some((_, _, list)) = self.spec.scc_stack.last_mut() {
            list.push((key, def_id, fn_idx));
        }
    }

    /// When a specialization finishes at the current SCC frame's base depth, run a monotone effect
    /// & ABI fixpoint across all functions produced in that group so recursive/mutually recursive
    /// specializations propagate `Ask` / `Throw` effects and `WithCtx` ABI consistently.
    pub(crate) fn finalize_scc_if_root(&mut self, span: Span) {
        let should_run = self
            .spec
            .scc_stack
            .last()
            .is_some_and(|(base_depth, _, list)| {
                *base_depth == self.spec.depth && !list.is_empty()
            });
        if !should_run {
            return;
        }
        if let Some((_, _, list)) = self.spec.scc_stack.last_mut() {
            let group = std::mem::take(list);
            self.finalize_scc_group(group, span);
        }
    }

    pub(super) fn finalize_scc_group(&mut self, group: Vec<SpecSccEntry>, span: Span) {
        if group.is_empty() {
            return;
        }
        if group.len() <= 1 && self.spec.specialized_fns.get(group[0].2).is_none() {
            return;
        }

        let mut def_to_idx: FxIndexMap<DefId, usize> = fx_index_map();
        let mut infos: Vec<(SpecializeKey, DefId, usize, SpecializedFnInfo)> = Vec::new();
        for (key, def_id, fn_idx) in group {
            if let Some(info) = self.state.specializations.get(&key) {
                def_to_idx.insert(def_id, infos.len());
                infos.push((key, def_id, fn_idx, info));
            }
        }

        // Collect direct specialized-fn call edges outside effect barriers (`Provide`/`Try`/`Closure`).
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); infos.len()];
        for (caller_pos, &(_, _, fn_idx, _)) in infos.iter().enumerate() {
            let mut callees = Vec::new();
            collect_spec_callees(&self.spec.specialized_fns[fn_idx].body, &mut callees);
            for callee_def in callees {
                if let Some(&callee_pos) = def_to_idx.get(&callee_def) {
                    edges[caller_pos].push(callee_pos);
                }
            }
        }

        // Monotone fixpoint loop: propagate inferred `Ask` & `Throw` across unbarriered SCC edges.
        // Callees with explicit `! { ... }` annotations already merged their fixed signature at
        // call sites and cannot widen here; explicit callers must NOT be silently widened.
        let mut changed = true;
        let mut reported_mismatch: FxIndexSet<(usize, Symbol)> = fx_index_set();
        let mut reported_undeclared_ask: FxIndexSet<(usize, Symbol)> = fx_index_set();
        let mut reported_undeclared_throw: FxIndexSet<(usize, Symbol)> = fx_index_set();
        while changed {
            changed = false;
            for caller_pos in 0..infos.len() {
                let caller_explicit = infos[caller_pos].3.has_explicit_effects;
                let caller_name = self.interner.resolve(infos[caller_pos].3.name).to_owned();
                let mut caller_eff = infos[caller_pos].3.effects.clone();
                let mut grew = false;
                for &callee_pos in &edges[caller_pos] {
                    if infos[callee_pos].3.has_explicit_effects {
                        continue;
                    }
                    let callee_eff = infos[callee_pos].3.effects.clone();
                    if let Some(ar) = &callee_eff.ask {
                        let rec = self.unify.normalize_record_row(ar);
                        if caller_explicit {
                            let decl_ask = caller_eff
                                .ask
                                .as_ref()
                                .map(|r| self.unify.normalize_record_row(r));
                            for (k, v) in rec.fields {
                                if let Some(da) = &decl_ask
                                    && let Some(&prev) = da.fields.get(&k)
                                {
                                    self.unify(prev, v, span);
                                } else if reported_undeclared_ask.insert((caller_pos, k)) {
                                    let fname = self.interner.resolve(k).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0401,
                                            format!(
                                                "undeclared `Ask` context field `{fname}` propagated via recursive specialization in `{caller_name}`"
                                            ),
                                        )
                                        .with_primary_label(span, "undeclared `Ask` propagated"),
                                    );
                                }
                            }
                        } else {
                            match &mut caller_eff.ask {
                                Some(cur) => {
                                    for (k, v) in rec.fields {
                                        if let Some(&prev) = cur.fields.get(&k) {
                                            self.unify(prev, v, span);
                                        } else {
                                            cur.fields.insert(k, v);
                                            grew = true;
                                        }
                                    }
                                }
                                None if !rec.fields.is_empty() => {
                                    caller_eff.ask = Some(RecordRow::closed(rec.fields));
                                    grew = true;
                                }
                                None => {}
                            }
                        }
                    }
                    let callee_is_async = self.spec.specialized_fns[infos[callee_pos].2].is_async;
                    if !callee_is_async && let Some(vr) = &callee_eff.throw {
                        let var = self.unify.normalize_variant_row(vr);
                        if caller_explicit {
                            let decl_throw = caller_eff
                                .throw
                                .as_ref()
                                .map(|v| self.unify.normalize_variant_row(v));
                            for (tag, p) in var.cases {
                                if let Some(dt) = &decl_throw
                                    && let Some(&prev) = dt.cases.get(&tag)
                                {
                                    match (prev, p) {
                                        (Some(t1), Some(t2)) => self.unify(t1, t2, span),
                                        (None, None) => {}
                                        _ => {
                                            if reported_mismatch.insert((caller_pos, tag)) {
                                                let tname = self.interner.resolve(tag).to_owned();
                                                self.state.diagnostics.push(
                                                    Diagnostic::error(
                                                        ErrorCode::E0312,
                                                        format!(
                                                            "variant tag `#{tname}` thrown with inconsistent payload across recursive specialization"
                                                        ),
                                                    )
                                                    .with_primary_label(span, "payload mismatch"),
                                                );
                                            }
                                        }
                                    }
                                } else if reported_undeclared_throw.insert((caller_pos, tag)) {
                                    let tname = self.interner.resolve(tag).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0402,
                                            format!(
                                                "undeclared `Throw` variant `#{tname}` propagated via recursive specialization in `{caller_name}`"
                                            ),
                                        )
                                        .with_primary_label(span, "undeclared `Throw` propagated"),
                                    );
                                }
                            }
                        } else {
                            match &mut caller_eff.throw {
                                Some(cur) => {
                                    for (tag, p) in var.cases {
                                        if let Some(&prev) = cur.cases.get(&tag) {
                                            match (prev, p) {
                                                (Some(t1), Some(t2)) => self.unify(t1, t2, span),
                                                (None, None) => {}
                                                _ => {
                                                    if reported_mismatch.insert((caller_pos, tag)) {
                                                        let tname =
                                                            self.interner.resolve(tag).to_owned();
                                                        self.state.diagnostics.push(
                                                            Diagnostic::error(
                                                                ErrorCode::E0312,
                                                                format!(
                                                                    "variant tag `#{tname}` thrown with inconsistent payload across recursive specialization"
                                                                ),
                                                            )
                                                            .with_primary_label(
                                                                span,
                                                                "payload mismatch",
                                                            ),
                                                        );
                                                    }
                                                }
                                            }
                                        } else {
                                            cur.cases.insert(tag, p);
                                            grew = true;
                                        }
                                    }
                                }
                                None if !var.cases.is_empty() => {
                                    caller_eff.throw = Some(VariantRow::closed(var.cases));
                                    grew = true;
                                }
                                None => {}
                            }
                        }
                    }
                }
                if grew {
                    infos[caller_pos].3.effects = caller_eff;
                    changed = true;
                }
            }
        }

        // Compute final ABIs, update cache & def_tys/fn_schemes, patch TirFn bodies, and register
        // finalized specializations in `ctfe_fns` so compile-time evaluation can invoke them.
        let mut final_abis: FxIndexMap<DefId, EffectAbi> = fx_index_map();
        let mut finalized_entries: Vec<(DefId, usize)> = Vec::with_capacity(infos.len());
        for (key, def_id, fn_idx, mut info) in infos {
            let new_abi = info.effects.abi();
            info.abi = new_abi;
            info.in_progress = false;
            self.spec.barrier_depth_by_def.shift_remove(&def_id);
            final_abis.insert(def_id, new_abi);
            let is_async = self.spec.specialized_fns[fn_idx].is_async;
            self.spec.specialized_fns[fn_idx].abi = new_abi;
            let fn_ty = self.state.tys.alloc(TyKind::Fn {
                is_async,
                params: info.params.clone(),
                ret: info.ret,
                effects: info.effects.clone(),
            });
            self.state.def_tys.insert(def_id, fn_ty);
            if let Some(prev_scheme) = self.state.fn_schemes.get(&def_id).cloned() {
                let rc = self.collect_row_constraints(fn_ty, span);
                let runtime_abi = self.build_runtime_abi(is_async, new_abi, &info.params, info.ret);
                self.state.fn_schemes.insert(
                    def_id,
                    FnScheme {
                        ty: fn_ty,
                        type_params: prev_scheme.type_params,
                        param_lacks: rc.param_lacks,
                        row_kinds: rc.row_kinds,
                        effect_params: rc.effect_params,
                        container_effect_params: rc.container_effect_params,
                        error_row_params: rc.error_row_params,
                        runtime_abi,
                    },
                );
            }
            self.state.specializations.record(key, info);
            finalized_entries.push((def_id, fn_idx));
        }
        for (def_id, fn_idx) in finalized_entries {
            let fn_abi = final_abis[&def_id];
            let sf = &mut self.spec.specialized_fns[fn_idx];
            patch_scc_expr(&mut sf.body, &final_abis, fn_abi == EffectAbi::WithCtx);
            self.state.ctfe_fns.insert(def_id, sf.clone());
        }
    }
}

struct SpecCalleeCollector<'a> {
    out: &'a mut Vec<DefId>,
}

impl TirVisitor for SpecCalleeCollector<'_> {
    fn visit_expr(&mut self, expr: &TirExpr) {
        match &expr.kind {
            TirExprKind::Call { callee, .. } => {
                if let TirExprKind::DefRef(d) = callee.kind {
                    self.out.push(d);
                }
                walk_expr(self, expr);
            }
            // `Provide.body`, `Try.body`, and `Closure.body` are guarded by `with_effect_barrier`,
            // which already finalizes inner SCCs and forbids unfinalized outer recursion.
            TirExprKind::Provide { env, .. } => {
                self.visit_expr(env);
            }
            TirExprKind::Try { arms, .. } => {
                for arm in arms {
                    self.visit_match_arm(arm);
                }
            }
            TirExprKind::Closure { .. } => {}
            _ => walk_expr(self, expr),
        }
    }
}

fn collect_spec_callees(expr: &TirExpr, out: &mut Vec<DefId>) {
    let mut collector = SpecCalleeCollector { out };
    collector.visit_expr(expr);
}

struct SccPatcher<'a> {
    final_abis: &'a FxIndexMap<DefId, EffectAbi>,
    enclosing_has_ctx: bool,
}

impl TirMutVisitor for SccPatcher<'_> {
    fn visit_expr_mut(&mut self, expr: &mut TirExpr) {
        match &mut expr.kind {
            TirExprKind::Call {
                callee, callee_abi, ..
            } => {
                if let TirExprKind::DefRef(d) = callee.kind
                    && let Some(&abi) = self.final_abis.get(&d)
                {
                    *callee_abi = abi;
                }
                walk_expr_mut(self, expr);
            }
            TirExprKind::Provide {
                env,
                body,
                has_outer_ctx,
            } => {
                if self.enclosing_has_ctx {
                    *has_outer_ctx = true;
                }
                self.visit_expr_mut(env);
                let prev = self.enclosing_has_ctx;
                self.enclosing_has_ctx = true;
                self.visit_expr_mut(body);
                self.enclosing_has_ctx = prev;
            }
            TirExprKind::Closure { abi, body, .. } => {
                let prev = self.enclosing_has_ctx;
                self.enclosing_has_ctx = *abi == EffectAbi::WithCtx;
                self.visit_expr_mut(body);
                self.enclosing_has_ctx = prev;
            }
            _ => walk_expr_mut(self, expr),
        }
    }
}

fn patch_scc_expr(
    expr: &mut TirExpr,
    final_abis: &FxIndexMap<DefId, EffectAbi>,
    enclosing_has_ctx: bool,
) {
    let mut patcher = SccPatcher {
        final_abis,
        enclosing_has_ctx,
    };
    patcher.visit_expr_mut(expr);
}
