//! Declaration collection, guarded recursion validation, signature lowering, and top-level item checking.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, DefKind, LocalId, PrimTy, Res, ScopeOwner, TypeParamId};

use crate::abi::FnScheme;
use crate::tir::*;
use crate::ty::{AliasDefInfo, EffectAbi, EffectRow, OpaqueDefInfo, TyId, TyKind};

use super::{AliasTargetState, AmbientEffects, BodyCtx, Checker};

impl Checker<'_> {
    pub(super) fn collect_type_decls(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let span = self.hir.source_map.item_span(item_id);
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => self.collect_type_decls(&m.items),
                ItemKind::TypeAlias(t) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.decls.alias_exprs.insert(def_id, (t.ty, span));
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.decls.opaque_exprs.insert(def_id, (o.underlying, span));
                        let def_info = &self.resolved.defs[def_id.0 as usize];
                        let Some(name) = def_info.name.symbol() else {
                            continue;
                        };
                        let type_params = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let placeholder = self.state.tys.error;
                        self.state.tys.opaque_defs.insert(
                            def_id,
                            OpaqueDefInfo {
                                def_id,
                                name,
                                owner: def_info.owner,
                                type_params,
                                underlying: placeholder,
                            },
                        );
                    }
                }
                ItemKind::ExternType(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id)
                        && let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol()
                    {
                        self.state.tys.extern_names.insert(def_id, name);
                    }
                }
                _ => {}
            }
        }
    }

    /// Detect unguarded cyclic `type` / `opaque type` declarations (`E0330`) and mark guarded
    /// recursive `type` aliases (such as `Json::Value`) for lazy `TyKind::Alias` representation.
    pub(super) fn check_guarded_recursion(&mut self) {
        // 1. Solve per-parameter unguardedness to a monotone fixpoint across all `type` / `opaque type`
        // definitions so generic constructor-guarded wrappers (e.g. `type Box<T> = { value: T }`)
        // act as guards for `type Node = Box<Node>` while pass-through aliases (`type Id<T> = T`) do not.
        let mut local_unguarded_params: FxIndexMap<DefId, FxIndexSet<usize>> = fx_index_map();
        let type_def_exprs: Vec<(DefId, TypeExprId)> = self
            .decls
            .alias_exprs
            .iter()
            .chain(self.decls.opaque_exprs.iter())
            .map(|(&def_id, &(ty_id, _))| (def_id, ty_id))
            .collect();
        for &(def_id, _) in &type_def_exprs {
            local_unguarded_params.insert(def_id, fx_index_set());
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &(def_id, ty_id) in &type_def_exprs {
                let Some(owner_params) = self.resolved.item_type_params.get(&def_id) else {
                    continue;
                };
                if owner_params.is_empty() {
                    continue;
                }
                let mut found = fx_index_set();
                self.collect_unguarded_params_in_expr(
                    ty_id,
                    owner_params,
                    &local_unguarded_params,
                    &mut found,
                );
                let entry = local_unguarded_params.entry(def_id).or_default();
                for idx in found {
                    if entry.insert(idx) {
                        changed = true;
                    }
                }
            }
        }
        for (def_id, indices) in &local_unguarded_params {
            self.state
                .type_unguarded_params
                .insert(*def_id, indices.clone());
        }

        // 2. Build unguarded adjacency (direct TypeExpr::Path without crossing constructors)
        let mut unguarded_edges: FxIndexMap<DefId, Vec<DefId>> = fx_index_map();
        let mut all_alias_edges: FxIndexMap<DefId, Vec<DefId>> = fx_index_map();

        for (&def_id, &(ty_id, _)) in &self.decls.alias_exprs {
            let mut ung = Vec::new();
            let mut all = Vec::new();
            self.collect_type_deps(ty_id, false, &mut ung, &mut all);
            unguarded_edges.insert(def_id, ung);
            all_alias_edges.insert(def_id, all);
        }
        for (&def_id, &(ty_id, _)) in &self.decls.opaque_exprs {
            let mut ung = Vec::new();
            let mut all = Vec::new();
            self.collect_type_deps(ty_id, false, &mut ung, &mut all);
            unguarded_edges.insert(def_id, ung);
        }

        // Check unguarded cycles (E0330)
        let all_defs: Vec<DefId> = unguarded_edges.keys().copied().collect();
        for start in all_defs {
            if self.can_reach(start, start, &unguarded_edges) {
                self.decls.unguarded_bad.insert(start);
                let span = self
                    .decls
                    .alias_exprs
                    .get(&start)
                    .or_else(|| self.decls.opaque_exprs.get(&start))
                    .map_or_else(|| self.resolved.defs[start.0 as usize].span, |&(_, s)| s);
                let name = self.resolved.defs[start.0 as usize]
                    .name
                    .display(self.interner)
                    .into_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0330,
                        format!("unguarded cyclic type alias `{name}`"),
                    )
                    .with_primary_label(span, "type cycles without a constructor guard")
                    .with_note("recursive type aliases must pass through a variant, record, tuple, Array, Dict, Task, or function constructor"),
                );
            }
        }

        // Identify guarded recursive aliases (reachable from self in full alias graph)
        let alias_defs: Vec<DefId> = self.decls.alias_exprs.keys().copied().collect();
        for start in alias_defs {
            if !self.decls.unguarded_bad.contains(&start)
                && self.can_reach(start, start, &all_alias_edges)
            {
                self.decls.recursive_aliases.insert(start);
                let def_info = &self.resolved.defs[start.0 as usize];
                let Some(name) = def_info.name.symbol() else {
                    continue;
                };
                let type_params = self
                    .resolved
                    .item_type_params
                    .get(&start)
                    .cloned()
                    .unwrap_or_default();
                let placeholder = self.state.tys.error;
                self.state.tys.alias_defs.insert(
                    start,
                    AliasDefInfo {
                        def_id: start,
                        name,
                        type_params,
                        target: placeholder,
                        is_recursive: true,
                    },
                );
            }
        }
    }

    fn collect_unguarded_params_in_expr(
        &self,
        ty_id: TypeExprId,
        owner_params: &[TypeParamId],
        local_unguarded: &FxIndexMap<DefId, FxIndexSet<usize>>,
        out: &mut FxIndexSet<usize>,
    ) {
        if let TypeExpr::Path { args, .. } = &self.hir.types[ty_id] {
            match self.rf.type_res.get(&ty_id) {
                Some(&Res::TypeParam(tp)) => {
                    if let Some(idx) = owner_params.iter().position(|&p| p == tp) {
                        out.insert(idx);
                    }
                }
                Some(&Res::Def(DefKind::TypeAlias | DefKind::OpaqueType, target)) => {
                    let target_unguarded = local_unguarded
                        .get(&target)
                        .or_else(|| self.state.type_unguarded_params.get(&target));
                    if let Some(indices) = target_unguarded {
                        for (idx, arg) in args.iter().enumerate() {
                            if indices.contains(&idx)
                                && let TypeArg::Type(t) = arg
                            {
                                self.collect_unguarded_params_in_expr(
                                    *t,
                                    owner_params,
                                    local_unguarded,
                                    out,
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    pub(super) fn collect_type_deps(
        &self,
        ty_id: TypeExprId,
        guarded: bool,
        unguarded_out: &mut Vec<DefId>,
        all_out: &mut Vec<DefId>,
    ) {
        match &self.hir.types[ty_id] {
            TypeExpr::Path { args, .. } => {
                if let Some(&Res::Def(kind, target)) = self.rf.type_res.get(&ty_id) {
                    if matches!(kind, DefKind::TypeAlias | DefKind::OpaqueType) {
                        if !guarded {
                            unguarded_out.push(target);
                        }
                        if kind == DefKind::TypeAlias {
                            all_out.push(target);
                        }
                    }
                    let target_unguarded = matches!(kind, DefKind::TypeAlias | DefKind::OpaqueType)
                        .then(|| self.state.type_unguarded_params.get(&target))
                        .flatten();
                    for (idx, arg) in args.iter().enumerate() {
                        if let TypeArg::Type(t) = arg {
                            let arg_guarded = guarded
                                || matches!(kind, DefKind::ExternType)
                                || (matches!(kind, DefKind::TypeAlias | DefKind::OpaqueType)
                                    && target_unguarded.is_some_and(|s| !s.contains(&idx)));
                            self.collect_type_deps(*t, arg_guarded, unguarded_out, all_out);
                        }
                    }
                } else {
                    // Builtin containers (Array, Dict, Task, Option, Result) act as guards!
                    let arg_guarded = guarded
                        || matches!(
                            self.rf.type_res.get(&ty_id),
                            Some(Res::Prim(
                                PrimTy::Array
                                    | PrimTy::Dict
                                    | PrimTy::Task
                                    | PrimTy::Option
                                    | PrimTy::Result
                            ))
                        );
                    for arg in args {
                        if let TypeArg::Type(t) = arg {
                            self.collect_type_deps(*t, arg_guarded, unguarded_out, all_out);
                        }
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                for &e in elems {
                    self.collect_type_deps(e, true, unguarded_out, all_out);
                }
            }
            TypeExpr::Record { fields, .. } => {
                for &(_, fty) in fields {
                    self.collect_type_deps(fty, true, unguarded_out, all_out);
                }
            }
            TypeExpr::Variant { cases, .. } => {
                for &(_, p) in cases {
                    if let Some(pty) = p {
                        self.collect_type_deps(pty, true, unguarded_out, all_out);
                    }
                }
            }
            TypeExpr::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                for &p in params {
                    self.collect_type_deps(p, true, unguarded_out, all_out);
                }
                self.collect_type_deps(*ret, true, unguarded_out, all_out);
                for eff in effects {
                    match eff {
                        EffectItem::Ask(t) | EffectItem::Throw(t) => {
                            self.collect_type_deps(*t, true, unguarded_out, all_out);
                        }
                        EffectItem::RowVar(_) => {}
                    }
                }
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    pub(super) fn can_reach(
        &self,
        start: DefId,
        goal: DefId,
        edges: &FxIndexMap<DefId, Vec<DefId>>,
    ) -> bool {
        let mut stack = Vec::new();
        let mut visited = fx_index_set();
        if let Some(nexts) = edges.get(&start) {
            stack.extend(nexts.iter().copied());
        }
        while let Some(cur) = stack.pop() {
            if cur == goal {
                return true;
            }
            if !visited.insert(cur) {
                continue;
            }
            if let Some(nexts) = edges.get(&cur) {
                stack.extend(nexts.iter().copied());
            }
        }
        false
    }

    pub(super) fn resolve_alias_target(&mut self, def_id: DefId) -> TyId {
        if self.decls.unguarded_bad.contains(&def_id) {
            return self.state.tys.error;
        }
        match self.decls.alias_states.get(&def_id).copied() {
            Some(AliasTargetState::Resolved(target)) => return target,
            Some(AliasTargetState::InProgress) => {
                let span = self
                    .decls
                    .alias_exprs
                    .get(&def_id)
                    .map_or_else(|| self.resolved.defs[def_id.0 as usize].span, |&(_, s)| s);
                let name = self.resolved.defs[def_id.0 as usize]
                    .name
                    .display(self.interner)
                    .into_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0330,
                        format!("cyclic type alias `{name}` could not be resolved"),
                    )
                    .with_primary_label(span, "cyclic type alias"),
                );
                return self.state.tys.error;
            }
            None => {}
        }
        let Some(&(ty_expr_id, _)) = self.decls.alias_exprs.get(&def_id) else {
            return self
                .state
                .tys
                .alias_defs
                .get(&def_id)
                .map_or(self.state.tys.error, |info| info.target);
        };
        self.decls
            .alias_states
            .insert(def_id, AliasTargetState::InProgress);
        let target = self.lower_type_expr(ty_expr_id);
        self.decls
            .alias_states
            .insert(def_id, AliasTargetState::Resolved(target));

        let def_info = &self.resolved.defs[def_id.0 as usize];
        let type_params = self
            .resolved
            .item_type_params
            .get(&def_id)
            .cloned()
            .unwrap_or_default();
        let is_recursive = self.decls.recursive_aliases.contains(&def_id);
        if let Some(name) = def_info.name.symbol() {
            self.state.tys.alias_defs.insert(
                def_id,
                AliasDefInfo {
                    def_id,
                    name,
                    type_params,
                    target,
                    is_recursive,
                },
            );
        }
        target
    }

    pub(super) fn collect_signatures(&mut self, items: &[ItemId]) {
        // Pass 1: lower all `TypeAlias` and `OpaqueType` targets across the entire file first,
        // then solve their formal row-parameter constraints to a monotone fixpoint so Pass 2
        // (`Const`/`Fn`/`ExternBlock`) never observes placeholder `TyKind::Error` targets or
        // missing row-kind metadata regardless of declaration order.
        let mut type_defs: Vec<(DefId, Span)> = Vec::new();
        self.decls.in_type_def_pass = true;
        self.collect_type_def_targets(items, &mut type_defs);
        self.decls.in_type_def_pass = false;
        let pending_task_errs = std::mem::take(&mut self.decls.pending_task_err_checks);
        for (err_ty, err_span) in pending_task_errs {
            self.validate_task_err_ty(err_ty, err_span);
        }
        self.solve_type_row_constraints_fixpoint(&type_defs);
        // Pass 2: lower `Const`, `Fn`, and `ExternBlock` signatures.
        self.collect_value_signatures(items);
    }

    fn collect_type_def_targets(&mut self, items: &[ItemId], type_defs: &mut Vec<(DefId, Span)>) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.rf.item_defs.get(&item_id) {
                        self.with_transparent_scope(ScopeOwner::InlineMod(mod_def), |this| {
                            this.collect_type_def_targets(&m.items, type_defs);
                        });
                    } else {
                        self.collect_type_def_targets(&m.items, type_defs);
                    }
                }
                ItemKind::TypeAlias(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let _ = self.resolve_alias_target(def_id);
                        type_defs.push((def_id, self.hir.source_map.item_span(item_id)));
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let underlying = if self.decls.unguarded_bad.contains(&def_id) {
                            self.state.tys.error
                        } else {
                            self.lower_type_expr(o.underlying)
                        };
                        if let Some(info) = self.state.tys.opaque_defs.get_mut(&def_id) {
                            info.underlying = underlying;
                        }
                        type_defs.push((def_id, self.hir.source_map.item_span(item_id)));
                    }
                }
                _ => {}
            }
        }
    }

    fn solve_type_row_constraints_fixpoint(&mut self, type_defs: &[(DefId, Span)]) {
        if type_defs.is_empty() {
            return;
        }
        // Each param moves strictly upward in the finite lattice `⊥ < {Rec, Var, Eff} < Var+Eff < ⊤`
        // (`error_row_params`), guaranteeing convergence; record direct conflicts during solving so
        // cyclic conflicting opaques emit E0300 once without oscillation.
        let mut direct_conflicts: FxIndexMap<DefId, (Span, FxIndexSet<TypeParamId>)> =
            fx_index_map();
        let mut changed = true;
        while changed {
            changed = false;
            for &(def_id, span) in type_defs {
                let Some(target) = self
                    .state
                    .tys
                    .alias_defs
                    .get(&def_id)
                    .map(|a| a.target)
                    .or_else(|| {
                        self.state
                            .tys
                            .opaque_defs
                            .get(&def_id)
                            .map(|o| o.underlying)
                    })
                else {
                    continue;
                };
                let (next, conflicts) = self.collect_row_constraints_with_opts(target, span, false);
                if !conflicts.is_empty() {
                    direct_conflicts
                        .entry(def_id)
                        .or_insert_with(|| (span, fx_index_set()))
                        .1
                        .extend(conflicts);
                }
                let prev = self.state.type_row_constraints.get(&def_id);
                if prev != Some(&next) {
                    self.state.type_row_constraints.insert(def_id, next);
                    changed = true;
                }
            }
        }
        for (_, (span, tps)) in direct_conflicts {
            for tp in tps {
                let name = self
                    .interner
                    .resolve(self.resolved.type_params[tp.0 as usize].name)
                    .to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        format!(
                            "row parameter `..{name}` cannot be used with conflicting row kinds (record vs variant/effect)"
                        ),
                    )
                    .with_primary_label(span, "conflicting row parameter kind"),
                );
            }
        }
    }

    fn collect_value_signatures(&mut self, items: &[ItemId]) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.rf.item_defs.get(&item_id) {
                        self.with_transparent_scope(ScopeOwner::InlineMod(mod_def), |this| {
                            this.collect_value_signatures(&m.items);
                        });
                    } else {
                        self.collect_value_signatures(&m.items);
                    }
                }
                ItemKind::TypeAlias(_) | ItemKind::OpaqueType(_) => {}
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.decls.same_file_item_by_def.insert(def_id, item_id);
                        let ty = self.lower_type_expr(c.ty);
                        self.state.def_tys.insert(def_id, ty);
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.decls.same_file_item_by_def.insert(def_id, item_id);
                        let span = self.hir.source_map.item_span(item_id);
                        if f.kind == FnKind::Comptime {
                            self.state.comptime_fns.insert(def_id);
                            if f.sig.effects.as_ref().is_some_and(|e| !e.is_empty()) {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0503,
                                        "`comptime fn` must be pure and cannot declare effects",
                                    )
                                    .with_primary_label(
                                        span,
                                        "effects are forbidden on `comptime fn`",
                                    ),
                                );
                            }
                        }
                        let params: Vec<TyId> = f
                            .sig
                            .params
                            .iter()
                            .map(|p| self.lower_type_expr(p.ty))
                            .collect();
                        let ret = self.lower_type_expr(f.sig.ret_ty);
                        let effects =
                            self.lower_effects(f.sig.effects.as_deref().unwrap_or(&[]), span);
                        let abi = effects.abi();
                        let runtime_abi =
                            self.build_runtime_abi(f.kind == FnKind::Async, abi, &params, ret);
                        let fn_ty = self.state.tys.alloc(TyKind::Fn {
                            is_async: f.kind == FnKind::Async,
                            params,
                            ret,
                            effects,
                        });
                        self.state.def_tys.insert(def_id, fn_ty);

                        let type_params = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let has_comptime_type_param = type_params.iter().any(|tp| {
                            self.resolved.type_params[tp.0 as usize].kind
                                == TypeParamKind::ComptimeType
                        });
                        if has_comptime_type_param {
                            let mut seen_runtime_tp = false;
                            for &tp in &type_params {
                                if self.resolved.type_params[tp.0 as usize].kind
                                    == TypeParamKind::ComptimeType
                                {
                                    if seen_runtime_tp {
                                        let tp_span = self.resolved.type_params[tp.0 as usize].span;
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0301,
                                                "`comptime` type parameters must precede runtime type and row parameters",
                                            )
                                            .with_primary_label(
                                                tp_span,
                                                "move `comptime` type parameter before runtime parameters",
                                            ),
                                        );
                                        break;
                                    }
                                } else {
                                    seen_runtime_tp = true;
                                }
                            }
                            if f.kind == FnKind::Comptime {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0503,
                                        "`comptime fn` cannot declare `comptime T: type` parameters",
                                    )
                                    .with_primary_label(
                                        span,
                                        "use `fn<comptime T: type>` for compile-time type specialization",
                                    ),
                                );
                            } else {
                                self.state
                                    .comptime_type_fns
                                    .insert(def_id, (self.hir.file, item_id));
                            }
                        }
                        let rc = self.collect_row_constraints(fn_ty, span);
                        self.state.fn_schemes.insert(
                            def_id,
                            FnScheme {
                                ty: fn_ty,
                                type_params,
                                param_lacks: rc.param_lacks,
                                row_kinds: rc.row_kinds,
                                effect_params: rc.effect_params,
                                container_effect_params: rc.container_effect_params,
                                error_row_params: rc.error_row_params,
                                runtime_abi,
                            },
                        );
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    for (idx, ef) in eb.fns.iter().enumerate() {
                        if let Some(&def_id) = self.rf.extern_fn_defs.get(&(item_id, idx)) {
                            let span = Span::new(self.hir.file, ef.range);
                            let params: Vec<TyId> = ef
                                .sig
                                .params
                                .iter()
                                .map(|p| self.lower_type_expr(p.ty))
                                .collect();
                            let ret = self.lower_type_expr(ef.sig.ret_ty);
                            let effects =
                                self.lower_effects(ef.sig.effects.as_deref().unwrap_or(&[]), span);
                            let abi = effects.abi();
                            let runtime_abi =
                                self.build_runtime_abi(ef.is_async, abi, &params, ret);
                            let fn_ty = self.state.tys.alloc(TyKind::Fn {
                                is_async: ef.is_async,
                                params,
                                ret,
                                effects,
                            });
                            self.state.def_tys.insert(def_id, fn_ty);

                            let type_params = self
                                .resolved
                                .item_type_params
                                .get(&def_id)
                                .cloned()
                                .unwrap_or_default();
                            let rc = self.collect_row_constraints(fn_ty, span);
                            self.state.fn_schemes.insert(
                                def_id,
                                FnScheme {
                                    ty: fn_ty,
                                    type_params,
                                    param_lacks: rc.param_lacks,
                                    row_kinds: rc.row_kinds,
                                    effect_params: rc.effect_params,
                                    container_effect_params: rc.container_effect_params,
                                    error_row_params: rc.error_row_params,
                                    runtime_abi,
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Pre-pass checking all `comptime fn` definitions statically so their normalized TIR is
    /// registered in `state.ctfe_fns` before any `const` or runtime item invokes CTFE.
    pub(super) fn check_comptime_fn_defs(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    self.check_comptime_fn_defs(&m.items);
                }
                ItemKind::Fn(f) if f.kind == FnKind::Comptime => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.ensure_same_file_def_checked(def_id, item_id);
                    }
                }
                _ => {}
            }
        }
    }

    /// Ensure every same-file `const` and `fn` transitively reachable from `expr` has been
    /// type-checked into `state.ctfe_fns` / `state.ctfe_consts` before CTFE evaluates `expr`.
    pub(super) fn ensure_tir_deps_checked(&mut self, expr: &TirExpr) {
        let mut worklist = Vec::new();
        TirDefRefCollector { out: &mut worklist }.visit_expr(expr);
        self.drain_tir_dep_worklist(worklist);
    }

    /// Ensure `root_def` and every same-file `const` / `fn` it transitively references are
    /// present in `state.ctfe_fns` / `state.ctfe_consts` before CTFE evaluates `root_def`.
    pub(super) fn ensure_def_tir_checked(&mut self, root_def: DefId) {
        self.drain_tir_dep_worklist(vec![root_def]);
    }

    fn drain_tir_dep_worklist(&mut self, mut worklist: Vec<DefId>) {
        let mut visited = fx_index_set();
        while let Some(def_id) = worklist.pop() {
            if !visited.insert(def_id) {
                continue;
            }
            if let Some(&item_id) = self.decls.same_file_item_by_def.get(&def_id) {
                self.ensure_same_file_def_checked(def_id, item_id);
            }
            if let Some(tir_fn) = self.state.ctfe_fns.get(&def_id) {
                TirDefRefCollector { out: &mut worklist }.visit_expr(&tir_fn.body);
            } else if let Some(tir_const) = self.state.ctfe_consts.get(&def_id) {
                TirDefRefCollector { out: &mut worklist }.visit_expr(&tir_const.value);
            }
        }
    }

    pub(super) fn ensure_same_file_def_checked(&mut self, def_id: DefId, item_id: ItemId) {
        if self.decls.checked_defs.contains(&def_id) || self.decls.checking_defs.contains(&def_id) {
            return;
        }
        if self.state.comptime_type_fns.contains_key(&def_id) {
            return;
        }
        let Some(&out_hir) = self.hirs.get(&self.output_file) else {
            return;
        };
        let Some(out_rf) = self.resolved.files.get(&self.output_file) else {
            return;
        };

        self.decls.checking_defs.insert(def_id);

        let def_scopes = self.collect_ancestor_scopes(def_id);
        let _ = self.with_isolated_frame(
            out_hir,
            out_rf,
            BodyCtx::new(def_scopes),
            super::IsolatedLocalRetention::PrecheckedOutputFile,
            |this| {
                let item = &out_hir.items[item_id];
                match &item.kind {
                    ItemKind::Const(c) => {
                        let tir_const = this.check_const_item(item_id, def_id, c, item.visibility);
                        this.decls.prechecked_consts.insert(def_id, tir_const);
                    }
                    ItemKind::Fn(f) => {
                        if let Some(fn_name_sym) =
                            this.resolved.defs[def_id.0 as usize].name.symbol()
                        {
                            let (abi, params, ret_ty, body) =
                                this.check_fn_body_item(item_id, def_id, f);
                            if f.kind == FnKind::Comptime {
                                let transparent_scopes =
                                    this.body.transparent_scopes.iter().copied().collect();
                                let tir_fn = TirFn {
                                    def_id,
                                    name: fn_name_sym,
                                    visibility: item.visibility,
                                    is_async: false,
                                    abi,
                                    params,
                                    ret_ty,
                                    body,
                                    transparent_scopes,
                                };
                                this.state.ctfe_fns.insert(def_id, tir_fn.clone());
                                this.decls.comptime_tir_fns.push(tir_fn);
                            } else {
                                let tir_fn = TirFn {
                                    def_id,
                                    name: fn_name_sym,
                                    visibility: item.visibility,
                                    is_async: f.kind == FnKind::Async,
                                    abi,
                                    params,
                                    ret_ty,
                                    body,
                                    transparent_scopes: Vec::new(),
                                };
                                this.state.ctfe_fns.insert(def_id, tir_fn.clone());
                                this.decls.prechecked_fns.insert(def_id, tir_fn);
                            }
                        }
                    }
                    _ => {}
                }
            },
        );

        self.decls.checking_defs.shift_remove(&def_id);
        self.decls.checked_defs.insert(def_id);
    }

    pub(super) fn check_const_item(
        &mut self,
        item_id: ItemId,
        def_id: DefId,
        c: &ConstDecl,
        visibility: Visibility,
    ) -> TirConst {
        let const_span = self.hir.source_map.item_span(item_id);
        let ty = self
            .state
            .def_tys
            .get(&def_id)
            .copied()
            .unwrap_or(self.state.tys.error);
        let diag_before = self.state.diagnostics.len();
        let mut const_ctx = self.body.inherit_scopes();
        const_ctx.comptime_env = self.body.comptime_env.clone();
        let (mut value, inner_ctx) = self.with_body_ctx(const_ctx, |this| {
            let v = this.check_expr(c.value, ty);
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(true);
            this.flush_dict_key_checks();
            v
        });
        let name_sym = self.resolved.defs[def_id.0 as usize]
            .name
            .symbol()
            .unwrap_or_else(|| self.interner.intern("_"));
        let cname = self.interner.resolve(name_sym).to_owned();
        self.verify_fn_effects(
            &inner_ctx.ambient,
            &EffectRow::pure(),
            &cname,
            const_span,
            false,
            false,
        );
        self.normalize_tir_expr(&mut value);
        if self.state.diagnostics.len() == diag_before
            && self.comptime.is_attached()
            && let Some(cv) = self.eval_comptime_tir(&value, const_span)
        {
            value = self.comptime_value_to_tir(cv, ty, const_span);
            self.normalize_tir_expr(&mut value);
        }
        let tir_const = TirConst {
            def_id,
            name: name_sym,
            visibility,
            span: const_span,
            ty,
            value,
        };
        self.state.ctfe_consts.insert(def_id, tir_const.clone());
        tir_const
    }

    pub(super) fn check_fn_body_item(
        &mut self,
        item_id: ItemId,
        def_id: DefId,
        f: &FnDecl,
    ) -> (EffectAbi, Vec<(LocalId, Symbol, TyId)>, TyId, TirExpr) {
        let fn_span = self.hir.source_map.item_span(item_id);
        let fn_ty = self
            .state
            .def_tys
            .get(&def_id)
            .copied()
            .unwrap_or(self.state.tys.error);
        let (param_tys, ret_ty, decl_effects) = match self.state.tys.get(fn_ty).clone() {
            TyKind::Fn {
                params,
                ret,
                effects,
                ..
            } => (params, ret, effects),
            _ => (Vec::new(), self.state.tys.error, EffectRow::pure()),
        };
        let abi = self
            .state
            .fn_schemes
            .get(&def_id)
            .map_or_else(|| decl_effects.abi(), |s| s.runtime_abi.abi);
        let mut params = Vec::new();
        for (idx, (p, &pty)) in f.sig.params.iter().zip(&param_tys).enumerate() {
            if let Some(&lid) = self.rf.param_locals.get(&(item_id, idx))
                && let Some(pname) = p.name
            {
                self.local_tys.insert(lid, pty);
                if let Some(p_rabi) = self.fn_abi_from_ty(pty) {
                    self.local_fn_abis.insert(lid, p_rabi);
                }
                params.push((lid, pname, pty));
            }
        }
        let mut fn_init_ambient =
            AmbientEffects::new(f.kind == FnKind::Async, abi == EffectAbi::WithCtx);
        if let Some(ask_row) = &decl_effects.ask {
            fn_init_ambient.known_ask_fields = self.unify.normalize_record_row(ask_row).fields;
        }
        let mut fn_ctx = self.body.inherit_scopes();
        if let Some(scheme) = self.state.fn_schemes.get(&def_id) {
            fn_ctx.current_param_lacks = scheme.param_lacks.clone();
            fn_ctx.current_row_kinds = scheme.row_kinds.clone();
            fn_ctx.current_effect_params = scheme.effect_params.clone();
        }
        fn_ctx.current_ret_ty = Some(ret_ty);
        fn_ctx.in_comptime_fn_def = f.kind == FnKind::Comptime;
        fn_ctx.ambient = fn_init_ambient;
        fn_ctx.comptime_env = self.body.comptime_env.clone();

        let (body, _) = self.with_body_ctx(fn_ctx, |this| {
            let mut body = this.check_expr(f.body, ret_ty);
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(true);
            this.flush_dict_key_checks();
            let def_info = &this.resolved.defs[def_id.0 as usize];
            let fn_name = def_info.name.display(this.interner).into_owned();
            let fn_ambient =
                std::mem::replace(&mut this.body.ambient, AmbientEffects::new(false, false));
            this.verify_fn_effects(&fn_ambient, &decl_effects, &fn_name, fn_span, true, false);
            this.normalize_tir_expr(&mut body);
            body
        });
        (abi, params, ret_ty, body)
    }

    pub(super) fn check_root_stmts(&mut self, stmts: &[StmtId]) -> Vec<TirStmt> {
        if stmts.is_empty() {
            return Vec::new();
        }
        let first_span = self.hir.source_map.stmt_span(stmts[0]);
        let mut top_ctx = self.body.inherit_scopes();
        // File-root statements run in native ES Module top-level scope: top-level `await` and
        // unhandled `Throw` are permitted, while `Ask` still requires `provide` and `return` is forbidden.
        top_ctx.ambient = AmbientEffects::new(true, false);
        let (mut tir_stmts, _) = self.with_body_ctx(top_ctx, |this| {
            let mut out = Vec::with_capacity(stmts.len());
            for &stmt_id in stmts {
                out.push(this.check_stmt(stmt_id));
            }
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(true);
            this.flush_dict_key_checks();
            let top_ambient =
                std::mem::replace(&mut this.body.ambient, AmbientEffects::new(false, false));
            this.verify_fn_effects(
                &top_ambient,
                &EffectRow::pure(),
                "<top-level>",
                first_span,
                false,
                true,
            );
            out
        });
        for stmt in &mut tir_stmts {
            self.normalize_tir_stmt(stmt);
        }
        tir_stmts
    }

    pub(super) fn check_items(&mut self, items: &[ItemId]) -> Vec<TirItem> {
        let mut out = Vec::new();
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let sub = self
                            .with_transparent_scope(ScopeOwner::InlineMod(def_id), |this| {
                                this.check_items(&m.items)
                            });
                        if let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol() {
                            out.push(TirItem::Mod(TirMod {
                                def_id,
                                name,
                                visibility: item.visibility,
                                items: sub,
                            }));
                        }
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        if let Some(tir_const) = self.decls.prechecked_consts.shift_remove(&def_id)
                        {
                            out.push(TirItem::Const(tir_const));
                        } else {
                            self.decls.checking_defs.insert(def_id);
                            let tir_const =
                                self.check_const_item(item_id, def_id, c, item.visibility);
                            self.decls.checking_defs.shift_remove(&def_id);
                            self.decls.checked_defs.insert(def_id);
                            out.push(TirItem::Const(tir_const));
                        }
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        // `fn<comptime T: type>` is type-checked and emitted on demand per specialization.
                        // `comptime fn` was already statically checked in `check_comptime_fn_defs` and is erased from JS.
                        if f.kind == FnKind::Comptime
                            || self.state.comptime_type_fns.contains_key(&def_id)
                        {
                            continue;
                        }
                        if let Some(tir_fn) = self.decls.prechecked_fns.shift_remove(&def_id) {
                            out.push(TirItem::Fn(tir_fn));
                        } else {
                            self.decls.checking_defs.insert(def_id);
                            let (abi, params, ret_ty, body) =
                                self.check_fn_body_item(item_id, def_id, f);
                            self.decls.checking_defs.shift_remove(&def_id);
                            self.decls.checked_defs.insert(def_id);
                            if let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol()
                            {
                                let tir_fn = TirFn {
                                    def_id,
                                    name,
                                    visibility: item.visibility,
                                    is_async: f.kind == FnKind::Async,
                                    abi,
                                    params,
                                    ret_ty,
                                    body,
                                    transparent_scopes: Vec::new(),
                                };
                                self.state.ctfe_fns.insert(def_id, tir_fn.clone());
                                out.push(TirItem::Fn(tir_fn));
                            }
                        }
                    }
                }
                ItemKind::ExternBlock(eb) => {
                    let transparent_scopes: Vec<ScopeOwner> =
                        self.body.transparent_scopes.iter().copied().collect();
                    let mut fns = Vec::with_capacity(eb.fns.len());
                    for (idx, ef) in eb.fns.iter().enumerate() {
                        if let Some(&def_id) = self.rf.extern_fn_defs.get(&(item_id, idx))
                            && let Some(name) = self.resolved.defs[def_id.0 as usize].name.symbol()
                        {
                            let abi = self
                                .state
                                .fn_schemes
                                .get(&def_id)
                                .map_or(EffectAbi::Pure, |s| s.runtime_abi.abi);
                            let (params, ret_ty, effects) =
                                if let Some(&fty) = self.state.def_tys.get(&def_id) {
                                    let norm_fty = self.unify.normalize(&mut self.state.tys, fty);
                                    match self.state.tys.get(norm_fty).clone() {
                                        TyKind::Fn {
                                            params,
                                            ret,
                                            effects,
                                            ..
                                        } => (params, ret, effects),
                                        _ => (
                                            vec![self.state.tys.error; ef.sig.params.len()],
                                            self.state.tys.error,
                                            EffectRow::pure(),
                                        ),
                                    }
                                } else {
                                    (
                                        vec![self.state.tys.error; ef.sig.params.len()],
                                        self.state.tys.error,
                                        EffectRow::pure(),
                                    )
                                };
                            fns.push(TirExternFn {
                                def_id,
                                name,
                                visibility: ef.visibility,
                                is_async: ef.is_async,
                                abi,
                                params,
                                ret_ty,
                                effects,
                                transparent_scopes: transparent_scopes.clone(),
                            });
                        }
                    }
                    out.push(TirItem::ExternBlock(TirExternBlock {
                        from: eb.from.clone(),
                        fns,
                    }));
                }
                _ => {}
            }
        }
        out
    }
}

struct TirDefRefCollector<'a> {
    out: &'a mut Vec<DefId>,
}

impl TirVisitor for TirDefRefCollector<'_> {
    fn visit_expr(&mut self, expr: &TirExpr) {
        if let TirExprKind::DefRef(def_id) = expr.kind {
            self.out.push(def_id);
        }
        walk_expr(self, expr);
    }
}
