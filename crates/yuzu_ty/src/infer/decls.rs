//! Declaration collection, guarded recursion validation, signature lowering, and top-level item checking.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, DefKind, LocalId, PrimTy, Res, ResolvedFile, ScopeOwner};

use crate::abi::FnScheme;
use crate::const_order::analyze_module_consts;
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
        // 1. Build unguarded adjacency (direct TypeExpr::Path without crossing constructors)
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
                    let arg_guarded = guarded || matches!(kind, DefKind::ExternType);
                    for arg in args {
                        if let TypeArg::Type(t) = arg {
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
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.rf.item_defs.get(&item_id) {
                        self.with_transparent_scope(ScopeOwner::InlineMod(mod_def), |this| {
                            this.collect_signatures(&m.items);
                        });
                    } else {
                        self.collect_signatures(&m.items);
                    }
                }
                ItemKind::TypeAlias(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.resolve_alias_target(def_id);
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
                    }
                }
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
                            if !f.sig.effects.is_empty() {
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
                        let effects = self.lower_effects(&f.sig.effects, span);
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
                        let mut param_lacks = fx_index_map();
                        let mut row_kinds = fx_index_map();
                        let mut effect_params = fx_index_set();
                        let mut container_effect_params = fx_index_set();
                        self.collect_row_constraints(
                            fn_ty,
                            &mut param_lacks,
                            &mut row_kinds,
                            &mut effect_params,
                            &mut container_effect_params,
                        );
                        self.state.fn_schemes.insert(
                            def_id,
                            FnScheme {
                                ty: fn_ty,
                                type_params,
                                param_lacks,
                                row_kinds,
                                effect_params,
                                container_effect_params,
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
                            let effects = self.lower_effects(&ef.sig.effects, span);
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
                            let mut param_lacks = fx_index_map();
                            let mut row_kinds = fx_index_map();
                            let mut effect_params = fx_index_set();
                            let mut container_effect_params = fx_index_set();
                            self.collect_row_constraints(
                                fn_ty,
                                &mut param_lacks,
                                &mut row_kinds,
                                &mut effect_params,
                                &mut container_effect_params,
                            );
                            self.state.fn_schemes.insert(
                                def_id,
                                FnScheme {
                                    ty: fn_ty,
                                    type_params,
                                    param_lacks,
                                    row_kinds,
                                    effect_params,
                                    container_effect_params,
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

    /// Pre-pass checking all `comptime fn` definitions statically before any `const` or runtime
    /// item can invoke CTFE. Ensures 1-field shorthand `{ x }` records inside `comptime fn` bodies
    /// are recorded in `state.shorthand_record_exprs` regardless of item declaration order.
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

    pub(super) fn collect_expr_def_refs(
        hir: &ModuleHir,
        rf: &ResolvedFile,
        expr_id: ExprId,
        out: &mut Vec<DefId>,
    ) {
        match &hir.exprs[expr_id] {
            Expr::Path(_) => {
                if let Some(&Res::Def(DefKind::Const | DefKind::Fn, def_id)) =
                    rf.expr_res.get(&expr_id)
                {
                    out.push(def_id);
                }
            }
            Expr::Variant {
                payload: Some(p), ..
            } => Self::collect_expr_def_refs(hir, rf, *p, out),
            Expr::Record { spread, fields } => {
                if let Some(s) = spread {
                    Self::collect_expr_def_refs(hir, rf, *s, out);
                }
                for &(_, fe) in fields {
                    Self::collect_expr_def_refs(hir, rf, fe, out);
                }
            }
            Expr::Array(xs) | Expr::Tuple(xs) => {
                for &x in xs {
                    Self::collect_expr_def_refs(hir, rf, x, out);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::Field { base: expr, .. }
            | Expr::Throw(expr)
            | Expr::Closure { body: expr, .. } => {
                Self::collect_expr_def_refs(hir, rf, *expr, out);
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Provide {
                env: lhs,
                body: rhs,
            } => {
                Self::collect_expr_def_refs(hir, rf, *lhs, out);
                Self::collect_expr_def_refs(hir, rf, *rhs, out);
            }
            Expr::Call { callee, args, .. } => {
                Self::collect_expr_def_refs(hir, rf, *callee, out);
                for &a in args {
                    Self::collect_expr_def_refs(hir, rf, a, out);
                }
            }
            Expr::Block { stmts, tail } => {
                for &sid in stmts {
                    Self::collect_stmt_def_refs(hir, rf, sid, out);
                }
                if let Some(t) = tail {
                    Self::collect_expr_def_refs(hir, rf, *t, out);
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                Self::collect_expr_def_refs(hir, rf, *cond, out);
                Self::collect_expr_def_refs(hir, rf, *then_branch, out);
                if let Some(e) = else_branch {
                    Self::collect_expr_def_refs(hir, rf, *e, out);
                }
            }
            Expr::Match { scrutinee, arms } => {
                Self::collect_expr_def_refs(hir, rf, *scrutinee, out);
                for arm in arms {
                    if let Some(g) = arm.guard {
                        Self::collect_expr_def_refs(hir, rf, g, out);
                    }
                    Self::collect_expr_def_refs(hir, rf, arm.body, out);
                }
            }
            Expr::Try { body, arms, .. } => {
                Self::collect_expr_def_refs(hir, rf, *body, out);
                for arm in arms {
                    if let Some(g) = arm.guard {
                        Self::collect_expr_def_refs(hir, rf, g, out);
                    }
                    Self::collect_expr_def_refs(hir, rf, arm.body, out);
                }
            }
            Expr::Literal(_)
            | Expr::Variant { payload: None, .. }
            | Expr::PerformAsk
            | Expr::Missing => {}
        }
    }

    pub(super) fn collect_stmt_def_refs(
        hir: &ModuleHir,
        rf: &ResolvedFile,
        stmt_id: StmtId,
        out: &mut Vec<DefId>,
    ) {
        match &hir.stmts[stmt_id] {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Return(Some(value))
            | Stmt::Throw(value)
            | Stmt::Expr(value) => {
                Self::collect_expr_def_refs(hir, rf, *value, out);
            }
            Stmt::Const(c) => {
                Self::collect_expr_def_refs(hir, rf, c.value, out);
            }
            Stmt::For { iter, body, .. } | Stmt::While { cond: iter, body } => {
                Self::collect_expr_def_refs(hir, rf, *iter, out);
                Self::collect_expr_def_refs(hir, rf, *body, out);
            }
            Stmt::Return(None) | Stmt::Break | Stmt::Continue => {}
        }
    }

    /// Ensure every same-file `const` and `fn` transitively reachable from `expr_id` has been
    /// statically type-checked (populating `shorthand_record_exprs` and memoizing its TIR)
    /// before CTFE evaluates `expr_id`.
    pub(super) fn ensure_ctfe_deps_checked_for_expr(&mut self, expr_id: ExprId) {
        let mut initial_refs = Vec::new();
        Self::collect_expr_def_refs(self.hir, self.rf, expr_id, &mut initial_refs);
        let mut visited = fx_index_set();
        for def_id in initial_refs {
            self.ensure_ctfe_dep_dfs(def_id, &mut visited);
        }
    }

    /// Ensure `root_def` and every same-file `const` / `fn` it transitively references have been
    /// statically type-checked before CTFE evaluates `root_def`.
    pub(super) fn ensure_ctfe_deps_checked_for_def(&mut self, root_def: DefId) {
        let mut visited = fx_index_set();
        self.ensure_ctfe_dep_dfs(root_def, &mut visited);
    }

    pub(super) fn ensure_ctfe_dep_dfs(&mut self, def_id: DefId, visited: &mut FxIndexSet<DefId>) {
        if !visited.insert(def_id) {
            return;
        }
        let Some(&item_id) = self.decls.same_file_item_by_def.get(&def_id) else {
            return;
        };
        if self.state.comptime_type_fns.contains_key(&def_id) {
            return;
        }
        let Some(&out_hir) = self.hirs.get(&self.output_file) else {
            return;
        };
        let Some(out_rf) = self.resolved.files.get(&self.output_file) else {
            return;
        };
        let body_expr = match &out_hir.items[item_id].kind {
            ItemKind::Const(c) => Some(c.value),
            ItemKind::Fn(f) => Some(f.body),
            _ => None,
        };
        if let Some(body_id) = body_expr {
            let mut child_refs = Vec::new();
            Self::collect_expr_def_refs(out_hir, out_rf, body_id, &mut child_refs);
            for child in child_refs {
                self.ensure_ctfe_dep_dfs(child, visited);
            }
        }
        self.ensure_same_file_def_checked(def_id, item_id);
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
        let _ =
            self.with_isolated_frame(out_hir, out_rf, BodyCtx::new(def_scopes), true, 0, |this| {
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
                                this.decls.comptime_tir_fns.push(TirFn {
                                    def_id,
                                    name: fn_name_sym,
                                    visibility: item.visibility,
                                    is_async: false,
                                    abi,
                                    params,
                                    ret_ty,
                                    body,
                                    transparent_scopes,
                                });
                            } else {
                                this.decls.prechecked_fns.insert(
                                    def_id,
                                    TirFn {
                                        def_id,
                                        name: fn_name_sym,
                                        visibility: item.visibility,
                                        is_async: f.kind == FnKind::Async,
                                        abi,
                                        params,
                                        ret_ty,
                                        body,
                                        transparent_scopes: Vec::new(),
                                    },
                                );
                            }
                        }
                    }
                    _ => {}
                }
            });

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
        let mut const_ctx = BodyCtx::new(self.body.transparent_scopes.clone());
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
        TirConst {
            def_id,
            name: name_sym,
            visibility,
            ty,
            value,
        }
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
        let mut fn_ctx = BodyCtx::new(self.body.transparent_scopes.clone());
        fn_ctx.current_param_lacks = self
            .state
            .fn_schemes
            .get(&def_id)
            .map(|s| s.param_lacks.clone())
            .unwrap_or_else(fx_index_map);
        fn_ctx.current_ret_ty = Some(ret_ty);
        fn_ctx.in_comptime_fn_def = f.kind == FnKind::Comptime;
        fn_ctx.ambient = fn_init_ambient;
        fn_ctx.structural_body_expr = Some(f.body);
        fn_ctx.comptime_env = self.body.comptime_env.clone();

        let (body, _) = self.with_body_ctx(fn_ctx, |this| {
            let mut body = this.check_expr(f.body, ret_ty);
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(true);
            this.flush_dict_key_checks();
            let def_info = &this.resolved.defs[def_id.0 as usize];
            let fn_name = def_info.name.display(this.interner).into_owned();
            let is_entrypoint_main = matches!(def_info.owner, ScopeOwner::File(_))
                && def_info.visibility == Visibility::Public
                && matches!(f.kind, FnKind::Normal | FnKind::Async)
                && fn_name == "main";
            let fn_ambient =
                std::mem::replace(&mut this.body.ambient, AmbientEffects::new(false, false));
            this.verify_fn_effects(
                &fn_ambient,
                &decl_effects,
                &fn_name,
                fn_span,
                true,
                is_entrypoint_main,
            );
            this.normalize_tir_expr(&mut body);
            body
        });
        (abi, params, ret_ty, body)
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
                                out.push(TirItem::Fn(TirFn {
                                    def_id,
                                    name,
                                    visibility: item.visibility,
                                    is_async: f.kind == FnKind::Async,
                                    abi,
                                    params,
                                    ret_ty,
                                    body,
                                    transparent_scopes: Vec::new(),
                                }));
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

    pub(super) fn check_module_const_cycles(&mut self, items: &[TirItem]) {
        let order = analyze_module_consts(items);
        for c in order.cyclic_consts {
            let name = self.interner.resolve(c.name).to_owned();
            let span = self
                .resolved
                .defs
                .get(c.def_id.0 as usize)
                .map_or(c.value.span, |d| d.span);
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0501,
                    format!("cyclic `const` initializer detected involving `{name}`"),
                )
                .with_primary_label(span, "cyclic `const` initialization"),
            );
        }
    }
}
