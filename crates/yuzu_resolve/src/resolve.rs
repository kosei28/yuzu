//! Pass 3: resolve signatures, type annotations, row variable occurrences, expressions,
//! statements, patterns, and local scopes.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set, ice};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::{
    EffectItem, Expr, ExprId, ItemId, ItemKind, Pat, PatId, RowUseId, Stmt, StmtId, TypeArg,
    TypeExpr, TypeExprId, TypeParamKind,
};
use yuzu_std::StdBuiltinFn;

use crate::FileResolver;
use crate::def::{DefId, DefName, LocalId, LocalInfo, Res, TypeParamId, lookup_prim_ty};
use crate::scope::ScopeTarget;

impl FileResolver<'_> {
    fn with_local_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.local_scopes.push(fx_index_map());
        let out = f(self);
        self.local_scopes.pop();
        out
    }

    fn with_type_param_scope<R>(
        &mut self,
        def_id: Option<DefId>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let pushed = def_id.is_some_and(|id| self.push_type_params(id));
        let out = f(self);
        if pushed {
            self.type_param_scopes.pop();
        }
        out
    }

    fn push_type_params(&mut self, def_id: DefId) -> bool {
        let Some(tp_ids) = self.state.item_type_params.get(&def_id).cloned() else {
            return false;
        };
        let mut scope = fx_index_map();
        for tp_id in tp_ids {
            let info = &self.state.type_params[tp_id.0 as usize];
            scope.insert(info.name, tp_id);
        }
        self.type_param_scopes.push(scope);
        true
    }

    fn lookup_type_param(&self, sym: Symbol) -> Option<TypeParamId> {
        for scope in self.type_param_scopes.iter().rev() {
            if let Some(&tp_id) = scope.get(&sym) {
                return Some(tp_id);
            }
        }
        None
    }

    fn lookup_local(&self, sym: Symbol) -> Option<LocalId> {
        for scope in self.local_scopes.iter().rev() {
            if let Some(&lid) = scope.get(&sym) {
                return Some(lid);
            }
        }
        None
    }

    fn alloc_local(&mut self, name: Symbol, is_mut: bool, span: Span) -> LocalId {
        let raw = u32::try_from(self.locals.len()).unwrap_or_else(|_| {
            ice!("local variable table overflow");
        });
        let id = LocalId(raw);
        self.locals.push(LocalInfo {
            id,
            name,
            is_mut,
            span,
        });
        if let Some(scope) = self.local_scopes.last_mut() {
            scope.insert(name, id);
        }
        id
    }

    fn check_duplicate_param(
        &mut self,
        seen: &mut FxIndexMap<Symbol, Span>,
        name: Symbol,
        span: Span,
        context: &str,
    ) {
        if let Some(&prev_span) = seen.get(&name) {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0202,
                    format!(
                        "duplicate parameter `{}` in {context}",
                        self.interner.resolve(name)
                    ),
                )
                .with_primary_label(span, "duplicate parameter")
                .with_secondary_label(prev_span, "first declared here"),
            );
        } else {
            seen.insert(name, span);
        }
    }

    pub(crate) fn resolve_root_stmts(&mut self, stmts: &[StmtId]) {
        if stmts.is_empty() {
            return;
        }
        self.with_local_scope(|r| {
            for &stmt_id in stmts {
                r.resolve_stmt(stmt_id);
            }
        });
    }

    pub(crate) fn resolve_items(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.with_inline_mod_scope(mod_def, |r| r.resolve_items(&m.items));
                    }
                }
                ItemKind::TypeAlias(t) => {
                    let def_id = self.item_defs.get(&item_id).copied();
                    self.with_type_param_scope(def_id, |r| r.resolve_type(t.ty));
                }
                ItemKind::OpaqueType(o) => {
                    let def_id = self.item_defs.get(&item_id).copied();
                    self.with_type_param_scope(def_id, |r| r.resolve_type(o.underlying));
                }
                ItemKind::Const(c) => {
                    self.resolve_type(c.ty);
                    self.resolve_expr(c.value);
                }
                ItemKind::Fn(f) => {
                    let def_id = self.item_defs.get(&item_id).copied();
                    self.with_type_param_scope(def_id, |r| {
                        for p in &f.sig.params {
                            r.resolve_type(p.ty);
                        }
                        r.resolve_type(f.sig.ret_ty);
                        for eff in f.sig.effects.iter().flatten() {
                            r.resolve_effect_item(eff);
                        }
                        r.with_local_scope(|r| {
                            let mut seen_params = fx_index_map();
                            for (idx, p) in f.sig.params.iter().enumerate() {
                                let Some(name) = p.name else {
                                    continue;
                                };
                                let pspan = Span::new(r.hir.file, p.range);
                                r.check_duplicate_param(&mut seen_params, name, pspan, "function");
                                let local_id = r.alloc_local(name, false, pspan);
                                r.param_locals.insert((item_id, idx), local_id);
                            }
                            r.resolve_expr(f.body);
                        });
                    });
                }
                ItemKind::ExternBlock(eb) => {
                    for (fn_idx, efn) in eb.fns.iter().enumerate() {
                        let def_id = self.extern_fn_defs.get(&(item_id, fn_idx)).copied();
                        self.with_type_param_scope(def_id, |r| {
                            let mut seen_params = fx_index_map();
                            for p in &efn.sig.params {
                                if let Some(name) = p.name {
                                    let pspan = Span::new(r.hir.file, p.range);
                                    r.check_duplicate_param(
                                        &mut seen_params,
                                        name,
                                        pspan,
                                        "extern function",
                                    );
                                }
                                r.resolve_type(p.ty);
                            }
                            r.resolve_type(efn.sig.ret_ty);
                            for eff in efn.sig.effects.iter().flatten() {
                                r.resolve_effect_item(eff);
                            }
                        });
                    }
                }
                ItemKind::Use(_) | ItemKind::ExternType(_) => {}
            }
        }
    }

    fn resolve_effect_item(&mut self, eff: &EffectItem) {
        match eff {
            EffectItem::Ask(ty) | EffectItem::Throw(ty) => self.resolve_type(*ty),
            EffectItem::RowVar(row_use) => self.resolve_row_var(*row_use),
        }
    }

    fn resolve_row_var(&mut self, row_use: RowUseId) {
        let ru = self.hir.row_uses[row_use];
        let sym = ru.name;
        let span = Span::new(self.hir.file, ru.range);
        if let Some(tp_id) = self.lookup_type_param(sym) {
            let info = &self.state.type_params[tp_id.0 as usize];
            if info.kind == TypeParamKind::Row {
                self.row_uses.insert(row_use, tp_id);
                return;
            }
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0300,
                    format!(
                        "`{}` is a type parameter, not a row parameter (`..{}`)",
                        self.interner.resolve(sym),
                        self.interner.resolve(sym)
                    ),
                )
                .with_primary_label(span, "expected row parameter"),
            );
            return;
        }
        self.state.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0200,
                format!(
                    "unresolved row parameter `..{}`",
                    self.interner.resolve(sym)
                ),
            )
            .with_primary_label(span, "not declared in generic parameters"),
        );
    }

    fn resolve_type(&mut self, ty_id: TypeExprId) {
        let span = self.hir.source_map.type_span(ty_id);
        match &self.hir.types[ty_id] {
            TypeExpr::Path { segments, args } => {
                let res = self.resolve_type_path(ty_id, segments, span);
                self.type_res.insert(ty_id, res);
                for arg in args {
                    match arg {
                        TypeArg::Type(t) => self.resolve_type(*t),
                        TypeArg::RowVar(row_use) => self.resolve_row_var(*row_use),
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                for &e in elems {
                    self.resolve_type(e);
                }
            }
            TypeExpr::Record { fields, tail } => {
                for &(_, fty) in fields {
                    self.resolve_type(fty);
                }
                if let Some(row_use) = tail {
                    self.resolve_row_var(*row_use);
                }
            }
            TypeExpr::Variant { cases, tail } => {
                for &(_, payload) in cases {
                    if let Some(p) = payload {
                        self.resolve_type(p);
                    }
                }
                if let Some(row_use) = tail {
                    self.resolve_row_var(*row_use);
                }
            }
            TypeExpr::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                for &p in params {
                    self.resolve_type(p);
                }
                self.resolve_type(*ret);
                for eff in effects {
                    self.resolve_effect_item(eff);
                }
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    fn resolve_type_path(&mut self, ty_id: TypeExprId, segments: &[Symbol], span: Span) -> Res {
        if segments.len() == 1 {
            let sym = segments[0];
            let local_opt = self.lookup_local(sym);
            if let Some(tp_id) = self.lookup_type_param(sym) {
                let info = &self.state.type_params[tp_id.0 as usize];
                if info.kind == TypeParamKind::Row {
                    if let Some(lid) = local_opt {
                        return Res::Local(lid);
                    }
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            format!(
                                "row parameter `{}` must be written with `..` inside a record or variant row",
                                self.interner.resolve(sym)
                            ),
                        )
                        .with_primary_label(span, "row parameter used as plain type"),
                    );
                    return Res::Error;
                }
                if let Some(lid) = local_opt {
                    self.type_local_candidates.insert(ty_id, lid);
                }
                return Res::TypeParam(tp_id);
            }

            let mod_entry = self.state.scopes.lookup_lexical(&self.scope_stack, sym);
            if let Some(entry) = mod_entry {
                match entry.target {
                    ScopeTarget::StdType(st) => {
                        if let Some(lid) = local_opt {
                            self.type_local_candidates.insert(ty_id, lid);
                        }
                        return Res::StdType(st);
                    }
                    ScopeTarget::Def(kind, def_id) if kind.is_type() => {
                        if let Some(lid) = local_opt {
                            self.type_local_candidates.insert(ty_id, lid);
                        }
                        return Res::Def(kind, def_id);
                    }
                    _ => {
                        // A non-type module item shadows primitives in type position unless a
                        // local comptime `type` binding is in scope.
                        if let Some(lid) = local_opt {
                            return Res::Local(lid);
                        }
                    }
                }
            } else {
                let name = self.interner.resolve(sym);
                if let Some(prim) = lookup_prim_ty(name) {
                    if let Some(lid) = local_opt {
                        self.type_local_candidates.insert(ty_id, lid);
                    }
                    return Res::Prim(prim);
                }

                if let Some(lid) = local_opt {
                    return Res::Local(lid);
                }
            }
        }

        let res = self.resolve_path(segments, span, true);
        if let Res::Def(kind, _) = res
            && !kind.is_type()
        {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!(
                        "expected a type, found {} `{}`",
                        kind.describe(),
                        full.join("::")
                    ),
                )
                .with_primary_label(span, "not a type"),
            );
            return Res::Error;
        }
        if let Res::StdFn(_) = res {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a type, found function `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a type"),
            );
            return Res::Error;
        }
        res
    }

    fn resolve_expr(&mut self, expr_id: ExprId) {
        let span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Literal(_) | Expr::PerformAsk | Expr::Missing => {}
            Expr::Path(segments) => {
                let res = self.resolve_value_path(segments, span);
                self.expr_res.insert(expr_id, res);
            }
            Expr::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.resolve_expr(*p);
                }
            }
            Expr::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.resolve_expr(*s);
                }
                for &(_, val) in fields {
                    self.resolve_expr(val);
                }
            }
            Expr::Array(elems) | Expr::Tuple(elems) => {
                for &e in elems {
                    self.resolve_expr(e);
                }
            }
            Expr::Unary { expr, .. } | Expr::Throw(expr) => self.resolve_expr(*expr),
            Expr::Binary { lhs, rhs, .. } => {
                self.resolve_expr(*lhs);
                self.resolve_expr(*rhs);
            }
            Expr::Field { base, .. } => self.resolve_expr(*base),
            Expr::Call {
                callee,
                type_args,
                args,
            } => {
                self.resolve_expr(*callee);
                for ta in type_args {
                    match ta {
                        TypeArg::Type(t) => self.resolve_type(*t),
                        TypeArg::RowVar(row_use) => self.resolve_row_var(*row_use),
                    }
                }
                for &a in args {
                    self.resolve_expr(a);
                }
            }
            Expr::Block { stmts, tail } => {
                self.with_local_scope(|r| {
                    for &stmt_id in stmts {
                        r.resolve_stmt(stmt_id);
                    }
                    if let Some(t) = tail {
                        r.resolve_expr(*t);
                    }
                });
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                self.resolve_expr(*cond);
                self.resolve_expr(*then_branch);
                if let Some(e) = else_branch {
                    self.resolve_expr(*e);
                }
            }
            Expr::Match { scrutinee, arms } => {
                self.resolve_expr(*scrutinee);
                for arm in arms {
                    self.with_local_scope(|r| {
                        r.bind_pat(arm.pat, false);
                        if let Some(g) = arm.guard {
                            r.resolve_expr(g);
                        }
                        r.resolve_expr(arm.body);
                    });
                }
            }
            Expr::Try {
                body,
                catch_binder,
                arms,
            } => {
                self.resolve_expr(*body);
                self.with_local_scope(|r| {
                    if let Some(binder) = catch_binder {
                        let lid =
                            r.alloc_local(binder.sym, false, Span::new(r.hir.file, binder.range));
                        r.try_catch_locals.insert(expr_id, lid);
                    }
                    for arm in arms {
                        r.with_local_scope(|r| {
                            r.bind_pat(arm.pat, false);
                            if let Some(g) = arm.guard {
                                r.resolve_expr(g);
                            }
                            r.resolve_expr(arm.body);
                        });
                    }
                });
            }
            Expr::Provide { env, body } => {
                self.resolve_expr(*env);
                self.resolve_expr(*body);
            }
            Expr::Closure {
                params,
                ret_ty,
                effects,
                body,
                ..
            } => {
                // Resolve parameter, return, and effect types in the enclosing lexical scope so
                // earlier closure parameters cannot shadow outer `type` bindings.
                for p in params {
                    if let Some(ty) = p.ty {
                        self.resolve_type(ty);
                    }
                }
                if let Some(r_ty) = ret_ty {
                    self.resolve_type(*r_ty);
                }
                if let Some(effs) = effects {
                    for eff in effs {
                        self.resolve_effect_item(eff);
                    }
                }
                self.with_local_scope(|r| {
                    let mut seen_params = fx_index_map();
                    for (idx, p) in params.iter().enumerate() {
                        let Some(name) = p.name else {
                            continue;
                        };
                        let pspan = Span::new(r.hir.file, p.range);
                        r.check_duplicate_param(&mut seen_params, name, pspan, "closure");
                        let lid = r.alloc_local(name, false, pspan);
                        r.closure_param_locals.insert((expr_id, idx), lid);
                    }
                    r.resolve_expr(*body);
                });
            }
        }
    }

    fn resolve_stmt(&mut self, stmt_id: StmtId) {
        match &self.hir.stmts[stmt_id] {
            Stmt::Let {
                is_mut,
                pat,
                ty,
                value,
            } => {
                if let Some(t) = ty {
                    self.resolve_type(*t);
                }
                self.resolve_expr(*value);
                self.bind_pat(*pat, *is_mut);
            }
            Stmt::Const(c) => {
                self.resolve_type(c.ty);
                self.resolve_expr(c.value);
                if let Some(name) = c.name {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    let lid = self.alloc_local(name, false, span);
                    self.stmt_locals.insert(stmt_id, lid);
                }
            }
            Stmt::Assign {
                target,
                target_range,
                value,
            } => {
                self.resolve_expr(*value);
                let span = Span::new(self.hir.file, *target_range);
                if let Some(lid) = self.lookup_local(*target) {
                    if !self.locals[lid.0 as usize].is_mut {
                        let def_span = self.locals[lid.0 as usize].span;
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0206,
                                format!(
                                    "cannot assign to immutable local variable `{}`",
                                    self.interner.resolve(*target)
                                ),
                            )
                            .with_primary_label(span, "cannot assign here")
                            .with_secondary_label(def_span, "consider declaring with `let mut`"),
                        );
                    }
                    self.assign_targets.insert(stmt_id, lid);
                } else {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0206,
                            format!(
                                "cannot assign to `{}`: target must be a mutable local variable",
                                self.interner.resolve(*target)
                            ),
                        )
                        .with_primary_label(span, "not a mutable local variable"),
                    );
                }
            }
            Stmt::For {
                pat, iter, body, ..
            } => {
                self.resolve_expr(*iter);
                self.with_local_scope(|r| {
                    r.bind_pat(*pat, false);
                    r.resolve_expr(*body);
                });
            }
            Stmt::While { cond, body } => {
                self.resolve_expr(*cond);
                self.resolve_expr(*body);
            }
            Stmt::Return(expr) => {
                if let Some(e) = expr {
                    self.resolve_expr(*e);
                }
            }
            Stmt::Expr(expr) => self.resolve_expr(*expr),
            Stmt::Break | Stmt::Continue => {}
        }
    }

    fn bind_pat(&mut self, pat_id: PatId, is_mut: bool) {
        let mut seen = fx_index_set();
        self.bind_pat_with_reuse(pat_id, is_mut, None, &mut seen);
    }

    fn bind_pat_with_reuse(
        &mut self,
        pat_id: PatId,
        is_mut: bool,
        reuse: Option<&FxIndexMap<Symbol, LocalId>>,
        seen_in_pat: &mut FxIndexSet<Symbol>,
    ) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(sym) => {
                let span = self.hir.source_map.pat_span(pat_id);
                if !seen_in_pat.insert(*sym) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0202,
                            format!(
                                "identifier `{}` bound more than once in same pattern",
                                self.interner.resolve(*sym)
                            ),
                        )
                        .with_primary_label(span, "duplicate pattern binding"),
                    );
                }
                let lid = if let Some(map) = reuse
                    && let Some(&existing) = map.get(sym)
                {
                    existing
                } else {
                    self.alloc_local(*sym, is_mut, span)
                };
                self.pat_locals.insert(pat_id, lid);
            }
            Pat::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.bind_pat_with_reuse(*p, is_mut, reuse, seen_in_pat);
                }
            }
            Pat::Tuple(elems) => {
                for &e in elems {
                    self.bind_pat_with_reuse(e, is_mut, reuse, seen_in_pat);
                }
            }
            Pat::Record { fields, .. } => {
                for &(_, sub) in fields {
                    self.bind_pat_with_reuse(sub, is_mut, reuse, seen_in_pat);
                }
            }
            Pat::Or(alts) => {
                if alts.is_empty() {
                    return;
                }
                let mut first_seen = seen_in_pat.clone();
                let mut first_bindings: FxIndexMap<Symbol, LocalId> = fx_index_map();
                self.bind_pat_with_reuse(alts[0], is_mut, reuse, &mut first_seen);
                self.collect_bound_locals(alts[0], &mut first_bindings);

                for &alt in &alts[1..] {
                    let mut alt_seen = seen_in_pat.clone();
                    self.bind_pat_with_reuse(alt, is_mut, Some(&first_bindings), &mut alt_seen);
                    let mut alt_bindings: FxIndexMap<Symbol, LocalId> = fx_index_map();
                    self.collect_bound_locals(alt, &mut alt_bindings);
                    if alt_bindings.len() != first_bindings.len()
                        || !alt_bindings.keys().all(|k| first_bindings.contains_key(k))
                    {
                        let span = self.hir.source_map.pat_span(alt);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0200,
                                "all alternatives in an OR pattern must bind the same set of variables",
                            )
                            .with_primary_label(span, "inconsistent bindings across `|` pattern"),
                        );
                    }
                }
                *seen_in_pat = first_seen;
            }
            Pat::Wildcard | Pat::Literal(_) | Pat::Error => {}
        }
    }

    fn collect_bound_locals(&self, pat_id: PatId, out: &mut FxIndexMap<Symbol, LocalId>) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(sym) => {
                if let Some(&lid) = self.pat_locals.get(&pat_id) {
                    out.insert(*sym, lid);
                }
            }
            Pat::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.collect_bound_locals(*p, out);
                }
            }
            Pat::Tuple(elems) => {
                for &e in elems {
                    self.collect_bound_locals(e, out);
                }
            }
            Pat::Record { fields, .. } => {
                for &(_, sub) in fields {
                    self.collect_bound_locals(sub, out);
                }
            }
            Pat::Or(alts) => {
                if let Some(&first) = alts.first() {
                    self.collect_bound_locals(first, out);
                }
            }
            Pat::Wildcard | Pat::Literal(_) | Pat::Error => {}
        }
    }

    fn resolve_value_path(&mut self, segments: &[Symbol], span: Span) -> Res {
        if segments.len() == 1
            && let Some(lid) = self.lookup_local(segments[0])
        {
            return Res::Local(lid);
        }
        if segments.len() == 1
            && let Some(tp_id) = self.lookup_type_param(segments[0])
            && self.state.type_params[tp_id.0 as usize].kind == TypeParamKind::ComptimeType
        {
            return Res::TypeParam(tp_id);
        }
        let shadowed_in_lexical = segments.first().is_some_and(|&first| {
            self.state
                .scopes
                .lookup_lexical(&self.scope_stack, first)
                .is_some()
        });
        if !shadowed_in_lexical && segments.len() == 2 {
            let m = self.interner.resolve(segments[0]);
            let f = self.interner.resolve(segments[1]);
            if let Some(builtin) = StdBuiltinFn::lookup(m, f) {
                return Res::StdFn(builtin);
            }
        }
        let res = self.resolve_path(segments, span, false);
        if let Res::Def(kind, _) = res
            && !kind.is_value()
        {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!(
                        "expected a value, found {} `{}`",
                        kind.describe(),
                        full.join("::")
                    ),
                )
                .with_primary_label(span, "not a value"),
            );
            return Res::Error;
        }
        if let Res::StdType(_) = res {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a value, found type `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a value"),
            );
            return Res::Error;
        }
        res
    }

    fn resolve_path(&mut self, segments: &[Symbol], span: Span, prefer_type: bool) -> Res {
        let Some(&first) = segments.first() else {
            return Res::Error;
        };

        let Some(cur) = self.state.scopes.lookup_lexical(&self.scope_stack, first) else {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("unresolved path `{}`", full.join("::")),
                )
                .with_primary_label(span, "not found in this scope"),
            );
            return Res::Error;
        };

        let entry =
            match self.step_target_segments(cur, DefName::Named(first), &segments[1..], span) {
                Ok((entry, diags)) => {
                    self.state.diagnostics.extend(diags);
                    entry
                }
                Err(diags) => {
                    self.state.diagnostics.extend(diags);
                    return Res::Error;
                }
            };

        match entry.target {
            ScopeTarget::Def(kind, id) => Res::Def(kind, id),
            ScopeTarget::StdType(ty) => Res::StdType(ty),
            ScopeTarget::StdFn(f) => Res::StdFn(f),
            ScopeTarget::StdMod(_) => {
                let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0200,
                        format!(
                            "expected a {}, found standard module `{}`",
                            if prefer_type { "type" } else { "value" },
                            full.join("::")
                        ),
                    )
                    .with_primary_label(
                        span,
                        if prefer_type {
                            "not a type"
                        } else {
                            "not a value"
                        },
                    ),
                );
                Res::Error
            }
        }
    }
}
