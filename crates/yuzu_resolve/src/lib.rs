//! Name resolution, lexical inline `mod` scoping, visibility checking, and prelude binding.
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, and `yuzu_std`.
//!
//! # Postconditions
//! - Every path expression, path type, pattern identifier, and assignment target is mapped to a
//!   concrete [`Res`] or [`LocalId`] (or `Res::Error` on diagnostic recovery).
//! - Inline `mod` blocks inherit outer lexical bindings and enforce `pub` visibility from outside.

#![forbid(unsafe_code)]

use yuzu_base::{FxIndexMap, Interner, Span, Symbol, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
pub use yuzu_std::StdBuiltinFn;

/// Unique identifier for a module-level item definition.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefId(pub u32);

/// Unique identifier for a local variable or parameter binding.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub u32);

/// Built-in primitive or prelude type.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PrimTy {
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Array,
    Dict,
    Task,
    Option,
    Result,
}

/// Kind of module-level definition.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    Mod,
    Fn,
    Const,
    TypeAlias,
    OpaqueType,
    ExternType,
}

/// Metadata stored for each resolved module-level definition.
#[derive(Clone, Debug)]
pub struct DefInfo {
    pub id: DefId,
    pub kind: DefKind,
    pub name: Symbol,
    pub item_id: ItemId,
    pub visibility: Visibility,
    pub owner_mod: Option<DefId>,
    pub span: Span,
}

/// Metadata stored for each local variable or parameter.
#[derive(Clone, Debug)]
pub struct LocalInfo {
    pub id: LocalId,
    pub name: Symbol,
    pub is_mut: bool,
    pub span: Span,
}

/// Resolution target for any identifier or qualified path.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Res {
    Local(LocalId),
    Def(DefKind, DefId),
    Prim(PrimTy),
    StdFn(StdBuiltinFn),
    Error,
}

/// Single member entry in a module scope table.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ModMember {
    pub kind: DefKind,
    pub def_id: DefId,
    pub visibility: Visibility,
}

/// Member table keyed by enclosing module (`None` = file root).
pub type ModMembersMap = FxIndexMap<Option<DefId>, FxIndexMap<Symbol, ModMember>>;

/// Local `use` / `pub use` re-export recorded for codegen.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Reexport {
    pub owner_mod: Option<DefId>,
    pub target_kind: DefKind,
    pub target_id: DefId,
    pub alias: Symbol,
    pub visibility: Visibility,
}

/// Output of resolving a single [`ModuleHir`].
#[derive(Clone, Debug)]
pub struct ResolvedModule {
    pub defs: Vec<DefInfo>,
    pub item_defs: FxIndexMap<ItemId, DefId>,
    /// Members of each inline `mod` (keyed by module `DefId`, or `None` for file root).
    pub mod_members: ModMembersMap,
    pub reexports: Vec<Reexport>,
    pub expr_res: FxIndexMap<ExprId, Res>,
    pub type_res: FxIndexMap<TypeExprId, Res>,
    pub pat_locals: FxIndexMap<PatId, LocalId>,
    pub stmt_locals: FxIndexMap<StmtId, LocalId>,
    pub param_locals: FxIndexMap<(ItemId, usize), LocalId>,
    pub closure_param_locals: FxIndexMap<(ExprId, usize), LocalId>,
    pub assign_targets: FxIndexMap<StmtId, LocalId>,
    pub locals: Vec<LocalInfo>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Resolve all names and visibility rules within a single [`ModuleHir`].
#[must_use]
pub fn resolve_module(hir: &ModuleHir, interner: &Interner) -> ResolvedModule {
    let mut r = Resolver {
        hir,
        interner,
        defs: Vec::new(),
        item_defs: fx_index_map(),
        mod_members: fx_index_map(),
        reexports: Vec::new(),
        expr_res: fx_index_map(),
        type_res: fx_index_map(),
        pat_locals: fx_index_map(),
        stmt_locals: fx_index_map(),
        param_locals: fx_index_map(),
        closure_param_locals: fx_index_map(),
        assign_targets: fx_index_map(),
        locals: Vec::new(),
        diagnostics: Vec::new(),
        mod_stack: vec![None],
        local_scopes: Vec::new(),
    };

    // Pass 1: collect all module-level items recursively (supports forward references between fns)
    r.collect_items(&hir.root_items, None);
    // Pass 2: process local `use` / `pub use` re-exports
    r.process_uses(&hir.root_items, None);
    // Pass 3: resolve all item bodies and type annotations
    r.resolve_items(&hir.root_items, None);

    ResolvedModule {
        defs: r.defs,
        item_defs: r.item_defs,
        mod_members: r.mod_members,
        reexports: r.reexports,
        expr_res: r.expr_res,
        type_res: r.type_res,
        pat_locals: r.pat_locals,
        stmt_locals: r.stmt_locals,
        param_locals: r.param_locals,
        closure_param_locals: r.closure_param_locals,
        assign_targets: r.assign_targets,
        locals: r.locals,
        diagnostics: r.diagnostics,
    }
}

struct Resolver<'a> {
    hir: &'a ModuleHir,
    interner: &'a Interner,
    defs: Vec<DefInfo>,
    item_defs: FxIndexMap<ItemId, DefId>,
    mod_members: ModMembersMap,
    reexports: Vec<Reexport>,
    expr_res: FxIndexMap<ExprId, Res>,
    type_res: FxIndexMap<TypeExprId, Res>,
    pat_locals: FxIndexMap<PatId, LocalId>,
    stmt_locals: FxIndexMap<StmtId, LocalId>,
    param_locals: FxIndexMap<(ItemId, usize), LocalId>,
    closure_param_locals: FxIndexMap<(ExprId, usize), LocalId>,
    assign_targets: FxIndexMap<StmtId, LocalId>,
    locals: Vec<LocalInfo>,
    diagnostics: Vec<Diagnostic>,
    /// Stack of enclosing inline modules (`None` = file root, outer -> inner).
    mod_stack: Vec<Option<DefId>>,
    /// Stack of block-level local variable scopes.
    local_scopes: Vec<FxIndexMap<Symbol, LocalId>>,
}

impl Resolver<'_> {
    fn alloc_def(
        &mut self,
        kind: DefKind,
        name: Symbol,
        item_id: ItemId,
        visibility: Visibility,
        owner_mod: Option<DefId>,
    ) -> DefId {
        let id = DefId(u32::try_from(self.defs.len()).unwrap_or(u32::MAX));
        let span = self.hir.source_map.item_span(item_id);
        self.defs.push(DefInfo {
            id,
            kind,
            name,
            item_id,
            visibility,
            owner_mod,
            span,
        });
        self.item_defs.insert(item_id, id);

        let members = self
            .mod_members
            .entry(owner_mod)
            .or_insert_with(fx_index_map);
        if let Some(prev) = members.get(&name) {
            let prev_span = self.defs[prev.def_id.0 as usize].span;
            self.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0202,
                    format!(
                        "duplicate definition `{}` in module",
                        self.interner.resolve(name)
                    ),
                )
                .with_primary_label(span, "redefined here")
                .with_secondary_label(prev_span, "first defined here"),
            );
        } else {
            members.insert(
                name,
                ModMember {
                    kind,
                    def_id: id,
                    visibility,
                },
            );
        }
        id
    }

    fn alloc_local(&mut self, name: Symbol, is_mut: bool, span: Span) -> LocalId {
        let id = LocalId(u32::try_from(self.locals.len()).unwrap_or(u32::MAX));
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

    fn collect_items(&mut self, items: &[ItemId], owner_mod: Option<DefId>) {
        self.mod_members
            .entry(owner_mod)
            .or_insert_with(fx_index_map);
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    let mod_def =
                        self.alloc_def(DefKind::Mod, m.name, item_id, item.visibility, owner_mod);
                    self.collect_items(&m.items, Some(mod_def));
                }
                ItemKind::Fn(f) => {
                    self.alloc_def(DefKind::Fn, f.name, item_id, item.visibility, owner_mod);
                }
                ItemKind::Const(c) => {
                    self.alloc_def(DefKind::Const, c.name, item_id, item.visibility, owner_mod);
                }
                ItemKind::TypeAlias(t) => {
                    self.alloc_def(
                        DefKind::TypeAlias,
                        t.name,
                        item_id,
                        item.visibility,
                        owner_mod,
                    );
                }
                ItemKind::OpaqueType(o) => {
                    self.alloc_def(
                        DefKind::OpaqueType,
                        o.name,
                        item_id,
                        item.visibility,
                        owner_mod,
                    );
                }
                ItemKind::ExternType(e) => {
                    self.alloc_def(
                        DefKind::ExternType,
                        e.name,
                        item_id,
                        item.visibility,
                        owner_mod,
                    );
                }
                ItemKind::Use(_) | ItemKind::ExternBlock(_) => {}
            }
        }
    }

    fn process_uses(&mut self, items: &[ItemId], owner_mod: Option<DefId>) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.mod_stack.push(Some(mod_def));
                        self.process_uses(&m.items, Some(mod_def));
                        self.mod_stack.pop();
                    }
                }
                ItemKind::Use(u) if u.from.is_none() => {
                    for binding in &u.bindings {
                        let span = Span::new(self.hir.file, binding.range);
                        if let Res::Def(kind, target_id) = self.resolve_path(&binding.path, span) {
                            let members = self
                                .mod_members
                                .entry(owner_mod)
                                .or_insert_with(fx_index_map);
                            if let Some(prev) = members.get(&binding.alias) {
                                let prev_span = self.defs[prev.def_id.0 as usize].span;
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0202,
                                        format!(
                                            "duplicate binding `{}` in module scope",
                                            self.interner.resolve(binding.alias)
                                        ),
                                    )
                                    .with_primary_label(span, "re-imported here")
                                    .with_secondary_label(prev_span, "first defined here"),
                                );
                            } else {
                                members.insert(
                                    binding.alias,
                                    ModMember {
                                        kind,
                                        def_id: target_id,
                                        visibility: item.visibility,
                                    },
                                );
                                self.reexports.push(Reexport {
                                    owner_mod,
                                    target_kind: kind,
                                    target_id,
                                    alias: binding.alias,
                                    visibility: item.visibility,
                                });
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn resolve_items(&mut self, items: &[ItemId], _owner_mod: Option<DefId>) {
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&mod_def) = self.item_defs.get(&item_id) {
                        self.mod_stack.push(Some(mod_def));
                        self.resolve_items(&m.items, Some(mod_def));
                        self.mod_stack.pop();
                    }
                }
                ItemKind::TypeAlias(t) => self.resolve_type(t.ty),
                ItemKind::OpaqueType(o) => self.resolve_type(o.underlying),
                ItemKind::Const(c) => {
                    self.resolve_type(c.ty);
                    self.resolve_expr(c.value);
                }
                ItemKind::Fn(f) => {
                    for p in &f.params {
                        self.resolve_type(p.ty);
                    }
                    self.resolve_type(f.ret_ty);
                    self.local_scopes.push(fx_index_map());
                    for (idx, p) in f.params.iter().enumerate() {
                        let local_id =
                            self.alloc_local(p.name, false, Span::new(self.hir.file, p.range));
                        self.param_locals.insert((item_id, idx), local_id);
                    }
                    self.resolve_expr(f.body);
                    self.local_scopes.pop();
                }
                ItemKind::Use(_) | ItemKind::ExternType(_) | ItemKind::ExternBlock(_) => {}
            }
        }
    }

    fn resolve_type(&mut self, ty_id: TypeExprId) {
        match &self.hir.types[ty_id] {
            TypeExpr::Path { segments, args } => {
                let span = self.hir.source_map.type_span(ty_id);
                let res = self.resolve_type_path(segments, span);
                self.type_res.insert(ty_id, res);
                for arg in args {
                    if let TypeArg::Type(t) = arg {
                        self.resolve_type(*t);
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                for &e in elems {
                    self.resolve_type(e);
                }
            }
            TypeExpr::Record { fields, .. } => {
                for &(_, fty) in fields {
                    self.resolve_type(fty);
                }
            }
            TypeExpr::Variant { cases, .. } => {
                for &(_, payload) in cases {
                    if let Some(p) = payload {
                        self.resolve_type(p);
                    }
                }
            }
            TypeExpr::Fn { params, ret, .. } => {
                for &p in params {
                    self.resolve_type(p);
                }
                self.resolve_type(*ret);
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    fn resolve_type_path(&mut self, segments: &[Symbol], span: Span) -> Res {
        if segments.len() == 1 {
            let name = self.interner.resolve(segments[0]);
            if let Some(prim) = lookup_prim_ty(name) {
                return Res::Prim(prim);
            }
        }
        let res = self.resolve_path(segments, span);
        if let Res::Def(kind, _) = res
            && !matches!(
                kind,
                DefKind::TypeAlias | DefKind::OpaqueType | DefKind::ExternType
            )
        {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a type, found {kind:?} `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a type"),
            );
            return Res::Error;
        }
        res
    }

    fn resolve_expr(&mut self, expr_id: ExprId) {
        match &self.hir.exprs[expr_id] {
            Expr::Literal(_) | Expr::PerformAsk | Expr::Missing => {}
            Expr::Path(segments) => {
                let span = self.hir.source_map.expr_span(expr_id);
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
            Expr::Unary { expr, .. } => self.resolve_expr(*expr),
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
                    if let TypeArg::Type(t) = ta {
                        self.resolve_type(*t);
                    }
                }
                for &a in args {
                    self.resolve_expr(a);
                }
            }
            Expr::Block { stmts, tail } => {
                self.local_scopes.push(fx_index_map());
                for &stmt_id in stmts {
                    self.resolve_stmt(stmt_id);
                }
                if let Some(t) = tail {
                    self.resolve_expr(*t);
                }
                self.local_scopes.pop();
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
                    self.local_scopes.push(fx_index_map());
                    self.bind_pat(arm.pat, false);
                    if let Some(g) = arm.guard {
                        self.resolve_expr(g);
                    }
                    self.resolve_expr(arm.body);
                    self.local_scopes.pop();
                }
            }
            Expr::Try { body, arms, .. } => {
                self.resolve_expr(*body);
                for arm in arms {
                    self.local_scopes.push(fx_index_map());
                    self.bind_pat(arm.pat, false);
                    if let Some(g) = arm.guard {
                        self.resolve_expr(g);
                    }
                    self.resolve_expr(arm.body);
                    self.local_scopes.pop();
                }
            }
            Expr::Provide { env, body } => {
                self.resolve_expr(*env);
                self.resolve_expr(*body);
            }
            Expr::Throw(expr) => self.resolve_expr(*expr),
            Expr::Closure {
                params,
                ret_ty,
                body,
                ..
            } => {
                if let Some(r) = ret_ty {
                    self.resolve_type(*r);
                }
                self.local_scopes.push(fx_index_map());
                for (idx, p) in params.iter().enumerate() {
                    if let Some(ty) = p.ty {
                        self.resolve_type(ty);
                    }
                    let lid = self.alloc_local(p.name, false, Span::new(self.hir.file, p.range));
                    self.closure_param_locals.insert((expr_id, idx), lid);
                }
                self.resolve_expr(*body);
                self.local_scopes.pop();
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
                let span = self.hir.source_map.stmt_span(stmt_id);
                let lid = self.alloc_local(c.name, false, span);
                self.stmt_locals.insert(stmt_id, lid);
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
                        self.diagnostics.push(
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
                    self.diagnostics.push(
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
                self.local_scopes.push(fx_index_map());
                self.bind_pat(*pat, false);
                self.resolve_expr(*body);
                self.local_scopes.pop();
            }
            Stmt::While { cond, body } => {
                self.resolve_expr(*cond);
                self.resolve_expr(*body);
            }
            Stmt::Detach { body } => self.resolve_expr(*body),
            Stmt::Return(expr) => {
                if let Some(e) = expr {
                    self.resolve_expr(*e);
                }
            }
            Stmt::Throw(expr) | Stmt::Expr(expr) => self.resolve_expr(*expr),
            Stmt::Break | Stmt::Continue => {}
        }
    }

    fn bind_pat(&mut self, pat_id: PatId, is_mut: bool) {
        match &self.hir.pats[pat_id] {
            Pat::Ident(sym) => {
                let span = self.hir.source_map.pat_span(pat_id);
                let lid = self.alloc_local(*sym, is_mut, span);
                self.pat_locals.insert(pat_id, lid);
            }
            Pat::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.bind_pat(*p, is_mut);
                }
            }
            Pat::Tuple(elems) => {
                for &e in elems {
                    self.bind_pat(e, is_mut);
                }
            }
            Pat::Record { fields, .. } => {
                for &(_, sub) in fields {
                    self.bind_pat(sub, is_mut);
                }
            }
            Pat::Or(alts) => {
                for &a in alts {
                    self.bind_pat(a, is_mut);
                }
            }
            Pat::Wildcard | Pat::Literal(_) | Pat::Error => {}
        }
    }

    fn lookup_local(&self, sym: Symbol) -> Option<LocalId> {
        for scope in self.local_scopes.iter().rev() {
            if let Some(&lid) = scope.get(&sym) {
                return Some(lid);
            }
        }
        None
    }

    fn resolve_value_path(&mut self, segments: &[Symbol], span: Span) -> Res {
        if segments.len() == 1
            && let Some(lid) = self.lookup_local(segments[0])
        {
            return Res::Local(lid);
        }
        // Check lexical module chain first so local modules can shadow prelude names
        let shadowed_in_lexical = segments.first().is_some_and(|first| {
            self.mod_stack.iter().rev().any(|mod_opt| {
                self.mod_members
                    .get(mod_opt)
                    .is_some_and(|m| m.contains_key(first))
            })
        });
        if !shadowed_in_lexical && segments.len() == 2 {
            let m = self.interner.resolve(segments[0]);
            let f = self.interner.resolve(segments[1]);
            if let Some(builtin) = StdBuiltinFn::lookup(m, f) {
                return Res::StdFn(builtin);
            }
        }
        let res = self.resolve_path(segments, span);
        if let Res::Def(kind, _) = res
            && !matches!(kind, DefKind::Fn | DefKind::Const)
        {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("expected a value, found {kind:?} `{}`", full.join("::")),
                )
                .with_primary_label(span, "not a value"),
            );
            return Res::Error;
        }
        res
    }

    /// Resolve a possibly qualified path using lexical inline `mod` scoping and `pub` checks.
    fn resolve_path(&mut self, segments: &[Symbol], span: Span) -> Res {
        let Some(&first) = segments.first() else {
            return Res::Error;
        };

        // Search enclosing lexical module chain from innermost to file root
        let mut found: Option<(DefKind, DefId)> = None;
        for &mod_opt in self.mod_stack.iter().rev() {
            if let Some(members) = self.mod_members.get(&mod_opt)
                && let Some(entry) = members.get(&first)
            {
                found = Some((entry.kind, entry.def_id));
                break;
            }
        }

        let Some((mut cur_kind, mut cur_id)) = found else {
            let full: Vec<&str> = segments.iter().map(|s| self.interner.resolve(*s)).collect();
            self.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0200,
                    format!("unresolved path `{}`", full.join("::")),
                )
                .with_primary_label(span, "not found in this scope"),
            );
            return Res::Error;
        };

        for &seg in &segments[1..] {
            if cur_kind != DefKind::Mod {
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0200,
                        format!(
                            "`{}` is not a module",
                            self.interner.resolve(self.defs[cur_id.0 as usize].name)
                        ),
                    )
                    .with_primary_label(span, "expected module"),
                );
                return Res::Error;
            }
            let Some(members) = self.mod_members.get(&Some(cur_id)) else {
                return Res::Error;
            };
            let Some(&ModMember {
                kind: next_kind,
                def_id: next_id,
                visibility: vis,
            }) = members.get(&seg)
            else {
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0200,
                        format!(
                            "`{}` not found in module `{}`",
                            self.interner.resolve(seg),
                            self.interner.resolve(self.defs[cur_id.0 as usize].name)
                        ),
                    )
                    .with_primary_label(span, "unresolved member"),
                );
                return Res::Error;
            };

            // Enforce `pub` visibility unless we are lexically inside `cur_id`
            let inside_target = self.mod_stack.contains(&Some(cur_id));
            if vis == Visibility::Private && !inside_target {
                let def_span = self.defs[next_id.0 as usize].span;
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0203,
                        format!(
                            "`{}` is private to module `{}`",
                            self.interner.resolve(seg),
                            self.interner.resolve(self.defs[cur_id.0 as usize].name)
                        ),
                    )
                    .with_primary_label(span, "private item accessed here")
                    .with_secondary_label(def_span, "defined as private here"),
                );
            }

            cur_kind = next_kind;
            cur_id = next_id;
        }

        Res::Def(cur_kind, cur_id)
    }
}

fn lookup_prim_ty(name: &str) -> Option<PrimTy> {
    Some(match name {
        "Unit" => PrimTy::Unit,
        "Never" => PrimTy::Never,
        "Bool" => PrimTy::Bool,
        "Int" => PrimTy::Int,
        "Float" => PrimTy::Float,
        "BigInt" => PrimTy::BigInt,
        "String" => PrimTy::String,
        "Array" => PrimTy::Array,
        "Dict" => PrimTy::Dict,
        "Task" => PrimTy::Task,
        "Option" => PrimTy::Option,
        "Result" => PrimTy::Result,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use yuzu_base::FileId;
    use yuzu_syntax::parse;

    use super::*;

    #[test]
    fn lexical_inline_mod_sees_outer_and_blocks_private_access() {
        let mut interner = Interner::new();
        let src = r#"
const BASE: Int = 10;

pub mod Inner {
  fn secret() -> Int { BASE }
  pub fn exposed() -> Int { secret() }
}

pub fn ok() -> Int { Inner::exposed() }
pub fn bad() -> Int { Inner::secret() }
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);

        assert_eq!(resolved.diagnostics.len(), 1, "{:?}", resolved.diagnostics);
        assert_eq!(resolved.diagnostics[0].code, ErrorCode::E0203);
    }

    #[test]
    fn rejects_assignment_to_immutable_local() {
        let mut interner = Interner::new();
        let src = "fn f() -> Int { let x = 1; x = 2; x }";
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        assert_eq!(resolved.diagnostics.len(), 1);
        assert_eq!(resolved.diagnostics[0].code, ErrorCode::E0206);
    }
}
