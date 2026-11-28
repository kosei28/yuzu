//! Bidirectional type inference, deferred operator constraint resolution, and TIR construction.

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Span, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{DefId, DefKind, LocalId, PrimTy, Res, ResolvedModule, StdBuiltinFn};

use crate::tir::*;
use crate::ty::{EffectRow, RecordRow, TyId, TyInterner, TyKind};
use crate::unify::UnifyTable;

/// Output of type checking a resolved module.
#[derive(Clone, Debug)]
pub struct CheckOutput {
    pub tys: TyInterner,
    pub tir: TirModule,
    pub diagnostics: Vec<Diagnostic>,
}

/// Type check `hir` (with `resolved` bindings) and emit [`TirModule`].
#[must_use]
pub fn check_module(
    hir: &ModuleHir,
    resolved: &ResolvedModule,
    interner: &mut Interner,
) -> CheckOutput {
    let mut checker = Checker {
        hir,
        resolved,
        interner,
        tys: TyInterner::new(),
        unify: UnifyTable::new(),
        alias_exprs: fx_index_map(),
        resolving_aliases: fx_index_set(),
        def_tys: fx_index_map(),
        local_tys: fx_index_map(),
        current_ret_ty: None,
        loop_depth: 0,
        diagnostics: Vec::new(),
    };

    checker.collect_type_aliases(&hir.root_items);
    checker.collect_signatures(&hir.root_items);
    let tir_items = checker.check_items(&hir.root_items);
    let reexports = resolved
        .reexports
        .iter()
        .filter(|r| {
            r.owner_mod.is_none()
                && r.visibility == Visibility::Public
                && matches!(r.target_kind, DefKind::Fn | DefKind::Const | DefKind::Mod)
        })
        .map(|r| TirReexport {
            target: r.target_id,
            alias: r.alias,
        })
        .collect();

    CheckOutput {
        tys: checker.tys,
        tir: TirModule {
            items: tir_items,
            reexports,
        },
        diagnostics: checker.diagnostics,
    }
}

struct Checker<'a> {
    hir: &'a ModuleHir,
    resolved: &'a ResolvedModule,
    interner: &'a mut Interner,
    tys: TyInterner,
    unify: UnifyTable,
    alias_exprs: FxIndexMap<DefId, TypeExprId>,
    resolving_aliases: FxIndexSet<DefId>,
    def_tys: FxIndexMap<DefId, TyId>,
    local_tys: FxIndexMap<LocalId, TyId>,
    current_ret_ty: Option<TyId>,
    loop_depth: u32,
    diagnostics: Vec<Diagnostic>,
}

impl Checker<'_> {
    fn collect_type_aliases(&mut self, items: &[ItemId]) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => self.collect_type_aliases(&m.items),
                ItemKind::TypeAlias(t) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        self.alias_exprs.insert(def_id, t.ty);
                    }
                }
                _ => {}
            }
        }
    }

    fn resolve_type_alias(&mut self, def_id: DefId, span: Span) -> TyId {
        if let Some(&cached) = self.def_tys.get(&def_id) {
            return cached;
        }
        if !self.resolving_aliases.insert(def_id) {
            self.diagnostics.push(
                Diagnostic::error(ErrorCode::E0330, "cyclic type alias detected")
                    .with_primary_label(span, "type alias cycles on itself"),
            );
            return self.tys.error;
        }
        let ty = if let Some(&ty_expr_id) = self.alias_exprs.get(&def_id) {
            self.lower_type_expr(ty_expr_id)
        } else {
            self.tys.error
        };
        self.resolving_aliases.shift_remove(&def_id);
        self.def_tys.insert(def_id, ty);
        ty
    }

    fn collect_signatures(&mut self, items: &[ItemId]) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => self.collect_signatures(&m.items),
                ItemKind::TypeAlias(_) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        let span = self.hir.source_map.item_span(item_id);
                        self.resolve_type_alias(def_id, span);
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        let ty = self.lower_type_expr(c.ty);
                        self.def_tys.insert(def_id, ty);
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        let params: Vec<TyId> = f
                            .params
                            .iter()
                            .map(|p| self.lower_type_expr(p.ty))
                            .collect();
                        let ret = self.lower_type_expr(f.ret_ty);
                        let fn_ty = self.tys.alloc(TyKind::Fn {
                            is_async: f.kind == FnKind::Async,
                            params,
                            ret,
                            effects: EffectRow::pure(),
                        });
                        self.def_tys.insert(def_id, fn_ty);
                    }
                }
                _ => {}
            }
        }
    }

    fn require_type_arg(
        &mut self,
        args: &[TypeArg],
        index: usize,
        name: &str,
        expected_count: usize,
        span: Span,
    ) -> TyId {
        match args.get(index) {
            Some(TypeArg::Type(t)) => self.lower_type_expr(*t),
            _ => {
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0301,
                        format!(
                            "`{name}` expects {expected_count} type argument(s), found {}",
                            args.len()
                        ),
                    )
                    .with_primary_label(span, "missing or invalid type argument"),
                );
                self.tys.error
            }
        }
    }

    fn lower_type_expr(&mut self, ty_id: TypeExprId) -> TyId {
        let span = self.hir.source_map.type_span(ty_id);
        match &self.hir.types[ty_id] {
            TypeExpr::Unit => self.tys.unit,
            TypeExpr::Error => self.tys.error,
            TypeExpr::Tuple(elems) => {
                let ts: Vec<TyId> = elems.iter().map(|&e| self.lower_type_expr(e)).collect();
                self.tys.alloc(TyKind::Tuple(ts))
            }
            TypeExpr::Record { fields, tail } => {
                if tail.is_some() {
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0310,
                            "open record row tails (`..R`) are not yet supported in M1",
                        )
                        .with_primary_label(span, "open row tail"),
                    );
                }
                let mut map = fx_index_map();
                for &(k, v) in fields {
                    let vty = self.lower_type_expr(v);
                    if map.insert(k, vty).is_some() {
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record type",
                                    self.interner.resolve(k)
                                ),
                            )
                            .with_primary_label(span, "duplicate record field"),
                        );
                    }
                }
                self.tys.alloc(TyKind::Record(RecordRow::closed(map)))
            }
            TypeExpr::Variant { cases, tail } => {
                if tail.is_some() {
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0310,
                            "open variant row tails (`..V`) are not yet supported in M1",
                        )
                        .with_primary_label(span, "open row tail"),
                    );
                }
                let mut map = fx_index_map();
                for &(tag, payload) in cases {
                    let pty = payload.map(|p| self.lower_type_expr(p));
                    if map.insert(tag, pty).is_some() {
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate variant tag `#{}` in variant type",
                                    self.interner.resolve(tag)
                                ),
                            )
                            .with_primary_label(span, "duplicate variant tag"),
                        );
                    }
                }
                self.tys.alloc(TyKind::Variant(crate::ty::VariantRow {
                    cases: map,
                    tail: crate::ty::RowTail::Closed,
                }))
            }
            TypeExpr::Fn {
                is_async,
                params,
                ret,
                ..
            } => {
                let ps: Vec<TyId> = params.iter().map(|&p| self.lower_type_expr(p)).collect();
                let r = self.lower_type_expr(*ret);
                self.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: ps,
                    ret: r,
                    effects: EffectRow::pure(),
                })
            }
            TypeExpr::Path { args, .. } => {
                let res = self
                    .resolved
                    .type_res
                    .get(&ty_id)
                    .copied()
                    .unwrap_or(Res::Error);
                match res {
                    Res::Prim(PrimTy::Unit) => self.tys.unit,
                    Res::Prim(PrimTy::Never) => self.tys.never,
                    Res::Prim(PrimTy::Bool) => self.tys.bool,
                    Res::Prim(PrimTy::Int) => self.tys.int,
                    Res::Prim(PrimTy::Float) => self.tys.float,
                    Res::Prim(PrimTy::BigInt) => self.tys.bigint,
                    Res::Prim(PrimTy::String) => self.tys.string,
                    Res::Prim(PrimTy::Array) => {
                        let elem = self.require_type_arg(args, 0, "Array", 1, span);
                        self.tys.alloc(TyKind::Array(elem))
                    }
                    Res::Prim(PrimTy::Dict) => {
                        let k = self.require_type_arg(args, 0, "Dict", 2, span);
                        let v = self.require_type_arg(args, 1, "Dict", 2, span);
                        self.tys.alloc(TyKind::Dict(k, v))
                    }
                    Res::Prim(PrimTy::Option) => {
                        let inner = self.require_type_arg(args, 0, "Option", 1, span);
                        self.tys.option_of(inner, self.interner)
                    }
                    Res::Prim(PrimTy::Result) => {
                        let ok = self.require_type_arg(args, 0, "Result", 2, span);
                        let err = self.require_type_arg(args, 1, "Result", 2, span);
                        self.tys.result_of(ok, err, self.interner)
                    }
                    Res::Prim(PrimTy::Task) => {
                        let ok = self.require_type_arg(args, 0, "Task", 2, span);
                        let err = self.require_type_arg(args, 1, "Task", 2, span);
                        self.tys.alloc(TyKind::Task { ok, err })
                    }
                    Res::Def(DefKind::TypeAlias, def_id) => self.resolve_type_alias(def_id, span),
                    Res::Error => self.tys.error,
                    other => {
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("type `{other:?}` is not yet supported in M1"),
                            )
                            .with_primary_label(span, "unsupported type in M1"),
                        );
                        self.tys.error
                    }
                }
            }
        }
    }

    fn check_items(&mut self, items: &[ItemId]) -> Vec<TirItem> {
        let mut out = Vec::new();
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        let sub = self.check_items(&m.items);
                        out.push(TirItem::Mod(TirMod {
                            def_id,
                            name: m.name,
                            visibility: item.visibility,
                            items: sub,
                        }));
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        let ty = self.def_tys.get(&def_id).copied().unwrap_or(self.tys.error);
                        let value = self.check_expr(c.value, ty);
                        out.push(TirItem::Const(TirConst {
                            def_id,
                            name: c.name,
                            visibility: item.visibility,
                            ty,
                            value,
                        }));
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.resolved.item_defs.get(&item_id) {
                        let fn_ty = self.def_tys.get(&def_id).copied().unwrap_or(self.tys.error);
                        let (param_tys, ret_ty) = match self.tys.get(fn_ty).clone() {
                            TyKind::Fn { params, ret, .. } => (params, ret),
                            _ => (Vec::new(), self.tys.error),
                        };
                        let mut params = Vec::new();
                        for (idx, (p, &pty)) in f.params.iter().zip(&param_tys).enumerate() {
                            if let Some(&lid) = self.resolved.param_locals.get(&(item_id, idx)) {
                                self.local_tys.insert(lid, pty);
                                params.push((lid, p.name, pty));
                            }
                        }
                        let prev_ret = self.current_ret_ty.replace(ret_ty);
                        let body = self.check_expr(f.body, ret_ty);
                        self.current_ret_ty = prev_ret;

                        out.push(TirItem::Fn(TirFn {
                            def_id,
                            name: f.name,
                            visibility: item.visibility,
                            is_async: f.kind == FnKind::Async,
                            params,
                            ret_ty,
                            body,
                        }));
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn check_expr(&mut self, expr_id: ExprId, expected: TyId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        let expected_norm = self.unify.resolve(&self.tys, expected);

        // Bidirectional checking for blocks, `if`, closures, and empty arrays
        match &self.hir.exprs[expr_id] {
            Expr::Block { stmts, tail } => {
                let mut tir_stmts = Vec::with_capacity(stmts.len());
                let mut diverges = false;
                for &stmt_id in stmts {
                    let s = self.check_stmt(stmt_id);
                    if matches!(s, TirStmt::Return(_) | TirStmt::Break | TirStmt::Continue) {
                        diverges = true;
                    }
                    tir_stmts.push(s);
                }
                let (tir_tail, block_ty) = if let Some(t) = tail {
                    let te = self.check_expr(*t, expected_norm);
                    let ty = te.ty;
                    (Some(Box::new(te)), ty)
                } else if diverges {
                    (None, self.tys.never)
                } else {
                    self.unify.unify(
                        &self.tys,
                        self.interner,
                        expected_norm,
                        self.tys.unit,
                        span,
                        &mut self.diagnostics,
                    );
                    (None, self.tys.unit)
                };
                return TirExpr {
                    ty: block_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: tir_stmts,
                        tail: tir_tail,
                    },
                };
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let tir_cond = self.check_expr(*cond, self.tys.bool);
                if let Some(else_id) = else_branch {
                    let tir_then = self.check_expr(*then_branch, expected_norm);
                    let tir_else = self.check_expr(*else_id, expected_norm);
                    return TirExpr {
                        ty: expected_norm,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: Some(Box::new(tir_else)),
                        },
                    };
                }
                let tir_then = self.check_expr(*then_branch, self.tys.unit);
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    expected_norm,
                    self.tys.unit,
                    span,
                    &mut self.diagnostics,
                );
                return TirExpr {
                    ty: self.tys.unit,
                    span,
                    kind: TirExprKind::If {
                        cond: Box::new(tir_cond),
                        then_branch: Box::new(tir_then),
                        else_branch: None,
                    },
                };
            }
            _ => {}
        }

        match (
            &self.hir.exprs[expr_id],
            self.tys.get(expected_norm).clone(),
        ) {
            (
                Expr::Closure {
                    is_async,
                    params,
                    ret_ty,
                    body,
                    ..
                },
                TyKind::Fn {
                    is_async: exp_async,
                    params: exp_params,
                    ret: exp_ret,
                    ..
                },
            ) => {
                if *is_async != exp_async || params.len() != exp_params.len() {
                    let synthesized = self.synth_expr(expr_id);
                    self.unify.unify(
                        &self.tys,
                        self.interner,
                        expected_norm,
                        synthesized.ty,
                        span,
                        &mut self.diagnostics,
                    );
                    return synthesized;
                }
                let mut tir_params = Vec::new();
                for (idx, (p, &exp_pty)) in params.iter().zip(&exp_params).enumerate() {
                    let pty = if let Some(ann) = p.ty {
                        let ann_ty = self.lower_type_expr(ann);
                        self.unify.unify(
                            &self.tys,
                            self.interner,
                            exp_pty,
                            ann_ty,
                            Span::new(self.hir.file, p.range),
                            &mut self.diagnostics,
                        );
                        ann_ty
                    } else {
                        exp_pty
                    };
                    if let Some(&lid) = self.resolved.closure_param_locals.get(&(expr_id, idx)) {
                        self.local_tys.insert(lid, pty);
                        tir_params.push((lid, p.name, pty));
                    }
                }
                let target_ret = if let Some(r_ann) = ret_ty {
                    let ann_ret = self.lower_type_expr(*r_ann);
                    self.unify.unify(
                        &self.tys,
                        self.interner,
                        exp_ret,
                        ann_ret,
                        span,
                        &mut self.diagnostics,
                    );
                    ann_ret
                } else {
                    exp_ret
                };
                let prev_ret = self.current_ret_ty.replace(target_ret);
                let tir_body = self.check_expr(*body, target_ret);
                self.current_ret_ty = prev_ret;
                return TirExpr {
                    ty: expected_norm,
                    span,
                    kind: TirExprKind::Closure {
                        is_async: *is_async,
                        params: tir_params,
                        body: Box::new(tir_body),
                    },
                };
            }
            (Expr::Array(elems), TyKind::Array(_)) if elems.is_empty() => {
                return TirExpr {
                    ty: expected_norm,
                    span,
                    kind: TirExprKind::Array(Vec::new()),
                };
            }
            _ => {}
        }

        let expr = self.synth_expr(expr_id);
        self.unify.unify(
            &self.tys,
            self.interner,
            expected_norm,
            expr.ty,
            span,
            &mut self.diagnostics,
        );
        expr
    }

    fn synth_expr(&mut self, expr_id: ExprId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Literal(lit) => {
                let ty = match lit {
                    Literal::Unit => self.tys.unit,
                    Literal::Bool(_) => self.tys.bool,
                    Literal::Int(_) => self.tys.int,
                    Literal::Float(_) => self.tys.float,
                    Literal::BigInt(_) => self.tys.bigint,
                    Literal::String(_) => self.tys.string,
                };
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(lit.clone()),
                }
            }
            Expr::Path(_) => {
                let res = self
                    .resolved
                    .expr_res
                    .get(&expr_id)
                    .copied()
                    .unwrap_or(Res::Error);
                match res {
                    Res::Local(lid) => {
                        let ty = self.local_tys.get(&lid).copied().unwrap_or(self.tys.error);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::Local(lid),
                        }
                    }
                    Res::Def(_, def_id) => {
                        let ty = self.def_tys.get(&def_id).copied().unwrap_or(self.tys.error);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::DefRef(def_id),
                        }
                    }
                    Res::StdFn(builtin) => {
                        let ty = self.std_builtin_ty(builtin);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::StdBuiltin(builtin),
                        }
                    }
                    _ => TirExpr {
                        ty: self.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    },
                }
            }
            Expr::Tuple(elems) => {
                let mut tir_elems = Vec::with_capacity(elems.len());
                let mut tys = Vec::with_capacity(elems.len());
                for &e in elems {
                    let te = self.synth_expr(e);
                    tys.push(te.ty);
                    tir_elems.push(te);
                }
                let ty = self.tys.alloc(TyKind::Tuple(tys));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Tuple(tir_elems),
                }
            }
            Expr::Array(elems) => {
                let elem_ty = self.unify.fresh_var(&mut self.tys);
                let mut tir_elems = Vec::with_capacity(elems.len());
                for &e in elems {
                    tir_elems.push(self.check_expr(e, elem_ty));
                }
                let resolved_elem = self.unify.normalize(&mut self.tys, elem_ty);
                let ty = self.tys.alloc(TyKind::Array(resolved_elem));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Array(tir_elems),
                }
            }
            Expr::Record { spread, fields } => {
                let mut field_tys = fx_index_map();
                let tir_spread = if let Some(sp) = spread {
                    let sp_expr = self.synth_expr(*sp);
                    let sp_ty = self.unify.resolve(&self.tys, sp_expr.ty);
                    match self.tys.get(sp_ty).clone() {
                        TyKind::Record(row) => {
                            for (k, v) in row.fields {
                                field_tys.insert(k, v);
                            }
                        }
                        TyKind::Error => {}
                        _ => {
                            let found = self.tys.display(sp_ty, self.interner);
                            self.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!("record spread requires a record, found `{found}`"),
                                )
                                .with_primary_label(sp_expr.span, "expected record"),
                            );
                        }
                    }
                    Some(Box::new(sp_expr))
                } else {
                    None
                };

                let mut tir_fields = Vec::with_capacity(fields.len());
                let mut seen_literal_fields = fx_index_set();
                for &(name, val_id) in fields {
                    let val = self.synth_expr(val_id);
                    if !seen_literal_fields.insert(name) {
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "duplicate field `{}` in record literal",
                                    self.interner.resolve(name)
                                ),
                            )
                            .with_primary_label(val.span, "duplicate record field"),
                        );
                    }
                    field_tys.insert(name, val.ty);
                    tir_fields.push((name, val));
                }
                let ty = self.tys.alloc(TyKind::Record(RecordRow::closed(field_tys)));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Record {
                        spread: tir_spread,
                        fields: tir_fields,
                    },
                }
            }
            Expr::Field { base, field } => {
                let base_expr = self.synth_expr(*base);
                let base_ty = self.unify.resolve(&self.tys, base_expr.ty);
                let field_ty = match self.tys.get(base_ty).clone() {
                    TyKind::Record(row) => {
                        if let Some(&fty) = row.fields.get(field) {
                            fty
                        } else {
                            self.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!(
                                        "record has no field `{}`",
                                        self.interner.resolve(*field)
                                    ),
                                )
                                .with_primary_label(span, "unknown field"),
                            );
                            self.tys.error
                        }
                    }
                    TyKind::Error => self.tys.error,
                    _ => {
                        let found = self.tys.display(base_ty, self.interner);
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "cannot access field `{}` on non-record type `{found}`",
                                    self.interner.resolve(*field)
                                ),
                            )
                            .with_primary_label(span, "not a record"),
                        );
                        self.tys.error
                    }
                };
                TirExpr {
                    ty: field_ty,
                    span,
                    kind: TirExprKind::Field {
                        base: Box::new(base_expr),
                        field: *field,
                    },
                }
            }
            Expr::Unary { op, expr } => {
                let inner = self.synth_expr(*expr);
                let inner_ty = self.unify.resolve(&self.tys, inner.ty);
                match op {
                    UnaryOp::Not => {
                        self.unify.unify(
                            &self.tys,
                            self.interner,
                            self.tys.bool,
                            inner_ty,
                            inner.span,
                            &mut self.diagnostics,
                        );
                        TirExpr {
                            ty: self.tys.bool,
                            span,
                            kind: TirExprKind::Unary {
                                op: ResolvedUnaryOp::BoolNot,
                                expr: Box::new(inner),
                            },
                        }
                    }
                    UnaryOp::Neg => {
                        let resolved_op = match self.tys.get(inner_ty) {
                            TyKind::Int => ResolvedUnaryOp::IntNeg,
                            TyKind::Float => ResolvedUnaryOp::FloatNeg,
                            TyKind::BigInt => ResolvedUnaryOp::BigIntNeg,
                            TyKind::Error => ResolvedUnaryOp::IntNeg,
                            _ => {
                                let found = self.tys.display(inner_ty, self.interner);
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0341,
                                        format!("unary `-` cannot be applied to `{found}`"),
                                    )
                                    .with_primary_label(span, "expected numeric type"),
                                );
                                ResolvedUnaryOp::IntNeg
                            }
                        };
                        TirExpr {
                            ty: inner_ty,
                            span,
                            kind: TirExprKind::Unary {
                                op: resolved_op,
                                expr: Box::new(inner),
                            },
                        }
                    }
                    UnaryOp::Await => {
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0420,
                                "`await` is not yet supported in M1 (planned for M3)",
                            )
                            .with_primary_label(span, "unsupported in M1"),
                        );
                        TirExpr {
                            ty: self.tys.error,
                            span,
                            kind: TirExprKind::Error,
                        }
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => self.synth_binary(*op, *lhs, *rhs, span),
            Expr::Call { callee, args, .. } => {
                let callee_expr = self.synth_expr(*callee);
                let callee_ty = self.unify.resolve(&self.tys, callee_expr.ty);
                match self.tys.get(callee_ty).clone() {
                    TyKind::Fn {
                        is_async,
                        params,
                        ret,
                        ..
                    } => {
                        if params.len() != args.len() {
                            self.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0301,
                                    format!(
                                        "expected {} argument(s), found {}",
                                        params.len(),
                                        args.len()
                                    ),
                                )
                                .with_primary_label(span, "argument count mismatch"),
                            );
                        }
                        let mut tir_args = Vec::with_capacity(args.len());
                        for (idx, &arg_id) in args.iter().enumerate() {
                            if let Some(&exp_ty) = params.get(idx) {
                                tir_args.push(self.check_expr(arg_id, exp_ty));
                            } else {
                                tir_args.push(self.synth_expr(arg_id));
                            }
                        }
                        let ret_norm = self.unify.normalize(&mut self.tys, ret);
                        // Calling an `async fn` returns `Task<T, Never>` immediately (Spec §5.2)
                        let call_ty = if is_async {
                            self.tys.alloc(TyKind::Task {
                                ok: ret_norm,
                                err: self.tys.never,
                            })
                        } else {
                            ret_norm
                        };
                        TirExpr {
                            ty: call_ty,
                            span,
                            kind: TirExprKind::Call {
                                callee: Box::new(callee_expr),
                                args: tir_args,
                            },
                        }
                    }
                    TyKind::Error => TirExpr {
                        ty: self.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    },
                    _ => {
                        let found = self.tys.display(callee_ty, self.interner);
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("expected function in call expression, found `{found}`"),
                            )
                            .with_primary_label(callee_expr.span, "not callable"),
                        );
                        TirExpr {
                            ty: self.tys.error,
                            span,
                            kind: TirExprKind::Error,
                        }
                    }
                }
            }
            Expr::Block { stmts, tail } => {
                let mut tir_stmts = Vec::with_capacity(stmts.len());
                let mut diverges = false;
                for &stmt_id in stmts {
                    let s = self.check_stmt(stmt_id);
                    if matches!(s, TirStmt::Return(_) | TirStmt::Break | TirStmt::Continue) {
                        diverges = true;
                    }
                    tir_stmts.push(s);
                }
                let (tir_tail, block_ty) = if let Some(t) = tail {
                    let te = self.synth_expr(*t);
                    let ty = te.ty;
                    (Some(Box::new(te)), ty)
                } else if diverges {
                    (None, self.tys.never)
                } else {
                    (None, self.tys.unit)
                };
                TirExpr {
                    ty: block_ty,
                    span,
                    kind: TirExprKind::Block {
                        stmts: tir_stmts,
                        tail: tir_tail,
                    },
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let tir_cond = self.check_expr(*cond, self.tys.bool);
                if let Some(else_id) = else_branch {
                    let tir_then = self.synth_expr(*then_branch);
                    let tir_else = self.check_expr(*else_id, tir_then.ty);
                    let ty = self.unify.resolve(&self.tys, tir_then.ty);
                    TirExpr {
                        ty,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: Some(Box::new(tir_else)),
                        },
                    }
                } else {
                    let tir_then = self.check_expr(*then_branch, self.tys.unit);
                    TirExpr {
                        ty: self.tys.unit,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: None,
                        },
                    }
                }
            }
            Expr::Closure {
                is_async,
                params,
                ret_ty,
                body,
                ..
            } => {
                let mut param_tys = Vec::with_capacity(params.len());
                let mut tir_params = Vec::with_capacity(params.len());
                for (idx, p) in params.iter().enumerate() {
                    let pty =
                        p.ty.map(|t| self.lower_type_expr(t))
                            .unwrap_or_else(|| self.unify.fresh_var(&mut self.tys));
                    if let Some(&lid) = self.resolved.closure_param_locals.get(&(expr_id, idx)) {
                        self.local_tys.insert(lid, pty);
                        tir_params.push((lid, p.name, pty));
                    }
                    param_tys.push(pty);
                }
                let prev_ret = self.current_ret_ty;
                let tir_body = if let Some(r_ann) = ret_ty {
                    let r_ty = self.lower_type_expr(*r_ann);
                    self.current_ret_ty = Some(r_ty);
                    self.check_expr(*body, r_ty)
                } else {
                    self.current_ret_ty = None;
                    self.synth_expr(*body)
                };
                self.current_ret_ty = prev_ret;
                let fn_ty = self.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: param_tys,
                    ret: tir_body.ty,
                    effects: EffectRow::pure(),
                });
                TirExpr {
                    ty: fn_ty,
                    span,
                    kind: TirExprKind::Closure {
                        is_async: *is_async,
                        params: tir_params,
                        body: Box::new(tir_body),
                    },
                }
            }
            Expr::Missing => TirExpr {
                ty: self.tys.error,
                span,
                kind: TirExprKind::Error,
            },
            Expr::Variant { .. }
            | Expr::Match { .. }
            | Expr::Try { .. }
            | Expr::PerformAsk
            | Expr::Provide { .. }
            | Expr::Throw(_) => {
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        "expression form is not yet supported in M1 (planned for M2/M3)",
                    )
                    .with_primary_label(span, "unsupported in M1"),
                );
                TirExpr {
                    ty: self.tys.error,
                    span,
                    kind: TirExprKind::Error,
                }
            }
        }
    }

    fn synth_binary(
        &mut self,
        op: BinaryOp,
        lhs_id: ExprId,
        rhs_id: ExprId,
        span: Span,
    ) -> TirExpr {
        let lhs = self.synth_expr(lhs_id);
        let rhs = self.synth_expr(rhs_id);
        let lty = self.unify.resolve(&self.tys, lhs.ty);
        let rty = self.unify.resolve(&self.tys, rhs.ty);

        let (resolved_op, out_ty) = match op {
            BinaryOp::And | BinaryOp::Or => {
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    self.tys.bool,
                    lty,
                    lhs.span,
                    &mut self.diagnostics,
                );
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    self.tys.bool,
                    rty,
                    rhs.span,
                    &mut self.diagnostics,
                );
                let rop = if op == BinaryOp::And {
                    ResolvedBinOp::BoolAnd
                } else {
                    ResolvedBinOp::BoolOr
                };
                (rop, self.tys.bool)
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    lty,
                    rty,
                    span,
                    &mut self.diagnostics,
                );
                let norm = self.unify.resolve(&self.tys, lty);
                let rop = match (op, self.tys.get(norm)) {
                    (BinaryOp::Add, TyKind::Int) => ResolvedBinOp::IntAdd,
                    (BinaryOp::Sub, TyKind::Int) => ResolvedBinOp::IntSub,
                    (BinaryOp::Mul, TyKind::Int) => ResolvedBinOp::IntMul,
                    (BinaryOp::Add, TyKind::Float) => ResolvedBinOp::FloatAdd,
                    (BinaryOp::Sub, TyKind::Float) => ResolvedBinOp::FloatSub,
                    (BinaryOp::Mul, TyKind::Float) => ResolvedBinOp::FloatMul,
                    (BinaryOp::Add, TyKind::BigInt) => ResolvedBinOp::BigIntAdd,
                    (BinaryOp::Sub, TyKind::BigInt) => ResolvedBinOp::BigIntSub,
                    (BinaryOp::Mul, TyKind::BigInt) => ResolvedBinOp::BigIntMul,
                    (_, TyKind::Error) => ResolvedBinOp::IntAdd,
                    (_, TyKind::Infer(_)) => {
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve numeric operator",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                        ResolvedBinOp::IntAdd
                    }
                    _ => {
                        let found = self.tys.display(norm, self.interner);
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!("arithmetic operator cannot be applied to `{found}`"),
                            )
                            .with_primary_label(span, "expected `Int`, `Float`, or `BigInt`"),
                        );
                        ResolvedBinOp::IntAdd
                    }
                };
                (rop, norm)
            }
            BinaryOp::Div => {
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    self.tys.float,
                    lty,
                    lhs.span,
                    &mut self.diagnostics,
                );
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    self.tys.float,
                    rty,
                    rhs.span,
                    &mut self.diagnostics,
                );
                (ResolvedBinOp::FloatDiv, self.tys.float)
            }
            BinaryOp::Concat => {
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    lty,
                    rty,
                    span,
                    &mut self.diagnostics,
                );
                let norm = self.unify.resolve(&self.tys, lty);
                let rop = match self.tys.get(norm) {
                    TyKind::String => ResolvedBinOp::StrConcat,
                    TyKind::Array(_) => ResolvedBinOp::ArrayConcat,
                    TyKind::Error => ResolvedBinOp::StrConcat,
                    _ => {
                        let found = self.tys.display(norm, self.interner);
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!(
                                    "operator `++` requires `String` or `Array<T>`, found `{found}`"
                                ),
                            )
                            .with_primary_label(span, "invalid operand for `++`"),
                        );
                        ResolvedBinOp::StrConcat
                    }
                };
                (rop, norm)
            }
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    lty,
                    rty,
                    span,
                    &mut self.diagnostics,
                );
                let norm = self.unify.resolve(&self.tys, lty);
                if !matches!(
                    self.tys.get(norm),
                    TyKind::Int | TyKind::Float | TyKind::BigInt | TyKind::String | TyKind::Error
                ) {
                    let found = self.tys.display(norm, self.interner);
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0341,
                            format!("ordering operator cannot be applied to `{found}`"),
                        )
                        .with_primary_label(span, "expected `Int`, `Float`, `BigInt`, or `String`"),
                    );
                }
                let rop = match op {
                    BinaryOp::Lt => ResolvedBinOp::Lt,
                    BinaryOp::LtEq => ResolvedBinOp::LtEq,
                    BinaryOp::Gt => ResolvedBinOp::Gt,
                    _ => ResolvedBinOp::GtEq,
                };
                (rop, self.tys.bool)
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                self.unify.unify(
                    &self.tys,
                    self.interner,
                    lty,
                    rty,
                    span,
                    &mut self.diagnostics,
                );
                let norm = self.unify.resolve(&self.tys, lty);
                if !self.is_eq_type(norm) {
                    let found = self.tys.display(norm, self.interner);
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0341,
                            format!("type `{found}` does not support equality comparison"),
                        )
                        .with_primary_label(span, "equality not supported"),
                    );
                }
                let is_prim = matches!(
                    self.tys.get(norm),
                    TyKind::Unit
                        | TyKind::Bool
                        | TyKind::Int
                        | TyKind::Float
                        | TyKind::BigInt
                        | TyKind::String
                        | TyKind::Error
                );
                let rop = match (op, is_prim) {
                    (BinaryOp::Eq, true) => ResolvedBinOp::PrimEq,
                    (BinaryOp::Neq, true) => ResolvedBinOp::PrimNeq,
                    (BinaryOp::Eq, false) => ResolvedBinOp::StructEq,
                    _ => ResolvedBinOp::StructNeq,
                };
                (rop, self.tys.bool)
            }
        };

        TirExpr {
            ty: out_ty,
            span,
            kind: TirExprKind::Binary {
                op: resolved_op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
        }
    }

    fn is_eq_type(&self, id: TyId) -> bool {
        let id = self.unify.resolve(&self.tys, id);
        match self.tys.get(id) {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Error => true,
            TyKind::Tuple(elems) => elems.iter().all(|&e| self.is_eq_type(e)),
            TyKind::Array(elem) => self.is_eq_type(*elem),
            TyKind::Dict(k, v) => self.is_eq_type(*k) && self.is_eq_type(*v),
            TyKind::Record(row) => row.fields.values().all(|&v| self.is_eq_type(v)),
            TyKind::Variant(row) => row.cases.values().flatten().all(|&v| self.is_eq_type(v)),
            TyKind::Fn { .. } | TyKind::Task { .. } | TyKind::Infer(_) => false,
        }
    }

    fn check_stmt(&mut self, stmt_id: StmtId) -> TirStmt {
        match &self.hir.stmts[stmt_id] {
            Stmt::Let {
                is_mut,
                pat,
                ty,
                value,
            } => {
                let val_expr = if let Some(t) = ty {
                    let exp = self.lower_type_expr(*t);
                    self.check_expr(*value, exp)
                } else {
                    self.synth_expr(*value)
                };
                let tir_pat = self.bind_pat_ty(*pat, val_expr.ty);
                TirStmt::Let {
                    is_mut: *is_mut,
                    pat: tir_pat,
                    value: val_expr,
                }
            }
            Stmt::Const(c) => {
                let exp = self.lower_type_expr(c.ty);
                let val = self.check_expr(c.value, exp);
                if let Some(&lid) = self.resolved.stmt_locals.get(&stmt_id) {
                    self.local_tys.insert(lid, exp);
                    TirStmt::Let {
                        is_mut: false,
                        pat: TirPat::Ident(lid, c.name),
                        value: val,
                    }
                } else {
                    TirStmt::Expr(val)
                }
            }
            Stmt::Assign { value, .. } => {
                if let Some(&lid) = self.resolved.assign_targets.get(&stmt_id) {
                    let target_ty = self.local_tys.get(&lid).copied().unwrap_or(self.tys.error);
                    let val = self.check_expr(*value, target_ty);
                    TirStmt::Assign {
                        target: lid,
                        value: val,
                    }
                } else {
                    let val = self.synth_expr(*value);
                    TirStmt::Expr(val)
                }
            }
            Stmt::For {
                pat, iter, body, ..
            } => {
                let elem_ty = self.unify.fresh_var(&mut self.tys);
                let arr_ty = self.tys.alloc(TyKind::Array(elem_ty));
                let tir_iter = self.check_expr(*iter, arr_ty);
                let resolved_elem = self.unify.normalize(&mut self.tys, elem_ty);
                let tir_pat = self.bind_pat_ty(*pat, resolved_elem);
                self.loop_depth += 1;
                let tir_body = self.check_expr(*body, self.tys.unit);
                self.loop_depth -= 1;
                TirStmt::For {
                    pat: tir_pat,
                    iter: tir_iter,
                    body: tir_body,
                }
            }
            Stmt::While { cond, body } => {
                let tir_cond = self.check_expr(*cond, self.tys.bool);
                self.loop_depth += 1;
                let tir_body = self.check_expr(*body, self.tys.unit);
                self.loop_depth -= 1;
                TirStmt::While {
                    cond: tir_cond,
                    body: tir_body,
                }
            }
            Stmt::Return(expr) => {
                let ret_exp = self.current_ret_ty.unwrap_or(self.tys.unit);
                let tir_expr = expr.map(|e| self.check_expr(e, ret_exp));
                if tir_expr.is_none() {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.unify.unify(
                        &self.tys,
                        self.interner,
                        ret_exp,
                        self.tys.unit,
                        span,
                        &mut self.diagnostics,
                    );
                }
                TirStmt::Return(tir_expr)
            }
            Stmt::Break => {
                if self.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`break` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Break
            }
            Stmt::Continue => {
                if self.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`continue` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Continue
            }
            Stmt::Expr(e) => TirStmt::Expr(self.synth_expr(*e)),
            Stmt::Throw(e) | Stmt::Detach { body: e } => {
                let span = self.hir.source_map.stmt_span(stmt_id);
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0421,
                        "effect/async statement is not yet supported in M1 (planned for M3)",
                    )
                    .with_primary_label(span, "unsupported in M1"),
                );
                TirStmt::Expr(self.synth_expr(*e))
            }
        }
    }

    fn bind_pat_ty(&mut self, pat_id: PatId, ty: TyId) -> TirPat {
        let span = self.hir.source_map.pat_span(pat_id);
        let ty = self.unify.resolve(&self.tys, ty);
        match &self.hir.pats[pat_id] {
            Pat::Wildcard => TirPat::Wildcard,
            Pat::Ident(sym) => {
                if let Some(&lid) = self.resolved.pat_locals.get(&pat_id) {
                    self.local_tys.insert(lid, ty);
                    TirPat::Ident(lid, *sym)
                } else {
                    TirPat::Wildcard
                }
            }
            Pat::Tuple(elems) => {
                let elem_tys: Vec<TyId> = match self.tys.get(ty).clone() {
                    TyKind::Tuple(ts) if ts.len() == elems.len() => ts,
                    TyKind::Error => vec![self.tys.error; elems.len()],
                    _ => {
                        let found = self.tys.display(ty, self.interner);
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("expected tuple pattern match against `{found}`"),
                            )
                            .with_primary_label(span, "tuple pattern mismatch"),
                        );
                        vec![self.tys.error; elems.len()]
                    }
                };
                let subs = elems
                    .iter()
                    .zip(elem_tys)
                    .map(|(&p, t)| self.bind_pat_ty(p, t))
                    .collect();
                TirPat::Tuple(subs)
            }
            Pat::Record { fields, .. } => {
                let mut tir_fields = Vec::new();
                let row = match self.tys.get(ty).clone() {
                    TyKind::Record(r) => Some(r),
                    TyKind::Error => None,
                    _ => {
                        let found = self.tys.display(ty, self.interner);
                        self.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("record pattern cannot match `{found}`"),
                            )
                            .with_primary_label(span, "expected record"),
                        );
                        None
                    }
                };
                for &(name, sub_pat) in fields {
                    let fty = row
                        .as_ref()
                        .and_then(|r| r.fields.get(&name).copied())
                        .unwrap_or_else(|| {
                            if row.is_some() {
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0310,
                                        format!(
                                            "record has no field `{}`",
                                            self.interner.resolve(name)
                                        ),
                                    )
                                    .with_primary_label(span, "unknown field in pattern"),
                                );
                            }
                            self.tys.error
                        });
                    tir_fields.push((name, self.bind_pat_ty(sub_pat, fty)));
                }
                TirPat::Record(tir_fields)
            }
            Pat::Error => TirPat::Wildcard,
            Pat::Literal(_) | Pat::Variant { .. } | Pat::Or(_) => {
                self.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        "refutable pattern is not allowed in `let` / `for` binding",
                    )
                    .with_primary_label(span, "refutable pattern"),
                );
                TirPat::Wildcard
            }
        }
    }

    fn std_builtin_ty(&mut self, builtin: StdBuiltinFn) -> TyId {
        match builtin {
            StdBuiltinFn::IntDiv | StdBuiltinFn::IntRem => {
                let ret = self.tys.option_of(self.tys.int, self.interner);
                self.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![self.tys.int, self.tys.int],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::StringLen => self.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.tys.string],
                ret: self.tys.int,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::StringContains => self.tys.alloc(TyKind::Fn {
                is_async: false,
                params: vec![self.tys.string, self.tys.string],
                ret: self.tys.bool,
                effects: EffectRow::pure(),
            }),
            StdBuiltinFn::ArrayGet => {
                let elem = self.unify.fresh_var(&mut self.tys);
                let arr = self.tys.alloc(TyKind::Array(elem));
                let ret = self.tys.option_of(elem, self.interner);
                self.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr, self.tys.int],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::ArrayLen => {
                let elem = self.unify.fresh_var(&mut self.tys);
                let arr = self.tys.alloc(TyKind::Array(elem));
                self.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![arr],
                    ret: self.tys.int,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictEmpty => {
                let k = self.unify.fresh_var(&mut self.tys);
                let v = self.unify.fresh_var(&mut self.tys);
                let dict = self.tys.alloc(TyKind::Dict(k, v));
                self.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictGet => {
                let k = self.unify.fresh_var(&mut self.tys);
                let v = self.unify.fresh_var(&mut self.tys);
                let dict = self.tys.alloc(TyKind::Dict(k, v));
                let ret = self.tys.option_of(v, self.interner);
                self.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k],
                    ret,
                    effects: EffectRow::pure(),
                })
            }
            StdBuiltinFn::DictSet => {
                let k = self.unify.fresh_var(&mut self.tys);
                let v = self.unify.fresh_var(&mut self.tys);
                let dict = self.tys.alloc(TyKind::Dict(k, v));
                self.tys.alloc(TyKind::Fn {
                    is_async: false,
                    params: vec![dict, k, v],
                    ret: dict,
                    effects: EffectRow::pure(),
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::FileId;
    use yuzu_resolve::resolve_module;
    use yuzu_syntax::parse;

    use super::*;

    #[test]
    fn type_checks_closures_records_pipe_and_rejects_mismatch() {
        let mut interner = Interner::new();
        let src = r#"
fn apply(x: Int, f: (Int) -> Int) -> Int {
  f(x)
}

pub fn ok() -> Bool {
  let rec = { a: 1, b: "hi" };
  let updated = { ...rec, a: 2 };
  let n = updated.a |> apply((v) => v * 3);
  n == 6 && ({ a: 2, b: "hi" } == updated)
}

pub fn bad() -> Int {
  "oops" + 1
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(resolved.diagnostics.is_empty());
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0300)
        );
    }
}
