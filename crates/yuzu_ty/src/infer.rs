//! Bidirectional type inference, generic instantiation, Rémy row spread/field/variant
//! checking, opaque boundary enforcement, guarded recursion check, and TIR construction.

use yuzu_base::{
    FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map, fx_index_set,
};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::{
    DefId, DefKind, LocalId, PrimTy, Res, ResolvedFile, ResolvedProject, ScopeOwner, StdBuiltinFn,
    TypeParamId,
};

use crate::tir::*;
use crate::ty::{
    AliasDefInfo, CanonTy, EffectRow, GenericArg, OpaqueDefInfo, RecordRow, RowKind, RowTail, TyId,
    TyInterner, TyKind, VariantRow,
};
use crate::unify::{UnifyCtx, UnifyTable};

/// Output of type checking a single resolved module.
#[derive(Clone, Debug)]
pub struct CheckOutput {
    pub tys: TyInterner,
    pub tir: TirModule,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Debug)]
struct FnScheme {
    ty: TyId,
    type_params: Vec<TypeParamId>,
    param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    row_kinds: FxIndexMap<TypeParamId, RowKind>,
}

/// Type check a single standalone module (convenience wrapper over [`check_project`]).
#[must_use]
pub fn check_module(
    hir: &ModuleHir,
    resolved: &ResolvedProject,
    interner: &mut Interner,
) -> CheckOutput {
    let mut hirs = fx_index_map();
    hirs.insert(hir.file, hir);
    let mut proj = check_project(&hirs, resolved, interner);
    let tir = proj.modules.shift_remove(&hir.file).unwrap_or(TirModule {
        file: hir.file,
        items: Vec::new(),
        reexports: Vec::new(),
    });
    CheckOutput {
        tys: proj.tys,
        tir,
        diagnostics: proj.diagnostics,
    }
}

/// Type check all files in a [`ResolvedProject`] in topological order.
#[must_use]
pub fn check_project(
    hirs: &FxIndexMap<FileId, &ModuleHir>,
    resolved: &ResolvedProject,
    interner: &mut Interner,
) -> TirProject {
    let mut tys = TyInterner::new();
    for tp in &resolved.type_params {
        tys.type_param_names.insert(tp.id, tp.name);
    }

    let mut state = ProjectTypeState {
        tys,
        def_tys: fx_index_map(),
        fn_schemes: fx_index_map(),
        diagnostics: Vec::new(),
    };
    let mut modules = fx_index_map();

    for &file_id in &resolved.order {
        let Some(&hir) = hirs.get(&file_id) else {
            continue;
        };
        let Some(rf) = resolved.files.get(&file_id) else {
            continue;
        };

        let mut checker = Checker {
            hir,
            resolved,
            rf,
            interner,
            state: &mut state,
            unify: UnifyTable::new(),
            alias_exprs: fx_index_map(),
            opaque_exprs: fx_index_map(),
            recursive_aliases: fx_index_set(),
            unguarded_bad: fx_index_set(),
            resolving_aliases: fx_index_set(),
            local_tys: fx_index_map(),
            transparent_scopes: fx_index_set(),
            current_param_lacks: fx_index_map(),
            current_ret_ty: None,
            loop_depth: 0,
        };
        checker.transparent_scopes.insert(ScopeOwner::File(file_id));

        checker.collect_type_decls(&hir.root_items);
        checker.check_guarded_recursion();
        checker.collect_signatures(&hir.root_items);
        let tir_items = checker.check_items(&hir.root_items);

        let reexports = rf
            .reexports
            .iter()
            .filter(|r| {
                r.visibility == Visibility::Public
                    && matches!(
                        r.target_kind,
                        DefKind::Fn | DefKind::Const | DefKind::Mod | DefKind::FileMod
                    )
            })
            .map(|r| TirReexport {
                owner: r.owner,
                target: r.target_id,
                alias: r.alias,
                from_file: r.from_file,
                is_namespace: r.is_namespace,
            })
            .collect();

        modules.insert(
            file_id,
            TirModule {
                file: file_id,
                items: tir_items,
                reexports,
            },
        );
    }

    TirProject {
        order: resolved.order.clone(),
        tys: state.tys,
        modules,
        diagnostics: state.diagnostics,
    }
}

struct ProjectTypeState {
    tys: TyInterner,
    def_tys: FxIndexMap<DefId, TyId>,
    fn_schemes: FxIndexMap<DefId, FnScheme>,
    diagnostics: Vec<Diagnostic>,
}

struct Checker<'a> {
    hir: &'a ModuleHir,
    resolved: &'a ResolvedProject,
    rf: &'a ResolvedFile,
    interner: &'a mut Interner,
    state: &'a mut ProjectTypeState,
    unify: UnifyTable,
    alias_exprs: FxIndexMap<DefId, (TypeExprId, Span)>,
    opaque_exprs: FxIndexMap<DefId, (TypeExprId, Span)>,
    recursive_aliases: FxIndexSet<DefId>,
    unguarded_bad: FxIndexSet<DefId>,
    resolving_aliases: FxIndexSet<DefId>,
    local_tys: FxIndexMap<LocalId, TyId>,
    transparent_scopes: FxIndexSet<ScopeOwner>,
    current_param_lacks: FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
    current_ret_ty: Option<TyId>,
    loop_depth: u32,
}

impl Checker<'_> {
    fn collect_type_decls(&mut self, items: &[ItemId]) {
        for &item_id in items {
            let span = self.hir.source_map.item_span(item_id);
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => self.collect_type_decls(&m.items),
                ItemKind::TypeAlias(t) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.alias_exprs.insert(def_id, (t.ty, span));
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.opaque_exprs.insert(def_id, (o.underlying, span));
                        let def_info = &self.resolved.defs[def_id.0 as usize];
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
                                name: def_info.name,
                                owner: def_info.owner,
                                type_params,
                                underlying: placeholder,
                            },
                        );
                    }
                }
                ItemKind::ExternType(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let def_info = &self.resolved.defs[def_id.0 as usize];
                        self.state.tys.extern_names.insert(def_id, def_info.name);
                    }
                }
                _ => {}
            }
        }
    }

    /// Detect unguarded cyclic `type` / `opaque type` declarations (`E0330`) and mark guarded
    /// recursive `type` aliases (such as `Json::Value`) for lazy `TyKind::Alias` representation.
    fn check_guarded_recursion(&mut self) {
        // 1. Build unguarded adjacency (direct TypeExpr::Path without crossing constructors)
        let mut unguarded_edges: FxIndexMap<DefId, Vec<DefId>> = fx_index_map();
        let mut all_alias_edges: FxIndexMap<DefId, Vec<DefId>> = fx_index_map();

        for (&def_id, &(ty_id, _)) in &self.alias_exprs {
            let mut ung = Vec::new();
            let mut all = Vec::new();
            self.collect_type_deps(ty_id, false, &mut ung, &mut all);
            unguarded_edges.insert(def_id, ung);
            all_alias_edges.insert(def_id, all);
        }
        for (&def_id, &(ty_id, _)) in &self.opaque_exprs {
            let mut ung = Vec::new();
            let mut all = Vec::new();
            self.collect_type_deps(ty_id, false, &mut ung, &mut all);
            unguarded_edges.insert(def_id, ung);
        }

        // Check unguarded cycles (E0330)
        let all_defs: Vec<DefId> = unguarded_edges.keys().copied().collect();
        for start in all_defs {
            if self.can_reach(start, start, &unguarded_edges) {
                self.unguarded_bad.insert(start);
                let span = self
                    .alias_exprs
                    .get(&start)
                    .or_else(|| self.opaque_exprs.get(&start))
                    .map_or_else(|| self.resolved.defs[start.0 as usize].span, |&(_, s)| s);
                let name = self
                    .interner
                    .resolve(self.resolved.defs[start.0 as usize].name)
                    .to_owned();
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
        let alias_defs: Vec<DefId> = self.alias_exprs.keys().copied().collect();
        for start in alias_defs {
            if !self.unguarded_bad.contains(&start)
                && self.can_reach(start, start, &all_alias_edges)
            {
                self.recursive_aliases.insert(start);
                let def_info = &self.resolved.defs[start.0 as usize];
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
                        name: def_info.name,
                        type_params,
                        target: placeholder,
                        is_recursive: true,
                    },
                );
            }
        }
    }

    fn collect_type_deps(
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
            TypeExpr::Fn { params, ret, .. } => {
                for &p in params {
                    self.collect_type_deps(p, true, unguarded_out, all_out);
                }
                self.collect_type_deps(*ret, true, unguarded_out, all_out);
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }

    fn can_reach(&self, start: DefId, goal: DefId, edges: &FxIndexMap<DefId, Vec<DefId>>) -> bool {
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

    fn resolve_alias_target(&mut self, def_id: DefId) -> TyId {
        if self.unguarded_bad.contains(&def_id) {
            return self.state.tys.error;
        }
        if let Some(info) = self.state.tys.alias_defs.get(&def_id)
            && info.target != self.state.tys.error
        {
            return info.target;
        }
        if !self.resolving_aliases.insert(def_id) {
            return self.state.tys.error;
        }
        let target = if let Some(&(ty_expr_id, _)) = self.alias_exprs.get(&def_id) {
            self.lower_type_expr(ty_expr_id)
        } else {
            self.state.tys.error
        };
        self.resolving_aliases.shift_remove(&def_id);

        let def_info = &self.resolved.defs[def_id.0 as usize];
        let type_params = self
            .resolved
            .item_type_params
            .get(&def_id)
            .cloned()
            .unwrap_or_default();
        let is_recursive = self.recursive_aliases.contains(&def_id);
        self.state.tys.alias_defs.insert(
            def_id,
            AliasDefInfo {
                def_id,
                name: def_info.name,
                type_params,
                target,
                is_recursive,
            },
        );
        target
    }

    fn collect_signatures(&mut self, items: &[ItemId]) {
        for &item_id in items {
            match &self.hir.items[item_id].kind {
                ItemKind::Mod(m) => self.collect_signatures(&m.items),
                ItemKind::TypeAlias(_) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.resolve_alias_target(def_id);
                    }
                }
                ItemKind::OpaqueType(o) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let underlying = if self.unguarded_bad.contains(&def_id) {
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
                        let ty = self.lower_type_expr(c.ty);
                        self.state.def_tys.insert(def_id, ty);
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let params: Vec<TyId> = f
                            .params
                            .iter()
                            .map(|p| self.lower_type_expr(p.ty))
                            .collect();
                        let ret = self.lower_type_expr(f.ret_ty);
                        let fn_ty = self.state.tys.alloc(TyKind::Fn {
                            is_async: f.kind == FnKind::Async,
                            params,
                            ret,
                            effects: EffectRow::pure(),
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
                        self.collect_row_constraints(fn_ty, &mut param_lacks, &mut row_kinds);
                        self.state.fn_schemes.insert(
                            def_id,
                            FnScheme {
                                ty: fn_ty,
                                type_params,
                                param_lacks,
                                row_kinds,
                            },
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_row_constraints(
        &self,
        ty: TyId,
        lacks: &mut FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
        kinds: &mut FxIndexMap<TypeParamId, RowKind>,
    ) {
        let mut seen = fx_index_set();
        self.collect_row_constraints_inner(ty, lacks, kinds, &mut seen);
    }

    fn collect_row_constraints_inner(
        &self,
        ty: TyId,
        lacks: &mut FxIndexMap<TypeParamId, FxIndexSet<Symbol>>,
        kinds: &mut FxIndexMap<TypeParamId, RowKind>,
        seen: &mut FxIndexSet<TyId>,
    ) {
        if !seen.insert(ty) {
            return;
        }
        match self.state.tys.get(ty) {
            TyKind::Tuple(elems) => {
                for &e in elems {
                    self.collect_row_constraints_inner(e, lacks, kinds, seen);
                }
            }
            TyKind::Array(e) => self.collect_row_constraints_inner(*e, lacks, kinds, seen),
            TyKind::Dict(k, v) => {
                self.collect_row_constraints_inner(*k, lacks, kinds, seen);
                self.collect_row_constraints_inner(*v, lacks, kinds, seen);
            }
            TyKind::Task { ok, err } => {
                self.collect_row_constraints_inner(*ok, lacks, kinds, seen);
                self.collect_row_constraints_inner(*err, lacks, kinds, seen);
            }
            TyKind::Record(row) => {
                if let RowTail::Param(tp) = row.tail {
                    kinds.insert(tp, RowKind::Record);
                    lacks
                        .entry(tp)
                        .or_insert_with(fx_index_set)
                        .extend(row.fields.keys().copied());
                }
                for &v in row.fields.values() {
                    self.collect_row_constraints_inner(v, lacks, kinds, seen);
                }
            }
            TyKind::Variant(row) => {
                if let RowTail::Param(tp) = row.tail {
                    kinds.insert(tp, RowKind::Variant);
                    lacks
                        .entry(tp)
                        .or_insert_with(fx_index_set)
                        .extend(row.cases.keys().copied());
                }
                for &v in row.cases.values().flatten() {
                    self.collect_row_constraints_inner(v, lacks, kinds, seen);
                }
            }
            TyKind::Fn { params, ret, .. } => {
                for &p in params {
                    self.collect_row_constraints_inner(p, lacks, kinds, seen);
                }
                self.collect_row_constraints_inner(*ret, lacks, kinds, seen);
            }
            TyKind::Opaque { args, .. }
            | TyKind::Extern { args, .. }
            | TyKind::Alias { args, .. } => {
                for a in args {
                    match a {
                        GenericArg::Type(t) => {
                            self.collect_row_constraints_inner(*t, lacks, kinds, seen);
                        }
                        GenericArg::RecordRow(r) => {
                            if let RowTail::Param(tp) = r.tail {
                                kinds.insert(tp, RowKind::Record);
                                lacks
                                    .entry(tp)
                                    .or_insert_with(fx_index_set)
                                    .extend(r.fields.keys().copied());
                            }
                            for &v in r.fields.values() {
                                self.collect_row_constraints_inner(v, lacks, kinds, seen);
                            }
                        }
                        GenericArg::VariantRow(v) => {
                            if let RowTail::Param(tp) = v.tail {
                                kinds.insert(tp, RowKind::Variant);
                                lacks
                                    .entry(tp)
                                    .or_insert_with(fx_index_set)
                                    .extend(v.cases.keys().copied());
                            }
                            for &p in v.cases.values().flatten() {
                                self.collect_row_constraints_inner(p, lacks, kinds, seen);
                            }
                        }
                        GenericArg::RowTail(_) => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn check_type_arg_count(
        &mut self,
        args: &[TypeArg],
        name: &str,
        expected: usize,
        span: Span,
    ) -> bool {
        if args.len() != expected {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0301,
                    format!(
                        "`{name}` expects {expected} type argument(s), found {}",
                        args.len()
                    ),
                )
                .with_primary_label(span, "type argument count mismatch"),
            );
            false
        } else {
            true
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
                if args.len() == expected_count {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0301,
                            format!("`{name}` expects a type argument at position {}", index + 1),
                        )
                        .with_primary_label(span, "expected type argument"),
                    );
                }
                self.state.tys.error
            }
        }
    }

    fn lower_generic_args(
        &mut self,
        ty_id: TypeExprId,
        args: &[TypeArg],
        expected_params: &[TypeParamId],
        name: &str,
        span: Span,
    ) -> Vec<GenericArg> {
        self.check_type_arg_count(args, name, expected_params.len(), span);
        let mut out = Vec::with_capacity(expected_params.len());
        for (idx, &tp_id) in expected_params.iter().enumerate() {
            let tp_kind = self.resolved.type_params[tp_id.0 as usize].kind;
            match args.get(idx) {
                Some(TypeArg::Type(t)) => {
                    let lowered = self.lower_type_expr(*t);
                    if tp_kind == TypeParamKind::Row {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "`{name}` expects a row argument (`..R`) at position {}",
                                    idx + 1
                                ),
                            )
                            .with_primary_label(span, "expected row argument"),
                        );
                        out.push(GenericArg::RowTail(RowTail::Error));
                    } else {
                        out.push(GenericArg::Type(lowered));
                    }
                }
                Some(TypeArg::RowVar(_)) => {
                    let tail = self
                        .rf
                        .type_arg_row_res
                        .get(&(ty_id, idx))
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param);
                    if tp_kind == TypeParamKind::Row {
                        out.push(GenericArg::RowTail(tail));
                    } else {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "`{name}` expects a type argument at position {}, found row variable",
                                    idx + 1
                                ),
                            )
                            .with_primary_label(span, "expected type argument"),
                        );
                        out.push(GenericArg::Type(self.state.tys.error));
                    }
                }
                None => {
                    if tp_kind == TypeParamKind::Row {
                        out.push(GenericArg::RowTail(RowTail::Error));
                    } else {
                        out.push(GenericArg::Type(self.state.tys.error));
                    }
                }
            }
        }
        out
    }

    fn lower_type_expr(&mut self, ty_id: TypeExprId) -> TyId {
        let span = self.hir.source_map.type_span(ty_id);
        match &self.hir.types[ty_id] {
            TypeExpr::Unit => self.state.tys.unit,
            TypeExpr::Error => self.state.tys.error,
            TypeExpr::Tuple(elems) => {
                let ts: Vec<TyId> = elems.iter().map(|&e| self.lower_type_expr(e)).collect();
                self.state.tys.alloc(TyKind::Tuple(ts))
            }
            TypeExpr::Record { fields, tail } => {
                let row_tail = if tail.is_some() {
                    self.rf
                        .row_tail_res
                        .get(&ty_id)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param)
                } else {
                    RowTail::Closed
                };
                let mut map = fx_index_map();
                for &(k, v) in fields {
                    let vty = self.lower_type_expr(v);
                    if map.insert(k, vty).is_some() {
                        self.state.diagnostics.push(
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
                self.state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(map, row_tail)))
            }
            TypeExpr::Variant { cases, tail } => {
                let row_tail = if tail.is_some() {
                    self.rf
                        .row_tail_res
                        .get(&ty_id)
                        .copied()
                        .map_or(RowTail::Error, RowTail::Param)
                } else {
                    RowTail::Closed
                };
                let mut map = fx_index_map();
                for &(tag, payload) in cases {
                    let pty = payload.map(|p| self.lower_type_expr(p));
                    if map.insert(tag, pty).is_some() {
                        self.state.diagnostics.push(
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
                self.state
                    .tys
                    .alloc(TyKind::Variant(VariantRow::open(map, row_tail)))
            }
            TypeExpr::Fn {
                is_async,
                params,
                ret,
                ..
            } => {
                let ps: Vec<TyId> = params.iter().map(|&p| self.lower_type_expr(p)).collect();
                let r = self.lower_type_expr(*ret);
                self.state.tys.alloc(TyKind::Fn {
                    is_async: *is_async,
                    params: ps,
                    ret: r,
                    effects: EffectRow::pure(),
                })
            }
            TypeExpr::Path { args, .. } => {
                let res = self.rf.type_res.get(&ty_id).copied().unwrap_or(Res::Error);
                match res {
                    Res::TypeParam(tp_id) => {
                        if !args.is_empty() {
                            let name = self
                                .interner
                                .resolve(self.resolved.type_params[tp_id.0 as usize].name)
                                .to_owned();
                            self.check_type_arg_count(args, &name, 0, span);
                        }
                        self.state.tys.alloc(TyKind::Param(tp_id))
                    }
                    Res::Prim(PrimTy::Unit) => {
                        self.check_type_arg_count(args, "Unit", 0, span);
                        self.state.tys.unit
                    }
                    Res::Prim(PrimTy::Never) => {
                        self.check_type_arg_count(args, "Never", 0, span);
                        self.state.tys.never
                    }
                    Res::Prim(PrimTy::Bool) => {
                        self.check_type_arg_count(args, "Bool", 0, span);
                        self.state.tys.bool
                    }
                    Res::Prim(PrimTy::Int) => {
                        self.check_type_arg_count(args, "Int", 0, span);
                        self.state.tys.int
                    }
                    Res::Prim(PrimTy::Float) => {
                        self.check_type_arg_count(args, "Float", 0, span);
                        self.state.tys.float
                    }
                    Res::Prim(PrimTy::BigInt) => {
                        self.check_type_arg_count(args, "BigInt", 0, span);
                        self.state.tys.bigint
                    }
                    Res::Prim(PrimTy::String) => {
                        self.check_type_arg_count(args, "String", 0, span);
                        self.state.tys.string
                    }
                    Res::Prim(PrimTy::Array) => {
                        self.check_type_arg_count(args, "Array", 1, span);
                        let elem = self.require_type_arg(args, 0, "Array", 1, span);
                        self.state.tys.alloc(TyKind::Array(elem))
                    }
                    Res::Prim(PrimTy::Dict) => {
                        self.check_type_arg_count(args, "Dict", 2, span);
                        let k = self.require_type_arg(args, 0, "Dict", 2, span);
                        let v = self.require_type_arg(args, 1, "Dict", 2, span);
                        self.state.tys.alloc(TyKind::Dict(k, v))
                    }
                    Res::Prim(PrimTy::Option) => {
                        self.check_type_arg_count(args, "Option", 1, span);
                        let inner = self.require_type_arg(args, 0, "Option", 1, span);
                        self.state.tys.option_of(inner, self.interner)
                    }
                    Res::Prim(PrimTy::Result) => {
                        self.check_type_arg_count(args, "Result", 2, span);
                        let ok = self.require_type_arg(args, 0, "Result", 2, span);
                        let err = self.require_type_arg(args, 1, "Result", 2, span);
                        self.state.tys.result_of(ok, err, self.interner)
                    }
                    Res::Prim(PrimTy::Task) => {
                        self.check_type_arg_count(args, "Task", 2, span);
                        let ok = self.require_type_arg(args, 0, "Task", 2, span);
                        let err = self.require_type_arg(args, 1, "Task", 2, span);
                        self.state.tys.alloc(TyKind::Task { ok, err })
                    }
                    Res::Def(DefKind::TypeAlias, def_id) => {
                        if self.unguarded_bad.contains(&def_id) {
                            return self.state.tys.error;
                        }
                        let name = self
                            .interner
                            .resolve(self.resolved.defs[def_id.0 as usize].name)
                            .to_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(ty_id, args, &tp_ids, &name, span);

                        let is_rec = self.recursive_aliases.contains(&def_id)
                            || self
                                .state
                                .tys
                                .alias_defs
                                .get(&def_id)
                                .is_some_and(|i| i.is_recursive);
                        if is_rec {
                            self.state.tys.alloc(TyKind::Alias {
                                def_id,
                                args: gargs,
                            })
                        } else {
                            let target = if self.alias_exprs.contains_key(&def_id) {
                                self.resolve_alias_target(def_id)
                            } else {
                                self.state
                                    .tys
                                    .alias_defs
                                    .get(&def_id)
                                    .map_or(self.state.tys.error, |i| i.target)
                            };
                            self.state.tys.substitute(target, &tp_ids, &gargs)
                        }
                    }
                    Res::Def(DefKind::OpaqueType, def_id) => {
                        let name = self
                            .interner
                            .resolve(self.resolved.defs[def_id.0 as usize].name)
                            .to_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(ty_id, args, &tp_ids, &name, span);
                        self.state.tys.alloc(TyKind::Opaque {
                            def_id,
                            args: gargs,
                        })
                    }
                    Res::Def(DefKind::ExternType, def_id) => {
                        let name = self
                            .interner
                            .resolve(self.resolved.defs[def_id.0 as usize].name)
                            .to_owned();
                        let tp_ids = self
                            .resolved
                            .item_type_params
                            .get(&def_id)
                            .cloned()
                            .unwrap_or_default();
                        let gargs = self.lower_generic_args(ty_id, args, &tp_ids, &name, span);
                        self.state.tys.alloc(TyKind::Extern {
                            def_id,
                            args: gargs,
                        })
                    }
                    Res::Error => self.state.tys.error,
                    _ => self.state.tys.error,
                }
            }
        }
    }

    fn expand_head(&mut self, ty: TyId) -> TyId {
        let r = self.unify.resolve(&self.state.tys, ty);
        let exp = self.state.tys.expand_head(r, &self.transparent_scopes);
        self.unify.resolve(&self.state.tys, exp)
    }

    fn unify(&mut self, expected: TyId, actual: TyId, span: Span) {
        let ctx = UnifyCtx {
            interner: self.interner,
            transparent_scopes: &self.transparent_scopes,
            param_lacks: &self.current_param_lacks,
        };
        self.unify.unify(
            &mut self.state.tys,
            ctx,
            expected,
            actual,
            span,
            &mut self.state.diagnostics,
        );
    }

    fn instantiate_fn(
        &mut self,
        def_id: DefId,
        call_expr: Option<(ExprId, &[TypeArg])>,
        span: Span,
    ) -> TyId {
        let Some(scheme) = self.state.fn_schemes.get(&def_id).cloned() else {
            return self
                .state
                .def_tys
                .get(&def_id)
                .copied()
                .unwrap_or(self.state.tys.error);
        };
        if scheme.type_params.is_empty() {
            if let Some((_, targs)) = call_expr
                && !targs.is_empty()
            {
                let name = self
                    .interner
                    .resolve(self.resolved.defs[def_id.0 as usize].name)
                    .to_owned();
                self.check_type_arg_count(targs, &name, 0, span);
            }
            return scheme.ty;
        }

        let mut ty_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut rec_map: FxIndexMap<TypeParamId, RecordRow> = fx_index_map();
        let mut var_map: FxIndexMap<TypeParamId, VariantRow> = fx_index_map();

        let explicit = call_expr.filter(|(_, targs)| !targs.is_empty());
        if let Some((call_id, targs)) = explicit {
            let name = self
                .interner
                .resolve(self.resolved.defs[def_id.0 as usize].name)
                .to_owned();
            self.check_type_arg_count(targs, &name, scheme.type_params.len(), span);
            for (idx, &tp) in scheme.type_params.iter().enumerate() {
                let kind = self.resolved.type_params[tp.0 as usize].kind;
                match targs.get(idx) {
                    Some(TypeArg::Type(t)) => {
                        let lowered = self.lower_type_expr(*t);
                        if kind == TypeParamKind::Row {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`{name}` expects a row argument (`..R`) at position {}",
                                        idx + 1
                                    ),
                                )
                                .with_primary_label(span, "expected row argument"),
                            );
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Error));
                            var_map.insert(tp, VariantRow::open(fx_index_map(), RowTail::Error));
                        } else {
                            ty_map.insert(tp, lowered);
                        }
                    }
                    Some(TypeArg::RowVar(_)) => {
                        if kind != TypeParamKind::Row {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "`{name}` expects a type argument at position {}, found row variable",
                                        idx + 1
                                    ),
                                )
                                .with_primary_label(span, "expected type argument"),
                            );
                            ty_map.insert(tp, self.state.tys.error);
                        } else {
                            let arg_tp =
                                self.rf.call_type_arg_row_res.get(&(call_id, idx)).copied();
                            if let Some(arg_tp_id) = arg_tp
                                && let Some(req_lacks) = scheme.param_lacks.get(&tp)
                            {
                                let guaranteed = self.current_param_lacks.get(&arg_tp_id);
                                for &sym in req_lacks {
                                    if !guaranteed.is_some_and(|s| s.contains(&sym)) {
                                        self.state.diagnostics.push(
                                            Diagnostic::error(
                                                ErrorCode::E0311,
                                                format!(
                                                    "row argument is not guaranteed to lack label `{}` required by `{name}`",
                                                    self.interner.resolve(sym)
                                                ),
                                            )
                                            .with_primary_label(span, "missing lacks constraint"),
                                        );
                                    }
                                }
                            }
                            let tail = arg_tp.map_or(RowTail::Error, RowTail::Param);
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), tail));
                            var_map.insert(tp, VariantRow::open(fx_index_map(), tail));
                        }
                    }
                    None => {
                        if kind == TypeParamKind::Row {
                            let rk = scheme
                                .row_kinds
                                .get(&tp)
                                .copied()
                                .unwrap_or(RowKind::Record);
                            let lacks = scheme
                                .param_lacks
                                .get(&tp)
                                .cloned()
                                .unwrap_or_else(fx_index_set);
                            let rv = self.unify.fresh_row_var(rk, lacks);
                            rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                            var_map
                                .insert(tp, VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                        } else {
                            let fv = self.unify.fresh_var(&mut self.state.tys);
                            ty_map.insert(tp, fv);
                        }
                    }
                }
            }
        } else {
            for &tp in &scheme.type_params {
                let kind = self.resolved.type_params[tp.0 as usize].kind;
                if kind == TypeParamKind::Row {
                    let rk = scheme
                        .row_kinds
                        .get(&tp)
                        .copied()
                        .unwrap_or(RowKind::Record);
                    let lacks = scheme
                        .param_lacks
                        .get(&tp)
                        .cloned()
                        .unwrap_or_else(fx_index_set);
                    let rv = self.unify.fresh_row_var(rk, lacks);
                    rec_map.insert(tp, RecordRow::open(fx_index_map(), RowTail::Infer(rv)));
                    var_map.insert(tp, VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                } else {
                    let fv = self.unify.fresh_var(&mut self.state.tys);
                    ty_map.insert(tp, fv);
                }
            }
        }

        self.state
            .tys
            .substitute_maps(scheme.ty, &ty_map, &rec_map, &var_map)
    }

    fn check_items(&mut self, items: &[ItemId]) -> Vec<TirItem> {
        let mut out = Vec::new();
        for &item_id in items {
            let item = &self.hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        self.transparent_scopes
                            .insert(ScopeOwner::InlineMod(def_id));
                        let sub = self.check_items(&m.items);
                        self.transparent_scopes
                            .shift_remove(&ScopeOwner::InlineMod(def_id));
                        out.push(TirItem::Mod(TirMod {
                            def_id,
                            name: m.name,
                            visibility: item.visibility,
                            items: sub,
                        }));
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let ty = self
                            .state
                            .def_tys
                            .get(&def_id)
                            .copied()
                            .unwrap_or(self.state.tys.error);
                        let mut value = self.check_expr(c.value, ty);
                        self.normalize_tir_expr(&mut value);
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
                    if let Some(&def_id) = self.rf.item_defs.get(&item_id) {
                        let fn_ty = self
                            .state
                            .def_tys
                            .get(&def_id)
                            .copied()
                            .unwrap_or(self.state.tys.error);
                        let (param_tys, ret_ty) = match self.state.tys.get(fn_ty).clone() {
                            TyKind::Fn { params, ret, .. } => (params, ret),
                            _ => (Vec::new(), self.state.tys.error),
                        };
                        let mut params = Vec::new();
                        for (idx, (p, &pty)) in f.params.iter().zip(&param_tys).enumerate() {
                            if let Some(&lid) = self.rf.param_locals.get(&(item_id, idx)) {
                                self.local_tys.insert(lid, pty);
                                params.push((lid, p.name, pty));
                            }
                        }
                        let prev_lacks = std::mem::replace(
                            &mut self.current_param_lacks,
                            self.state
                                .fn_schemes
                                .get(&def_id)
                                .map(|s| s.param_lacks.clone())
                                .unwrap_or_else(fx_index_map),
                        );
                        let prev_ret = self.current_ret_ty.replace(ret_ty);
                        let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
                        let mut body = self.check_expr(f.body, ret_ty);
                        self.normalize_tir_expr(&mut body);
                        self.loop_depth = prev_loop;
                        self.current_ret_ty = prev_ret;
                        self.current_param_lacks = prev_lacks;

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

    fn normalize_tir_expr(&mut self, expr: &mut TirExpr) {
        expr.ty = self.unify.normalize(&mut self.state.tys, expr.ty);
        match &mut expr.kind {
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.normalize_tir_expr(p);
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.normalize_tir_expr(s);
                }
                for (_, v) in fields {
                    self.normalize_tir_expr(v);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.normalize_tir_expr(x);
                }
            }
            TirExprKind::Unary { expr: inner, .. } => self.normalize_tir_expr(inner),
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.normalize_tir_expr(lhs);
                self.normalize_tir_expr(rhs);
            }
            TirExprKind::Field { base, .. } => self.normalize_tir_expr(base),
            TirExprKind::Call { callee, args } => {
                self.normalize_tir_expr(callee);
                for a in args {
                    self.normalize_tir_expr(a);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.normalize_tir_stmt(s);
                }
                if let Some(t) = tail {
                    self.normalize_tir_expr(t);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.normalize_tir_expr(cond);
                self.normalize_tir_expr(then_branch);
                if let Some(e) = else_branch {
                    self.normalize_tir_expr(e);
                }
            }
            TirExprKind::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                self.normalize_tir_expr(scrutinee);
                *scrutinee_ty = self.unify.normalize(&mut self.state.tys, *scrutinee_ty);
                for arm in arms {
                    if let Some(g) = &mut arm.guard {
                        self.normalize_tir_expr(g);
                    }
                    self.normalize_tir_expr(&mut arm.body);
                }
            }
            TirExprKind::Closure { params, body, .. } => {
                for (_, _, pty) in params {
                    *pty = self.unify.normalize(&mut self.state.tys, *pty);
                }
                self.normalize_tir_expr(body);
            }
            TirExprKind::Literal(_)
            | TirExprKind::Local(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::Error => {}
        }
    }

    fn normalize_tir_stmt(&mut self, stmt: &mut TirStmt) {
        match stmt {
            TirStmt::Let { value, .. } | TirStmt::Assign { value, .. } | TirStmt::Expr(value) => {
                self.normalize_tir_expr(value);
            }
            TirStmt::For { iter, body, .. } => {
                self.normalize_tir_expr(iter);
                self.normalize_tir_expr(body);
            }
            TirStmt::While { cond, body } => {
                self.normalize_tir_expr(cond);
                self.normalize_tir_expr(body);
            }
            TirStmt::Return(e) => {
                if let Some(expr) = e {
                    self.normalize_tir_expr(expr);
                }
            }
            TirStmt::Break | TirStmt::Continue => {}
        }
    }

    fn check_expr(&mut self, expr_id: ExprId, expected: TyId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        let expected_norm = self.unify.resolve(&self.state.tys, expected);
        let expected_head = self.expand_head(expected_norm);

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
                    (None, self.state.tys.never)
                } else {
                    self.unify(expected_norm, self.state.tys.unit, span);
                    (None, self.state.tys.unit)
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
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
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
                let tir_then = self.check_expr(*then_branch, self.state.tys.unit);
                self.unify(expected_norm, self.state.tys.unit, span);
                return TirExpr {
                    ty: self.state.tys.unit,
                    span,
                    kind: TirExprKind::If {
                        cond: Box::new(tir_cond),
                        then_branch: Box::new(tir_then),
                        else_branch: None,
                    },
                };
            }
            Expr::Match { scrutinee, arms } => {
                return self.check_match(*scrutinee, arms, Some(expected_norm), span);
            }
            _ => {}
        }

        match (
            &self.hir.exprs[expr_id],
            self.state.tys.get(expected_head).clone(),
        ) {
            (Expr::Variant { tag, payload }, TyKind::Variant(row)) => {
                let flat = self.unify.normalize_variant_row(&row);
                if let Some(&exp_payload) = flat.cases.get(tag) {
                    let tir_payload = match (exp_payload, payload) {
                        (Some(exp_pty), Some(p_expr)) => {
                            Some(Box::new(self.check_expr(*p_expr, exp_pty)))
                        }
                        (None, None) => None,
                        (None, Some(p_expr)) => {
                            let pe = self.synth_expr(*p_expr);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0312,
                                    format!(
                                        "variant tag `#{}` does not take a payload",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "unexpected payload"),
                            );
                            Some(Box::new(pe))
                        }
                        (Some(_), None) => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0312,
                                    format!(
                                        "variant tag `#{}` expects a payload",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "missing payload"),
                            );
                            None
                        }
                    };
                    return TirExpr {
                        ty: expected_norm,
                        span,
                        kind: TirExprKind::Variant {
                            tag: *tag,
                            payload: tir_payload,
                        },
                    };
                }
            }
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
                    self.unify(expected_norm, synthesized.ty, span);
                    return synthesized;
                }
                let mut tir_params = Vec::new();
                for (idx, (p, &exp_pty)) in params.iter().zip(&exp_params).enumerate() {
                    let pty = if let Some(ann) = p.ty {
                        let ann_ty = self.lower_type_expr(ann);
                        self.unify(exp_pty, ann_ty, Span::new(self.hir.file, p.range));
                        ann_ty
                    } else {
                        exp_pty
                    };
                    if let Some(&lid) = self.rf.closure_param_locals.get(&(expr_id, idx)) {
                        self.local_tys.insert(lid, pty);
                        tir_params.push((lid, p.name, pty));
                    }
                }
                let target_ret = if let Some(r_ann) = ret_ty {
                    let ann_ret = self.lower_type_expr(*r_ann);
                    self.unify(exp_ret, ann_ret, span);
                    ann_ret
                } else {
                    exp_ret
                };
                let prev_ret = self.current_ret_ty.replace(target_ret);
                let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
                let tir_body = self.check_expr(*body, target_ret);
                self.loop_depth = prev_loop;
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
        let expr_head = self.expand_head(expr.ty);
        // Directional bottom-type coercion: diverging (`Never`) expressions satisfy any expected type,
        // while non-`Never` expressions are NEVER silently coerced into `Never`!
        if !matches!(self.state.tys.get(expr_head), TyKind::Never) {
            self.unify(expected_norm, expr.ty, span);
        }
        expr
    }

    fn check_match(
        &mut self,
        scrutinee_id: ExprId,
        arms: &[MatchArm],
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let scrutinee = self.synth_expr(scrutinee_id);
        let scrutinee_ty = self.unify.normalize(&mut self.state.tys, scrutinee.ty);
        let mut inferred_res: Option<TyId> = expected;

        let mut handled_tags: FxIndexSet<Symbol> = fx_index_set();
        let mut tir_arms = Vec::with_capacity(arms.len());

        for arm in arms {
            let arm_span = Span::new(self.hir.file, arm.range);

            // Row Narrowing: catch-all binder after unguarded variant tag arms gets remaining row!
            let narrowed_ty = self.compute_row_narrowed_ty(scrutinee_ty, arm.pat, &handled_tags);
            let pat_ty = narrowed_ty.unwrap_or(scrutinee_ty);
            let tir_pat = self.bind_pat_ty(arm.pat, pat_ty, true);

            // Only unguarded irrefutable top-level variant tag patterns narrow subsequent arms
            if arm.guard.is_none() {
                self.record_handled_variant_tags(arm.pat, &mut handled_tags);
            }

            let tir_guard = arm.guard.map(|g| self.check_expr(g, self.state.tys.bool));
            let tir_body = if let Some(target_ty) = inferred_res {
                self.check_expr(arm.body, target_ty)
            } else {
                let body = self.synth_expr(arm.body);
                let body_head = self.expand_head(body.ty);
                if !matches!(self.state.tys.get(body_head), TyKind::Never) {
                    inferred_res = Some(body.ty);
                }
                body
            };

            tir_arms.push(TirMatchArm {
                pat: tir_pat,
                guard: tir_guard,
                body: tir_body,
                span: arm_span,
            });
        }

        let final_scrut_ty = self.unify.normalize(&mut self.state.tys, scrutinee_ty);
        let raw_res_ty = inferred_res.unwrap_or(if arms.is_empty() {
            self.state.tys.unit
        } else {
            self.state.tys.never
        });
        let final_res_ty = self.unify.normalize(&mut self.state.tys, raw_res_ty);
        TirExpr {
            ty: final_res_ty,
            span,
            kind: TirExprKind::Match {
                scrutinee: Box::new(scrutinee),
                scrutinee_ty: final_scrut_ty,
                arms: tir_arms,
            },
        }
    }

    fn compute_row_narrowed_ty(
        &mut self,
        scrut_ty: TyId,
        pat_id: PatId,
        handled_tags: &FxIndexSet<Symbol>,
    ) -> Option<TyId> {
        if handled_tags.is_empty() || !matches!(self.hir.pats[pat_id], Pat::Ident(_)) {
            return None;
        }
        let head = self.expand_head(scrut_ty);
        let TyKind::Variant(row) = self.state.tys.get(head).clone() else {
            return None;
        };
        let flat = self.unify.normalize_variant_row(&row);
        let mut remaining = fx_index_map();
        for (tag, payload) in flat.cases {
            if !handled_tags.contains(&tag) {
                remaining.insert(tag, payload);
            }
        }
        if remaining.is_empty() && flat.tail == RowTail::Closed {
            return Some(self.state.tys.never);
        }
        Some(
            self.state
                .tys
                .alloc(TyKind::Variant(VariantRow::open(remaining, flat.tail))),
        )
    }

    fn record_handled_variant_tags(&self, pat_id: PatId, handled: &mut FxIndexSet<Symbol>) {
        match &self.hir.pats[pat_id] {
            Pat::Variant { tag, payload } => {
                let payload_irref = payload.is_none_or(|p| self.is_pat_irrefutable(p));
                if payload_irref {
                    handled.insert(*tag);
                }
            }
            Pat::Or(alts) => {
                for &alt in alts {
                    self.record_handled_variant_tags(alt, handled);
                }
            }
            _ => {}
        }
    }

    fn is_pat_irrefutable(&self, pat_id: PatId) -> bool {
        match &self.hir.pats[pat_id] {
            Pat::Wildcard | Pat::Ident(_) | Pat::Error => true,
            Pat::Tuple(elems) => elems.iter().all(|&e| self.is_pat_irrefutable(e)),
            Pat::Record { fields, .. } => {
                fields.iter().all(|&(_, sub)| self.is_pat_irrefutable(sub))
            }
            Pat::Literal(Literal::Unit) => true,
            Pat::Literal(_) | Pat::Variant { .. } | Pat::Or(_) => false,
        }
    }

    fn synth_expr(&mut self, expr_id: ExprId) -> TirExpr {
        let span = self.hir.source_map.expr_span(expr_id);
        match &self.hir.exprs[expr_id] {
            Expr::Literal(lit) => {
                let ty = match lit {
                    Literal::Unit => self.state.tys.unit,
                    Literal::Bool(_) => self.state.tys.bool,
                    Literal::Int(_) => self.state.tys.int,
                    Literal::Float(_) => self.state.tys.float,
                    Literal::BigInt(_) => self.state.tys.bigint,
                    Literal::String(_) => self.state.tys.string,
                };
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Literal(lit.clone()),
                }
            }
            Expr::Path(_) => {
                let res = self
                    .rf
                    .expr_res
                    .get(&expr_id)
                    .copied()
                    .unwrap_or(Res::Error);
                match res {
                    Res::Local(lid) => {
                        let ty = self
                            .local_tys
                            .get(&lid)
                            .copied()
                            .unwrap_or(self.state.tys.error);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::Local(lid),
                        }
                    }
                    Res::Def(DefKind::Fn, def_id) => {
                        let ty = self.instantiate_fn(def_id, None, span);
                        TirExpr {
                            ty,
                            span,
                            kind: TirExprKind::DefRef(def_id),
                        }
                    }
                    Res::Def(_, def_id) => {
                        let ty = self
                            .state
                            .def_tys
                            .get(&def_id)
                            .copied()
                            .unwrap_or(self.state.tys.error);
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
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    },
                }
            }
            Expr::Variant { tag, payload } => {
                let (tir_payload, payload_ty) = match payload {
                    Some(p) => {
                        let pe = self.synth_expr(*p);
                        let pty = pe.ty;
                        (Some(Box::new(pe)), Some(pty))
                    }
                    None => (None, None),
                };
                let mut lacks = fx_index_set();
                lacks.insert(*tag);
                let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                let mut cases = fx_index_map();
                cases.insert(*tag, payload_ty);
                let ty = self
                    .state
                    .tys
                    .alloc(TyKind::Variant(VariantRow::open(cases, RowTail::Infer(rv))));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Variant {
                        tag: *tag,
                        payload: tir_payload,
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
                let ty = self.state.tys.alloc(TyKind::Tuple(tys));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Tuple(tir_elems),
                }
            }
            Expr::Array(elems) => {
                let elem_ty = self.unify.fresh_var(&mut self.state.tys);
                let mut tir_elems = Vec::with_capacity(elems.len());
                for &e in elems {
                    tir_elems.push(self.check_expr(e, elem_ty));
                }
                let resolved_elem = self.unify.normalize(&mut self.state.tys, elem_ty);
                let ty = self.state.tys.alloc(TyKind::Array(resolved_elem));
                TirExpr {
                    ty,
                    span,
                    kind: TirExprKind::Array(tir_elems),
                }
            }
            Expr::Record { spread, fields } => {
                let mut field_tys = fx_index_map();
                let mut row_tail = RowTail::Closed;
                let tir_spread = if let Some(sp) = spread {
                    let sp_expr = self.synth_expr(*sp);
                    let sp_head = self.expand_head(sp_expr.ty);
                    match self.state.tys.get(sp_head).clone() {
                        TyKind::Record(row) => {
                            let flat = self.unify.normalize_record_row(&row);
                            field_tys = flat.fields;
                            row_tail = flat.tail;
                        }
                        TyKind::Infer(_) => {
                            let rv = self.unify.fresh_row_var(RowKind::Record, fx_index_set());
                            let open_rec = self.state.tys.alloc(TyKind::Record(RecordRow::open(
                                fx_index_map(),
                                RowTail::Infer(rv),
                            )));
                            self.unify(open_rec, sp_head, sp_expr.span);
                            row_tail = RowTail::Infer(rv);
                        }
                        TyKind::Error => {
                            row_tail = RowTail::Error;
                        }
                        _ => {
                            let found = self.state.tys.display(sp_head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!("record spread requires a record, found `{found}`"),
                                )
                                .with_primary_label(sp_expr.span, "expected record"),
                            );
                            row_tail = RowTail::Error;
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
                        self.state.diagnostics.push(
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
                    let already_known = field_tys.contains_key(&name);
                    if !already_known {
                        match row_tail {
                            RowTail::Closed | RowTail::Error => {}
                            RowTail::Infer(rv) => {
                                self.unify.add_row_lacks(rv, name);
                            }
                            RowTail::Param(tp) => {
                                let allowed = self
                                    .current_param_lacks
                                    .get(&tp)
                                    .is_some_and(|s| s.contains(&name));
                                if !allowed {
                                    let tp_name = self
                                        .interner
                                        .resolve(self.resolved.type_params[tp.0 as usize].name)
                                        .to_owned();
                                    let fname = self.interner.resolve(name).to_owned();
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0311,
                                            format!(
                                                "cannot extend open row `..{tp_name}` with field `{fname}`: row lacks constraint `{tp_name} \\ {fname}` is not guaranteed by signature"
                                            ),
                                        )
                                        .with_primary_label(val.span, "potential duplicate field on open row"),
                                    );
                                }
                            }
                        }
                    }
                    field_tys.insert(name, val.ty);
                    tir_fields.push((name, val));
                }
                let ty = self
                    .state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(field_tys, row_tail)));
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
                let base_head = self.expand_head(base_expr.ty);
                let field_ty = match self.state.tys.get(base_head).clone() {
                    TyKind::Record(row) => {
                        let flat = self.unify.normalize_record_row(&row);
                        if let Some(&fty) = flat.fields.get(field) {
                            fty
                        } else if matches!(flat.tail, RowTail::Infer(_)) {
                            let fty = self.unify.fresh_var(&mut self.state.tys);
                            let mut lacks = fx_index_set();
                            lacks.insert(*field);
                            let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                            let mut req = fx_index_map();
                            req.insert(*field, fty);
                            let expected_rec = self
                                .state
                                .tys
                                .alloc(TyKind::Record(RecordRow::open(req, RowTail::Infer(rv))));
                            self.unify(expected_rec, base_head, span);
                            fty
                        } else {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0310,
                                    format!(
                                        "record has no field `{}`",
                                        self.interner.resolve(*field)
                                    ),
                                )
                                .with_primary_label(span, "unknown field"),
                            );
                            self.state.tys.error
                        }
                    }
                    TyKind::Infer(_) => {
                        let fty = self.unify.fresh_var(&mut self.state.tys);
                        let mut lacks = fx_index_set();
                        lacks.insert(*field);
                        let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                        let mut req = fx_index_map();
                        req.insert(*field, fty);
                        let expected_rec = self
                            .state
                            .tys
                            .alloc(TyKind::Record(RecordRow::open(req, RowTail::Infer(rv))));
                        self.unify(expected_rec, base_head, span);
                        fty
                    }
                    TyKind::Error => self.state.tys.error,
                    _ => {
                        let found = self.state.tys.display(base_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!(
                                    "cannot access field `{}` on non-record type `{found}`",
                                    self.interner.resolve(*field)
                                ),
                            )
                            .with_primary_label(span, "not a record"),
                        );
                        self.state.tys.error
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
                let inner_head = self.expand_head(inner.ty);
                match op {
                    UnaryOp::Not => {
                        self.unify(self.state.tys.bool, inner.ty, inner.span);
                        TirExpr {
                            ty: self.state.tys.bool,
                            span,
                            kind: TirExprKind::Unary {
                                op: ResolvedUnaryOp::BoolNot,
                                expr: Box::new(inner),
                            },
                        }
                    }
                    UnaryOp::Neg => {
                        let resolved_op = match self.state.tys.get(inner_head) {
                            TyKind::Int => ResolvedUnaryOp::IntNeg,
                            TyKind::Float => ResolvedUnaryOp::FloatNeg,
                            TyKind::BigInt => ResolvedUnaryOp::BigIntNeg,
                            TyKind::Error => ResolvedUnaryOp::IntNeg,
                            TyKind::Infer(_) => {
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0340,
                                        "type annotation needed to resolve unary `-`",
                                    )
                                    .with_primary_label(span, "ambiguous operand type"),
                                );
                                ResolvedUnaryOp::IntNeg
                            }
                            _ => {
                                let found = self.state.tys.display(inner_head, self.interner);
                                self.state.diagnostics.push(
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
                            ty: inner_head,
                            span,
                            kind: TirExprKind::Unary {
                                op: resolved_op,
                                expr: Box::new(inner),
                            },
                        }
                    }
                    UnaryOp::Await => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0420,
                                "`await` is not yet supported in M2 (planned for M3)",
                            )
                            .with_primary_label(span, "unsupported in M2"),
                        );
                        TirExpr {
                            ty: self.state.tys.error,
                            span,
                            kind: TirExprKind::Error,
                        }
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => self.synth_binary(*op, *lhs, *rhs, span),
            Expr::Call {
                callee,
                type_args,
                args,
            } => {
                // Directly instantiate generic `fn` calls with any explicit `type_args`
                let callee_expr = if matches!(self.hir.exprs[*callee], Expr::Path(_))
                    && let Some(&Res::Def(DefKind::Fn, def_id)) = self.rf.expr_res.get(callee)
                {
                    let cspan = self.hir.source_map.expr_span(*callee);
                    let ty = self.instantiate_fn(def_id, Some((expr_id, type_args)), span);
                    TirExpr {
                        ty,
                        span: cspan,
                        kind: TirExprKind::DefRef(def_id),
                    }
                } else {
                    self.synth_expr(*callee)
                };

                let callee_head = self.expand_head(callee_expr.ty);
                match self.state.tys.get(callee_head).clone() {
                    TyKind::Fn {
                        is_async,
                        params,
                        ret,
                        ..
                    } => {
                        if params.len() != args.len() {
                            self.state.diagnostics.push(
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
                        let ret_norm = self.unify.normalize(&mut self.state.tys, ret);
                        let call_ty = if is_async {
                            self.state.tys.alloc(TyKind::Task {
                                ok: ret_norm,
                                err: self.state.tys.never,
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
                        ty: self.state.tys.error,
                        span,
                        kind: TirExprKind::Error,
                    },
                    _ => {
                        let found = self.state.tys.display(callee_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("expected function in call expression, found `{found}`"),
                            )
                            .with_primary_label(callee_expr.span, "not callable"),
                        );
                        TirExpr {
                            ty: self.state.tys.error,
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
                    (None, self.state.tys.never)
                } else {
                    (None, self.state.tys.unit)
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
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
                if let Some(else_id) = else_branch {
                    let tir_then = self.synth_expr(*then_branch);
                    let then_head = self.expand_head(tir_then.ty);
                    let (tir_else, ty) = if matches!(self.state.tys.get(then_head), TyKind::Never) {
                        let te = self.synth_expr(*else_id);
                        let res_ty = self.unify.resolve(&self.state.tys, te.ty);
                        (te, res_ty)
                    } else {
                        let te = self.check_expr(*else_id, tir_then.ty);
                        let res_ty = self.unify.resolve(&self.state.tys, tir_then.ty);
                        (te, res_ty)
                    };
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
                    let tir_then = self.check_expr(*then_branch, self.state.tys.unit);
                    TirExpr {
                        ty: self.state.tys.unit,
                        span,
                        kind: TirExprKind::If {
                            cond: Box::new(tir_cond),
                            then_branch: Box::new(tir_then),
                            else_branch: None,
                        },
                    }
                }
            }
            Expr::Match { scrutinee, arms } => self.check_match(*scrutinee, arms, None, span),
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
                            .unwrap_or_else(|| self.unify.fresh_var(&mut self.state.tys));
                    if let Some(&lid) = self.rf.closure_param_locals.get(&(expr_id, idx)) {
                        self.local_tys.insert(lid, pty);
                        tir_params.push((lid, p.name, pty));
                    }
                    param_tys.push(pty);
                }
                let prev_ret = self.current_ret_ty;
                let prev_loop = std::mem::replace(&mut self.loop_depth, 0);
                let tir_body = if let Some(r_ann) = ret_ty {
                    let r_ty = self.lower_type_expr(*r_ann);
                    self.current_ret_ty = Some(r_ty);
                    self.check_expr(*body, r_ty)
                } else {
                    self.current_ret_ty = None;
                    self.synth_expr(*body)
                };
                self.loop_depth = prev_loop;
                self.current_ret_ty = prev_ret;
                let fn_ty = self.state.tys.alloc(TyKind::Fn {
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
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            },
            Expr::Try { .. } | Expr::PerformAsk | Expr::Provide { .. } | Expr::Throw(_) => {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        "effect expression is not yet supported in M2 (planned for M3)",
                    )
                    .with_primary_label(span, "unsupported in M2"),
                );
                TirExpr {
                    ty: self.state.tys.error,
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
        let lty = self.unify.resolve(&self.state.tys, lhs.ty);
        let rty = self.unify.resolve(&self.state.tys, rhs.ty);

        let (resolved_op, out_ty) = match op {
            BinaryOp::And | BinaryOp::Or => {
                self.unify(self.state.tys.bool, lty, lhs.span);
                self.unify(self.state.tys.bool, rty, rhs.span);
                let rop = if op == BinaryOp::And {
                    ResolvedBinOp::BoolAnd
                } else {
                    ResolvedBinOp::BoolOr
                };
                (rop, self.state.tys.bool)
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                let rop = match (op, self.state.tys.get(norm)) {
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
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve numeric operator",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                        ResolvedBinOp::IntAdd
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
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
                self.unify(self.state.tys.float, lty, lhs.span);
                self.unify(self.state.tys.float, rty, rhs.span);
                (ResolvedBinOp::FloatDiv, self.state.tys.float)
            }
            BinaryOp::Concat => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                let rop = match self.state.tys.get(norm) {
                    TyKind::String => ResolvedBinOp::StrConcat,
                    TyKind::Array(_) => ResolvedBinOp::ArrayConcat,
                    TyKind::Error => ResolvedBinOp::StrConcat,
                    TyKind::Infer(_) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve `++` operator",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                        ResolvedBinOp::StrConcat
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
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
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                match self.state.tys.get(norm) {
                    TyKind::Int
                    | TyKind::Float
                    | TyKind::BigInt
                    | TyKind::String
                    | TyKind::Error => {}
                    TyKind::Infer(_) => {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0340,
                                "type annotation needed to resolve ordering comparison",
                            )
                            .with_primary_label(span, "ambiguous operand type"),
                        );
                    }
                    _ => {
                        let found = self.state.tys.display(norm, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0341,
                                format!("ordering operator cannot be applied to `{found}`"),
                            )
                            .with_primary_label(
                                span,
                                "expected `Int`, `Float`, `BigInt`, or `String`",
                            ),
                        );
                    }
                }
                let rop = match op {
                    BinaryOp::Lt => ResolvedBinOp::Lt,
                    BinaryOp::LtEq => ResolvedBinOp::LtEq,
                    BinaryOp::Gt => ResolvedBinOp::Gt,
                    _ => ResolvedBinOp::GtEq,
                };
                (rop, self.state.tys.bool)
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                self.unify(lty, rty, span);
                let norm = self.expand_head(lty);
                if matches!(self.state.tys.get(norm), TyKind::Infer(_)) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0340,
                            "type annotation needed to resolve equality comparison",
                        )
                        .with_primary_label(span, "ambiguous operand type"),
                    );
                } else if !self.is_eq_type(norm) {
                    let found = self.state.tys.display(norm, self.interner);
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0341,
                            format!("type `{found}` does not support equality comparison"),
                        )
                        .with_primary_label(span, "equality not supported"),
                    );
                }
                let is_prim = matches!(
                    self.state.tys.get(norm),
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
                (rop, self.state.tys.bool)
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

    fn is_eq_type(&mut self, id: TyId) -> bool {
        let mut seen = fx_index_set();
        self.is_eq_type_inner(id, &mut seen, 0)
    }

    fn is_eq_type_inner(&mut self, id: TyId, seen: &mut FxIndexSet<CanonTy>, depth: u32) -> bool {
        if depth >= 64 {
            return false;
        }
        let id = self.unify.resolve(&self.state.tys, id);
        let key = self.unify.canonical_ty(&self.state.tys, id, 8);
        if !seen.insert(key.clone()) {
            // Coinductive: recursive data types (e.g. Json::Value, List<Int>) are Eq if components are Eq
            return true;
        }
        let res = match self.state.tys.get(id).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Error => true,
            TyKind::Tuple(elems) => elems
                .into_iter()
                .all(|e| self.is_eq_type_inner(e, seen, depth + 1)),
            TyKind::Array(elem) => self.is_eq_type_inner(elem, seen, depth + 1),
            TyKind::Dict(k, v) => {
                self.is_eq_type_inner(k, seen, depth + 1)
                    && self.is_eq_type_inner(v, seen, depth + 1)
            }
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .fields
                        .values()
                        .all(|&v| self.is_eq_type_inner(v, seen, depth + 1))
            }
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                matches!(flat.tail, RowTail::Closed)
                    && flat
                        .cases
                        .values()
                        .flatten()
                        .all(|&v| self.is_eq_type_inner(v, seen, depth + 1))
            }
            TyKind::Alias { def_id, args } => {
                if let Some(info) = self.state.tys.alias_defs.get(&def_id).cloned() {
                    let expanded = self
                        .state
                        .tys
                        .substitute(info.target, &info.type_params, &args);
                    self.is_eq_type_inner(expanded, seen, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Opaque { def_id, args } => {
                if let Some(info) = self.state.tys.opaque_defs.get(&def_id).cloned()
                    && self.transparent_scopes.contains(&info.owner)
                {
                    let expanded =
                        self.state
                            .tys
                            .substitute(info.underlying, &info.type_params, &args);
                    self.is_eq_type_inner(expanded, seen, depth + 1)
                } else {
                    false
                }
            }
            TyKind::Fn { .. }
            | TyKind::Task { .. }
            | TyKind::Extern { .. }
            | TyKind::Param(_)
            | TyKind::Infer(_) => false,
        };
        seen.shift_remove(&key);
        res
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
                let tir_pat = self.bind_pat_ty(*pat, val_expr.ty, false);
                TirStmt::Let {
                    is_mut: *is_mut,
                    pat: tir_pat,
                    value: val_expr,
                }
            }
            Stmt::Const(c) => {
                let exp = self.lower_type_expr(c.ty);
                let val = self.check_expr(c.value, exp);
                if let Some(&lid) = self.rf.stmt_locals.get(&stmt_id) {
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
                if let Some(&lid) = self.rf.assign_targets.get(&stmt_id) {
                    let target_ty = self
                        .local_tys
                        .get(&lid)
                        .copied()
                        .unwrap_or(self.state.tys.error);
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
                let elem_ty = self.unify.fresh_var(&mut self.state.tys);
                let arr_ty = self.state.tys.alloc(TyKind::Array(elem_ty));
                let tir_iter = self.check_expr(*iter, arr_ty);
                let resolved_elem = self.unify.normalize(&mut self.state.tys, elem_ty);
                let tir_pat = self.bind_pat_ty(*pat, resolved_elem, false);
                self.loop_depth += 1;
                let tir_body = self.check_expr(*body, self.state.tys.unit);
                self.loop_depth -= 1;
                TirStmt::For {
                    pat: tir_pat,
                    iter: tir_iter,
                    body: tir_body,
                }
            }
            Stmt::While { cond, body } => {
                let tir_cond = self.check_expr(*cond, self.state.tys.bool);
                self.loop_depth += 1;
                let tir_body = self.check_expr(*body, self.state.tys.unit);
                self.loop_depth -= 1;
                TirStmt::While {
                    cond: tir_cond,
                    body: tir_body,
                }
            }
            Stmt::Return(expr) => {
                let ret_exp = self.current_ret_ty.unwrap_or(self.state.tys.unit);
                let tir_expr = expr.map(|e| self.check_expr(e, ret_exp));
                if tir_expr.is_none() {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.unify(ret_exp, self.state.tys.unit, span);
                }
                TirStmt::Return(tir_expr)
            }
            Stmt::Break => {
                if self.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`break` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Break
            }
            Stmt::Continue => {
                if self.loop_depth == 0 {
                    let span = self.hir.source_map.stmt_span(stmt_id);
                    self.state.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0300, "`continue` used outside of a loop")
                            .with_primary_label(span, "outside loop"),
                    );
                }
                TirStmt::Continue
            }
            Stmt::Expr(e) => TirStmt::Expr(self.synth_expr(*e)),
            Stmt::Throw(e) | Stmt::Detach { body: e } => {
                let span = self.hir.source_map.stmt_span(stmt_id);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0421,
                        "effect/async statement is not yet supported in M2 (planned for M3)",
                    )
                    .with_primary_label(span, "unsupported in M2"),
                );
                TirStmt::Expr(self.synth_expr(*e))
            }
        }
    }

    fn bind_pat_ty(&mut self, pat_id: PatId, ty: TyId, allow_refutable: bool) -> TirPat {
        let span = self.hir.source_map.pat_span(pat_id);
        let ty_head = self.expand_head(ty);
        match &self.hir.pats[pat_id] {
            Pat::Wildcard => TirPat::Wildcard,
            Pat::Ident(sym) => {
                if let Some(&lid) = self.rf.pat_locals.get(&pat_id) {
                    if let Some(&prev_ty) = self.local_tys.get(&lid) {
                        // Same LocalId bound across `|` OR pattern alternatives: unify types!
                        self.unify(prev_ty, ty, span);
                    } else {
                        self.local_tys.insert(lid, ty);
                    }
                    TirPat::Ident(lid, *sym)
                } else {
                    TirPat::Wildcard
                }
            }
            Pat::Literal(lit) => {
                if !allow_refutable && !matches!(lit, Literal::Unit) {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (literal) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                let lit_ty = match lit {
                    Literal::Unit => self.state.tys.unit,
                    Literal::Bool(_) => self.state.tys.bool,
                    Literal::Int(_) => self.state.tys.int,
                    Literal::Float(_) => self.state.tys.float,
                    Literal::BigInt(_) => self.state.tys.bigint,
                    Literal::String(_) => self.state.tys.string,
                };
                self.unify(ty, lit_ty, span);
                TirPat::Literal(lit.clone())
            }
            Pat::Variant { tag, payload } => {
                if !allow_refutable {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (variant) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                match self.state.tys.get(ty_head).clone() {
                    TyKind::Variant(row) => {
                        let flat = self.unify.normalize_variant_row(&row);
                        if let Some(&case_payload) = flat.cases.get(tag) {
                            let tir_sub = match (case_payload, payload) {
                                (Some(pty), Some(sub_pat)) => {
                                    Some(Box::new(self.bind_pat_ty(*sub_pat, pty, allow_refutable)))
                                }
                                (None, None) => None,
                                (None, Some(sub_pat)) => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{}` has no payload",
                                                self.interner.resolve(*tag)
                                            ),
                                        )
                                        .with_primary_label(span, "unexpected payload pattern"),
                                    );
                                    Some(Box::new(self.bind_pat_ty(
                                        *sub_pat,
                                        self.state.tys.error,
                                        allow_refutable,
                                    )))
                                }
                                (Some(_), None) => {
                                    self.state.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0312,
                                            format!(
                                                "variant tag `#{}` requires a payload pattern",
                                                self.interner.resolve(*tag)
                                            ),
                                        )
                                        .with_primary_label(span, "missing payload pattern"),
                                    );
                                    None
                                }
                            };
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        } else if matches!(flat.tail, RowTail::Infer(_)) {
                            let pty = payload.map(|_| self.unify.fresh_var(&mut self.state.tys));
                            let mut lacks = fx_index_set();
                            lacks.insert(*tag);
                            let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                            let mut cases = fx_index_map();
                            cases.insert(*tag, pty);
                            let req = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                                cases,
                                RowTail::Infer(rv),
                            )));
                            self.unify(ty_head, req, span);
                            let tir_sub = match (pty, payload) {
                                (Some(t), Some(sub)) => {
                                    Some(Box::new(self.bind_pat_ty(*sub, t, allow_refutable)))
                                }
                                _ => None,
                            };
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        } else {
                            let found = self.state.tys.display(ty_head, self.interner);
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0300,
                                    format!(
                                        "variant type `{found}` has no case `#{}`",
                                        self.interner.resolve(*tag)
                                    ),
                                )
                                .with_primary_label(span, "unknown variant tag in pattern"),
                            );
                            let tir_sub = payload.map(|sub| {
                                Box::new(self.bind_pat_ty(
                                    sub,
                                    self.state.tys.error,
                                    allow_refutable,
                                ))
                            });
                            TirPat::Variant {
                                tag: *tag,
                                payload: tir_sub,
                            }
                        }
                    }
                    TyKind::Infer(_) => {
                        let pty = payload.map(|_| self.unify.fresh_var(&mut self.state.tys));
                        let mut lacks = fx_index_set();
                        lacks.insert(*tag);
                        let rv = self.unify.fresh_row_var(RowKind::Variant, lacks);
                        let mut cases = fx_index_map();
                        cases.insert(*tag, pty);
                        let req = self
                            .state
                            .tys
                            .alloc(TyKind::Variant(VariantRow::open(cases, RowTail::Infer(rv))));
                        self.unify(ty_head, req, span);
                        let tir_sub = match (pty, payload) {
                            (Some(t), Some(sub)) => {
                                Some(Box::new(self.bind_pat_ty(*sub, t, allow_refutable)))
                            }
                            _ => None,
                        };
                        TirPat::Variant {
                            tag: *tag,
                            payload: tir_sub,
                        }
                    }
                    TyKind::Error => {
                        let tir_sub = payload.map(|sub| {
                            Box::new(self.bind_pat_ty(sub, self.state.tys.error, allow_refutable))
                        });
                        TirPat::Variant {
                            tag: *tag,
                            payload: tir_sub,
                        }
                    }
                    _ => {
                        let found = self.state.tys.display(ty_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("variant pattern cannot match non-variant type `{found}`"),
                            )
                            .with_primary_label(span, "expected variant type"),
                        );
                        TirPat::Wildcard
                    }
                }
            }
            Pat::Tuple(elems) => {
                let elem_tys: Vec<TyId> = match self.state.tys.get(ty_head).clone() {
                    TyKind::Tuple(ts) if ts.len() == elems.len() => ts,
                    TyKind::Infer(_) => {
                        let fresh: Vec<TyId> = (0..elems.len())
                            .map(|_| self.unify.fresh_var(&mut self.state.tys))
                            .collect();
                        let tup = self.state.tys.alloc(TyKind::Tuple(fresh.clone()));
                        self.unify(ty_head, tup, span);
                        fresh
                    }
                    TyKind::Error => vec![self.state.tys.error; elems.len()],
                    _ => {
                        let found = self.state.tys.display(ty_head, self.interner);
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0300,
                                format!("expected tuple pattern match against `{found}`"),
                            )
                            .with_primary_label(span, "tuple pattern mismatch"),
                        );
                        vec![self.state.tys.error; elems.len()]
                    }
                };
                let subs = elems
                    .iter()
                    .zip(elem_tys)
                    .map(|(&p, t)| self.bind_pat_ty(p, t, allow_refutable))
                    .collect();
                TirPat::Tuple(subs)
            }
            Pat::Record { fields, has_rest } => {
                let mut req_fields = fx_index_map();
                for &(name, _) in fields {
                    let fty = self.unify.fresh_var(&mut self.state.tys);
                    req_fields.insert(name, fty);
                }
                let tail = if *has_rest {
                    let lacks: FxIndexSet<Symbol> = fields.iter().map(|&(k, _)| k).collect();
                    let rv = self.unify.fresh_row_var(RowKind::Record, lacks);
                    RowTail::Infer(rv)
                } else {
                    RowTail::Closed
                };
                let req_rec = self
                    .state
                    .tys
                    .alloc(TyKind::Record(RecordRow::open(req_fields.clone(), tail)));
                self.unify(ty_head, req_rec, span);

                let mut tir_fields = Vec::with_capacity(fields.len());
                for &(name, sub_pat) in fields {
                    let fty = req_fields
                        .get(&name)
                        .copied()
                        .unwrap_or(self.state.tys.error);
                    let fty_norm = self.unify.normalize(&mut self.state.tys, fty);
                    tir_fields.push((name, self.bind_pat_ty(sub_pat, fty_norm, allow_refutable)));
                }
                TirPat::Record {
                    fields: tir_fields,
                    has_rest: *has_rest,
                }
            }
            Pat::Or(alts) => {
                if !allow_refutable {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0300,
                            "refutable pattern (`|`) is not allowed in `let` / `for` binding",
                        )
                        .with_primary_label(span, "refutable pattern"),
                    );
                }
                let tir_alts = alts
                    .iter()
                    .map(|&a| self.bind_pat_ty(a, ty, allow_refutable))
                    .collect();
                TirPat::Or(tir_alts)
            }
            Pat::Error => TirPat::Wildcard,
        }
    }

    fn std_builtin_ty(&mut self, builtin: StdBuiltinFn) -> TyId {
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
        let resolved = resolve_module(&lowered.hir, &mut interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(resolved.diagnostics.is_empty());
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0300)
        );
    }

    #[test]
    fn row_polymorphism_lacks_and_row_narrowing() {
        let mut interner = Interner::new();
        let src = r#"
fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } {
  { ...rec, updatedAt: now }
}

fn unwrapOrSkip<T, ..Rest>(state: [#Idle | #Ready(T) | ..Rest]) -> Option<[..Rest]> {
  match state {
    #Idle     => #None,
    #Ready(_) => #None,
    other     => #Some(other),
  }
}

pub fn good() -> Int {
  let r = attachAudit({ id: 1 }, 42);
  let _rem: Option<[#Failed(String)]> = unwrapOrSkip(#Failed("boom"));
  r.id + r.updatedAt
}

pub fn badDuplicate() -> Int {
  let r = attachAudit({ updatedAt: 1, id: 2 }, 42);
  r.id
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &mut interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );
        assert_eq!(checked.diagnostics.len(), 1, "{:?}", checked.diagnostics);
        assert_eq!(checked.diagnostics[0].code, ErrorCode::E0311);
    }

    #[test]
    fn opaque_boundary_and_recursive_json_value_alias() {
        let mut interner = Interner::new();
        let src = r#"
pub type JsonValue = [
  | #Null
  | #Bool(Bool)
  | #Num(Float)
  | #Str(String)
  | #Arr(Array<JsonValue>)
  | #Obj(Dict<String, JsonValue>)
];

pub mod Email {
  pub opaque type T = String;

  pub fn make(raw: String) -> T {
    raw
  }

  pub fn toStr(e: T) -> String {
    e
  }

  pub fn same(a: T, b: T) -> Bool {
    a == b
  }
}

pub fn okJson(v: JsonValue) -> Bool {
  v == #Arr([#Null, #Str("hi")])
}

pub fn badOpaqueAssign() -> Email::T {
  "raw@example.com"
}

pub fn badOpaqueEq(a: Email::T, b: Email::T) -> Bool {
  a == b
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &mut interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);

        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0320),
            "{:?}",
            checked.diagnostics
        );
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|d| d.code == ErrorCode::E0341),
            "{:?}",
            checked.diagnostics
        );
    }

    #[test]
    fn reviewer_soundness_regressions_are_rejected_and_generic_recursive_terminates() {
        let mut interner = Interner::new();
        // 1. Symmetric Never coercion must be rejected (E0300)
        let s1 = "pub fn coerce<A, B>(x: A) -> B { let n: Never = x; n }";
        let p1 = parse(FileId::new(0), s1);
        let l1 = lower_file(FileId::new(0), &p1.syntax(), &mut interner);
        let r1 = resolve_module(&l1.hir, &mut interner);
        let c1 = check_module(&l1.hir, &r1, &mut interner);
        assert!(
            c1.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "coerce via Never must fail: {:?}",
            c1.diagnostics
        );

        // 2. Stale RowTail clobbering must be rejected (E0310)
        let s2 = r#"
fn pair<..R>(x: { f: { ..R }, ..R }) -> ({ ..R }, { f: { ..R }, ..R }) { (x.f, x) }
pub fn boom() -> Int {
  let (fake, _) = pair({ f: { a: 1 }, b: "hello" });
  String::len(fake.b)
}
"#;
        let p2 = parse(FileId::new(0), s2);
        let l2 = lower_file(FileId::new(0), &p2.syntax(), &mut interner);
        let r2 = resolve_module(&l2.hir, &mut interner);
        let c2 = check_module(&l2.hir, &r2, &mut interner);
        assert!(
            c2.diagnostics.iter().any(|d| d.code == ErrorCode::E0310),
            "stale tail clobbering must fail: {:?}",
            c2.diagnostics
        );

        // 3. Lacks drop when linking Infer row var to rigid Param must fail (E0311)
        let s3 = r#"
fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } { { ...rec, updatedAt: now } }
fn bypass<..S>(rec: { ..S }) -> Int {
  let r = attachAudit(rec, 42);
  r.updatedAt
}
"#;
        let p3 = parse(FileId::new(0), s3);
        let l3 = lower_file(FileId::new(0), &p3.syntax(), &mut interner);
        let r3 = resolve_module(&l3.hir, &mut interner);
        let c3 = check_module(&l3.hir, &r3, &mut interner);
        assert!(
            c3.diagnostics.iter().any(|d| d.code == ErrorCode::E0311),
            "lacks drop on rigid param must fail: {:?}",
            c3.diagnostics
        );

        // 4. Generic variant alias must substitute row tail properly (E0300 on mismatch)
        let s4 = r#"
pub type OpenVar<..V> = [#A | ..V];
pub fn badCast<..R1, ..R2>(x: OpenVar<..R1>) -> OpenVar<..R2> { x }
"#;
        let p4 = parse(FileId::new(0), s4);
        let l4 = lower_file(FileId::new(0), &p4.syntax(), &mut interner);
        let r4 = resolve_module(&l4.hir, &mut interner);
        let c4 = check_module(&l4.hir, &r4, &mut interner);
        assert!(
            c4.diagnostics.iter().any(|d| d.code == ErrorCode::E0300),
            "generic variant alias row cast must fail: {:?}",
            c4.diagnostics
        );

        // 5. Generic recursive alias & transparent recursive opaque terminate without stack overflow
        let s5 = r#"
pub type List<T> = [#Nil | #Cons((T, List<T>))];

pub mod OpaqueList {
  pub opaque type T<X> = [#Nil | #Cons((X, T<X>))];
  pub fn single(v: Int) -> T<Int> { #Cons((v, #Nil)) }
  pub fn same(a: T<Int>, b: T<Int>) -> Bool { a == b }
}

pub fn checkList(xs: List<Int>, ys: List<Int>) -> Bool {
  let z: List<Int> = #Cons((1, xs));
  z == ys
}
"#;
        let p5 = parse(FileId::new(0), s5);
        let l5 = lower_file(FileId::new(0), &p5.syntax(), &mut interner);
        let r5 = resolve_module(&l5.hir, &mut interner);
        let c5 = check_module(&l5.hir, &r5, &mut interner);
        assert!(c5.diagnostics.is_empty(), "{:?}", c5.diagnostics);

        // 6. Opaque type is not a constructor guard for unguarded cycles (E0330)
        let s6 = r#"
opaque type O<T> = T;
type Bad<X> = O<Bad<X>>;
"#;
        let p6 = parse(FileId::new(0), s6);
        let l6 = lower_file(FileId::new(0), &p6.syntax(), &mut interner);
        let r6 = resolve_module(&l6.hir, &mut interner);
        let c6 = check_module(&l6.hir, &r6, &mut interner);
        assert!(
            c6.diagnostics.iter().any(|d| d.code == ErrorCode::E0330),
            "opaque-wrapped cycle must fail with E0330: {:?}",
            c6.diagnostics
        );
    }
}
