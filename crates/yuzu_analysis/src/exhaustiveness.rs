//! Luc Maranget pattern-matrix usefulness algorithm for Yuzu `match` exhaustiveness (`E0410`)
//! and unreachable arm detection (`W0410`).

use yuzu_base::{FxIndexSet, Interner, Span, Symbol, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::Literal;
use yuzu_ty::{
    CanonArg, CanonRecordRow, CanonTy, CanonVariantRow, RowTail, ScopeOwner, TirExpr, TirExprKind,
    TirItem, TirMatchArm, TirModule, TirPat, TirProject, TirStmt, TyId, TyInterner, TyKind,
    VariantRow,
};

/// Run exhaustiveness and unreachable-arm analysis across all modules in a [`TirProject`].
#[must_use]
pub fn analyze_project(project: &TirProject, interner: &Interner) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut tys = project.tys.clone();
    for &file_id in &project.order {
        if let Some(module) = project.modules.get(&file_id) {
            analyze_module_with_tys(module, &mut tys, interner, &mut diagnostics);
        }
    }
    diagnostics
}

/// Run exhaustiveness and unreachable-arm analysis on a single [`TirModule`].
#[must_use]
pub fn analyze_module(
    module: &TirModule,
    tys: &TyInterner,
    interner: &Interner,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut tys_clone = tys.clone();
    analyze_module_with_tys(module, &mut tys_clone, interner, &mut diagnostics);
    diagnostics
}

fn analyze_module_with_tys(
    module: &TirModule,
    tys: &mut TyInterner,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut scopes = fx_index_set();
    scopes.insert(ScopeOwner::File(module.file));
    let mut analyzer = Analyzer {
        tys,
        interner,
        transparent_scopes: scopes,
        diagnostics,
    };
    analyzer.walk_items(&module.items);
    for f in &module.comptime_fns {
        analyzer.walk_fn(f);
    }
}

struct Analyzer<'a> {
    tys: &'a mut TyInterner,
    interner: &'a Interner,
    transparent_scopes: FxIndexSet<ScopeOwner>,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl Analyzer<'_> {
    fn walk_fn(&mut self, f: &yuzu_ty::TirFn) {
        if f.transparent_scopes.is_empty() {
            self.walk_expr(&f.body);
        } else {
            let prev = std::mem::replace(
                &mut self.transparent_scopes,
                f.transparent_scopes.iter().copied().collect(),
            );
            self.walk_expr(&f.body);
            self.transparent_scopes = prev;
        }
    }

    fn walk_items(&mut self, items: &[TirItem]) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    self.transparent_scopes
                        .insert(ScopeOwner::InlineMod(m.def_id));
                    self.walk_items(&m.items);
                    self.transparent_scopes
                        .shift_remove(&ScopeOwner::InlineMod(m.def_id));
                }
                TirItem::Const(c) => self.walk_expr(&c.value),
                TirItem::Fn(f) => self.walk_fn(f),
                TirItem::ExternBlock(_) => {}
            }
        }
    }

    fn walk_expr(&mut self, expr: &TirExpr) {
        match &expr.kind {
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.walk_expr(p);
                }
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.walk_expr(s);
                }
                for (_, v) in fields {
                    self.walk_expr(v);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.walk_expr(x);
                }
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => self.walk_expr(inner),
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.walk_expr(lhs);
                self.walk_expr(rhs);
            }
            TirExprKind::Field { base, .. } => self.walk_expr(base),
            TirExprKind::Call { callee, args, .. } => {
                self.walk_expr(callee);
                for a in args {
                    self.walk_expr(a);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.walk_stmt(s);
                }
                if let Some(t) = tail {
                    self.walk_expr(t);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.walk_expr(cond);
                self.walk_expr(then_branch);
                if let Some(e) = else_branch {
                    self.walk_expr(e);
                }
            }
            TirExprKind::Match {
                scrutinee,
                scrutinee_ty,
                arms,
            } => {
                self.walk_expr(scrutinee);
                self.check_match(*scrutinee_ty, arms, expr.span, true);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.walk_expr(g);
                    }
                    self.walk_expr(&arm.body);
                }
            }
            TirExprKind::Try {
                body,
                scrutinee_ty,
                arms,
                ..
            } => {
                self.walk_expr(body);
                // Partial catch is valid in `try ... catch`, so only check unreachable arms (W0410)
                self.check_match(*scrutinee_ty, arms, expr.span, false);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.walk_expr(g);
                    }
                    self.walk_expr(&arm.body);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                self.walk_expr(env);
                self.walk_expr(body);
            }
            TirExprKind::Closure { body, .. } => self.walk_expr(body),
            TirExprKind::Literal(_)
            | TirExprKind::Local(_)
            | TirExprKind::DefRef(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => {}
        }
    }

    fn walk_stmt(&mut self, stmt: &TirStmt) {
        match stmt {
            TirStmt::Let { value, .. }
            | TirStmt::Assign { value, .. }
            | TirStmt::Expr(value)
            | TirStmt::Throw(value) => {
                self.walk_expr(value);
            }
            TirStmt::For { iter, body, .. } => {
                self.walk_expr(iter);
                self.walk_expr(body);
            }
            TirStmt::While { cond, body } => {
                self.walk_expr(cond);
                self.walk_expr(body);
            }
            TirStmt::Return(e) => {
                if let Some(expr) = e {
                    self.walk_expr(expr);
                }
            }
            TirStmt::Break | TirStmt::Continue => {}
        }
    }

    fn check_match(
        &mut self,
        scrutinee_ty: TyId,
        arms: &[TirMatchArm],
        span: Span,
        require_exhaustive: bool,
    ) {
        let head = self.tys.expand_head(scrutinee_ty, &self.transparent_scopes);
        if matches!(self.tys.get(head), TyKind::Error) {
            return;
        }
        if !require_exhaustive && matches!(self.tys.get(head), TyKind::Never) {
            return;
        }

        let mut covered_matrix: Vec<Vec<Pat>> = Vec::new();
        let col_tys = vec![scrutinee_ty];

        for arm in arms {
            let pat = lower_tir_pat(&arm.pat);
            let row = vec![pat.clone()];

            // Check usefulness against all prior UNGUARDED rows
            if !self.is_useful(&covered_matrix, &row, &col_tys) {
                self.diagnostics.push(
                    Diagnostic::warning(
                        ErrorCode::W0410,
                        if require_exhaustive {
                            "unreachable match arm"
                        } else {
                            "unreachable catch arm"
                        },
                    )
                    .with_primary_label(arm.span, "this arm will never be reached"),
                );
            }

            // Only unguarded arms guarantee coverage for subsequent arms and exhaustiveness
            if arm.guard.is_none() {
                for expanded in expand_or_pat(&pat) {
                    covered_matrix.push(vec![expanded]);
                }
            }
        }

        if !require_exhaustive {
            return;
        }

        // Check overall exhaustiveness by searching for a witness matching `_` not in `covered_matrix`
        if let Some(witnesses) = self.find_witness(&covered_matrix, &[Pat::Wild], &col_tys) {
            let missing = witnesses
                .first()
                .map(|w| w.display(self.interner))
                .unwrap_or_else(|| "_".to_owned());
            self.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0410,
                    format!("non-exhaustive match expression: missing pattern `{missing}`"),
                )
                .with_primary_label(span, format!("pattern `{missing}` not covered")),
            );
        }
    }

    fn is_useful(&mut self, matrix: &[Vec<Pat>], row: &[Pat], col_tys: &[TyId]) -> bool {
        self.find_witness(matrix, row, col_tys).is_some()
    }

    /// Maranget usefulness with concrete witness construction.
    /// Returns `Some(witness_row)` if `row` matches at least one value not matched by `matrix`.
    fn find_witness(
        &mut self,
        matrix: &[Vec<Pat>],
        row: &[Pat],
        col_tys: &[TyId],
    ) -> Option<Vec<Witness>> {
        if row.is_empty() {
            return if matrix.is_empty() {
                Some(Vec::new())
            } else {
                None
            };
        }

        // Expand OR pattern in the query row
        if let Pat::Or(alts) = &row[0] {
            for alt in alts {
                let mut sub_row = row.to_vec();
                sub_row[0] = alt.clone();
                if let Some(w) = self.find_witness(matrix, &sub_row, col_tys) {
                    return Some(w);
                }
            }
            return None;
        }

        let col_ty = self.tys.expand_head(col_tys[0], &self.transparent_scopes);
        let rest_tys = &col_tys[1..];

        match self.tys.get(col_ty).clone() {
            TyKind::Never => {
                // Uninhabited type has 0 values -> no witness exists (trivially exhaustive!)
                None
            }
            TyKind::Error => None,
            TyKind::Unit => {
                let spec_m = specialize_unit(matrix);
                let spec_r = specialize_row_unit(row)?;
                let mut w = self.find_witness(&spec_m, &spec_r, rest_tys)?;
                w.insert(0, Witness::Unit);
                Some(w)
            }
            TyKind::Bool => match &row[0] {
                Pat::Bool(b) => {
                    let spec_m = specialize_bool(matrix, *b);
                    let spec_r = &row[1..];
                    let mut w = self.find_witness(&spec_m, spec_r, rest_tys)?;
                    w.insert(0, Witness::Bool(*b));
                    Some(w)
                }
                Pat::Wild => {
                    for b in [true, false] {
                        let spec_m = specialize_bool(matrix, b);
                        if let Some(mut w) = self.find_witness(&spec_m, &row[1..], rest_tys) {
                            w.insert(0, Witness::Bool(b));
                            return Some(w);
                        }
                    }
                    None
                }
                _ => None,
            },
            TyKind::Tuple(elem_tys) => {
                if !self.is_inhabited_root(col_tys[0]) {
                    return None;
                }
                let arity = elem_tys.len();
                let mut new_tys = elem_tys;
                new_tys.extend_from_slice(rest_tys);
                let spec_m = specialize_tuple(matrix, arity);
                let spec_r = specialize_row_tuple(row, arity)?;
                let mut w = self.find_witness(&spec_m, &spec_r, &new_tys)?;
                let tuple_w: Vec<Witness> = w.drain(0..arity).collect();
                w.insert(0, Witness::Tuple(tuple_w));
                Some(w)
            }
            TyKind::Record(rec_row) => {
                if !self.is_inhabited_root(col_tys[0]) {
                    return None;
                }
                // Collect ordered field keys mentioned in matrix or query row
                let mut field_keys = fx_index_set();
                collect_record_fields_in_col(matrix, &mut field_keys);
                if let Pat::Record(fs) = &row[0] {
                    for (k, _) in fs {
                        field_keys.insert(*k);
                    }
                }
                let keys: Vec<Symbol> = field_keys.into_iter().collect();
                let mut new_tys: Vec<TyId> = keys
                    .iter()
                    .map(|k| rec_row.fields.get(k).copied().unwrap_or(self.tys.error))
                    .collect();
                new_tys.extend_from_slice(rest_tys);

                let spec_m = specialize_record(matrix, &keys);
                let spec_r = specialize_row_record(row, &keys)?;
                let mut w = self.find_witness(&spec_m, &spec_r, &new_tys)?;
                let field_ws: Vec<(Symbol, Witness)> =
                    keys.iter().copied().zip(w.drain(0..keys.len())).collect();
                w.insert(0, Witness::Record(field_ws));
                Some(w)
            }
            TyKind::Variant(vrow) => {
                match &row[0] {
                    Pat::Variant { tag, payload } => {
                        let case_pty = vrow.cases.get(tag).copied().flatten();
                        let mut new_tys = Vec::new();
                        if let Some(pty) = case_pty {
                            new_tys.push(pty);
                        }
                        new_tys.extend_from_slice(rest_tys);

                        let spec_m = specialize_variant(matrix, *tag, case_pty.is_some());
                        let mut spec_r = Vec::new();
                        if case_pty.is_some() {
                            spec_r.push(payload.as_deref().cloned().unwrap_or(Pat::Wild));
                        }
                        spec_r.extend_from_slice(&row[1..]);
                        let mut w = self.find_witness(&spec_m, &spec_r, &new_tys)?;
                        let pw = if case_pty.is_some() {
                            Some(Box::new(w.remove(0)))
                        } else {
                            None
                        };
                        w.insert(
                            0,
                            Witness::Variant {
                                tag: *tag,
                                payload: pw,
                            },
                        );
                        Some(w)
                    }
                    Pat::Wild => {
                        // When column 0 of `matrix` contains no explicit variant constructors
                        // (it is either empty or all wildcards), expanding `vrow.cases` on a
                        // recursive variant like `type Nat = [#Succ(Nat) | #Zero]` or
                        // `type List = Option<(Int, List)>` would diverge indefinitely.
                        // Instead, check inhabitedness via least-fixed-point induction and
                        // delegate directly to `default_matrix`!
                        if !col0_has_variant_constructors(matrix) {
                            if !self.is_inhabited_root(col_tys[0]) {
                                return None;
                            }
                            let def_m = default_matrix(matrix);
                            let mut w = self.find_witness(&def_m, &row[1..], rest_tys)?;
                            let col_w = if matrix.is_empty() {
                                self.shallow_variant_witness(&vrow)
                            } else {
                                Witness::Wild
                            };
                            w.insert(0, col_w);
                            return Some(w);
                        }

                        // Test every known case in the variant row
                        for (&tag, &case_pty) in &vrow.cases {
                            let mut new_tys = Vec::new();
                            if let Some(pty) = case_pty {
                                new_tys.push(pty);
                            }
                            new_tys.extend_from_slice(rest_tys);

                            let spec_m = specialize_variant(matrix, tag, case_pty.is_some());
                            let mut spec_r = Vec::new();
                            if case_pty.is_some() {
                                spec_r.push(Pat::Wild);
                            }
                            spec_r.extend_from_slice(&row[1..]);
                            if let Some(mut w) = self.find_witness(&spec_m, &spec_r, &new_tys) {
                                let pw = if case_pty.is_some() {
                                    Some(Box::new(w.remove(0)))
                                } else {
                                    None
                                };
                                w.insert(0, Witness::Variant { tag, payload: pw });
                                return Some(w);
                            }
                        }

                        // If the variant row is open (`..Rest` / `..?r`), unseen tags remain possible!
                        if vrow.tail != RowTail::Closed {
                            let def_m = default_matrix(matrix);
                            if let Some(mut w) = self.find_witness(&def_m, &row[1..], rest_tys) {
                                w.insert(0, Witness::OpenTail);
                                return Some(w);
                            }
                        }
                        None
                    }
                    _ => None,
                }
            }
            // Infinite / opaque domains (Int, Float, BigInt, String, Opaque outside defining mod, etc.)
            _ => match &row[0] {
                Pat::Lit(lit) => {
                    let spec_m = specialize_lit(matrix, lit);
                    let mut w = self.find_witness(&spec_m, &row[1..], rest_tys)?;
                    w.insert(0, Witness::Lit(lit.clone()));
                    Some(w)
                }
                Pat::Wild => {
                    // Since the domain is infinite, there always exists some uncovered value not
                    // explicitly named in column 0 -> check default matrix!
                    let def_m = default_matrix(matrix);
                    let mut w = self.find_witness(&def_m, &row[1..], rest_tys)?;
                    w.insert(0, Witness::Wild);
                    Some(w)
                }
                _ => {
                    let def_m = default_matrix(matrix);
                    let mut w = self.find_witness(&def_m, &row[1..], rest_tys)?;
                    w.insert(0, Witness::Wild);
                    Some(w)
                }
            },
        }
    }

    /// Least-fixed-point inhabitedness check respecting `self.transparent_scopes`.
    /// Returns `false` for `Never`, `Error`, empty closed variants, and purely cyclic
    /// recursive types with no inhabited base case (e.g. `type Empty = [#Wrap(Empty)]`).
    fn is_inhabited_root(&mut self, ty: TyId) -> bool {
        let mut visiting = fx_index_set();
        self.is_inhabited(ty, &mut visiting, 0)
    }

    fn is_inhabited(&mut self, ty: TyId, visiting: &mut FxIndexSet<CanonTy>, depth: u32) -> bool {
        if depth >= 64 {
            return true;
        }
        // Structural `Arena<TyKind>` nodes are acyclic — cycles can ONLY pass through
        // `TyKind::Alias` or transparent `TyKind::Opaque` definitions. Only track cycle keys
        // at those named indirections (and never treat a `DepthCap`-truncated key as a cycle)
        // so deeply nested non-recursive types (depth >= 9) never falsely report uninhabited!
        match self.tys.get(ty).clone() {
            TyKind::Alias { def_id, args } => {
                let Some(info) = self.tys.alias_defs.get(&def_id).cloned() else {
                    return true;
                };
                let key = self.tys.canonical_key(ty, 16);
                let track_cycle = !canon_ty_has_depth_cap(&key);
                if track_cycle && !visiting.insert(key.clone()) {
                    return false;
                }
                let expanded = self.tys.substitute(info.target, &info.type_params, &args);
                let res = self.is_inhabited(expanded, visiting, depth + 1);
                if track_cycle {
                    visiting.shift_remove(&key);
                }
                res
            }
            TyKind::Opaque { def_id, args } => {
                let Some(info) = self.tys.opaque_defs.get(&def_id).cloned() else {
                    return true;
                };
                if !self.transparent_scopes.contains(&info.owner) {
                    return true;
                }
                let key = self.tys.canonical_key(ty, 16);
                let track_cycle = !canon_ty_has_depth_cap(&key);
                if track_cycle && !visiting.insert(key.clone()) {
                    return false;
                }
                let expanded = self
                    .tys
                    .substitute(info.underlying, &info.type_params, &args);
                let res = self.is_inhabited(expanded, visiting, depth + 1);
                if track_cycle {
                    visiting.shift_remove(&key);
                }
                res
            }
            TyKind::Never | TyKind::Error => false,
            TyKind::Tuple(elems) => elems
                .into_iter()
                .all(|e| self.is_inhabited(e, visiting, depth + 1)),
            TyKind::Record(rec_row) => rec_row
                .fields
                .values()
                .all(|&f| self.is_inhabited(f, visiting, depth + 1)),
            TyKind::Variant(vrow) => {
                if vrow.tail != RowTail::Closed {
                    true
                } else {
                    vrow.cases.values().any(|opt_pty| match opt_pty {
                        None => true,
                        Some(pty) => self.is_inhabited(*pty, visiting, depth + 1),
                    })
                }
            }
            _ => true,
        }
    }

    /// Build a shallow, non-recursive witness for an empty-matrix variant column.
    fn shallow_variant_witness(&mut self, vrow: &VariantRow) -> Witness {
        // Prefer a payload-less base case if one exists, otherwise the first inhabited case
        // with a shallow `_` payload witness so recursive variants never recurse here.
        for (&tag, &case_pty) in &vrow.cases {
            if case_pty.is_none() {
                return Witness::Variant { tag, payload: None };
            }
        }
        for (&tag, &case_pty) in &vrow.cases {
            if let Some(pty) = case_pty
                && self.is_inhabited_root(pty)
            {
                return Witness::Variant {
                    tag,
                    payload: Some(Box::new(Witness::Wild)),
                };
            }
        }
        if vrow.tail != RowTail::Closed {
            Witness::OpenTail
        } else {
            Witness::Wild
        }
    }
}

fn col0_has_variant_constructors(matrix: &[Vec<Pat>]) -> bool {
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            if matches!(p0, Pat::Variant { .. }) {
                return true;
            }
        }
    }
    false
}

fn canon_arg_has_depth_cap(arg: &CanonArg) -> bool {
    match arg {
        CanonArg::Type(t) => canon_ty_has_depth_cap(t),
        CanonArg::RecordRow(fs, _) => fs.iter().any(|(_, t)| canon_ty_has_depth_cap(t)),
        CanonArg::VariantRow(cs, _) => cs
            .iter()
            .any(|(_, opt_t)| opt_t.as_ref().is_some_and(canon_ty_has_depth_cap)),
        CanonArg::RowTail(_) => false,
    }
}

fn canon_record_row_has_depth_cap(r: &CanonRecordRow) -> bool {
    r.0.iter().any(|(_, t)| canon_ty_has_depth_cap(t))
}

fn canon_variant_row_has_depth_cap(v: &CanonVariantRow) -> bool {
    v.0.iter()
        .any(|(_, opt_t)| opt_t.as_ref().is_some_and(canon_ty_has_depth_cap))
}

fn canon_ty_has_depth_cap(ct: &CanonTy) -> bool {
    match ct {
        CanonTy::DepthCap => true,
        CanonTy::Tuple(xs) => xs.iter().any(canon_ty_has_depth_cap),
        CanonTy::Array(e) => canon_ty_has_depth_cap(e),
        CanonTy::Dict(k, v) | CanonTy::Task(k, v) => {
            canon_ty_has_depth_cap(k) || canon_ty_has_depth_cap(v)
        }
        CanonTy::Record(fs, _) => fs.iter().any(|(_, t)| canon_ty_has_depth_cap(t)),
        CanonTy::Variant(cs, _) => cs
            .iter()
            .any(|(_, opt_t)| opt_t.as_ref().is_some_and(canon_ty_has_depth_cap)),
        CanonTy::Fn(_, ps, ret, ask, throw, _, _) => {
            ps.iter().any(canon_ty_has_depth_cap)
                || canon_ty_has_depth_cap(ret)
                || ask.as_ref().is_some_and(canon_record_row_has_depth_cap)
                || throw.as_ref().is_some_and(canon_variant_row_has_depth_cap)
        }
        CanonTy::Opaque(_, args) | CanonTy::Extern(_, args) | CanonTy::Alias(_, args) => {
            args.iter().any(canon_arg_has_depth_cap)
        }
        CanonTy::Unit
        | CanonTy::Never
        | CanonTy::Bool
        | CanonTy::Int
        | CanonTy::Float
        | CanonTy::BigInt
        | CanonTy::String
        | CanonTy::Unknown
        | CanonTy::Param(_)
        | CanonTy::Infer(_)
        | CanonTy::Error => false,
    }
}

/// Simplified pattern representation for Maranget matrix operations.
#[derive(Clone, Debug)]
enum Pat {
    Wild,
    Unit,
    Bool(bool),
    Lit(LitKey),
    Variant {
        tag: Symbol,
        payload: Option<Box<Pat>>,
    },
    Tuple(Vec<Pat>),
    Record(Vec<(Symbol, Pat)>),
    Or(Vec<Pat>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum LitKey {
    Int(i64),
    FloatBits(u64),
    BigInt(String),
    String(String),
}

fn lower_tir_pat(pat: &TirPat) -> Pat {
    match pat {
        TirPat::Wildcard | TirPat::Ident(_, _) => Pat::Wild,
        TirPat::Literal(lit) => match lit {
            Literal::Unit => Pat::Unit,
            Literal::Bool(b) => Pat::Bool(*b),
            Literal::Int(n) => Pat::Lit(LitKey::Int(*n)),
            Literal::Float(f) => {
                // JS `===` treats `-0.0 === 0.0` as `true`; canonicalize `-0.0` to `+0.0`
                let bits = if *f == 0.0 {
                    0.0_f64.to_bits()
                } else {
                    f.to_bits()
                };
                Pat::Lit(LitKey::FloatBits(bits))
            }
            Literal::BigInt(s) => Pat::Lit(LitKey::BigInt(s.clone())),
            Literal::String(s) => Pat::Lit(LitKey::String(s.clone())),
        },
        TirPat::Variant { tag, payload } => Pat::Variant {
            tag: *tag,
            payload: payload.as_deref().map(|p| Box::new(lower_tir_pat(p))),
        },
        TirPat::Tuple(elems) => Pat::Tuple(elems.iter().map(lower_tir_pat).collect()),
        TirPat::Record { fields, .. } => {
            Pat::Record(fields.iter().map(|(k, p)| (*k, lower_tir_pat(p))).collect())
        }
        TirPat::Or(alts) => Pat::Or(alts.iter().map(lower_tir_pat).collect()),
    }
}

fn expand_or_pat(pat: &Pat) -> Vec<Pat> {
    match pat {
        Pat::Or(alts) => alts.iter().flat_map(expand_or_pat).collect(),
        other => vec![other.clone()],
    }
}

#[derive(Clone, Debug)]
enum Witness {
    Wild,
    OpenTail,
    Unit,
    Bool(bool),
    Lit(LitKey),
    Variant {
        tag: Symbol,
        payload: Option<Box<Witness>>,
    },
    Tuple(Vec<Witness>),
    Record(Vec<(Symbol, Witness)>),
}

impl Witness {
    fn display(&self, interner: &Interner) -> String {
        match self {
            Self::Wild => "_".to_owned(),
            Self::OpenTail => "_ (open variant tail)".to_owned(),
            Self::Unit => "()".to_owned(),
            Self::Bool(b) => b.to_string(),
            Self::Lit(LitKey::Int(n)) => n.to_string(),
            Self::Lit(LitKey::FloatBits(b)) => f64::from_bits(*b).to_string(),
            Self::Lit(LitKey::BigInt(s)) => format!("{s}n"),
            Self::Lit(LitKey::String(s)) => format!("{s:?}"),
            Self::Variant { tag, payload } => match payload {
                Some(p) => format!("#{}({})", interner.resolve(*tag), p.display(interner)),
                None => format!("#{}", interner.resolve(*tag)),
            },
            Self::Tuple(elems) => {
                let ps: Vec<String> = elems.iter().map(|e| e.display(interner)).collect();
                format!("({})", ps.join(", "))
            }
            Self::Record(fields) => {
                if fields.is_empty() {
                    "{ .. }".to_owned()
                } else {
                    let ps: Vec<String> = fields
                        .iter()
                        .map(|(k, w)| format!("{}: {}", interner.resolve(*k), w.display(interner)))
                        .collect();
                    format!("{{ {}, .. }}", ps.join(", "))
                }
            }
        }
    }
}

fn default_matrix(matrix: &[Vec<Pat>]) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            if matches!(p0, Pat::Wild) {
                out.push(row[1..].to_vec());
            }
        }
    }
    out
}

fn specialize_unit(matrix: &[Vec<Pat>]) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            if matches!(p0, Pat::Wild | Pat::Unit) {
                out.push(row[1..].to_vec());
            }
        }
    }
    out
}

fn specialize_row_unit(row: &[Pat]) -> Option<Vec<Pat>> {
    match &row[0] {
        Pat::Wild | Pat::Unit => Some(row[1..].to_vec()),
        _ => None,
    }
}

fn specialize_bool(matrix: &[Vec<Pat>], target: bool) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            match p0 {
                Pat::Bool(b) if b == target => out.push(row[1..].to_vec()),
                Pat::Wild => out.push(row[1..].to_vec()),
                _ => {}
            }
        }
    }
    out
}

fn specialize_lit(matrix: &[Vec<Pat>], target: &LitKey) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            match &p0 {
                Pat::Lit(l) if l == target => out.push(row[1..].to_vec()),
                Pat::Wild => out.push(row[1..].to_vec()),
                _ => {}
            }
        }
    }
    out
}

fn specialize_tuple(matrix: &[Vec<Pat>], arity: usize) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            match p0 {
                Pat::Tuple(mut elems) if elems.len() == arity => {
                    elems.extend_from_slice(&row[1..]);
                    out.push(elems);
                }
                Pat::Wild => {
                    let mut expanded = vec![Pat::Wild; arity];
                    expanded.extend_from_slice(&row[1..]);
                    out.push(expanded);
                }
                _ => {}
            }
        }
    }
    out
}

fn specialize_row_tuple(row: &[Pat], arity: usize) -> Option<Vec<Pat>> {
    match &row[0] {
        Pat::Tuple(elems) if elems.len() == arity => {
            let mut out = elems.clone();
            out.extend_from_slice(&row[1..]);
            Some(out)
        }
        Pat::Wild => {
            let mut out = vec![Pat::Wild; arity];
            out.extend_from_slice(&row[1..]);
            Some(out)
        }
        _ => None,
    }
}

fn collect_record_fields_in_col(matrix: &[Vec<Pat>], out: &mut FxIndexSet<Symbol>) {
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            if let Pat::Record(fs) = p0 {
                for (k, _) in fs {
                    out.insert(k);
                }
            }
        }
    }
}

fn specialize_record(matrix: &[Vec<Pat>], keys: &[Symbol]) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            match p0 {
                Pat::Record(fs) => {
                    let mut expanded = Vec::with_capacity(keys.len() + row.len() - 1);
                    for k in keys {
                        let sub = fs
                            .iter()
                            .find(|(fk, _)| fk == k)
                            .map(|(_, p)| p.clone())
                            .unwrap_or(Pat::Wild);
                        expanded.push(sub);
                    }
                    expanded.extend_from_slice(&row[1..]);
                    out.push(expanded);
                }
                Pat::Wild => {
                    let mut expanded = vec![Pat::Wild; keys.len()];
                    expanded.extend_from_slice(&row[1..]);
                    out.push(expanded);
                }
                _ => {}
            }
        }
    }
    out
}

fn specialize_row_record(row: &[Pat], keys: &[Symbol]) -> Option<Vec<Pat>> {
    match &row[0] {
        Pat::Record(fs) => {
            let mut expanded = Vec::with_capacity(keys.len() + row.len() - 1);
            for k in keys {
                let sub = fs
                    .iter()
                    .find(|(fk, _)| fk == k)
                    .map(|(_, p)| p.clone())
                    .unwrap_or(Pat::Wild);
                expanded.push(sub);
            }
            expanded.extend_from_slice(&row[1..]);
            Some(expanded)
        }
        Pat::Wild => {
            let mut expanded = vec![Pat::Wild; keys.len()];
            expanded.extend_from_slice(&row[1..]);
            Some(expanded)
        }
        _ => None,
    }
}

fn specialize_variant(matrix: &[Vec<Pat>], tag: Symbol, has_payload: bool) -> Vec<Vec<Pat>> {
    let mut out = Vec::new();
    for row in matrix {
        for p0 in expand_or_pat(&row[0]) {
            match p0 {
                Pat::Variant { tag: t, payload } if t == tag => {
                    let mut expanded = Vec::with_capacity(row.len());
                    if has_payload {
                        expanded.push(payload.map(|b| *b).unwrap_or(Pat::Wild));
                    }
                    expanded.extend_from_slice(&row[1..]);
                    out.push(expanded);
                }
                Pat::Wild => {
                    let mut expanded = Vec::with_capacity(row.len());
                    if has_payload {
                        expanded.push(Pat::Wild);
                    }
                    expanded.extend_from_slice(&row[1..]);
                    out.push(expanded);
                }
                _ => {}
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner};
    use yuzu_hir::lower_file;
    use yuzu_resolve::resolve_module;
    use yuzu_syntax::parse;
    use yuzu_ty::check_module;

    use super::*;

    #[test]
    fn detects_missing_variant_case_and_unreachable_arm() {
        let mut interner = Interner::new();
        let src = r#"
pub fn missing(x: Option<Int>) -> Int {
  match x {
    #Some(v) => v,
  }
}

pub fn unreachable(x: Option<Int>) -> Int {
  match x {
    #Some(v) => v,
    #None    => 0,
    _        => 1,
  }
}

pub fn guardedNonExhaustive(x: Option<Int>) -> Int {
  match x {
    #Some(v) if v > 0 => v,
    #None             => 0,
  }
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &mut interner);
        let checked = check_module(&lowered.hir, &resolved, &mut interner);
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);

        let diags = analyze_module(&checked.tir, &checked.tys, &interner);
        let e0410_count = diags.iter().filter(|d| d.code == ErrorCode::E0410).count();
        let w0410_count = diags.iter().filter(|d| d.code == ErrorCode::W0410).count();
        assert_eq!(e0410_count, 2, "{diags:?}");
        assert_eq!(w0410_count, 1, "{diags:?}");
    }
}
