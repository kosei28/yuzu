//! Luc Maranget pattern-matrix usefulness algorithm for Yuzu `match` exhaustiveness (`E0410`)
//! and unreachable arm detection (`W0410`).

use yuzu_base::{FxIndexSet, Interner, Span, Symbol, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::Literal;
use yuzu_ty::{
    RowTail, ScopeOwner, TirExpr, TirExprKind, TirFn, TirItem, TirMatchArm, TirModule, TirPat,
    TirProject, TirVisitor, TyId, TyInterner, TyKind, VariantRow, canonicalize_bigint_str,
    walk_expr, walk_item,
};

use crate::inhabited::is_inhabited;

/// Canonical literal key shared by exhaustiveness checking and decision-tree lowering.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LitKey {
    Unit,
    Bool(bool),
    Int(i64),
    FloatBits(u64),
    BigInt(String),
    String(String),
}

impl LitKey {
    pub(crate) fn from_literal(lit: &Literal) -> Self {
        match lit {
            Literal::Unit => Self::Unit,
            Literal::Bool(b) => Self::Bool(*b),
            Literal::Int(n) => Self::Int(*n),
            // JS `===` treats `-0.0 === 0.0` as `true`; canonicalize `-0.0` to `+0.0`.
            Literal::Float(f) => {
                let bits = if *f == 0.0 {
                    0.0_f64.to_bits()
                } else {
                    f.to_bits()
                };
                Self::FloatBits(bits)
            }
            Literal::BigInt(s) => Self::BigInt(canonicalize_bigint_str(s)),
            Literal::String(s) => Self::String(s.clone()),
        }
    }
}

/// Run exhaustiveness and unreachable-arm analysis across all modules in a [`TirProject`].
pub(crate) fn analyze_project_exhaustiveness(
    project: &mut TirProject,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for &file_id in &project.order {
        if let Some(module) = project.modules.get(&file_id) {
            analyze_module_exhaustiveness(module, &mut project.tys, interner, diagnostics);
        }
    }
}

/// Run exhaustiveness and unreachable-arm analysis on a single [`TirModule`].
pub(crate) fn analyze_module_exhaustiveness(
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
    for item in &module.items {
        analyzer.visit_item(item);
    }
    for stmt in &module.top_level_stmts {
        analyzer.visit_stmt(stmt);
    }
    for f in &module.comptime_fns {
        analyzer.visit_fn(f);
    }
}

struct Analyzer<'a> {
    tys: &'a mut TyInterner,
    interner: &'a Interner,
    transparent_scopes: FxIndexSet<ScopeOwner>,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl TirVisitor for Analyzer<'_> {
    fn visit_item(&mut self, item: &TirItem) {
        if let TirItem::Mod(m) = item {
            let scope = ScopeOwner::InlineMod(m.def_id);
            let inserted = self.transparent_scopes.insert(scope);
            for child in &m.items {
                self.visit_item(child);
            }
            if inserted {
                self.transparent_scopes.shift_remove(&scope);
            }
        } else {
            walk_item(self, item);
        }
    }

    fn visit_fn(&mut self, func: &TirFn) {
        if func.transparent_scopes.is_empty() {
            self.visit_expr(&func.body);
        } else {
            let prev = std::mem::replace(
                &mut self.transparent_scopes,
                func.transparent_scopes.iter().copied().collect(),
            );
            self.visit_expr(&func.body);
            self.transparent_scopes = prev;
        }
    }

    fn visit_expr(&mut self, expr: &TirExpr) {
        match &expr.kind {
            TirExprKind::Match {
                scrutinee_ty, arms, ..
            } => {
                self.check_match(*scrutinee_ty, arms, expr.span, true);
            }
            TirExprKind::Try {
                scrutinee_ty, arms, ..
            } => {
                // Partial catch is valid in `try ... catch`, so only check unreachable arms (W0410).
                self.check_match(*scrutinee_ty, arms, expr.span, false);
            }
            _ => {}
        }
        walk_expr(self, expr);
    }
}

impl Analyzer<'_> {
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
            // Variant-tag catch arms over a non-throwing `try` body already report `E0411` during
            // type checking; emit `W0410` on catch-all/non-variant arms that can never trigger.
            for arm in arms {
                if !tir_pat_contains_variant(&arm.pat) {
                    self.diagnostics.push(
                        Diagnostic::warning(ErrorCode::W0410, "unreachable catch arm")
                            .with_primary_label(arm.span, "this arm will never be reached"),
                    );
                }
            }
            return;
        }

        let mut covered_matrix: Vec<Vec<Pat>> = Vec::new();
        let col_tys = vec![scrutinee_ty];

        for arm in arms {
            let pat = lower_tir_pat(&arm.pat);
            let row = vec![pat.clone()];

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

            // Only unguarded arms guarantee coverage for subsequent arms and exhaustiveness.
            if arm.guard.is_none() {
                for expanded in expand_or_pat(&pat) {
                    covered_matrix.push(vec![expanded]);
                }
            }
        }

        if !require_exhaustive {
            return;
        }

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

    fn find_witness(
        &mut self,
        matrix: &[Vec<Pat>],
        row: &[Pat],
        col_tys: &[TyId],
    ) -> Option<Vec<Witness>> {
        if row.is_empty() {
            return matrix.is_empty().then(Vec::new);
        }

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
            TyKind::Never | TyKind::Error => None,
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
                    let mut w = self.find_witness(&spec_m, &row[1..], rest_tys)?;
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
                if !is_inhabited(self.tys, &self.transparent_scopes, col_tys[0]) {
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
                if !is_inhabited(self.tys, &self.transparent_scopes, col_tys[0]) {
                    return None;
                }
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
            TyKind::Variant(vrow) => match &row[0] {
                Pat::Variant { tag, payload } => {
                    if vrow.tail == RowTail::Closed && !vrow.cases.contains_key(tag) {
                        return None;
                    }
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
                    // When column 0 has no explicit variant constructors, avoid unrolling recursive
                    // variants by checking inhabitedness and delegating to `default_matrix`.
                    if !col0_has_variant_constructors(matrix) {
                        if !is_inhabited(self.tys, &self.transparent_scopes, col_tys[0]) {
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
            },
            _ => match &row[0] {
                Pat::Lit(lit) => {
                    let spec_m = specialize_lit(matrix, lit);
                    let mut w = self.find_witness(&spec_m, &row[1..], rest_tys)?;
                    w.insert(0, Witness::Lit(lit.clone()));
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

    fn shallow_variant_witness(&mut self, vrow: &VariantRow) -> Witness {
        for (&tag, &case_pty) in &vrow.cases {
            if case_pty.is_none() {
                return Witness::Variant { tag, payload: None };
            }
        }
        for (&tag, &case_pty) in &vrow.cases {
            if let Some(pty) = case_pty
                && is_inhabited(self.tys, &self.transparent_scopes, pty)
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
    matrix
        .iter()
        .flat_map(|row| expand_or_pat(&row[0]))
        .any(|p0| matches!(p0, Pat::Variant { .. }))
}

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

fn lower_tir_pat(pat: &TirPat) -> Pat {
    match pat {
        TirPat::Wildcard | TirPat::Ident(_, _) => Pat::Wild,
        TirPat::Literal(lit) => match LitKey::from_literal(lit) {
            LitKey::Unit => Pat::Unit,
            LitKey::Bool(b) => Pat::Bool(b),
            other => Pat::Lit(other),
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

fn tir_pat_contains_variant(pat: &TirPat) -> bool {
    match pat {
        TirPat::Variant { .. } => true,
        TirPat::Or(alts) => alts.iter().any(tir_pat_contains_variant),
        TirPat::Tuple(elems) => elems.iter().any(tir_pat_contains_variant),
        TirPat::Record { fields, .. } => fields.iter().any(|(_, p)| tir_pat_contains_variant(p)),
        TirPat::Wildcard | TirPat::Literal(_) | TirPat::Ident(_, _) => false,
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
            Self::Lit(LitKey::Unit) => "()".to_owned(),
            Self::Lit(LitKey::Bool(b)) => b.to_string(),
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
        let resolved = resolve_module(&lowered.hir, &interner);
        let mut checked = check_module(&lowered.hir, &resolved, &mut interner);
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);

        let diags = crate::analyze_module(&checked.tir, &mut checked.tys, &interner);
        let e0410_count = diags.iter().filter(|d| d.code == ErrorCode::E0410).count();
        let w0410_count = diags.iter().filter(|d| d.code == ErrorCode::W0410).count();
        assert_eq!(e0410_count, 2, "{diags:?}");
        assert_eq!(w0410_count, 1, "{diags:?}");
    }

    #[test]
    fn reports_unreachable_never_catch_and_rejects_missing_closed_variant_tag() {
        let mut interner = Interner::new();
        let src = r#"
pub fn deadCatch() -> Int {
  try {
    42
  } catch _ {
    _ => 0,
  }
}
"#;
        let parsed = parse(FileId::new(0), src);
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        let resolved = resolve_module(&lowered.hir, &interner);
        let mut checked = check_module(&lowered.hir, &resolved, &mut interner);
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);

        let diags = crate::analyze_module(&checked.tir, &mut checked.tys, &interner);
        assert_eq!(
            diags.iter().filter(|d| d.code == ErrorCode::W0410).count(),
            1,
            "{diags:?}"
        );

        // Closed variant row `[#A | #B]` must never produce a witness for an absent tag `#Ghost`.
        let mut tys = yuzu_ty::TyInterner::new();
        let a_sym = interner.intern("A");
        let b_sym = interner.intern("B");
        let ghost_sym = interner.intern("Ghost");
        let mut cases = yuzu_base::fx_index_map();
        cases.insert(a_sym, None);
        cases.insert(b_sym, None);
        let closed_var = tys.alloc(TyKind::Variant(yuzu_ty::VariantRow::closed(cases)));
        let mut analyzer_diags = Vec::new();
        let mut analyzer = Analyzer {
            tys: &mut tys,
            interner: &interner,
            transparent_scopes: yuzu_base::fx_index_set(),
            diagnostics: &mut analyzer_diags,
        };
        let ghost_pat = Pat::Variant {
            tag: ghost_sym,
            payload: None,
        };
        assert!(
            analyzer
                .find_witness(&[], &[ghost_pat], &[closed_var])
                .is_none()
        );
    }
}
