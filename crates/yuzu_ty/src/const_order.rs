//! Eager module-level `const` dependency analysis for cycle detection (`E0501`) and
//! TDZ-free topological emission in `yuzu_js`.

use yuzu_base::{FxIndexMap, FxIndexSet, fx_index_map, fx_index_set};
use yuzu_resolve::{DefId, LocalId};

use crate::tir::{TirConst, TirExpr, TirExprKind, TirFn, TirItem, TirPat, TirStmt};

/// Result of analyzing eager module-level `const` initializer dependencies within a single file.
#[derive(Clone, Debug)]
pub struct ModuleConstOrder<'a> {
    /// All module-level and inline-`mod` `const` items in topological order `(tir_const, is_root)`
    /// such that every non-cyclic eager dependency is emitted before its dependents.
    pub ordered: Vec<(&'a TirConst, bool)>,
    /// All `const` items that participate in an eager initialization cycle (`C -> ... -> C`).
    pub cyclic_consts: Vec<&'a TirConst>,
}

/// Analyze all `const` items in `items` (including nested inline `mod`s) to compute a
/// deterministic topological initialization order and report any eager initialization cycles.
#[must_use]
pub fn analyze_module_consts(items: &[TirItem]) -> ModuleConstOrder<'_> {
    let mut consts: Vec<(&TirConst, bool)> = Vec::new();
    let mut fns_by_def: FxIndexMap<DefId, &TirFn> = fx_index_map();
    collect_consts_and_fns(items, true, &mut consts, &mut fns_by_def);
    if consts.is_empty() {
        return ModuleConstOrder {
            ordered: Vec::new(),
            cyclic_consts: Vec::new(),
        };
    }

    let mut const_index: FxIndexMap<DefId, usize> = fx_index_map();
    for (idx, &(c, _)) in consts.iter().enumerate() {
        const_index.insert(c.def_id, idx);
    }

    let mut deps: Vec<FxIndexSet<usize>> = Vec::with_capacity(consts.len());
    for &(c, _) in &consts {
        let mut walker = ConstDepWalker {
            consts: &consts,
            const_index: &const_index,
            fns_by_def: &fns_by_def,
            active_fns: fx_index_set(),
            active_called_consts: fx_index_set(),
            active_locals: fx_index_set(),
            local_inits: fx_index_map(),
            steps: 0,
            out: fx_index_set(),
        };
        walker.walk_expr(&c.value, false);
        deps.push(walker.out);
    }

    // Identify every const that can reach itself in the eager dependency graph.
    let mut cyclic_consts = Vec::new();
    for (start, &(c, _)) in consts.iter().enumerate() {
        if can_reach_self(start, &deps) {
            cyclic_consts.push(c);
        }
    }

    // Topological sort (post-order DFS with cycle guard).
    let mut ordered_indices = Vec::with_capacity(consts.len());
    let mut state = vec![0u8; consts.len()];
    for start in 0..consts.len() {
        topo_visit(start, &deps, &mut state, &mut ordered_indices);
    }
    let ordered = ordered_indices.into_iter().map(|i| consts[i]).collect();

    ModuleConstOrder {
        ordered,
        cyclic_consts,
    }
}

fn collect_consts_and_fns<'a>(
    items: &'a [TirItem],
    is_root: bool,
    consts: &mut Vec<(&'a TirConst, bool)>,
    fns_by_def: &mut FxIndexMap<DefId, &'a TirFn>,
) {
    for item in items {
        match item {
            TirItem::Const(c) => consts.push((c, is_root)),
            TirItem::Fn(f) => {
                fns_by_def.insert(f.def_id, f);
            }
            TirItem::Mod(m) => collect_consts_and_fns(&m.items, false, consts, fns_by_def),
            TirItem::ExternBlock(_) => {}
        }
    }
}

fn can_reach_self(start: usize, deps: &[FxIndexSet<usize>]) -> bool {
    let mut stack: Vec<usize> = deps[start].iter().copied().collect();
    let mut visited = fx_index_set();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if !visited.insert(cur) {
            continue;
        }
        for &next in &deps[cur] {
            stack.push(next);
        }
    }
    false
}

fn topo_visit(idx: usize, deps: &[FxIndexSet<usize>], state: &mut [u8], ordered: &mut Vec<usize>) {
    if state[idx] != 0 {
        return;
    }
    state[idx] = 1;
    for &dep_idx in &deps[idx] {
        if dep_idx != idx {
            topo_visit(dep_idx, deps, state, ordered);
        }
    }
    state[idx] = 2;
    ordered.push(idx);
}

const MAX_WALK_STEPS: u32 = 4096;

struct ConstDepWalker<'a> {
    consts: &'a [(&'a TirConst, bool)],
    const_index: &'a FxIndexMap<DefId, usize>,
    fns_by_def: &'a FxIndexMap<DefId, &'a TirFn>,
    active_fns: FxIndexSet<DefId>,
    active_called_consts: FxIndexSet<DefId>,
    active_locals: FxIndexSet<LocalId>,
    local_inits: FxIndexMap<LocalId, Vec<&'a TirExpr>>,
    steps: u32,
    out: FxIndexSet<usize>,
}

impl<'a> ConstDepWalker<'a> {
    fn walk_expr(&mut self, expr: &'a TirExpr, invoked: bool) {
        if self.steps >= MAX_WALK_STEPS {
            return;
        }
        self.steps += 1;

        match &expr.kind {
            TirExprKind::DefRef(did) => {
                if let Some(&cidx) = self.const_index.get(did) {
                    self.out.insert(cidx);
                    if invoked && self.active_called_consts.insert(*did) {
                        self.walk_expr(&self.consts[cidx].0.value, true);
                        self.active_called_consts.shift_remove(did);
                    }
                } else if invoked
                    && let Some(&f) = self.fns_by_def.get(did)
                    && self.active_fns.insert(*did)
                {
                    self.walk_expr(&f.body, false);
                    self.active_fns.shift_remove(did);
                }
            }
            TirExprKind::Local(lid) => {
                if invoked
                    && let Some(inits) = self.local_inits.get(lid).cloned()
                    && self.active_locals.insert(*lid)
                {
                    for init_expr in inits {
                        self.walk_expr(init_expr, true);
                    }
                    self.active_locals.shift_remove(lid);
                }
            }
            TirExprKind::Call { callee, args, .. } => {
                for a in args {
                    self.walk_expr(a, false);
                }
                let peeled = peel_effect_adapt(callee);
                match &peeled.kind {
                    TirExprKind::DefRef(did) if self.fns_by_def.contains_key(did) => {
                        let f = self.fns_by_def[did];
                        if self.active_fns.insert(*did) {
                            let saved = self.bind_call_params(&f.params, args);
                            self.walk_expr(&f.body, invoked);
                            self.restore_call_params(saved);
                            self.active_fns.shift_remove(did);
                        }
                    }
                    TirExprKind::Closure { params, body, .. } => {
                        let saved = self.bind_call_params(params, args);
                        self.walk_expr(body, invoked);
                        self.restore_call_params(saved);
                    }
                    _ => {
                        self.walk_expr(callee, true);
                    }
                }
            }
            TirExprKind::Closure { body, .. } => {
                if invoked {
                    self.walk_expr(body, false);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.walk_stmt(s, invoked);
                }
                if let Some(t) = tail {
                    self.walk_expr(t, invoked);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.walk_expr(cond, false);
                self.walk_expr(then_branch, invoked);
                if let Some(e) = else_branch {
                    self.walk_expr(e, invoked);
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.walk_expr(scrutinee, false);
                for a in arms {
                    if let Some(g) = &a.guard {
                        self.walk_expr(g, false);
                    }
                    self.walk_expr(&a.body, invoked);
                }
            }
            TirExprKind::Try { body, arms, .. } => {
                self.walk_expr(body, invoked);
                for a in arms {
                    if let Some(g) = &a.guard {
                        self.walk_expr(g, false);
                    }
                    self.walk_expr(&a.body, invoked);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                self.walk_expr(env, false);
                self.walk_expr(body, invoked);
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.walk_expr(s, false);
                }
                for (_, v) in fields {
                    self.walk_expr(v, false);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.walk_expr(x, false);
                }
            }
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.walk_expr(p, false);
                }
            }
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.walk_expr(lhs, false);
                self.walk_expr(rhs, false);
            }
            TirExprKind::EffectAdapt { inner, .. } => {
                self.walk_expr(inner, invoked);
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Field { base: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner) => {
                self.walk_expr(inner, false);
            }
            TirExprKind::Literal(_)
            | TirExprKind::StdBuiltin(_)
            | TirExprKind::PerformAsk
            | TirExprKind::Error => {}
        }
    }

    fn walk_stmt(&mut self, stmt: &'a TirStmt, return_invoked: bool) {
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                self.walk_expr(value, false);
                if let TirPat::Ident(lid, _) = pat {
                    self.local_inits.entry(*lid).or_default().push(value);
                }
            }
            TirStmt::Assign { target, value } => {
                self.walk_expr(value, false);
                self.local_inits.entry(*target).or_default().push(value);
            }
            TirStmt::Expr(value) | TirStmt::Throw(value) | TirStmt::Detach { body: value } => {
                self.walk_expr(value, false);
            }
            TirStmt::Return(Some(value)) => self.walk_expr(value, return_invoked),
            TirStmt::While { cond, body } => {
                self.walk_expr(cond, false);
                self.walk_expr(body, false);
            }
            TirStmt::For { iter, body, .. } => {
                self.walk_expr(iter, false);
                self.walk_expr(body, false);
            }
            TirStmt::Return(None) | TirStmt::Break | TirStmt::Continue => {}
        }
    }

    fn bind_call_params(
        &mut self,
        params: &[(LocalId, yuzu_base::Symbol, crate::ty::TyId)],
        args: &'a [TirExpr],
    ) -> Vec<(LocalId, Option<Vec<&'a TirExpr>>)> {
        let mut saved = Vec::with_capacity(params.len());
        for (&(lid, _, _), arg) in params.iter().zip(args) {
            let prev = self.local_inits.insert(lid, vec![arg]);
            saved.push((lid, prev));
        }
        saved
    }

    fn restore_call_params(&mut self, saved: Vec<(LocalId, Option<Vec<&'a TirExpr>>)>) {
        for (lid, prev) in saved {
            if let Some(v) = prev {
                self.local_inits.insert(lid, v);
            } else {
                self.local_inits.shift_remove(&lid);
            }
        }
    }
}

fn peel_effect_adapt(mut expr: &TirExpr) -> &TirExpr {
    while let TirExprKind::EffectAdapt { inner, .. } = &expr.kind {
        expr = inner;
    }
    expr
}
