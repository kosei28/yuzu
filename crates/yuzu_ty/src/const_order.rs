//! Sound conservative eager module-level `const` dependency analysis for cycle detection
//! (`E0501`) and TDZ-free topological emission in `yuzu_js`.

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
            visited_deep_fns: fx_index_set(),
            visited_deep_consts: fx_index_set(),
            visited_deep_locals: fx_index_set(),
            local_inits: fx_index_map(),
            active_provide_envs: Vec::new(),
            saw_call: false,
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

fn collect_pat_locals(pat: &TirPat, out: &mut Vec<LocalId>) {
    match pat {
        TirPat::Ident(lid, _) => out.push(*lid),
        TirPat::Variant {
            payload: Some(p), ..
        } => collect_pat_locals(p, out),
        TirPat::Tuple(elems) | TirPat::Or(elems) => {
            for e in elems {
                collect_pat_locals(e, out);
            }
        }
        TirPat::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pat_locals(p, out);
            }
        }
        TirPat::Wildcard | TirPat::Literal(_) | TirPat::Variant { payload: None, .. } => {}
    }
}

/// Linear-time conservative reachability walker for module-level `const` initializers.
///
/// Operates in two modes:
/// - `deep = false`: top-level value construction before any call. `Closure` bodies and plain
///   function references are not entered, allowing recursive `const` closures (`const F = (n) => ... F(n - 1)`)
///   and lazy closure containers (`const BOX = { f: () => Y }`).
/// - `deep = true` (sticky): entered on any `TirExprKind::Call` and never reset to `false`.
///   Walks callee, all arguments, reachable closures, containers, bound pattern locals, functions,
///   and referenced `const` initializers with permanent memoization sets (linear time, complete).
struct ConstDepWalker<'a> {
    consts: &'a [(&'a TirConst, bool)],
    const_index: &'a FxIndexMap<DefId, usize>,
    fns_by_def: &'a FxIndexMap<DefId, &'a TirFn>,
    visited_deep_fns: FxIndexSet<DefId>,
    visited_deep_consts: FxIndexSet<DefId>,
    visited_deep_locals: FxIndexSet<LocalId>,
    local_inits: FxIndexMap<LocalId, Vec<&'a TirExpr>>,
    active_provide_envs: Vec<&'a TirExpr>,
    saw_call: bool,
    out: FxIndexSet<usize>,
}

impl<'a> ConstDepWalker<'a> {
    fn record_local_init(&mut self, lid: LocalId, init: &'a TirExpr, deep: bool) {
        let entry = self.local_inits.entry(lid).or_default();
        entry.push(init);
        for &penv in &self.active_provide_envs {
            entry.push(penv);
        }
        if !deep && self.visited_deep_locals.contains(&lid) {
            self.walk_expr(init, true);
            let penvs = self.active_provide_envs.clone();
            for penv in penvs {
                self.walk_expr(penv, true);
            }
        }
    }

    fn bind_pat(&mut self, pat: &TirPat, init: &'a TirExpr, deep: bool) {
        let mut lids = Vec::new();
        collect_pat_locals(pat, &mut lids);
        for lid in lids {
            self.record_local_init(lid, init, deep);
        }
    }

    fn walk_expr(&mut self, expr: &'a TirExpr, deep: bool) {
        match &expr.kind {
            TirExprKind::DefRef(did) => {
                if let Some(&cidx) = self.const_index.get(did) {
                    self.out.insert(cidx);
                    if deep && self.visited_deep_consts.insert(*did) {
                        self.walk_expr(&self.consts[cidx].0.value, true);
                    }
                } else if deep
                    && let Some(&f) = self.fns_by_def.get(did)
                    && self.visited_deep_fns.insert(*did)
                {
                    self.walk_expr(&f.body, true);
                }
            }
            TirExprKind::Local(lid) => {
                if deep
                    && self.visited_deep_locals.insert(*lid)
                    && let Some(inits) = self.local_inits.get(lid).cloned()
                {
                    for init_expr in inits {
                        self.walk_expr(init_expr, true);
                    }
                }
            }
            TirExprKind::Call { callee, args, .. } => {
                // Any runtime call during `const` init enters sticky `deep = true` mode for both
                // the callee and every argument (covering curried calls, record/container-stored
                // closures, const HOFs, extern HOFs, and recursive HOFs soundly).
                self.saw_call = true;
                self.walk_expr(callee, true);
                for a in args {
                    self.walk_expr(a, true);
                }
            }
            TirExprKind::Closure { body, .. } => {
                if deep {
                    self.walk_expr(body, true);
                }
            }
            TirExprKind::Block { stmts, tail } => {
                for s in stmts {
                    self.walk_stmt(s, deep);
                }
                if let Some(t) = tail {
                    self.walk_expr(t, deep);
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.walk_expr(cond, deep);
                self.walk_expr(then_branch, deep);
                if let Some(e) = else_branch {
                    self.walk_expr(e, deep);
                }
            }
            TirExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.walk_expr(scrutinee, deep);
                for a in arms {
                    self.bind_pat(&a.pat, scrutinee, deep);
                    if let Some(g) = &a.guard {
                        self.walk_expr(g, deep);
                    }
                    self.walk_expr(&a.body, deep);
                }
            }
            TirExprKind::Try {
                body,
                catch_binder,
                arms,
                ..
            } => {
                self.walk_expr(body, deep);
                if let Some((lid, _)) = catch_binder {
                    self.record_local_init(*lid, body, deep);
                }
                for a in arms {
                    self.bind_pat(&a.pat, body, deep);
                    if let Some(g) = &a.guard {
                        self.walk_expr(g, deep);
                    }
                    self.walk_expr(&a.body, deep);
                }
            }
            TirExprKind::Provide { env, body, .. } => {
                let prev_saw_call = std::mem::replace(&mut self.saw_call, false);
                self.active_provide_envs.push(env);
                self.walk_expr(body, deep);
                self.active_provide_envs.pop();
                let body_called = self.saw_call;
                self.saw_call = prev_saw_call || body_called;
                self.walk_expr(env, deep || body_called);
            }
            TirExprKind::Record { spread, fields } => {
                if let Some(s) = spread {
                    self.walk_expr(s, deep);
                }
                for (_, v) in fields {
                    self.walk_expr(v, deep);
                }
            }
            TirExprKind::Array(xs) | TirExprKind::Tuple(xs) => {
                for x in xs {
                    self.walk_expr(x, deep);
                }
            }
            TirExprKind::Variant { payload, .. } => {
                if let Some(p) = payload {
                    self.walk_expr(p, deep);
                }
            }
            TirExprKind::Binary { lhs, rhs, .. } => {
                self.walk_expr(lhs, deep);
                self.walk_expr(rhs, deep);
            }
            TirExprKind::Unary { expr: inner, .. }
            | TirExprKind::Field { base: inner, .. }
            | TirExprKind::Throw(inner)
            | TirExprKind::Await(inner)
            | TirExprKind::EffectAdapt { inner, .. } => {
                self.walk_expr(inner, deep);
            }
            TirExprKind::PerformAsk => {
                if deep {
                    let penvs = self.active_provide_envs.clone();
                    for penv in penvs {
                        self.walk_expr(penv, true);
                    }
                }
            }
            TirExprKind::Literal(_) | TirExprKind::StdBuiltin(_) | TirExprKind::Error => {}
        }
    }

    fn walk_stmt(&mut self, stmt: &'a TirStmt, deep: bool) {
        match stmt {
            TirStmt::Let { pat, value, .. } => {
                self.walk_expr(value, deep);
                self.bind_pat(pat, value, deep);
            }
            TirStmt::Assign { target, value } => {
                let effective_deep = deep || self.visited_deep_locals.contains(target);
                self.walk_expr(value, effective_deep);
                self.record_local_init(*target, value, effective_deep);
            }
            TirStmt::Expr(value) | TirStmt::Throw(value) | TirStmt::Detach { body: value } => {
                self.walk_expr(value, deep);
            }
            TirStmt::Return(Some(value)) => self.walk_expr(value, deep),
            TirStmt::While { cond, body } => {
                self.walk_expr(cond, deep);
                self.walk_expr(body, deep);
            }
            TirStmt::For { pat, iter, body } => {
                self.walk_expr(iter, deep);
                self.bind_pat(pat, iter, deep);
                self.walk_expr(body, deep);
            }
            TirStmt::Return(None) | TirStmt::Break | TirStmt::Continue => {}
        }
    }
}
