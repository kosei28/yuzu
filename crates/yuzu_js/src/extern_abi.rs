//! Symmetric type-driven JS FFI ABI planning for `extern` declarations:
//! bidirectional `Task` <-> JS `Promise` adaptation, higher-order function / callback adapters,
//! `#JsError` catching, and `Task`-returning function detection.

use yuzu_base::{FxIndexSet, Interner, Symbol};
use yuzu_ty::{
    EffectAbi, EffectRow, EffectTail, HeadExpander, RowTail, ScopeOwner, TirExternFn, TirFn, TyId,
    TyInterner, TyKind,
};

const MAX_COERCION_DEPTH: usize = 16;

/// Controls which `$yuzuThrow` payloads an `extern fn` wrapper may rethrow unwrapped
/// when `wraps_js_error` is `true` (all other throws are wrapped into `#JsError(e)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ExternThrowPassThrough {
    /// Open `Throw` row (`..V` / `..E`): any `$yuzuThrow` may match the declared effect.
    AnyYuzuThrow,
    /// Closed `Throw` row: only `$yuzuThrow` values whose `.type` is in this list may pass through.
    DeclaredTags(Vec<Symbol>),
}

/// Type-driven coercion across the Yuzu <-> JS FFI boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum JsCoercion {
    /// No runtime adaptation needed.
    Identity,
    /// `Yuzu -> JS`: unwrap a Yuzu `$yuzuTask` into a standard JS `Promise` via `$yuzuToPromise`.
    TaskToJsPromise { ok: Box<JsCoercion> },
    /// `JS -> Yuzu`: wrap a JS `Promise`/thenable into a Yuzu `$yuzuTask` via `$yuzuFromPromise`.
    JsPromiseToTask {
        ok: Box<JsCoercion>,
        wraps_js_error: bool,
        throw_pass_through: ExternThrowPassThrough,
    },
    /// `Yuzu -> JS` callback adapter: adapts JS args (`JS -> Yuzu`), forwards `$ctx` when
    /// `abi == WithCtx`, invokes the Yuzu closure, and coerces the result (`Yuzu -> JS`).
    FnToJs {
        is_async: bool,
        abi: EffectAbi,
        params: Vec<JsCoercion>,
        ret: Box<JsCoercion>,
    },
    /// `JS -> Yuzu` function adapter: adapts Yuzu args (`Yuzu -> JS`) and optional `$ctx`,
    /// invokes the JS function with `#JsError` catching and `async` / `Task` boxing, and
    /// coerces the result (`JS -> Yuzu`).
    FnFromJs(Box<ExternFnBoundary>),
    /// Structural record coercion: spreads the object and adapts only fields requiring coercion.
    Record(Vec<(Symbol, JsCoercion)>),
    /// Structural array coercion: maps elements through a non-identity element coercion.
    Array(Box<JsCoercion>),
    /// Structural tuple coercion: adapts tuple elements (at least one element is non-identity).
    Tuple(Vec<JsCoercion>),
    /// Structural variant (`Option` / tagged union) coercion: adapts payloads for tags requiring
    /// coercion and passes other tags through untouched.
    Variant(Vec<(Symbol, JsCoercion)>),
}

impl JsCoercion {
    #[must_use]
    pub(crate) const fn is_identity(&self) -> bool {
        matches!(self, Self::Identity)
    }
}

/// Complete JS boundary plan shared by `extern fn` declarations and JS functions returned from
/// `extern fn`s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ExternFnBoundary {
    pub(crate) is_async: bool,
    pub(crate) abi: EffectAbi,
    pub(crate) param_coercions: Vec<JsCoercion>,
    pub(crate) ret_coercion: JsCoercion,
    pub(crate) wraps_js_error: bool,
    pub(crate) throw_pass_through: ExternThrowPassThrough,
}

impl ExternFnBoundary {
    #[must_use]
    pub(crate) fn needs_fn_wrapper(&self) -> bool {
        self.is_async
            || self.abi == EffectAbi::WithCtx
            || self.wraps_js_error
            || !self.ret_coercion.is_identity()
            || self.param_coercions.iter().any(|c| !c.is_identity())
    }
}

fn ty_is_task(ret_ty: TyId, transparent_scopes: &[ScopeOwner], tys: &mut TyInterner) -> bool {
    let scopes: FxIndexSet<ScopeOwner> = transparent_scopes.iter().copied().collect();
    let ret_head = HeadExpander::transparent(&scopes).expand_static(tys, ret_ty);
    matches!(tys.get(ret_head), TyKind::Task { .. })
}

/// Return `true` when a non-`async` `TirFn` returns `Task<T, E>` after alias and
/// transparent-opaque head expansion.
#[must_use]
pub fn fn_returns_task(f: &TirFn, tys: &mut TyInterner) -> bool {
    !f.is_async && ty_is_task(f.ret_ty, &f.transparent_scopes, tys)
}

/// Return `true` when a non-`async` `extern fn` returns `Task<T, E>` after alias and
/// transparent-opaque head expansion.
#[must_use]
pub fn extern_returns_task(ef: &TirExternFn, tys: &mut TyInterner) -> bool {
    !ef.is_async && ty_is_task(ef.ret_ty, &ef.transparent_scopes, tys)
}

/// Derive the symmetric boundary coercion plan for an `extern fn`.
#[must_use]
pub(crate) fn plan_extern_fn(
    ef: &TirExternFn,
    tys: &mut TyInterner,
    interner: &Interner,
) -> ExternFnBoundary {
    let scopes: FxIndexSet<ScopeOwner> = ef.transparent_scopes.iter().copied().collect();
    let planner = CoercionPlanner {
        expander: HeadExpander::transparent(&scopes),
        js_err_sym: interner.lookup("JsError"),
    };
    planner.plan_fn_from_js(ef.is_async, &ef.params, ef.ret_ty, &ef.effects, tys, 0)
}

struct CoercionPlanner<'a> {
    expander: HeadExpander<'a>,
    js_err_sym: Option<Symbol>,
}

impl CoercionPlanner<'_> {
    fn plan_fn_from_js(
        &self,
        is_async: bool,
        params: &[TyId],
        ret_ty: TyId,
        effects: &EffectRow,
        tys: &mut TyInterner,
        depth: usize,
    ) -> ExternFnBoundary {
        let param_coercions = params
            .iter()
            .map(|&pty| self.plan_to_js(pty, tys, depth + 1))
            .collect();
        let ret_coercion = self.plan_from_js(ret_ty, tys, depth + 1);
        let (wraps_js_error, throw_pass_through) = self.effect_throw_plan(effects);
        ExternFnBoundary {
            is_async,
            abi: effects.abi(),
            param_coercions,
            ret_coercion,
            wraps_js_error,
            throw_pass_through,
        }
    }

    fn plan_to_js(&self, ty: TyId, tys: &mut TyInterner, depth: usize) -> JsCoercion {
        if depth > MAX_COERCION_DEPTH {
            return JsCoercion::Identity;
        }
        let head = self.expander.expand_static(tys, ty);
        match tys.get(head).clone() {
            TyKind::Task { ok, .. } => {
                let ok_c = self.plan_to_js(ok, tys, depth + 1);
                JsCoercion::TaskToJsPromise { ok: Box::new(ok_c) }
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let abi = effects.abi();
                let param_coercions: Vec<JsCoercion> = params
                    .iter()
                    .map(|&pty| self.plan_from_js(pty, tys, depth + 1))
                    .collect();
                let ret_coercion = self.plan_to_js(ret, tys, depth + 1);
                if is_async
                    || abi == EffectAbi::WithCtx
                    || !ret_coercion.is_identity()
                    || param_coercions.iter().any(|c| !c.is_identity())
                {
                    JsCoercion::FnToJs {
                        is_async,
                        abi,
                        params: param_coercions,
                        ret: Box::new(ret_coercion),
                    }
                } else {
                    JsCoercion::Identity
                }
            }
            TyKind::Record(row) => {
                let mut fields = Vec::new();
                for (&name, &fty) in &row.fields {
                    let c = self.plan_to_js(fty, tys, depth + 1);
                    if !c.is_identity() {
                        fields.push((name, c));
                    }
                }
                if fields.is_empty() {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Record(fields)
                }
            }
            TyKind::Array(elem) => {
                let c = self.plan_to_js(elem, tys, depth + 1);
                if c.is_identity() {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Array(Box::new(c))
                }
            }
            TyKind::Tuple(elems) => {
                let cs: Vec<JsCoercion> = elems
                    .iter()
                    .map(|&ety| self.plan_to_js(ety, tys, depth + 1))
                    .collect();
                if cs.iter().all(JsCoercion::is_identity) {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Tuple(cs)
                }
            }
            TyKind::Variant(row) => {
                let mut cases = Vec::new();
                for (&tag, &payload) in &row.cases {
                    if let Some(pty) = payload {
                        let c = self.plan_to_js(pty, tys, depth + 1);
                        if !c.is_identity() {
                            cases.push((tag, c));
                        }
                    }
                }
                if cases.is_empty() {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Variant(cases)
                }
            }
            _ => JsCoercion::Identity,
        }
    }

    fn plan_from_js(&self, ty: TyId, tys: &mut TyInterner, depth: usize) -> JsCoercion {
        if depth > MAX_COERCION_DEPTH {
            return JsCoercion::Identity;
        }
        let head = self.expander.expand_static(tys, ty);
        match tys.get(head).clone() {
            TyKind::Task { ok, err } => {
                let ok_c = self.plan_from_js(ok, tys, depth + 1);
                let (wraps_js_error, throw_pass_through) = self.task_err_plan(err, tys);
                JsCoercion::JsPromiseToTask {
                    ok: Box::new(ok_c),
                    wraps_js_error,
                    throw_pass_through,
                }
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let boundary =
                    self.plan_fn_from_js(is_async, &params, ret, &effects, tys, depth + 1);
                if boundary.needs_fn_wrapper() {
                    JsCoercion::FnFromJs(Box::new(boundary))
                } else {
                    JsCoercion::Identity
                }
            }
            TyKind::Record(row) => {
                let mut fields = Vec::new();
                for (&name, &fty) in &row.fields {
                    let c = self.plan_from_js(fty, tys, depth + 1);
                    if !c.is_identity() {
                        fields.push((name, c));
                    }
                }
                if fields.is_empty() {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Record(fields)
                }
            }
            TyKind::Array(elem) => {
                let c = self.plan_from_js(elem, tys, depth + 1);
                if c.is_identity() {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Array(Box::new(c))
                }
            }
            TyKind::Tuple(elems) => {
                let cs: Vec<JsCoercion> = elems
                    .iter()
                    .map(|&ety| self.plan_from_js(ety, tys, depth + 1))
                    .collect();
                if cs.iter().all(JsCoercion::is_identity) {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Tuple(cs)
                }
            }
            TyKind::Variant(row) => {
                let mut cases = Vec::new();
                for (&tag, &payload) in &row.cases {
                    if let Some(pty) = payload {
                        let c = self.plan_from_js(pty, tys, depth + 1);
                        if !c.is_identity() {
                            cases.push((tag, c));
                        }
                    }
                }
                if cases.is_empty() {
                    JsCoercion::Identity
                } else {
                    JsCoercion::Variant(cases)
                }
            }
            _ => JsCoercion::Identity,
        }
    }

    fn effect_throw_plan(&self, effects: &EffectRow) -> (bool, ExternThrowPassThrough) {
        let eff_open = matches!(effects.tail, EffectTail::Param(_));
        if let Some(v) = &effects.throw {
            let wraps = self.js_err_sym.is_some_and(|s| v.cases.contains_key(&s));
            let pass_through = if eff_open || v.tail != RowTail::Closed {
                ExternThrowPassThrough::AnyYuzuThrow
            } else {
                ExternThrowPassThrough::DeclaredTags(v.cases.keys().copied().collect())
            };
            (wraps, pass_through)
        } else if eff_open {
            (false, ExternThrowPassThrough::AnyYuzuThrow)
        } else {
            (false, ExternThrowPassThrough::DeclaredTags(Vec::new()))
        }
    }

    fn task_err_plan(&self, err: TyId, tys: &mut TyInterner) -> (bool, ExternThrowPassThrough) {
        let err_head = self.expander.expand_static(tys, err);
        match tys.get(err_head).clone() {
            TyKind::Variant(v) => {
                let wraps = self.js_err_sym.is_some_and(|s| v.cases.contains_key(&s));
                let pass_through = if v.tail != RowTail::Closed {
                    ExternThrowPassThrough::AnyYuzuThrow
                } else {
                    ExternThrowPassThrough::DeclaredTags(v.cases.keys().copied().collect())
                };
                (wraps, pass_through)
            }
            TyKind::Param(_) => (false, ExternThrowPassThrough::AnyYuzuThrow),
            _ => (false, ExternThrowPassThrough::DeclaredTags(Vec::new())),
        }
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner, fx_index_map};
    use yuzu_hir::Visibility;
    use yuzu_ty::{AliasDefInfo, DefId, EffectRow, OpaqueDefInfo, VariantRow};

    use super::*;

    #[test]
    fn plan_extern_fn_computes_symmetric_coercions_for_tasks_callbacks_and_returned_fns() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();

        let js_err = interner.intern("JsError");
        let io_err = interner.intern("IoErr");
        let fn_name = interner.intern("fetchData");
        let alias_name = interner.intern("FetchTask");
        let opaque_name = interner.intern("HiddenErr");
        let file_scope = ScopeOwner::File(FileId::new(0));

        // Opaque error wrapping `[#JsError(String) | #IoErr]` transparent to `file_scope`.
        let mut err_cases = fx_index_map();
        err_cases.insert(js_err, Some(tys.string));
        err_cases.insert(io_err, None);
        let err_variant = tys.alloc(TyKind::Variant(VariantRow::closed(err_cases)));
        let opaque_def = DefId(10);
        tys.opaque_defs.insert(
            opaque_def,
            OpaqueDefInfo {
                def_id: opaque_def,
                name: opaque_name,
                owner: file_scope,
                type_params: Vec::new(),
                underlying: err_variant,
            },
        );
        let opaque_err = tys.alloc(TyKind::Opaque {
            def_id: opaque_def,
            args: Vec::new(),
        });

        // Alias `type FetchTask = Task<Int, HiddenErr>`
        let task_ty = tys.alloc(TyKind::Task {
            ok: tys.int,
            err: opaque_err,
        });
        let alias_def = DefId(11);
        tys.alias_defs.insert(
            alias_def,
            AliasDefInfo {
                def_id: alias_def,
                name: alias_name,
                type_params: Vec::new(),
                target: task_ty,
                is_recursive: false,
            },
        );
        let alias_task = tys.alloc(TyKind::Alias {
            def_id: alias_def,
            args: Vec::new(),
        });

        // Callback parameter `(Int) -> FetchTask` (non-async Task-returning callback)
        let cb_ty = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![tys.int],
            ret: alias_task,
            effects: EffectRow::pure(),
        });

        // Top-level Throw row `[#JsError(String)]`
        let mut top_throw = fx_index_map();
        top_throw.insert(js_err, Some(tys.string));
        let ef = TirExternFn {
            def_id: DefId(1),
            name: fn_name,
            visibility: Visibility::Public,
            is_async: false,
            abi: EffectAbi::Pure,
            params: vec![alias_task, cb_ty],
            ret_ty: alias_task,
            effects: EffectRow::new(
                None,
                Some(VariantRow::closed(top_throw)),
                EffectTail::Closed,
            ),
            transparent_scopes: vec![file_scope],
        };

        assert!(extern_returns_task(&ef, &mut tys));
        let plan = plan_extern_fn(&ef, &mut tys, &interner);
        assert_eq!(plan.param_coercions.len(), 2);
        assert_eq!(
            plan.param_coercions[0],
            JsCoercion::TaskToJsPromise {
                ok: Box::new(JsCoercion::Identity),
            }
        );
        assert_eq!(
            plan.param_coercions[1],
            JsCoercion::FnToJs {
                is_async: false,
                abi: EffectAbi::Pure,
                params: vec![JsCoercion::Identity],
                ret: Box::new(JsCoercion::TaskToJsPromise {
                    ok: Box::new(JsCoercion::Identity),
                }),
            }
        );
        assert!(plan.wraps_js_error);
        assert_eq!(
            plan.throw_pass_through,
            ExternThrowPassThrough::DeclaredTags(vec![js_err])
        );
        assert_eq!(
            plan.ret_coercion,
            JsCoercion::JsPromiseToTask {
                ok: Box::new(JsCoercion::Identity),
                wraps_js_error: true,
                throw_pass_through: ExternThrowPassThrough::DeclaredTags(vec![js_err, io_err]),
            }
        );

        // Returned async function with `#JsError` produces `FnFromJs`; pure sync function collapses to `Identity`.
        let mut ret_fn_throw = fx_index_map();
        ret_fn_throw.insert(js_err, Some(tys.string));
        let returned_async_fn_ty = tys.alloc(TyKind::Fn {
            is_async: true,
            params: vec![tys.int],
            ret: tys.int,
            effects: EffectRow::new(
                None,
                Some(VariantRow::closed(ret_fn_throw)),
                EffectTail::Closed,
            ),
        });
        let make_async_ef = TirExternFn {
            def_id: DefId(2),
            name: fn_name,
            visibility: Visibility::Public,
            is_async: false,
            abi: EffectAbi::Pure,
            params: Vec::new(),
            ret_ty: returned_async_fn_ty,
            effects: EffectRow::pure(),
            transparent_scopes: vec![file_scope],
        };
        let make_async_plan = plan_extern_fn(&make_async_ef, &mut tys, &interner);
        assert_eq!(
            make_async_plan.ret_coercion,
            JsCoercion::FnFromJs(Box::new(ExternFnBoundary {
                is_async: true,
                abi: EffectAbi::Pure,
                param_coercions: vec![JsCoercion::Identity],
                ret_coercion: JsCoercion::Identity,
                wraps_js_error: true,
                throw_pass_through: ExternThrowPassThrough::DeclaredTags(vec![js_err]),
            }))
        );

        let pure_fn_ty = tys.alloc(TyKind::Fn {
            is_async: false,
            params: vec![tys.int],
            ret: tys.int,
            effects: EffectRow::pure(),
        });
        let make_pure_ef = TirExternFn {
            def_id: DefId(3),
            name: fn_name,
            visibility: Visibility::Public,
            is_async: false,
            abi: EffectAbi::Pure,
            params: Vec::new(),
            ret_ty: pure_fn_ty,
            effects: EffectRow::pure(),
            transparent_scopes: vec![file_scope],
        };
        assert_eq!(
            plan_extern_fn(&make_pure_ef, &mut tys, &interner).ret_coercion,
            JsCoercion::Identity
        );
    }

    #[test]
    fn plan_extern_fn_recurses_through_containers_and_collapses_pure_containers_to_identity() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();

        let id_sym = interner.intern("id");
        let query_sym = interner.intern("query");
        let some_sym = interner.intern("Some");
        let none_sym = interner.intern("None");
        let js_err = interner.intern("JsError");
        let fn_name = interner.intern("containerApi");
        let file_scope = ScopeOwner::File(FileId::new(0));

        let mut js_err_cases = fx_index_map();
        js_err_cases.insert(js_err, Some(tys.string));
        let js_err_variant = tys.alloc(TyKind::Variant(VariantRow::closed(js_err_cases.clone())));
        let task_ty = tys.alloc(TyKind::Task {
            ok: tys.int,
            err: js_err_variant,
        });
        let async_query_ty = tys.alloc(TyKind::Fn {
            is_async: true,
            params: vec![tys.string],
            ret: tys.string,
            effects: EffectRow::new(
                None,
                Some(VariantRow::closed(js_err_cases)),
                EffectTail::Closed,
            ),
        });

        // `{ id: Int, query: async (String) -> String ! { Throw<[#JsError(String)]> } }`
        let mut rec_fields = fx_index_map();
        rec_fields.insert(id_sym, tys.int);
        rec_fields.insert(query_sym, async_query_ty);
        let client_rec_ty = tys.alloc(TyKind::Record(yuzu_ty::RecordRow::closed(rec_fields)));

        // `Array<Task<Int, [#JsError(String)]>>` (param: Yuzu -> JS)
        let task_arr_ty = tys.alloc(TyKind::Array(task_ty));

        // `(Int, Option<Task<Int, [#JsError(String)]>>)` (param: Yuzu -> JS)
        let mut opt_task_cases = fx_index_map();
        opt_task_cases.insert(some_sym, Some(task_ty));
        opt_task_cases.insert(none_sym, None);
        let opt_task_ty = tys.alloc(TyKind::Variant(VariantRow::closed(opt_task_cases)));
        let tup_ty = tys.alloc(TyKind::Tuple(vec![tys.int, opt_task_ty]));

        // Pure containers with no async/Task/WithCtx inside must collapse to `Identity`.
        let mut pure_rec_fields = fx_index_map();
        pure_rec_fields.insert(id_sym, tys.int);
        let pure_rec_ty = tys.alloc(TyKind::Record(yuzu_ty::RecordRow::closed(pure_rec_fields)));
        let pure_arr_ty = tys.alloc(TyKind::Array(pure_rec_ty));
        let mut pure_opt_cases = fx_index_map();
        pure_opt_cases.insert(some_sym, Some(pure_arr_ty));
        pure_opt_cases.insert(none_sym, None);
        let pure_opt_ty = tys.alloc(TyKind::Variant(VariantRow::closed(pure_opt_cases)));
        let pure_tup_ty = tys.alloc(TyKind::Tuple(vec![tys.int, pure_opt_ty]));

        let ef = TirExternFn {
            def_id: DefId(20),
            name: fn_name,
            visibility: Visibility::Public,
            is_async: false,
            abi: EffectAbi::Pure,
            params: vec![task_arr_ty, tup_ty, pure_tup_ty],
            ret_ty: client_rec_ty,
            effects: EffectRow::pure(),
            transparent_scopes: vec![file_scope],
        };
        let plan = plan_extern_fn(&ef, &mut tys, &interner);

        assert_eq!(
            plan.param_coercions[0],
            JsCoercion::Array(Box::new(JsCoercion::TaskToJsPromise {
                ok: Box::new(JsCoercion::Identity),
            }))
        );
        assert_eq!(
            plan.param_coercions[1],
            JsCoercion::Tuple(vec![
                JsCoercion::Identity,
                JsCoercion::Variant(vec![(
                    some_sym,
                    JsCoercion::TaskToJsPromise {
                        ok: Box::new(JsCoercion::Identity),
                    },
                )]),
            ])
        );
        assert_eq!(plan.param_coercions[2], JsCoercion::Identity);
        assert!(matches!(
            plan.ret_coercion,
            JsCoercion::Record(ref fields)
                if fields.len() == 1
                    && fields[0].0 == query_sym
                    && matches!(fields[0].1, JsCoercion::FnFromJs(_))
        ));
    }
}
