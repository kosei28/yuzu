//! JS FFI ABI planning for `extern` declarations (callback adapters, `#JsError` wrapping,
//! and non-`async` `Task<T, E>` Promise boxing).

use yuzu_base::{FxIndexSet, Interner, Symbol};
use yuzu_ty::{
    EffectAbi, EffectTail, HeadExpander, RowTail, ScopeOwner, TirExternFn, TyInterner, TyKind,
};

/// Controls which `$yuzuThrow` payloads an `extern fn` wrapper may rethrow unwrapped
/// when `wraps_js_error` is `true` (all other throws are wrapped into `#JsError(e)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ExternThrowPassThrough {
    /// Open `Throw` row (`..V` / `..E`): any `$yuzuThrow` may match the declared effect.
    AnyYuzuThrow,
    /// Closed `Throw` row: only `$yuzuThrow` values whose `.type` is in this list may pass through.
    DeclaredTags(Vec<Symbol>),
}

/// Callback parameter metadata for an `extern fn` so JS codegen adapts `WithCtx` and `async` callbacks.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) struct ExternCallbackParam {
    pub(crate) is_async: bool,
    pub(crate) abi: EffectAbi,
    pub(crate) param_count: usize,
}

/// Complete JS wrapper plan derived from a [`TirExternFn`]'s semantic type signature.
#[derive(Clone, Debug)]
pub(crate) struct ExternAbiPlan {
    pub(crate) param_callbacks: Vec<Option<ExternCallbackParam>>,
    pub(crate) wraps_js_error: bool,
    pub(crate) throw_pass_through: ExternThrowPassThrough,
    pub(crate) returns_task: bool,
    pub(crate) task_wraps_js_error: bool,
    pub(crate) task_throw_pass_through: ExternThrowPassThrough,
}

/// Return `true` when a non-`async` `extern fn` returns `Task<T, E>` after alias and
/// transparent-opaque head expansion.
#[must_use]
pub fn extern_returns_task(ef: &TirExternFn, tys: &mut TyInterner) -> bool {
    if ef.is_async {
        return false;
    }
    let scopes: FxIndexSet<ScopeOwner> = ef.transparent_scopes.iter().copied().collect();
    let ret_head = HeadExpander::transparent(&scopes).expand_static(tys, ef.ret_ty);
    matches!(tys.get(ret_head), TyKind::Task { .. })
}

/// Derive callback adapters, `#JsError` catching, and `Task` boxing plan for an `extern fn`.
#[must_use]
pub(crate) fn plan_extern_fn(
    ef: &TirExternFn,
    tys: &mut TyInterner,
    interner: &Interner,
) -> ExternAbiPlan {
    let scopes: FxIndexSet<ScopeOwner> = ef.transparent_scopes.iter().copied().collect();
    let expander = HeadExpander::transparent(&scopes);
    let js_err_sym = interner.lookup("JsError");

    let mut param_callbacks = vec![None; ef.params.len()];
    for (p_idx, &pty) in ef.params.iter().enumerate() {
        let p_head = expander.expand_static(tys, pty);
        if let TyKind::Fn {
            is_async: cb_async,
            params: cb_params,
            effects: cb_eff,
            ..
        } = tys.get(p_head).clone()
        {
            let cb_abi = cb_eff.abi();
            if cb_async || cb_abi == EffectAbi::WithCtx {
                param_callbacks[p_idx] = Some(ExternCallbackParam {
                    is_async: cb_async,
                    abi: cb_abi,
                    param_count: cb_params.len(),
                });
            }
        }
    }

    let eff_open = matches!(ef.effects.tail, EffectTail::Param(_));
    let mut wraps_js_error = false;
    let mut throw_pass_through = ExternThrowPassThrough::DeclaredTags(Vec::new());
    if let Some(v) = &ef.effects.throw {
        wraps_js_error = js_err_sym.is_some_and(|s| v.cases.contains_key(&s));
        throw_pass_through = if eff_open || v.tail != RowTail::Closed {
            ExternThrowPassThrough::AnyYuzuThrow
        } else {
            ExternThrowPassThrough::DeclaredTags(v.cases.keys().copied().collect())
        };
    } else if eff_open {
        throw_pass_through = ExternThrowPassThrough::AnyYuzuThrow;
    }

    let mut returns_task = false;
    let mut task_wraps_js_error = false;
    let mut task_throw_pass_through = ExternThrowPassThrough::DeclaredTags(Vec::new());
    if !ef.is_async {
        let ret_head = expander.expand_static(tys, ef.ret_ty);
        if let TyKind::Task { err, .. } = tys.get(ret_head).clone() {
            returns_task = true;
            let err_head = expander.expand_static(tys, err);
            match tys.get(err_head).clone() {
                TyKind::Variant(v) => {
                    task_wraps_js_error = js_err_sym.is_some_and(|s| v.cases.contains_key(&s));
                    task_throw_pass_through = if v.tail != RowTail::Closed {
                        ExternThrowPassThrough::AnyYuzuThrow
                    } else {
                        ExternThrowPassThrough::DeclaredTags(v.cases.keys().copied().collect())
                    };
                }
                TyKind::Param(_) => {
                    task_throw_pass_through = ExternThrowPassThrough::AnyYuzuThrow;
                }
                _ => {}
            }
        }
    }

    ExternAbiPlan {
        param_callbacks,
        wraps_js_error,
        throw_pass_through,
        returns_task,
        task_wraps_js_error,
        task_throw_pass_through,
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner, fx_index_map};
    use yuzu_hir::Visibility;
    use yuzu_ty::{AliasDefInfo, DefId, EffectRow, OpaqueDefInfo, VariantRow};

    use super::*;

    #[test]
    fn plan_extern_fn_computes_callbacks_js_error_and_aliased_task() {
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

        // Callback parameter `async (Int) -> Int`
        let cb_ty = tys.alloc(TyKind::Fn {
            is_async: true,
            params: vec![tys.int],
            ret: tys.int,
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
            params: vec![tys.string, cb_ty],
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
        assert_eq!(plan.param_callbacks.len(), 2);
        assert!(plan.param_callbacks[0].is_none());
        assert_eq!(
            plan.param_callbacks[1],
            Some(ExternCallbackParam {
                is_async: true,
                abi: EffectAbi::Pure,
                param_count: 1,
            })
        );
        assert!(plan.wraps_js_error);
        assert_eq!(
            plan.throw_pass_through,
            ExternThrowPassThrough::DeclaredTags(vec![js_err])
        );
        assert!(plan.returns_task);
        assert!(plan.task_wraps_js_error);
        assert_eq!(
            plan.task_throw_pass_through,
            ExternThrowPassThrough::DeclaredTags(vec![js_err, io_err])
        );
    }
}
