//! Compile-time specialization for `Json::decode<T>` and `Json::encode<T>`.

mod decode;
mod encode;

use yuzu_base::{Span, Symbol, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::{DefId, LocalId, StdBuiltinFn};

use crate::comptime_api::SpecializedFnInfo;
use crate::infer::Checker;
use crate::tir::{TirBuilder, TirExpr, TirMatchArm, TirPat};
use crate::ty::{EffectRow, TyId, TyKind, VariantRow};
use crate::unify::UnifyCtx;

pub(super) struct JsonTagMatch<'a> {
    pub(super) scrutinee: TirExpr,
    pub(super) tag: Symbol,
    pub(super) binder: (LocalId, Symbol),
    pub(super) guard: Option<TirExpr>,
    pub(super) ok_body: TirExpr,
    pub(super) err_msg: &'a str,
}

impl Checker<'_> {
    pub(super) fn alloc_spec_def_id(&mut self) -> DefId {
        let id = DefId(self.state.next_spec_def_id);
        self.state.next_spec_def_id += 1;
        id
    }

    pub(super) fn alloc_synth_local(&mut self, ty: TyId) -> LocalId {
        let id = LocalId(self.spec.next_synth_local);
        self.spec.next_synth_local += 1;
        self.local_tys.insert(id, ty);
        id
    }

    pub(super) fn extract_option_inner(&mut self, ty: TyId) -> Option<TyId> {
        let head =
            crate::ty::HeadExpander::aliases_except_json().expand_static(&mut self.state.tys, ty);
        crate::ty::extract_option_inner(&self.state.tys, self.interner, head)
    }

    pub(super) fn add_type_mismatch_throw(&mut self, eff: &mut EffectRow, span: Span) {
        let tm_sym = self.interner.intern("TypeMismatch");
        let str_ty = self.state.tys.string;
        match &mut eff.throw {
            Some(vrow) => {
                if let Some(&prev) = vrow.cases.get(&tm_sym) {
                    match prev {
                        Some(prev_ty) => self.unify(prev_ty, str_ty, span),
                        None => {
                            self.state.diagnostics.push(
                                Diagnostic::error(
                                    ErrorCode::E0312,
                                    "`#TypeMismatch` must carry a `String` payload in `Json::decode`",
                                )
                                .with_primary_label(span, "conflicting `#TypeMismatch` payload"),
                            );
                        }
                    }
                } else {
                    vrow.cases.insert(tm_sym, Some(str_ty));
                }
            }
            None => {
                let mut cases = fx_index_map();
                cases.insert(tm_sym, Some(str_ty));
                eff.throw = Some(VariantRow::closed(cases));
            }
        }
    }

    pub(super) fn merge_into_effect_row(
        &mut self,
        dst: &mut EffectRow,
        src: &EffectRow,
        span: Span,
    ) {
        let ctx = UnifyCtx {
            interner: self.interner,
            transparent_scopes: &self.body.transparent_scopes,
            param_lacks: &self.body.current_param_lacks,
        };
        *dst = self.unify.merge_effect_rows(
            &mut self.state.tys,
            ctx,
            dst,
            src,
            span,
            &mut self.state.diagnostics,
        );
    }

    pub(super) fn synth_std_call(
        &mut self,
        builtin: StdBuiltinFn,
        args: Vec<TirExpr>,
        ret_ty: TyId,
        span: Span,
    ) -> TirExpr {
        let b = TirBuilder::new(span);
        let fn_ty = self.std_builtin_ty(builtin);
        b.call_pure(ret_ty, b.builtin(fn_ty, builtin), args)
    }

    pub(super) fn call_specialized(
        &mut self,
        info: &SpecializedFnInfo,
        arg_lid: LocalId,
        arg_ty: TyId,
        span: Span,
    ) -> TirExpr {
        let b = TirBuilder::new(span);
        let fn_ty = self.state.tys.alloc(TyKind::Fn {
            is_async: false,
            params: info.params.clone(),
            ret: info.ret,
            effects: info.effects.clone(),
        });
        b.call(
            info.ret,
            b.def_ref(fn_ty, info.spec_def_id),
            info.abi,
            false,
            false,
            vec![b.local(arg_ty, arg_lid)],
        )
    }

    pub(super) fn throw_type_mismatch(&mut self, msg: &str, span: Span) -> TirExpr {
        let b = TirBuilder::new(span);
        let tm_sym = self.interner.intern("TypeMismatch");
        let mut cases = fx_index_map();
        cases.insert(tm_sym, Some(self.state.tys.string));
        let vty = self
            .state
            .tys
            .alloc(TyKind::Variant(VariantRow::closed(cases)));
        b.throw(
            self.state.tys.never,
            b.variant(vty, tm_sym, Some(b.str_lit(self.state.tys.string, msg))),
        )
    }

    pub(super) fn match_single_json_tag(&mut self, spec: JsonTagMatch<'_>, span: Span) -> TirExpr {
        let b = TirBuilder::new(span);
        let ty = spec.ok_body.ty;
        let scrutinee_ty = spec.scrutinee.ty;
        let err_body = self.throw_type_mismatch(spec.err_msg, span);
        b.match_expr(
            ty,
            spec.scrutinee,
            scrutinee_ty,
            vec![
                TirMatchArm {
                    pat: TirPat::Variant {
                        tag: spec.tag,
                        payload: Some(Box::new(TirPat::Ident(spec.binder.0, spec.binder.1))),
                    },
                    guard: spec.guard,
                    body: spec.ok_body,
                    span,
                },
                TirMatchArm {
                    pat: TirPat::Wildcard,
                    guard: None,
                    body: err_body,
                    span,
                },
            ],
        )
    }
}
