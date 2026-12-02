//! Ambient effect capture flushing, `provide`/`try`/`throw` checking, and function effect verification.

use yuzu_base::{FxIndexMap, FxIndexSet, Span, Symbol, fx_index_map, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::*;
use yuzu_resolve::TypeParamId;

use crate::tir::*;
use crate::ty::{
    EffectRow, EffectTail, RecordRow, RowKind, RowTail, RowVarId, TyId, TyKind, VariantRow,
};
use crate::unify::{RowLacksConflict, UnifyCtx};

use super::lower_ty::TaskErrKind;
use super::{AmbientEffects, AskCapture, Checker};

impl Checker<'_> {
    pub(super) fn flush_ask_captures(&mut self, close_tails: bool) -> Vec<AskCapture> {
        self.resolve_known_ask_captures();
        let captures = std::mem::take(&mut self.body.ambient.ask_capture_vars);
        let mut still_open = Vec::new();
        for cap in captures {
            let flat = self
                .unify
                .normalize_record_row(&RecordRow::open(fx_index_map(), RowTail::Infer(cap.rv)));
            for (field, fty) in flat.fields {
                self.record_ask_field(field, fty, cap.span);
            }
            match flat.tail {
                RowTail::Param(tp) => {
                    if cap.from_perform_ask {
                        let tp_name = self
                            .interner
                            .resolve(self.resolved.type_params[tp.0 as usize].name)
                            .to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0401,
                                format!(
                                    "cannot reify `perform Ask()` with polymorphic row tail `..{tp_name}`"
                                ),
                            )
                            .with_primary_label(
                                cap.span,
                                "cannot materialize open polymorphic `Ask` row as a record value",
                            )
                            .with_note(
                                "project known fields directly (e.g. `let { field } = perform Ask();`)",
                            ),
                        );
                    } else {
                        self.body
                            .ambient
                            .ask_open_tails
                            .push((RowTail::Param(tp), cap.span));
                    }
                }
                RowTail::Infer(rem_rv) => {
                    if close_tails {
                        self.unify.close_record_row_var(rem_rv);
                    } else {
                        still_open.push(AskCapture {
                            rv: rem_rv,
                            span: cap.span,
                            from_perform_ask: cap.from_perform_ask,
                        });
                    }
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
        still_open
    }

    pub(super) fn resolve_known_ask_captures(&mut self) {
        if self.body.ambient.ask_capture_vars.is_empty()
            || self.body.ambient.known_ask_fields.is_empty()
        {
            return;
        }
        let captures = self.body.ambient.ask_capture_vars.clone();
        for cap in captures {
            let flat = self
                .unify
                .normalize_record_row(&RecordRow::open(fx_index_map(), RowTail::Infer(cap.rv)));
            for (field, fty) in flat.fields {
                if let Some(&known_ty) = self.body.ambient.known_ask_fields.get(&field) {
                    self.unify_in_container(fty, known_ty, cap.span);
                }
            }
        }
    }

    pub(super) fn flush_throw_captures(&mut self, close_tails: bool) {
        let captures = std::mem::take(&mut self.body.ambient.throw_capture_vars);
        for (rv, span) in captures {
            let flat = self
                .unify
                .normalize_variant_row(&VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
            for (tag, payload) in flat.cases {
                self.record_throw_case(tag, payload, span);
            }
            match flat.tail {
                RowTail::Param(tp) => {
                    self.body
                        .ambient
                        .throw_open_tails
                        .push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rem_rv) => {
                    if close_tails {
                        self.unify.close_variant_row_var(rem_rv);
                    } else {
                        self.body.ambient.throw_capture_vars.push((rem_rv, span));
                    }
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
    }

    pub(super) fn record_ask_field(&mut self, field: Symbol, ty: TyId, span: Span) {
        if let Some(&(prev_ty, _)) = self.body.ambient.ask_fields.get(&field) {
            self.unify_in_container(prev_ty, ty, span);
        } else {
            self.body.ambient.ask_fields.insert(field, (ty, span));
        }
    }

    pub(super) fn record_throw_case(&mut self, tag: Symbol, payload: Option<TyId>, span: Span) {
        if let Some(&(prev_payload, _)) = self.body.ambient.throw_cases.get(&tag) {
            match (prev_payload, payload) {
                (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, span),
                (None, None) => {}
                _ => {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0312,
                            format!(
                                "variant tag `#{}` thrown with inconsistent payload",
                                self.interner.resolve(tag)
                            ),
                        )
                        .with_primary_label(span, "payload mismatch"),
                    );
                }
            }
        } else {
            self.body.ambient.throw_cases.insert(tag, (payload, span));
        }
    }

    pub(super) fn merge_throw_ty(&mut self, ty: TyId, span: Span, track_infer_tail: bool) {
        let head = self.expand_head(ty);
        match self.state.tys.get(head).clone() {
            TyKind::Never => {}
            TyKind::Error => {
                // Keep an error marker in ambient throws so enclosing `try ... catch` never
                // collapses recovered `Task` error types to `Never`.
                self.body
                    .ambient
                    .throw_open_tails
                    .push((RowTail::Error, span));
            }
            TyKind::Variant(row) => {
                let flat = self.unify.normalize_variant_row(&row);
                for (tag, payload) in flat.cases {
                    self.record_throw_case(tag, payload, span);
                }
                match flat.tail {
                    RowTail::Param(tp) => {
                        self.body
                            .ambient
                            .throw_open_tails
                            .push((RowTail::Param(tp), span));
                    }
                    RowTail::Infer(rv) if track_infer_tail => {
                        self.body.ambient.throw_capture_vars.push((rv, span));
                    }
                    RowTail::Error => {
                        self.body
                            .ambient
                            .throw_open_tails
                            .push((RowTail::Error, span));
                    }
                    _ => {}
                }
            }
            TyKind::Infer(_) => {
                let rv = self.unify.fresh_row_var(RowKind::Variant, fx_index_set());
                let open_var = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                    fx_index_map(),
                    RowTail::Infer(rv),
                )));
                self.unify(open_var, head, span);
                self.body.ambient.throw_capture_vars.push((rv, span));
            }
            TyKind::Param(tp) => {
                self.body.ambient.throw_ty_params.push((tp, span));
            }
            TyKind::Opaque { .. } => match self.classify_task_err_ty(head) {
                TaskErrKind::Never => {}
                TaskErrKind::Variant | TaskErrKind::DynamicOrError => {
                    self.body.ambient.throw_opaque_tys.push((head, span));
                }
                TaskErrKind::Invalid => {
                    let ty_str = self.state.tys.display(head, self.interner);
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0402,
                            format!("cannot await `Task` with non-variant error type `{ty_str}`"),
                        )
                        .with_primary_label(span, "non-variant `Task` error type")
                        .with_note(
                            "`Task<T, E>` error type `E` must be `Never` or a variant type `[#Tag | ...]`",
                        ),
                    );
                    self.body
                        .ambient
                        .throw_open_tails
                        .push((RowTail::Error, span));
                }
            },
            _ => {
                let ty_str = self.state.tys.display(head, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!("cannot await `Task` with non-variant error type `{ty_str}`"),
                    )
                    .with_primary_label(span, "non-variant `Task` error type")
                    .with_note(
                        "`Task<T, E>` error type `E` must be `Never` or a variant type `[#Tag | ...]`",
                    ),
                );
                self.body
                    .ambient
                    .throw_open_tails
                    .push((RowTail::Error, span));
            }
        }
    }

    pub(crate) fn merge_effect_row_into_ambient(
        &mut self,
        eff: &EffectRow,
        merge_ask: bool,
        merge_throw: bool,
        span: Span,
    ) {
        let flat = self.normalize_and_validate_effect_row(eff, span);
        if merge_ask && let Some(ask_row) = &flat.ask {
            self.body.ambient.performed_ask_span.get_or_insert(span);
            let rec = self.unify.normalize_record_row(ask_row);
            for (k, v) in rec.fields {
                self.record_ask_field(k, v, span);
            }
            match rec.tail {
                RowTail::Param(tp) => {
                    self.body
                        .ambient
                        .ask_open_tails
                        .push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rv) => {
                    self.body.ambient.ask_capture_vars.push(AskCapture {
                        rv,
                        span,
                        from_perform_ask: false,
                    });
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
        if merge_throw && let Some(throw_row) = &flat.throw {
            let var = self.unify.normalize_variant_row(throw_row);
            for (tag, p) in var.cases {
                self.record_throw_case(tag, p, span);
            }
            match var.tail {
                RowTail::Param(tp) => {
                    self.body
                        .ambient
                        .throw_open_tails
                        .push((RowTail::Param(tp), span));
                }
                RowTail::Infer(rv) => {
                    self.body.ambient.throw_capture_vars.push((rv, span));
                }
                RowTail::Closed | RowTail::Error => {}
            }
        }
        if (merge_ask || merge_throw)
            && matches!(flat.tail, EffectTail::Param(_) | EffectTail::Infer(_))
        {
            self.body.ambient.poly_tails.push((flat.tail, span));
        }
    }

    pub(super) fn verify_fn_effects(
        &mut self,
        ambient: &AmbientEffects,
        decl_effects: &EffectRow,
        fn_name: &str,
        fn_span: Span,
        emit_unused_warnings: bool,
        allow_unhandled_throw: bool,
    ) {
        let decl = self.unify.normalize_effect_row(decl_effects);
        if decl.tail == EffectTail::Error {
            return;
        }

        // Flatten any late-linked `poly_tails` into concrete ask/throw requirements + remaining tails
        let mut req_ask = ambient.ask_fields.clone();
        let mut req_open_ask = ambient.ask_open_tails.clone();
        let mut req_performed_ask = ambient.performed_ask_span;
        let mut req_throw = ambient.throw_cases.clone();
        let mut req_open_throw = ambient.throw_open_tails.clone();
        let mut req_poly_tails: Vec<(EffectTail, Span)> = Vec::new();
        for &(pt, pspan) in &ambient.poly_tails {
            let resolved =
                self.normalize_and_validate_effect_row(&EffectRow::new(None, None, pt), pspan);
            if let Some(ar) = resolved.ask {
                req_performed_ask.get_or_insert(pspan);
                let rec = self.unify.normalize_record_row(&ar);
                for (k, v) in rec.fields {
                    if let Some(&(prev, _)) = req_ask.get(&k) {
                        self.unify_in_container(prev, v, pspan);
                    } else {
                        req_ask.insert(k, (v, pspan));
                    }
                }
                match rec.tail {
                    RowTail::Param(tp) => {
                        req_open_ask.push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.unify.close_record_row_var(rv);
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if let Some(vr) = resolved.throw {
                let var = self.unify.normalize_variant_row(&vr);
                for (tag, p) in var.cases {
                    if let Some(&(prev_p, _)) = req_throw.get(&tag) {
                        match (prev_p, p) {
                            (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                            (None, None) => {}
                            _ => {
                                let tname = self.interner.resolve(tag).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "thrown variant `#{tname}` payload mismatch in `{fn_name}`"
                                        ),
                                    )
                                    .with_primary_label(pspan, "payload mismatch"),
                                );
                            }
                        }
                    } else {
                        req_throw.insert(tag, (p, pspan));
                    }
                }
                match var.tail {
                    RowTail::Param(tp) => {
                        req_open_throw.push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.unify.close_variant_row_var(rv);
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if matches!(resolved.tail, EffectTail::Param(_)) {
                req_poly_tails.push((resolved.tail, pspan));
            }
        }

        // 1. Validate `Ask` requirements (E0401)
        let decl_ask = decl
            .ask
            .as_ref()
            .map(|r| self.unify.normalize_record_row(r));
        let mut used_ask = fx_index_set();
        for (field, (req_ty, req_span)) in &req_ask {
            if let Some(da) = &decl_ask
                && let Some(&decl_ty) = da.fields.get(field)
            {
                used_ask.insert(*field);
                // `Ask` field is a contravariant input provided by caller (`decl_ty <: req_ty`),
                // stored inside `$ctx` with no ABI adapter.
                self.unify_in_container(*req_ty, decl_ty, *req_span);
            } else {
                let fname = self.interner.resolve(*field).to_owned();
                let ty_str = self.state.tys.display(*req_ty, self.interner);
                let note = if fn_name == "<top-level>" {
                    format!("wrap the statement with `provide {{ {fname}: ... }} {{ ... }}`")
                } else {
                    format!(
                        "add `Ask<{{ {fname}: {ty_str} }}>` to the effect signature of `{fn_name}` or wrap with `provide {{ {fname}: ... }} {{ ... }}`"
                    )
                };
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        format!("undeclared `Ask` context field `{fname}` required in `{fn_name}`"),
                    )
                    .with_primary_label(*req_span, "context field required here")
                    .with_note(note),
                );
            }
        }
        for (tail, aspan) in &req_open_ask {
            if decl_ask.as_ref().is_none_or(|da| da.tail != *tail) {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        format!("undeclared polymorphic `Ask` row tail required in `{fn_name}`"),
                    )
                    .with_primary_label(*aspan, "polymorphic `Ask` context required here"),
                );
            }
        }
        if req_ask.is_empty()
            && req_open_ask.is_empty()
            && let Some(aspan) = req_performed_ask
            && decl_ask.is_none()
        {
            let note = if fn_name == "<top-level>" {
                "wrap the statement with `provide {} { ... }`".to_owned()
            } else {
                format!(
                    "add `Ask<{{}}>` to the effect signature of `{fn_name}` or wrap with `provide {{}} {{ ... }}`"
                )
            };
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0401,
                    format!("undeclared `Ask<{{}}>` context required in `{fn_name}`"),
                )
                .with_primary_label(aspan, "`Ask` context required here")
                .with_note(note),
            );
        }
        if emit_unused_warnings
            && decl.tail == EffectTail::Closed
            && req_poly_tails.is_empty()
            && req_open_ask.is_empty()
            && let Some(da) = &decl_ask
        {
            for &field in da.fields.keys() {
                if !used_ask.contains(&field) {
                    let fname = self.interner.resolve(field).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::warning(
                            ErrorCode::W0401,
                            format!("declared `Ask` field `{fname}` is never used in `{fn_name}`"),
                        )
                        .with_primary_label(fn_span, "unused `Ask` declaration"),
                    );
                }
            }
        }

        // 2. Validate `Throw` requirements (E0402)
        let decl_throw = decl
            .throw
            .as_ref()
            .map(|v| self.unify.normalize_variant_row(v));
        let mut used_throw = fx_index_set();
        for (tag, (req_payload, req_span)) in &req_throw {
            if let Some(dt) = &decl_throw
                && let Some(&decl_payload) = dt.cases.get(tag)
            {
                used_throw.insert(*tag);
                match (decl_payload, *req_payload) {
                    (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, *req_span),
                    (None, None) => {}
                    _ => {
                        let tname = self.interner.resolve(*tag).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0312,
                                format!(
                                    "thrown variant `#{tname}` payload does not match signature of `{fn_name}`"
                                ),
                            )
                            .with_primary_label(*req_span, "payload mismatch"),
                        );
                    }
                }
            } else if !allow_unhandled_throw {
                let tname = self.interner.resolve(*tag).to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!("undeclared `Throw` variant `#{tname}` in `{fn_name}`"),
                    )
                    .with_primary_label(*req_span, "error thrown or propagated here")
                    .with_note(format!(
                        "add `Throw<[#{tname}]>` to the effect signature of `{fn_name}` or catch it with `try ... catch`"
                    )),
                );
            }
        }
        for (tail, tspan) in &req_open_throw {
            if *tail == RowTail::Error {
                continue;
            }
            let covered_by_decl = decl_throw.as_ref().is_some_and(|dt| dt.tail == *tail)
                || matches!(*tail, RowTail::Param(tp) if decl.tail == EffectTail::Param(tp));
            if !covered_by_decl && !allow_unhandled_throw {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!("undeclared polymorphic `Throw` row tail in `{fn_name}`"),
                    )
                    .with_primary_label(*tspan, "polymorphic error thrown here"),
                );
            }
        }
        if !allow_unhandled_throw {
            for &(tp, tspan) in &ambient.throw_ty_params {
                let tp_name = self
                    .interner
                    .resolve(self.resolved.type_params[tp.0 as usize].name)
                    .to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!(
                            "cannot propagate unconstrained error type parameter `{tp_name}` in `{fn_name}`"
                        ),
                    )
                    .with_primary_label(tspan, "unconstrained `Task` error awaited here")
                    .with_note("use a variant row parameter `Task<T, [..E]>` with `Throw<[..E]>`, or catch all errors with `try ... catch`"),
                );
            }
            for &(oty, tspan) in &ambient.throw_opaque_tys {
                let ty_str = self.state.tys.display(oty, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        format!(
                            "cannot propagate opaque `Task` error type `{ty_str}` outside its defining module in `{fn_name}`"
                        ),
                    )
                    .with_primary_label(tspan, "opaque `Task` error awaited here")
                    .with_note("handle opaque `Task` errors with catch-all `try ... catch _ { _ => ... }`"),
                );
            }
        }
        if emit_unused_warnings
            && decl.tail == EffectTail::Closed
            && req_poly_tails.is_empty()
            && req_open_throw.is_empty()
            && let Some(dt) = &decl_throw
        {
            for &tag in dt.cases.keys() {
                if !used_throw.contains(&tag) {
                    let tname = self.interner.resolve(tag).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::warning(
                            ErrorCode::W0402,
                            format!(
                                "declared `Throw` variant `#{tname}` is never thrown in `{fn_name}`"
                            ),
                        )
                        .with_primary_label(fn_span, "unused `Throw` declaration"),
                    );
                }
            }
        }

        // 3. Validate abstract effect row tails (`..E`)
        for (pt, pspan) in req_poly_tails {
            if decl.tail != pt {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0401,
                        format!("undeclared effect row variable propagated in `{fn_name}`"),
                    )
                    .with_primary_label(pspan, "effect row variable not in function signature"),
                );
            }
        }
    }

    pub(super) fn check_provide(
        &mut self,
        expr_id: ExprId,
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let Expr::Provide { env, body } = self.hir.exprs[expr_id] else {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        };
        let env_expr = self.synth_expr(env);
        let env_head = self.expand_head(env_expr.ty);
        let (provided_fields, env_tail) = match self.state.tys.get(env_head).clone() {
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                (flat.fields, flat.tail)
            }
            TyKind::Error => (fx_index_map(), RowTail::Error),
            _ => {
                let found = self.state.tys.display(env_head, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        format!("`provide` requires a record expression, found `{found}`"),
                    )
                    .with_primary_label(env_expr.span, "expected record"),
                );
                (fx_index_map(), RowTail::Error)
            }
        };

        let outer_is_async = self.body.ambient.is_async_ctx;
        let outer_has_ctx = self.body.ambient.has_runtime_ctx;
        let mut inner_ambient = AmbientEffects::new(outer_is_async, true);
        inner_ambient.known_ask_fields = self.body.ambient.known_ask_fields.clone();
        for (&k, &v) in &provided_fields {
            inner_ambient.known_ask_fields.insert(k, v);
        }
        let (body_expr, inner) = self.with_ambient(inner_ambient, |this| {
            let expr = this.with_effect_barrier(span, |this| match expected {
                Some(exp) => this.check_expr(body, exp),
                None => this.synth_expr(body),
            });
            let _ = this.flush_ask_captures(true);
            this.flush_throw_captures(false);
            expr
        });

        // Re-normalize `env_expr.ty` AFTER checking `body` because `body` may have unified an
        // open inferred `env` row with additional concrete fields (preventing silent shadowing).
        let env_head_after = self.expand_head(env_expr.ty);
        let (provided_fields, env_tail) = match self.state.tys.get(env_head_after).clone() {
            TyKind::Record(row) => {
                let flat = self.unify.normalize_record_row(&row);
                (flat.fields, flat.tail)
            }
            TyKind::Error => (fx_index_map(), RowTail::Error),
            _ => (provided_fields, env_tail),
        };

        // Erase `Ask` fields satisfied by `env`, propagate remaining `Ask` fields & open tails to outer scope
        let mut propagated_ask = false;
        let mut propagated_ask_fields: Vec<(Symbol, Span)> = Vec::new();
        let mut propagated_open_ask = false;
        for (field, (req_ty, req_span)) in inner.ask_fields {
            if let Some(&prov_ty) = provided_fields.get(&field) {
                // `provide` supplies `prov_ty` where body expects `req_ty` (`prov_ty <: req_ty`),
                // stored inside `$ctx` with no ABI adapter.
                self.unify_in_container(req_ty, prov_ty, req_span);
            } else {
                propagated_ask = true;
                propagated_ask_fields.push((field, req_span));
                self.record_ask_field(field, req_ty, req_span);
            }
        }
        for &(tail, tspan) in &inner.ask_open_tails {
            if let RowTail::Param(tp) = tail {
                let guaranteed = self.body.current_param_lacks.get(&tp);
                for &field in provided_fields.keys() {
                    if !guaranteed.is_some_and(|s| s.contains(&field)) {
                        let fname = self.interner.resolve(field).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "`provide` field `{fname}` may shadow a field in polymorphic `Ask` row tail"
                                ),
                            )
                            .with_primary_label(tspan, "row tail is not guaranteed to lack provided field"),
                        );
                    }
                }
            }
        }
        if !inner.ask_open_tails.is_empty() {
            propagated_ask = true;
            propagated_open_ask = true;
            self.body
                .ambient
                .ask_open_tails
                .extend(inner.ask_open_tails);
        }
        for (tag, (payload, tspan)) in inner.throw_cases {
            self.record_throw_case(tag, payload, tspan);
        }
        self.body
            .ambient
            .throw_open_tails
            .extend(inner.throw_open_tails);
        self.body
            .ambient
            .throw_capture_vars
            .extend(inner.throw_capture_vars);
        self.body
            .ambient
            .throw_ty_params
            .extend(inner.throw_ty_params);
        self.body
            .ambient
            .throw_opaque_tys
            .extend(inner.throw_opaque_tys);
        for (pt, pspan) in inner.poly_tails {
            let resolved =
                self.normalize_and_validate_effect_row(&EffectRow::new(None, None, pt), pspan);
            if let Some(ar) = resolved.ask {
                let rec = self.unify.normalize_record_row(&ar);
                for (field, req_ty) in rec.fields {
                    if let Some(&prov_ty) = provided_fields.get(&field) {
                        self.unify_in_container(req_ty, prov_ty, pspan);
                    } else {
                        propagated_ask = true;
                        propagated_ask_fields.push((field, pspan));
                        self.record_ask_field(field, req_ty, pspan);
                    }
                }
                match rec.tail {
                    RowTail::Param(tp) => {
                        let guaranteed = self.body.current_param_lacks.get(&tp);
                        for &field in provided_fields.keys() {
                            if !guaranteed.is_some_and(|s| s.contains(&field)) {
                                let fname = self.interner.resolve(field).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0311,
                                        format!(
                                            "`provide` field `{fname}` may shadow a field in polymorphic `Ask` row tail"
                                        ),
                                    )
                                    .with_primary_label(pspan, "row tail is not guaranteed to lack provided field"),
                                );
                            }
                        }
                        propagated_ask = true;
                        propagated_open_ask = true;
                        self.body
                            .ambient
                            .ask_open_tails
                            .push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        for &field in provided_fields.keys() {
                            self.enforce_row_lacks(
                                rv,
                                field,
                                pspan,
                                "`provide` field may shadow inferred `Ask` row tail field",
                            );
                        }
                        propagated_ask = true;
                        propagated_open_ask = true;
                        self.body.ambient.ask_capture_vars.push(AskCapture {
                            rv,
                            span: pspan,
                            from_perform_ask: false,
                        });
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if let Some(vr) = resolved.throw {
                let var = self.unify.normalize_variant_row(&vr);
                for (tag, payload) in var.cases {
                    self.record_throw_case(tag, payload, pspan);
                }
                match var.tail {
                    RowTail::Param(tp) => {
                        self.body
                            .ambient
                            .throw_open_tails
                            .push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.body.ambient.throw_capture_vars.push((rv, pspan));
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if matches!(resolved.tail, EffectTail::Param(_) | EffectTail::Infer(_)) {
                if !provided_fields.is_empty() {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            "cannot `provide` context fields around an opaque polymorphic effect `..E` that may require conflicting field types",
                        )
                        .with_primary_label(pspan, "opaque polymorphic effect cannot be shadowed by `provide`"),
                    );
                }
                propagated_ask = true;
                propagated_open_ask = true;
                self.body.ambient.poly_tails.push((resolved.tail, pspan));
            }
        }

        // Guard against an open-row `provide env` silently overwriting outer `Ask` fields (`{ ...$ctx, ...env }`)
        match env_tail {
            RowTail::Param(tp) => {
                let guaranteed = self.body.current_param_lacks.get(&tp);
                for &(field, fspan) in &propagated_ask_fields {
                    if !guaranteed.is_some_and(|s| s.contains(&field)) {
                        let fname = self.interner.resolve(field).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "`provide` environment has an open row tail that is not guaranteed to lack outer `Ask` field `{fname}`"
                                ),
                            )
                            .with_primary_label(fspan, "outer `Ask` field may be overwritten by open `provide` env"),
                        );
                    }
                }
                if propagated_open_ask {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            "cannot use an open-row `provide` environment around a body that propagates polymorphic `Ask` or `..E` effects",
                        )
                        .with_primary_label(env_expr.span, "open `provide` env may conflict with polymorphic `Ask`"),
                    );
                }
            }
            RowTail::Infer(rv) => {
                for &(field, fspan) in &propagated_ask_fields {
                    self.enforce_row_lacks(
                        rv,
                        field,
                        fspan,
                        "`provide` environment may overwrite outer `Ask` field",
                    );
                }
                if propagated_open_ask {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            "cannot use an open-row `provide` environment around a body that propagates polymorphic `Ask` or `..E` effects",
                        )
                        .with_primary_label(env_expr.span, "open `provide` env may conflict with polymorphic `Ask`"),
                    );
                }
            }
            RowTail::Closed | RowTail::Error => {}
        }

        let has_outer_ctx = outer_has_ctx || propagated_ask;
        if propagated_ask {
            self.body.ambient.has_runtime_ctx = true;
        }

        TirExpr {
            ty: body_expr.ty,
            span,
            kind: TirExprKind::Provide {
                env: Box::new(env_expr),
                body: Box::new(body_expr),
                has_outer_ctx,
            },
        }
    }

    pub(super) fn check_try(
        &mut self,
        expr_id: ExprId,
        expected: Option<TyId>,
        span: Span,
    ) -> TirExpr {
        let Expr::Try {
            body,
            catch_binder,
            arms,
        } = &self.hir.exprs[expr_id]
        else {
            return TirExpr {
                ty: self.state.tys.error,
                span,
                kind: TirExprKind::Error,
            };
        };
        let body_id = *body;
        let catch_sym = *catch_binder;
        let arms_clone = arms.clone();

        let join_ty = expected.unwrap_or_else(|| self.unify.fresh_var(&mut self.state.tys));
        self.unify.enter_effect_join(&self.state.tys, &[join_ty]);

        let outer_is_async = self.body.ambient.is_async_ctx;
        let outer_has_ctx = self.body.ambient.has_runtime_ctx;
        let mut try_ambient = AmbientEffects::new(outer_is_async, outer_has_ctx);
        try_ambient.known_ask_fields = self.body.ambient.known_ask_fields.clone();
        let ((mut tir_body, body_abi, open_asks), inner) = self.with_ambient(try_ambient, |this| {
            let expr = this.with_effect_barrier(span, |this| this.check_expr(body_id, join_ty));
            let abi = this.expr_runtime_abi(&expr);
            let open_asks = this.flush_ask_captures(false);
            this.flush_throw_captures(false);
            (expr, abi, open_asks)
        });

        // Propagate all `Ask` requirements (and still-open captures) from `try` body to outer scope
        for (field, (req_ty, req_span)) in inner.ask_fields {
            self.record_ask_field(field, req_ty, req_span);
        }
        self.body
            .ambient
            .ask_open_tails
            .extend(inner.ask_open_tails);
        self.body.ambient.ask_capture_vars.extend(open_asks);
        if let Some(aspan) = inner.performed_ask_span {
            self.body.ambient.performed_ask_span.get_or_insert(aspan);
        }
        if inner.has_runtime_ctx {
            self.body.ambient.has_runtime_ctx = true;
        }

        // Flatten any late-linked `poly_tails` so concrete `Throw` cases/tails are visible here
        let mut inner_throw_cases = inner.throw_cases;
        let mut inner_throw_open_tails = inner.throw_open_tails;
        let mut inner_throw_capture_vars = inner.throw_capture_vars;
        let mut remaining_poly_tails: Vec<(EffectTail, Span)> = Vec::new();
        for (pt, pspan) in inner.poly_tails {
            let resolved =
                self.normalize_and_validate_effect_row(&EffectRow::new(None, None, pt), pspan);
            if let Some(ar) = resolved.ask {
                self.body.ambient.performed_ask_span.get_or_insert(pspan);
                let rec = self.unify.normalize_record_row(&ar);
                for (field, req_ty) in rec.fields {
                    self.record_ask_field(field, req_ty, pspan);
                }
                match rec.tail {
                    RowTail::Param(tp) => {
                        self.body
                            .ambient
                            .ask_open_tails
                            .push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        self.body.ambient.ask_capture_vars.push(AskCapture {
                            rv,
                            span: pspan,
                            from_perform_ask: false,
                        });
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if let Some(vr) = resolved.throw {
                let var = self.unify.normalize_variant_row(&vr);
                for (tag, p) in var.cases {
                    if let Some(&(prev, _)) = inner_throw_cases.get(&tag) {
                        match (prev, p) {
                            (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                            (None, None) => {}
                            _ => {
                                let tname = self.interner.resolve(tag).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "variant tag `#{tname}` thrown with inconsistent payload in `try` body"
                                        ),
                                    )
                                    .with_primary_label(pspan, "payload mismatch"),
                                );
                            }
                        }
                    } else {
                        inner_throw_cases.insert(tag, (p, pspan));
                    }
                }
                match var.tail {
                    RowTail::Param(tp) => {
                        inner_throw_open_tails.push((RowTail::Param(tp), pspan));
                    }
                    RowTail::Infer(rv) => {
                        inner_throw_capture_vars.push((rv, pspan));
                    }
                    RowTail::Closed | RowTail::Error => {}
                }
            }
            if matches!(resolved.tail, EffectTail::Param(_) | EffectTail::Infer(_)) {
                remaining_poly_tails.push((resolved.tail, pspan));
            }
        }

        let has_opaque_poly_throw = !remaining_poly_tails.is_empty()
            || !inner.throw_ty_params.is_empty()
            || !inner.throw_opaque_tys.is_empty();
        let body_has_open_tail = !inner_throw_open_tails.is_empty()
            || !inner_throw_capture_vars.is_empty()
            || has_opaque_poly_throw;
        self.body
            .ambient
            .poly_tails
            .extend(remaining_poly_tails.iter().copied());

        // Deduplicate rigid polymorphic `Throw` row tails (`..R1`, `..R2`, ...)
        let mut distinct_rigid_tails: Vec<(TypeParamId, Span)> = Vec::new();
        for &(tail, tspan) in &inner_throw_open_tails {
            if let RowTail::Param(tp) = tail
                && !distinct_rigid_tails.iter().any(|&(prev, _)| prev == tp)
            {
                distinct_rigid_tails.push((tp, tspan));
            }
        }

        let inspects_error = catch_sym.is_some()
            || arms_clone
                .iter()
                .any(|arm| !matches!(self.hir.pats[arm.pat], Pat::Wildcard));
        let mut invalid_inspect = false;
        if inspects_error {
            if has_opaque_poly_throw {
                invalid_inspect = true;
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0402,
                        "cannot inspect or narrow errors from polymorphic effect `..E` or unconstrained `Task` error type",
                    )
                    .with_primary_label(span, "opaque polymorphic error cannot be matched or bound")
                    .with_note("use catch-all `catch _ { _ => ... }` to handle opaque polymorphic errors"),
                );
            }
            if distinct_rigid_tails.len() > 1 {
                invalid_inspect = true;
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0311,
                        "cannot merge multiple distinct polymorphic `Throw` row tails in `try ... catch`",
                    )
                    .with_primary_label(span, "multiple distinct open `Throw` row tails")
                    .with_note("use catch-all `catch _ { _ => ... }` or handle each row tail separately"),
                );
            }
            for &(tp, tspan) in &distinct_rigid_tails {
                let guaranteed = self.body.current_param_lacks.get(&tp);
                for &tag in inner_throw_cases.keys() {
                    if !guaranteed.is_some_and(|s| s.contains(&tag)) {
                        invalid_inspect = true;
                        let tname = self.interner.resolve(tag).to_owned();
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0311,
                                format!(
                                    "polymorphic `Throw` row tail is not guaranteed to lack variant tag `#{tname}` in `try ... catch`"
                                ),
                            )
                            .with_primary_label(tspan, "missing lacks constraint for thrown variant"),
                        );
                    }
                }
            }
        }

        let has_extra_open_tail = has_opaque_poly_throw || distinct_rigid_tails.len() > 1;
        // Construct the variant type thrown by `body`
        let mut thrown_cases = fx_index_map();
        for (&tag, &(payload, _)) in &inner_throw_cases {
            thrown_cases.insert(tag, payload);
        }
        let thrown_tail = inner_throw_open_tails.first().map_or_else(
            || {
                inner_throw_capture_vars
                    .first()
                    .map_or(RowTail::Closed, |&(rv, _)| RowTail::Infer(rv))
            },
            |&(t, _)| t,
        );
        // Merge all `throw_capture_vars` into `thrown_tail` (when inspecting/binding errors) so
        // no inferred throw tail is silently dropped by `.first()` or lost on catch-all rethrow!
        if !invalid_inspect && inspects_error {
            for &(rv, rspan) in &inner_throw_capture_vars {
                if thrown_tail != RowTail::Infer(rv) {
                    let target_row = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        thrown_tail,
                    )));
                    let cap_row = self.state.tys.alloc(TyKind::Variant(VariantRow::open(
                        fx_index_map(),
                        RowTail::Infer(rv),
                    )));
                    self.unify_in_container(target_row, cap_row, rspan);
                }
            }
            if let RowTail::Infer(rv) = thrown_tail {
                for &tag in thrown_cases.keys() {
                    self.enforce_row_lacks(
                        rv,
                        tag,
                        span,
                        "`try ... catch` thrown variant row tail duplicates tag",
                    );
                }
            }
        }
        let has_error_throw = inner_throw_open_tails
            .iter()
            .any(|&(t, _)| t == RowTail::Error);
        let thrown_ty = if invalid_inspect || has_error_throw {
            self.state.tys.error
        } else if thrown_cases.is_empty() && !body_has_open_tail {
            self.state.tys.never
        } else {
            self.state
                .tys
                .alloc(TyKind::Variant(VariantRow::open(thrown_cases, thrown_tail)))
        };

        let tir_catch_binder = self
            .rf
            .try_catch_locals
            .get(&expr_id)
            .copied()
            .and_then(|lid| {
                self.local_tys.insert(lid, thrown_ty);
                catch_sym.map(|b| (lid, b.sym))
            });

        let mut any_non_never = {
            let bhead = self.expand_head(tir_body.ty);
            !matches!(self.state.tys.get(bhead), TyKind::Never)
        };

        let mut handled_tags: FxIndexSet<Symbol> = fx_index_set();
        let mut has_catch_all = false;
        let mut tir_arms = Vec::with_capacity(arms_clone.len());
        let mut arm_abis = Vec::with_capacity(arms_clone.len());
        let allow_unknown_tag_pat = !inner_throw_capture_vars.is_empty() && !invalid_inspect;

        for arm in &arms_clone {
            let arm_span = Span::new(self.hir.file, arm.range);

            // E0411: reject catching a variant tag never concretely thrown by `try` body
            // (including inventing concrete tags out of an opaque polymorphic `..V` / `..E` tail).
            let has_impossible_tag = if invalid_inspect {
                false
            } else {
                self.check_try_arm_tags(arm.pat, &inner_throw_cases, allow_unknown_tag_pat)
            };

            let pat_ty = if has_impossible_tag {
                self.state.tys.error
            } else {
                self.compute_row_narrowed_ty(thrown_ty, arm.pat, &handled_tags, has_extra_open_tail)
                    .unwrap_or(thrown_ty)
            };
            let tir_pat = self.bind_pat_ty(arm.pat, pat_ty, true);

            if arm.guard.is_none() {
                if self.is_pat_catch_all(arm.pat) {
                    has_catch_all = true;
                }
                self.record_handled_variant_tags(arm.pat, &mut handled_tags);
            }

            let tir_guard = arm.guard.map(|g| self.check_expr(g, self.state.tys.bool));
            let tir_arm_body = self.check_expr(arm.body, join_ty);
            let arm_abi = self.expr_runtime_abi(&tir_arm_body);
            let ab_head = self.expand_head(tir_arm_body.ty);
            if !matches!(self.state.tys.get(ab_head), TyKind::Never) {
                any_non_never = true;
            }

            tir_arms.push(TirMatchArm {
                pat: tir_pat,
                guard: tir_guard,
                body: tir_arm_body,
                span: arm_span,
            });
            arm_abis.push(arm_abi);
        }
        self.unify.exit_effect_join();
        if any_non_never && let Some(target_rabi) = self.fn_abi_from_ty(join_ty) {
            let bhead = self.expand_head(tir_body.ty);
            if !matches!(self.state.tys.get(bhead), TyKind::Never)
                && let Some(actual) = body_abi
            {
                tir_body = self.adapt_fn_expr_from_abi(tir_body, &actual, &target_rabi);
                tir_body.ty = join_ty;
            }
            for (arm, actual_opt) in tir_arms.iter_mut().zip(arm_abis) {
                let ahead = self.expand_head(arm.body.ty);
                if !matches!(self.state.tys.get(ahead), TyKind::Never)
                    && let Some(actual) = actual_opt
                {
                    let prev = std::mem::replace(
                        &mut arm.body,
                        TirExpr {
                            ty: self.state.tys.error,
                            span: arm.span,
                            kind: TirExprKind::Error,
                        },
                    );
                    arm.body = self.adapt_fn_expr_from_abi(prev, &actual, &target_rabi);
                    arm.body.ty = join_ty;
                }
            }
        }

        // Propagate uncaught errors to outer scope
        if !has_catch_all {
            for (tag, (payload, tspan)) in inner_throw_cases {
                if !handled_tags.contains(&tag) {
                    self.record_throw_case(tag, payload, tspan);
                }
            }
            self.body
                .ambient
                .throw_open_tails
                .extend(inner_throw_open_tails);
            // Subtract `handled_tags` from each normalized throw capture var before propagating
            // so tags unified by the `catch` arms themselves do not leak as uncaught outer throws.
            for (rv, rspan) in inner_throw_capture_vars {
                let flat = self
                    .unify
                    .normalize_variant_row(&VariantRow::open(fx_index_map(), RowTail::Infer(rv)));
                for (tag, payload) in flat.cases {
                    if !handled_tags.contains(&tag) {
                        self.record_throw_case(tag, payload, rspan);
                    }
                }
                match flat.tail {
                    RowTail::Param(tp) => {
                        self.body
                            .ambient
                            .throw_open_tails
                            .push((RowTail::Param(tp), rspan));
                    }
                    RowTail::Error => {
                        self.body
                            .ambient
                            .throw_open_tails
                            .push((RowTail::Error, rspan));
                    }
                    RowTail::Infer(rem_rv) => {
                        self.body.ambient.throw_capture_vars.push((rem_rv, rspan));
                    }
                    RowTail::Closed => {}
                }
            }
            self.body
                .ambient
                .throw_ty_params
                .extend(inner.throw_ty_params);
            self.body
                .ambient
                .throw_opaque_tys
                .extend(inner.throw_opaque_tys);
        }

        let final_res = if any_non_never || expected.is_some() {
            join_ty
        } else {
            tir_body.ty
        };
        let final_scrut = self.unify.normalize(&mut self.state.tys, thrown_ty);
        TirExpr {
            ty: self.unify.normalize(&mut self.state.tys, final_res),
            span,
            kind: TirExprKind::Try {
                body: Box::new(tir_body),
                catch_binder: tir_catch_binder,
                scrutinee_ty: final_scrut,
                arms: tir_arms,
            },
        }
    }

    pub(super) fn check_try_arm_tags(
        &mut self,
        pat_id: PatId,
        thrown_cases: &FxIndexMap<Symbol, (Option<TyId>, Span)>,
        body_has_open_tail: bool,
    ) -> bool {
        if body_has_open_tail {
            return false;
        }
        match &self.hir.pats[pat_id] {
            Pat::Variant { tag, .. } => {
                if !thrown_cases.contains_key(tag) {
                    let pspan = self.hir.source_map.pat_span(pat_id);
                    let tname = self.interner.resolve(*tag).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0411,
                            format!(
                                "catch arm handles variant `#{tname}` which is never thrown by the `try` body"
                            ),
                        )
                        .with_primary_label(pspan, "never thrown in `try` block"),
                    );
                    true
                } else {
                    false
                }
            }
            Pat::Or(alts) => {
                let mut bad = false;
                for &alt in alts {
                    if self.check_try_arm_tags(alt, thrown_cases, body_has_open_tail) {
                        bad = true;
                    }
                }
                bad
            }
            _ => false,
        }
    }

    pub(super) fn check_throw_expr(&mut self, expr_id: ExprId, span: Span) -> TirExpr {
        let inner = self.synth_expr(expr_id);
        let head = self.expand_head(inner.ty);
        let track_infer = !matches!(self.hir.exprs[expr_id], Expr::Variant { .. });
        match self.state.tys.get(head) {
            TyKind::Variant(_) | TyKind::Never | TyKind::Error => {
                self.merge_throw_ty(head, span, track_infer);
            }
            TyKind::Infer(_) => {
                self.merge_throw_ty(head, span, true);
            }
            _ => {
                let found = self.state.tys.display(head, self.interner);
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0300,
                        format!("`throw` requires a variant value, found `{found}`"),
                    )
                    .with_primary_label(inner.span, "expected variant value"),
                );
            }
        }
        inner
    }

    pub(super) fn enforce_row_lacks(
        &mut self,
        rv: RowVarId,
        label: Symbol,
        span: Span,
        reason: &str,
    ) {
        match self.unify.add_row_lacks(rv, label) {
            Ok(()) => {}
            Err(RowLacksConflict::AlreadyPresent) => {
                let lname = self.interner.resolve(label).to_owned();
                self.state.diagnostics.push(
                    Diagnostic::error(ErrorCode::E0311, format!("{reason} `{lname}`"))
                        .with_primary_label(span, "row lacks constraint violation"),
                );
            }
            Err(RowLacksConflict::ParamTail(tp)) => {
                let allowed = self
                    .body
                    .current_param_lacks
                    .get(&tp)
                    .is_some_and(|s| s.contains(&label));
                if !allowed {
                    let lname = self.interner.resolve(label).to_owned();
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0311,
                            format!("{reason} `{lname}`: open row tail is not guaranteed to lack `{lname}`"),
                        )
                        .with_primary_label(span, "missing row lacks constraint"),
                    );
                }
            }
        }
    }

    pub(super) fn normalize_and_validate_effect_row(
        &mut self,
        eff: &EffectRow,
        span: Span,
    ) -> EffectRow {
        let ctx = UnifyCtx {
            interner: self.interner,
            transparent_scopes: &self.body.transparent_scopes,
            param_lacks: &self.body.current_param_lacks,
        };
        self.unify.normalize_and_validate_effect_row(
            &mut self.state.tys,
            ctx,
            eff,
            span,
            &mut self.state.diagnostics,
        )
    }

    pub(super) fn effect_row_from_ambient(&mut self, ambient: &AmbientEffects) -> EffectRow {
        let mut ask_fields = fx_index_map();
        for (&k, &(v, _)) in &ambient.ask_fields {
            ask_fields.insert(k, v);
        }
        let mut ask_tail = RowTail::Closed;
        for &(t, tspan) in &ambient.ask_open_tails {
            if ask_tail == RowTail::Closed {
                ask_tail = t;
            } else if t != RowTail::Closed && t != ask_tail {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "specialized function cannot combine multiple distinct open `Ask` row tails",
                    )
                    .with_primary_label(tspan, "conflicting open `Ask` row tail"),
                );
            }
        }
        let mut throw_cases = fx_index_map();
        for (&tag, &(p, _)) in &ambient.throw_cases {
            throw_cases.insert(tag, p);
        }
        let mut throw_tail = RowTail::Closed;
        for &(t, tspan) in &ambient.throw_open_tails {
            if t == RowTail::Error {
                continue;
            }
            if throw_tail == RowTail::Closed {
                throw_tail = t;
            } else if t != RowTail::Closed && t != throw_tail {
                self.state.diagnostics.push(
                    Diagnostic::error(
                        ErrorCode::E0503,
                        "specialized function cannot combine multiple distinct open `Throw` row tails",
                    )
                    .with_primary_label(tspan, "conflicting open `Throw` row tail"),
                );
            }
        }
        for &(_, tspan) in &ambient.throw_ty_params {
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0503,
                    "specialized function cannot infer an unconstrained `Task` error type parameter; declare explicit effects",
                )
                .with_primary_label(tspan, "unconstrained error type parameter"),
            );
        }
        for &(oty, tspan) in &ambient.throw_opaque_tys {
            let ty_str = self.state.tys.display(oty, self.interner);
            self.state.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0402,
                    format!(
                        "specialized function cannot propagate opaque `Task` error type `{ty_str}` outside its defining module"
                    ),
                )
                .with_primary_label(tspan, "opaque `Task` error awaited here"),
            );
        }
        let mut eff_tail = EffectTail::Closed;
        let mut performed_ask = ambient.performed_ask_span;
        for &(pt, pspan) in &ambient.poly_tails {
            let resolved =
                self.normalize_and_validate_effect_row(&EffectRow::new(None, None, pt), pspan);
            if let Some(ar) = resolved.ask {
                performed_ask.get_or_insert(pspan);
                let flat = self.unify.normalize_record_row(&ar);
                for (k, v) in flat.fields {
                    if let Some(&prev) = ask_fields.get(&k) {
                        self.unify_in_container(prev, v, pspan);
                    } else {
                        ask_fields.insert(k, v);
                    }
                }
                if flat.tail != RowTail::Closed {
                    if ask_tail == RowTail::Closed {
                        ask_tail = flat.tail;
                    } else if ask_tail != flat.tail {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "specialized function cannot combine multiple distinct open `Ask` row tails",
                            )
                            .with_primary_label(pspan, "conflicting open `Ask` row tail"),
                        );
                    }
                }
            }
            if let Some(vr) = resolved.throw {
                let flat = self.unify.normalize_variant_row(&vr);
                for (tag, p) in flat.cases {
                    if let Some(&prev) = throw_cases.get(&tag) {
                        match (prev, p) {
                            (Some(t1), Some(t2)) => self.unify_in_container(t1, t2, pspan),
                            (None, None) => {}
                            _ => {
                                let tname = self.interner.resolve(tag).to_owned();
                                self.state.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0312,
                                        format!(
                                            "variant tag `#{tname}` thrown with inconsistent payload"
                                        ),
                                    )
                                    .with_primary_label(pspan, "payload mismatch"),
                                );
                            }
                        }
                    } else {
                        throw_cases.insert(tag, p);
                    }
                }
                if flat.tail != RowTail::Closed {
                    if throw_tail == RowTail::Closed {
                        throw_tail = flat.tail;
                    } else if throw_tail != flat.tail {
                        self.state.diagnostics.push(
                            Diagnostic::error(
                                ErrorCode::E0503,
                                "specialized function cannot combine multiple distinct open `Throw` row tails",
                            )
                            .with_primary_label(pspan, "conflicting open `Throw` row tail"),
                        );
                    }
                }
            }
            if resolved.tail != EffectTail::Closed {
                if eff_tail == EffectTail::Closed {
                    eff_tail = resolved.tail;
                } else if eff_tail != resolved.tail {
                    self.state.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0503,
                            "specialized function cannot combine multiple distinct polymorphic effect tails",
                        )
                        .with_primary_label(pspan, "conflicting effect row tail"),
                    );
                }
            }
        }
        let ask =
            (!ask_fields.is_empty() || ask_tail != RowTail::Closed || performed_ask.is_some())
                .then(|| RecordRow::open(ask_fields, ask_tail));
        let throw = (!throw_cases.is_empty() || throw_tail != RowTail::Closed)
            .then(|| VariantRow::open(throw_cases, throw_tail));
        EffectRow::new(ask, throw, eff_tail)
    }
}
