//! Stateless `std:type` compile-time reflection primitives and nominal module declaration lookup.
//!
//! All operations expand `type` aliases via [`HeadExpander::aliases_only`] so `opaque type`
//! nominal boundaries are strictly preserved.

use yuzu_base::{FxIndexSet, Interner, Span};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::Visibility;
use yuzu_resolve::{DefId, DefKind, ModMember, ResolvedProject, ScopeOwner, StdBuiltinFn};

use crate::comptime_api::ComptimeValue;
use crate::ty::{HeadExpander, TyId, TyInterner, TyKind, extract_option_inner};

/// Evaluate a boolean `std:type` type predicate (`Type::is*`), returning `None` if `builtin` is
/// not a unary predicate.
#[must_use]
pub fn eval_type_predicate(
    tys: &mut TyInterner,
    interner: &Interner,
    builtin: StdBuiltinFn,
    target_ty: TyId,
) -> Option<bool> {
    let head = HeadExpander::aliases_only().expand_static(tys, target_ty);
    Some(match builtin {
        StdBuiltinFn::TypeIsOpaque => matches!(tys.get(head), TyKind::Opaque { .. }),
        StdBuiltinFn::TypeIsRecord => matches!(tys.get(head), TyKind::Record(_)),
        StdBuiltinFn::TypeIsVariant => matches!(tys.get(head), TyKind::Variant(_)),
        StdBuiltinFn::TypeIsOption => extract_option_inner(tys, interner, head).is_some(),
        StdBuiltinFn::TypeIsArray => matches!(tys.get(head), TyKind::Array(_)),
        StdBuiltinFn::TypeIsTuple => matches!(tys.get(head), TyKind::Tuple(_)),
        StdBuiltinFn::TypeIsDict => matches!(tys.get(head), TyKind::Dict(_, _)),
        StdBuiltinFn::TypeIsPrimitive => matches!(
            tys.get(head),
            TyKind::Unit
                | TyKind::Bool
                | TyKind::Int
                | TyKind::Float
                | TyKind::BigInt
                | TyKind::String
        ),
        _ => return None,
    })
}

/// Evaluate `Type::fields(T)` with strict opaque boundary enforcement (`E0510`).
pub fn eval_type_fields(
    tys: &mut TyInterner,
    interner: &Interner,
    target_ty: TyId,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Vec<ComptimeValue>> {
    let head = HeadExpander::aliases_only().expand_static(tys, target_ty);
    match tys.get(head).clone() {
        TyKind::Record(row) => Some(
            row.fields
                .into_iter()
                .map(|(sym, fty)| ComptimeValue::FieldMeta {
                    name: interner.resolve(sym).to_owned(),
                    ty: fty,
                })
                .collect(),
        ),
        _ => {
            let ty_str = tys.display(head, interner);
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0510,
                    format!("`Type::fields` requires a record type, found `{ty_str}`"),
                )
                .with_primary_label(
                    span,
                    "invalid reflection target (opaque types cannot be inspected)",
                ),
            );
            None
        }
    }
}

/// Evaluate `Type::variants(T)` with strict opaque boundary enforcement (`E0510`).
pub fn eval_type_variants(
    tys: &mut TyInterner,
    interner: &Interner,
    target_ty: TyId,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Vec<ComptimeValue>> {
    let head = HeadExpander::aliases_only().expand_static(tys, target_ty);
    match tys.get(head).clone() {
        TyKind::Variant(row) => Some(
            row.cases
                .into_iter()
                .map(|(sym, pty)| ComptimeValue::VariantMeta {
                    tag: interner.resolve(sym).to_owned(),
                    has_payload: pty.is_some(),
                    payload_ty: pty,
                })
                .collect(),
        ),
        _ => {
            let ty_str = tys.display(head, interner);
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0510,
                    format!("`Type::variants` requires a variant type, found `{ty_str}`"),
                )
                .with_primary_label(span, "invalid reflection target"),
            );
            None
        }
    }
}

/// Evaluate `Type::inner(T)` for `Option<U>` or `Array<U>` (`E0510` otherwise).
pub fn eval_type_inner(
    tys: &mut TyInterner,
    interner: &Interner,
    target_ty: TyId,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<TyId> {
    let head = HeadExpander::aliases_only().expand_static(tys, target_ty);
    if let Some(inner) = extract_option_inner(tys, interner, head) {
        Some(inner)
    } else if let TyKind::Array(elem) = tys.get(head) {
        Some(*elem)
    } else {
        let ty_str = tys.display(head, interner);
        diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0510,
                format!("`Type::inner` requires `Option<T>` or `Array<T>`, found `{ty_str}`"),
            )
            .with_primary_label(span, "invalid reflection target"),
        );
        None
    }
}

/// Read/write compiler environment needed to resolve nominal module declarations via `std:type`.
pub struct ReflectEnv<'a> {
    pub resolved: &'a ResolvedProject,
    pub tys: &'a mut TyInterner,
    pub interner: &'a Interner,
    pub caller_scopes: &'a FxIndexSet<ScopeOwner>,
    pub diagnostics: &'a mut Vec<Diagnostic>,
}

impl std::fmt::Debug for ReflectEnv<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ReflectEnv").finish_non_exhaustive()
    }
}

/// Check whether `member` declared in `owner_scope` is lexically accessible from `caller_scopes`
/// under normal Yuzu module visibility rules.
#[must_use]
pub fn is_decl_accessible_from(
    resolved: &ResolvedProject,
    owner_scope: ScopeOwner,
    member: ModMember,
    caller_scopes: &FxIndexSet<ScopeOwner>,
) -> bool {
    if caller_scopes.contains(&owner_scope) {
        return true;
    }
    if member.visibility != Visibility::Public {
        return false;
    }
    let mut cur = owner_scope;
    loop {
        match cur {
            ScopeOwner::File(_) => {
                return caller_scopes.contains(&cur)
                    || resolved.public_defs.contains(&member.def_id);
            }
            ScopeOwner::InlineMod(mod_def_id) => {
                let mod_def = &resolved.defs[mod_def_id.0 as usize];
                let parent = mod_def.owner;
                if caller_scopes.contains(&parent) {
                    return true;
                }
                if mod_def.visibility != Visibility::Public {
                    return resolved.public_defs.contains(&member.def_id);
                }
                cur = parent;
            }
        }
    }
}

/// Look up an accessible function declaration `<decl_name>` inside the defining module of an
/// `opaque type` or `extern type` relative to `env.caller_scopes`.
pub fn resolve_type_decl(
    env: &mut ReflectEnv<'_>,
    target_ty: TyId,
    decl_name: &str,
    span: Span,
    emit_error: bool,
) -> Option<DefId> {
    let head = HeadExpander::aliases_only().expand_static(env.tys, target_ty);
    let owner = match env.tys.get(head) {
        TyKind::Opaque { def_id, .. } => env.tys.opaque_defs.get(def_id).map(|i| i.owner),
        TyKind::Extern { def_id, .. } => env.resolved.defs.get(def_id.0 as usize).map(|d| d.owner),
        _ => None,
    };
    let Some(owner_scope) = owner else {
        if emit_error {
            let ty_str = env.tys.display(head, env.interner);
            env.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!(
                        "`Type::callDecl` cannot look up `{decl_name}` on non-nominal type `{ty_str}`"
                    ),
                )
                .with_primary_label(span, "no defining module for type"),
            );
        }
        return None;
    };

    let decl_sym = env.interner.lookup(decl_name);
    let member = decl_sym.and_then(|sym| {
        env.resolved
            .mod_members
            .get(&owner_scope)
            .and_then(|members| members.get(&sym))
            .copied()
    });

    match member {
        Some(m)
            if matches!(m.kind, DefKind::Fn | DefKind::ExternFn)
                && is_decl_accessible_from(env.resolved, owner_scope, m, env.caller_scopes) =>
        {
            Some(m.def_id)
        }
        Some(m) if emit_error => {
            env.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!(
                        "declaration `{decl_name}` on target type is not accessible from this scope"
                    ),
                )
                .with_primary_label(
                    span,
                    "cannot invoke inaccessible declaration via `Type::callDecl`",
                )
                .with_secondary_label(m.span, "defined here"),
            );
            None
        }
        None if emit_error => {
            let ty_str = env.tys.display(head, env.interner);
            env.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!("declaration `{decl_name}` not found in defining module of `{ty_str}`"),
                )
                .with_primary_label(span, "missing declaration"),
            );
            None
        }
        _ => None,
    }
}
