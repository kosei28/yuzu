//! Public reachability computation and Private-in-Public (`E0208`) enforcement.

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, fx_index_set};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::{
    EffectItem, FnSig, ItemId, ItemKind, ModuleHir, TypeArg, TypeExpr, TypeExprId, Visibility,
};

use crate::ProjectState;
use crate::def::{DefId, DefInfo, DefKind, ModMembersMap, Res, ResolvedFile, ScopeOwner};

/// Compute all [`DefId`]s publicly reachable from each file's root exports (including `pub use`).
pub(crate) fn compute_public_defs(
    order: &[FileId],
    mod_members: &ModMembersMap,
    defs: &[DefInfo],
) -> FxIndexSet<DefId> {
    let mut public_defs = fx_index_set();
    let mut worklist: Vec<ScopeOwner> = order.iter().map(|&f| ScopeOwner::File(f)).collect();
    let mut visited_scopes: FxIndexSet<ScopeOwner> = fx_index_set();

    while let Some(scope) = worklist.pop() {
        if !visited_scopes.insert(scope) {
            continue;
        }
        let Some(members) = mod_members.get(&scope) else {
            continue;
        };
        for member in members.values() {
            if member.visibility != Visibility::Public {
                continue;
            }
            if defs[member.def_id.0 as usize].visibility != Visibility::Public {
                continue;
            }
            public_defs.insert(member.def_id);
            match member.kind {
                DefKind::Mod => worklist.push(ScopeOwner::InlineMod(member.def_id)),
                DefKind::FileMod => {
                    worklist.push(ScopeOwner::File(defs[member.def_id.0 as usize].file));
                }
                _ => {}
            }
        }
    }

    public_defs
}

/// Enforce Private-in-Public (`E0208`): a publicly reachable `fn`, `extern fn`, `const`, or `type`
/// signature must not expose a non-publicly-reachable type definition.
pub(crate) fn check_private_in_public(
    hirs: &FxIndexMap<FileId, &ModuleHir>,
    order: &[FileId],
    state: &ProjectState,
    public_defs: &FxIndexSet<DefId>,
    interner: &Interner,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut cx = PipChecker {
        state,
        public_defs,
        interner,
        diagnostics,
    };
    for &file_id in order {
        let (Some(&hir), Some(rf)) = (hirs.get(&file_id), state.files.get(&file_id)) else {
            continue;
        };
        cx.check_items(hir, rf, &hir.root_items);
    }
}

struct PipChecker<'a> {
    state: &'a ProjectState,
    public_defs: &'a FxIndexSet<DefId>,
    interner: &'a Interner,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl PipChecker<'_> {
    fn check_items(&mut self, hir: &ModuleHir, rf: &ResolvedFile, items: &[ItemId]) {
        for &item_id in items {
            let item = &hir.items[item_id];
            match &item.kind {
                ItemKind::Mod(m) => {
                    // Recurse into private mods because they may contain `pub` items re-exported via `pub use`.
                    self.check_items(hir, rf, &m.items);
                }
                ItemKind::ExternBlock(eb) => {
                    for (idx, ef) in eb.fns.iter().enumerate() {
                        if let Some(&ef_def) = rf.extern_fn_defs.get(&(item_id, idx))
                            && self.public_defs.contains(&ef_def)
                        {
                            self.check_fn_sig(hir, rf, &ef.sig);
                        }
                    }
                }
                ItemKind::Fn(f) => {
                    if let Some(&def_id) = rf.item_defs.get(&item_id)
                        && self.public_defs.contains(&def_id)
                    {
                        self.check_fn_sig(hir, rf, &f.sig);
                    }
                }
                ItemKind::Const(c) => {
                    if let Some(&def_id) = rf.item_defs.get(&item_id)
                        && self.public_defs.contains(&def_id)
                    {
                        self.check_type(hir, rf, c.ty);
                    }
                }
                ItemKind::TypeAlias(t) => {
                    if let Some(&def_id) = rf.item_defs.get(&item_id)
                        && self.public_defs.contains(&def_id)
                    {
                        self.check_type(hir, rf, t.ty);
                    }
                }
                // `OpaqueType`'s underlying representation is intentionally private.
                ItemKind::OpaqueType(_) | ItemKind::ExternType(_) | ItemKind::Use(_) => {}
            }
        }
    }

    fn check_fn_sig(&mut self, hir: &ModuleHir, rf: &ResolvedFile, sig: &FnSig) {
        for p in &sig.params {
            self.check_type(hir, rf, p.ty);
        }
        self.check_type(hir, rf, sig.ret_ty);
        for eff in sig.effects.iter().flatten() {
            match eff {
                EffectItem::Ask(t) | EffectItem::Throw(t) => self.check_type(hir, rf, *t),
                EffectItem::RowVar(_) => {}
            }
        }
    }

    fn check_type(&mut self, hir: &ModuleHir, rf: &ResolvedFile, ty_id: TypeExprId) {
        match &hir.types[ty_id] {
            TypeExpr::Path { args, .. } => {
                if let Some(&Res::Def(kind, target_def)) = rf.type_res.get(&ty_id)
                    && kind.is_type()
                    && !self.public_defs.contains(&target_def)
                {
                    let span = hir.source_map.type_span(ty_id);
                    let def_info = &self.state.defs[target_def.0 as usize];
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0208,
                            format!(
                                "private type `{}` cannot be exposed in public API",
                                def_info.name.display(self.interner)
                            ),
                        )
                        .with_primary_label(span, "private type exposed here")
                        .with_secondary_label(def_info.span, "type is private here"),
                    );
                }
                for arg in args {
                    if let TypeArg::Type(t) = arg {
                        self.check_type(hir, rf, *t);
                    }
                }
            }
            TypeExpr::Tuple(elems) => {
                for &e in elems {
                    self.check_type(hir, rf, e);
                }
            }
            TypeExpr::Record { fields, .. } => {
                for &(_, fty) in fields {
                    self.check_type(hir, rf, fty);
                }
            }
            TypeExpr::Variant { cases, .. } => {
                for &(_, payload) in cases {
                    if let Some(p) = payload {
                        self.check_type(hir, rf, p);
                    }
                }
            }
            TypeExpr::Fn {
                params,
                ret,
                effects,
                ..
            } => {
                for &p in params {
                    self.check_type(hir, rf, p);
                }
                self.check_type(hir, rf, *ret);
                for eff in effects {
                    match eff {
                        EffectItem::Ask(t) | EffectItem::Throw(t) => self.check_type(hir, rf, *t),
                        EffectItem::RowVar(_) => {}
                    }
                }
            }
            TypeExpr::Unit | TypeExpr::Error => {}
        }
    }
}
