//! Single source of truth for JS export naming conventions, dual-export predicates, and
//! deterministic module-level identifier allocation.

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, fx_index_map, fx_index_set};
use yuzu_hir::Visibility;
use yuzu_ty::{DefId, ScopeOwner, TirExternFn, TirFn, TirItem, TirReexport, TyInterner};

use crate::extern_abi::{extern_returns_task, fn_returns_task};
use crate::hygiene::sanitize_ident;

/// Reserved output subdirectory holding emitted `_std/*.mjs` runtime helpers.
pub const STD_OUT_DIR_NAME: &str = "_std";

/// Internal ESM export name for a root `pub async fn`, `Task`-returning `pub fn`, `pub extern`
/// async/`Task` function, or file-root re-export of a same-file async/`Task` function.
/// Cross-file Yuzu callers import this symbol directly to preserve `$yuzuTask` / `$yuzuBox` ABI.
#[must_use]
pub fn async_internal_export_name(def_id: DefId) -> String {
    format!("$yuzu_async_{}", def_id.0)
}

/// Internal ESM export alias synthesized when a cross-file specialized function references a
/// private helper function or `const` defined in another module.
#[must_use]
pub fn private_export_name(def_id: DefId) -> String {
    format!("$yuzu_priv_{}", def_id.0)
}

/// Return `true` when a root-level `TirFn` emits both an internal `$yuzu_async_<id>` binding
/// (for Yuzu callers) and a public JS `export async function` Promise wrapper.
#[must_use]
pub fn is_dual_exported_fn(f: &TirFn, tys: &mut TyInterner) -> bool {
    f.visibility == Visibility::Public && (f.is_async || fn_returns_task(f, tys))
}

/// Return `true` when a root-level `TirExternFn` emits both an internal `$yuzu_async_<id>` binding
/// and a public JS `export async function` Promise wrapper.
#[must_use]
pub fn is_dual_exported_extern(ef: &TirExternFn, tys: &mut TyInterner) -> bool {
    ef.visibility == Visibility::Public && (ef.is_async || extern_returns_task(ef, tys))
}

/// Deterministic table of JS identifiers allocated for all definitions and synthetic bindings in
/// one emitted ES module.
#[derive(Clone, Debug)]
pub(crate) struct ModuleNames {
    def_names: FxIndexMap<DefId, String>,
    used: FxIndexSet<String>,
}

impl ModuleNames {
    /// Assign unique JS identifiers for every definition in `root_items`:
    /// - Pass 1 reserves clean names for root-level declarations so public exports stay stable.
    /// - Pass 2 mangles nested inline `mod` items (`A__b`) and disambiguates collisions (`A__b$1`).
    pub(crate) fn collect(
        file: FileId,
        root_items: &[TirItem],
        reexports: &[TirReexport],
        tys: &mut TyInterner,
        interner: &Interner,
    ) -> Self {
        let mut names = Self {
            def_names: fx_index_map(),
            used: fx_index_set(),
        };

        for reexp in reexports {
            if reexp.owner == ScopeOwner::File(file) {
                let seg = sanitize_ident(interner.resolve(reexp.alias));
                names.used.insert(seg);
            }
        }

        for item in root_items {
            match item {
                TirItem::Mod(m) => {
                    let seg = sanitize_ident(interner.resolve(m.name));
                    let name = names.alloc_unique(seg);
                    names.def_names.insert(m.def_id, name);
                }
                TirItem::Fn(f) => {
                    let seg = sanitize_ident(interner.resolve(f.name));
                    if is_dual_exported_fn(f, tys) {
                        names.used.insert(seg);
                        let internal = names.alloc_unique(async_internal_export_name(f.def_id));
                        names.def_names.insert(f.def_id, internal);
                    } else {
                        let name = names.alloc_unique(seg);
                        names.def_names.insert(f.def_id, name);
                    }
                }
                TirItem::Const(c) => {
                    let seg = sanitize_ident(interner.resolve(c.name));
                    let name = names.alloc_unique(seg);
                    names.def_names.insert(c.def_id, name);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        let seg = sanitize_ident(interner.resolve(ef.name));
                        if is_dual_exported_extern(ef, tys) {
                            names.used.insert(seg);
                            let internal =
                                names.alloc_unique(async_internal_export_name(ef.def_id));
                            names.def_names.insert(ef.def_id, internal);
                        } else {
                            let name = names.alloc_unique(seg);
                            names.def_names.insert(ef.def_id, name);
                        }
                    }
                }
            }
        }

        for item in root_items {
            if let TirItem::Mod(m) = item {
                let seg = interner.resolve(m.name).to_owned();
                names.collect_nested(&m.items, &[seg], interner);
            }
        }

        names
    }

    fn collect_nested(&mut self, items: &[TirItem], prefix: &[String], interner: &Interner) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    let seg = interner.resolve(m.name).to_owned();
                    let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                    let name = self.alloc_unique(base);
                    self.def_names.insert(m.def_id, name);
                    let mut next_prefix = prefix.to_vec();
                    next_prefix.push(seg);
                    self.collect_nested(&m.items, &next_prefix, interner);
                }
                TirItem::Fn(f) => {
                    let seg = interner.resolve(f.name).to_owned();
                    let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                    let name = self.alloc_unique(base);
                    self.def_names.insert(f.def_id, name);
                }
                TirItem::Const(c) => {
                    let seg = interner.resolve(c.name).to_owned();
                    let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                    let name = self.alloc_unique(base);
                    self.def_names.insert(c.def_id, name);
                }
                TirItem::ExternBlock(eb) => {
                    for ef in &eb.fns {
                        let seg = interner.resolve(ef.name).to_owned();
                        let base = sanitize_ident(&format!("{}__{seg}", prefix.join("__")));
                        let name = self.alloc_unique(base);
                        self.def_names.insert(ef.def_id, name);
                    }
                }
            }
        }
    }

    pub(crate) fn alloc_unique(&mut self, base: String) -> String {
        if self.used.insert(base.clone()) {
            return base;
        }
        let mut idx = 1u32;
        loop {
            let candidate = format!("{base}${idx}");
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
            idx += 1;
        }
    }

    #[must_use]
    pub(crate) fn def_name(&self, id: DefId) -> String {
        self.def_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("$def_{}", id.0))
    }

    /// All module-scope identifiers (including root exports and dual-export wrappers) that local
    /// function scopes must not shadow.
    pub(crate) fn reserved_names(&self) -> impl Iterator<Item = &str> {
        self.used.iter().map(String::as_str)
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner, Span, TextRange};
    use yuzu_hir::Literal;
    use yuzu_ty::{EffectAbi, TirConst, TirExpr, TirExprKind, TirMod};

    use super::*;

    #[test]
    fn reserves_root_exports_and_disambiguates_nested_collisions() {
        let mut interner = Interner::new();
        let mut tys = TyInterner::new();
        let span = Span::new(FileId::new(0), TextRange::empty(0.into()));
        let unit_expr = TirExpr {
            ty: tys.unit,
            span,
            kind: TirExprKind::Literal(Literal::Unit),
        };

        let a_b_sym = interner.intern("A__b");
        let a_sym = interner.intern("A");
        let b_sym = interner.intern("b");
        let fetch_sym = interner.intern("fetch");

        let root_items = vec![
            TirItem::Const(TirConst {
                def_id: DefId(0),
                name: a_b_sym,
                visibility: Visibility::Public,
                span,
                ty: tys.unit,
                value: unit_expr.clone(),
            }),
            TirItem::Fn(TirFn {
                def_id: DefId(1),
                name: fetch_sym,
                visibility: Visibility::Public,
                is_async: true,
                abi: EffectAbi::Pure,
                params: Vec::new(),
                ret_ty: tys.unit,
                body: unit_expr.clone(),
                transparent_scopes: Vec::new(),
            }),
            TirItem::Mod(TirMod {
                def_id: DefId(2),
                name: a_sym,
                visibility: Visibility::Public,
                items: vec![TirItem::Const(TirConst {
                    def_id: DefId(3),
                    name: b_sym,
                    visibility: Visibility::Public,
                    span,
                    ty: tys.unit,
                    value: unit_expr,
                })],
            }),
        ];

        let mut names = ModuleNames::collect(FileId::new(0), &root_items, &[], &mut tys, &interner);
        assert_eq!(names.def_name(DefId(0)), "A__b");
        assert_eq!(names.def_name(DefId(1)), "$yuzu_async_1");
        assert_eq!(names.def_name(DefId(2)), "A");
        assert_eq!(names.def_name(DefId(3)), "A__b$1");
        // Both the wrapper name `fetch` and internal `$yuzu_async_1` are reserved.
        assert_eq!(names.alloc_unique("fetch".to_owned()), "fetch$1");
    }
}
