//! Internal type, row, generic argument, and effect representations backed by `la-arena`.

pub mod canon;
pub mod display;
pub mod expand;
pub mod fold;

use la_arena::{Arena, Idx};
use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Symbol, fx_index_map};
use yuzu_resolve::{DefId, ScopeOwner, TypeParamId};

pub use canon::{CanonArg, CanonRecordRow, CanonTy, CanonVariantRow, canonicalize_ty};
pub use expand::{HeadExpander, extract_option_inner};
pub use fold::{
    NoopResolver, NormalizeFolder, TyFolder, TyResolver, TyVisitor, TypeSubstituter,
    super_fold_effect_row, super_fold_generic_arg, super_fold_record_row, super_fold_ty,
    super_fold_variant_row, walk_effect_row, walk_generic_arg, walk_record_row, walk_ty,
    walk_variant_row,
};

/// Sentinel [`DefId`] for the built-in recursive `std:json::Value` alias type.
pub const JSON_VALUE_DEF_ID: DefId = DefId(u32::MAX - 1);

/// Compact handle to an allocated [`TyKind`].
pub type TyId = Idx<TyKind>;

/// Type inference variable identifier (`?T`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TyVarId(pub u32);

/// Row inference variable identifier (`..?r` / `..?v`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowVarId(pub u32);

/// Effect row inference variable identifier (`..?e`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffVarId(pub u32);

/// 2-tier JS calling convention for functions and closures.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EffectAbi {
    /// Pure or `Throw`-only (no `Ask`, no `..E`): `function f(args...)`
    Pure,
    /// Requires `Ask<R>` or carries effect polymorphism `..E`: `function f($ctx, args...)`
    WithCtx,
}

/// Whether a row variable stands for a record row or a variant row.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RowKind {
    Record,
    Variant,
}

/// Row tail for record and variant rows (Rémy row polymorphism).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RowTail {
    Closed,
    Param(TypeParamId),
    Infer(RowVarId),
    Error,
}

/// Record row: `{ f1: T1, f2: T2, ..tail }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordRow {
    pub fields: FxIndexMap<Symbol, TyId>,
    pub tail: RowTail,
}

impl RecordRow {
    #[must_use]
    pub fn closed(fields: FxIndexMap<Symbol, TyId>) -> Self {
        Self {
            fields,
            tail: RowTail::Closed,
        }
    }

    #[must_use]
    pub fn open(fields: FxIndexMap<Symbol, TyId>, tail: RowTail) -> Self {
        Self { fields, tail }
    }
}

/// Polymorphic variant row: `[ #Tag1 | #Tag2(T) | ..tail ]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantRow {
    pub cases: FxIndexMap<Symbol, Option<TyId>>,
    pub tail: RowTail,
}

impl VariantRow {
    #[must_use]
    pub fn closed(cases: FxIndexMap<Symbol, Option<TyId>>) -> Self {
        Self {
            cases,
            tail: RowTail::Closed,
        }
    }

    #[must_use]
    pub fn open(cases: FxIndexMap<Symbol, Option<TyId>>, tail: RowTail) -> Self {
        Self { cases, tail }
    }
}

/// Generic argument passed to a parameterized `type`, `opaque type`, or `extern type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenericArg {
    Type(TyId),
    RecordRow(RecordRow),
    VariantRow(VariantRow),
    EffectRow(EffectRow),
    /// Dual polymorphic argument carrying both a variant throw row (`[..E]`) and its linked
    /// effect row (`! { ..E }`) without dropping either component across alias/opaque expansion.
    VariantAndEffect(VariantRow, EffectRow),
    /// Tail-only row variable argument (`..R` / `..V` / `..E`).
    RowTail(RowTail),
}

/// Effect row tail (`Closed`, rigid `..E`, or inference `..?e`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EffectTail {
    Closed,
    Param(TypeParamId),
    Infer(EffVarId),
    Error,
}

/// Effect row: `! { Ask<R>, Throw<V>, ..tail }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectRow {
    pub ask: Option<RecordRow>,
    pub throw: Option<VariantRow>,
    pub tail: EffectTail,
    /// Preserves `WithCtx` runtime ABI when a pinned effect variable resolves to a pure row,
    /// without injecting a synthetic `Ask<{}>` capability requirement.
    pub pinned_with_ctx: bool,
}

impl EffectRow {
    #[must_use]
    pub const fn pure() -> Self {
        Self {
            ask: None,
            throw: None,
            tail: EffectTail::Closed,
            pinned_with_ctx: false,
        }
    }

    #[must_use]
    pub const fn new(ask: Option<RecordRow>, throw: Option<VariantRow>, tail: EffectTail) -> Self {
        Self {
            ask,
            throw,
            tail,
            pinned_with_ctx: false,
        }
    }

    /// Determine the JS Effect ABI: `WithCtx` iff `Ask`, pinned ABI, or effect row tail is present.
    #[must_use]
    pub const fn abi(&self) -> EffectAbi {
        if self.pinned_with_ctx
            || self.ask.is_some()
            || matches!(self.tail, EffectTail::Param(_) | EffectTail::Infer(_))
        {
            EffectAbi::WithCtx
        } else {
            EffectAbi::Pure
        }
    }
}

/// Metadata for an `opaque type` definition.
#[derive(Clone, Debug)]
pub struct OpaqueDefInfo {
    pub def_id: DefId,
    pub name: Symbol,
    pub owner: ScopeOwner,
    pub type_params: Vec<TypeParamId>,
    pub underlying: TyId,
}

/// Metadata for a (potentially recursive) `type` alias definition.
#[derive(Clone, Debug)]
pub struct AliasDefInfo {
    pub def_id: DefId,
    pub name: Symbol,
    pub type_params: Vec<TypeParamId>,
    pub target: TyId,
    pub is_recursive: bool,
}

/// Core Yuzu semantic type representation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TyKind {
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Tuple(Vec<TyId>),
    Array(TyId),
    Dict(TyId, TyId),
    Task {
        ok: TyId,
        err: TyId,
    },
    Record(RecordRow),
    Variant(VariantRow),
    Fn {
        is_async: bool,
        params: Vec<TyId>,
        ret: TyId,
        effects: EffectRow,
    },
    Opaque {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    Extern {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    Alias {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    /// Built-in `std:ffi::Unknown` nominal external type.
    Unknown,
    Param(TypeParamId),
    Infer(TyVarId),
    Error,
}

/// Arena storing all [`TyKind`] values and nominal/recursive type metadata for a compilation unit.
#[derive(Clone, Debug)]
pub struct TyInterner {
    arena: Arena<TyKind>,
    pub unit: TyId,
    pub never: TyId,
    pub bool: TyId,
    pub int: TyId,
    pub float: TyId,
    pub bigint: TyId,
    pub string: TyId,
    pub error: TyId,
    pub opaque_defs: FxIndexMap<DefId, OpaqueDefInfo>,
    pub alias_defs: FxIndexMap<DefId, AliasDefInfo>,
    pub extern_names: FxIndexMap<DefId, Symbol>,
    pub type_param_names: FxIndexMap<TypeParamId, Symbol>,
}

impl Default for TyInterner {
    fn default() -> Self {
        Self::new()
    }
}

impl TyInterner {
    #[must_use]
    pub fn new() -> Self {
        let mut arena = Arena::new();
        let unit = arena.alloc(TyKind::Unit);
        let never = arena.alloc(TyKind::Never);
        let bool = arena.alloc(TyKind::Bool);
        let int = arena.alloc(TyKind::Int);
        let float = arena.alloc(TyKind::Float);
        let bigint = arena.alloc(TyKind::BigInt);
        let string = arena.alloc(TyKind::String);
        let error = arena.alloc(TyKind::Error);
        Self {
            arena,
            unit,
            never,
            bool,
            int,
            float,
            bigint,
            string,
            error,
            opaque_defs: fx_index_map(),
            alias_defs: fx_index_map(),
            extern_names: fx_index_map(),
            type_param_names: fx_index_map(),
        }
    }

    pub fn alloc(&mut self, kind: TyKind) -> TyId {
        self.arena.alloc(kind)
    }

    #[must_use]
    pub fn get(&self, id: TyId) -> &TyKind {
        &self.arena[id]
    }

    /// Construct standard `Option<T>` = `[#Some(T) | #None]`.
    pub fn option_of(&mut self, inner: TyId, interner: &mut Interner) -> TyId {
        let some = interner.intern("Some");
        let none = interner.intern("None");
        let mut cases = fx_index_map();
        cases.insert(some, Some(inner));
        cases.insert(none, None);
        self.alloc(TyKind::Variant(VariantRow::closed(cases)))
    }

    /// Construct standard `Result<T, E>` = `[#Ok(T) | #Err(E)]`.
    pub fn result_of(&mut self, ok_ty: TyId, err_ty: TyId, interner: &mut Interner) -> TyId {
        let ok = interner.intern("Ok");
        let err = interner.intern("Err");
        let mut cases = fx_index_map();
        cases.insert(ok, Some(ok_ty));
        cases.insert(err, Some(err_ty));
        self.alloc(TyKind::Variant(VariantRow::closed(cases)))
    }

    /// Construct (and lazily register) the built-in recursive `Json::Value` type.
    pub fn json_value_ty(&mut self, interner: &mut Interner) -> TyId {
        let alias_ty = self.alloc(TyKind::Alias {
            def_id: JSON_VALUE_DEF_ID,
            args: Vec::new(),
        });
        if !self.alias_defs.contains_key(&JSON_VALUE_DEF_ID) {
            let name = interner.intern("Json::Value");
            let null_tag = interner.intern("Null");
            let bool_tag = interner.intern("Bool");
            let num_tag = interner.intern("Num");
            let str_tag = interner.intern("Str");
            let arr_tag = interner.intern("Arr");
            let obj_tag = interner.intern("Obj");

            let arr_ty = self.alloc(TyKind::Array(alias_ty));
            let obj_ty = self.alloc(TyKind::Dict(self.string, alias_ty));
            let mut cases = fx_index_map();
            cases.insert(null_tag, None);
            cases.insert(bool_tag, Some(self.bool));
            cases.insert(num_tag, Some(self.float));
            cases.insert(str_tag, Some(self.string));
            cases.insert(arr_tag, Some(arr_ty));
            cases.insert(obj_tag, Some(obj_ty));
            let target = self.alloc(TyKind::Variant(VariantRow::closed(cases)));
            self.alias_defs.insert(
                JSON_VALUE_DEF_ID,
                AliasDefInfo {
                    def_id: JSON_VALUE_DEF_ID,
                    name,
                    type_params: Vec::new(),
                    target,
                    is_recursive: true,
                },
            );
        }
        alias_ty
    }

    /// Substitute `type_params` with `args` inside `ty`.
    pub fn substitute(&mut self, ty: TyId, params: &[TypeParamId], args: &[GenericArg]) -> TyId {
        if params.is_empty() {
            return ty;
        }
        let mut ty_map: FxIndexMap<TypeParamId, TyId> = fx_index_map();
        let mut rec_map: FxIndexMap<TypeParamId, RecordRow> = fx_index_map();
        let mut var_map: FxIndexMap<TypeParamId, VariantRow> = fx_index_map();
        let mut eff_map: FxIndexMap<TypeParamId, EffectRow> = fx_index_map();
        for (&tp, arg) in params.iter().zip(args) {
            match arg {
                GenericArg::Type(t) => {
                    ty_map.insert(tp, *t);
                }
                GenericArg::RecordRow(r) => {
                    rec_map.insert(tp, r.clone());
                }
                GenericArg::VariantRow(v) => {
                    var_map.insert(tp, v.clone());
                }
                GenericArg::EffectRow(e) => {
                    eff_map.insert(tp, e.clone());
                }
                GenericArg::VariantAndEffect(v, e) => {
                    var_map.insert(tp, v.clone());
                    eff_map.insert(tp, e.clone());
                }
                GenericArg::RowTail(tail) => {
                    rec_map.insert(tp, RecordRow::open(fx_index_map(), *tail));
                    var_map.insert(tp, VariantRow::open(fx_index_map(), *tail));
                    let eff_tail = match *tail {
                        RowTail::Closed => EffectTail::Closed,
                        RowTail::Param(p) => EffectTail::Param(p),
                        RowTail::Infer(_) => EffectTail::Closed,
                        RowTail::Error => EffectTail::Error,
                    };
                    eff_map.insert(tp, EffectRow::new(None, None, eff_tail));
                }
            }
        }
        self.substitute_maps(ty, &ty_map, &rec_map, &var_map, &eff_map)
    }

    /// Substitute using explicit parameter-to-argument maps.
    pub fn substitute_maps(
        &mut self,
        ty: TyId,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> TyId {
        let mut sub = TypeSubstituter {
            ty_map,
            rec_map,
            var_map,
            eff_map,
        };
        sub.fold_ty(self, ty)
    }

    pub fn substitute_effect_row(
        &mut self,
        effects: EffectRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> EffectRow {
        let mut sub = TypeSubstituter {
            ty_map,
            rec_map,
            var_map,
            eff_map,
        };
        sub.fold_effect_row(self, effects)
    }

    pub fn substitute_record_row(
        &mut self,
        row: RecordRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> RecordRow {
        let mut sub = TypeSubstituter {
            ty_map,
            rec_map,
            var_map,
            eff_map,
        };
        sub.fold_record_row(self, row)
    }

    pub fn substitute_variant_row(
        &mut self,
        row: VariantRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> VariantRow {
        let mut sub = TypeSubstituter {
            ty_map,
            rec_map,
            var_map,
            eff_map,
        };
        sub.fold_variant_row(self, row)
    }

    /// Compute a depth-bounded structural canonical key without resolving inference variables.
    #[must_use]
    pub fn canonical_key(&self, id: TyId, max_depth: u32) -> CanonTy {
        canonicalize_ty(self, &NoopResolver, id, max_depth).0
    }

    /// Expand `TyKind::Alias` and transparent `TyKind::Opaque` layers at the head of `id`.
    pub fn expand_head(&mut self, id: TyId, transparent_scopes: &FxIndexSet<ScopeOwner>) -> TyId {
        HeadExpander::transparent(transparent_scopes).expand_static(self, id)
    }
}
