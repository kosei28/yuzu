//! Internal type, row, generic argument, and effect representations backed by `la-arena`.

use la_arena::{Arena, Idx};
use yuzu_base::{FxIndexMap, FxIndexSet, Interner, Symbol, fx_index_map, fx_index_set};
use yuzu_resolve::{DefId, ScopeOwner, TypeParamId};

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

/// 3-tier JS calling convention for functions and closures (ADR-0005).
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
    /// Tail-only row variable argument (`..R` / `..V`), applicable to either record or variant rows.
    RowTail(RowTail),
}

/// Canonical record row fields + tail used inside [`CanonTy`].
pub type CanonRecordRow = (Vec<(Symbol, CanonTy)>, RowTail);

/// Canonical variant row cases + tail used inside [`CanonTy`].
pub type CanonVariantRow = (Vec<(Symbol, Option<CanonTy>)>, RowTail);

/// Depth-bounded structural canonical key for coinductive recursion checks on generic aliases/opaques.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CanonTy {
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Tuple(Vec<CanonTy>),
    Array(Box<CanonTy>),
    Dict(Box<CanonTy>, Box<CanonTy>),
    Task(Box<CanonTy>, Box<CanonTy>),
    Record(Vec<(Symbol, CanonTy)>, RowTail),
    Variant(Vec<(Symbol, Option<CanonTy>)>, RowTail),
    Fn(
        bool,
        Vec<CanonTy>,
        Box<CanonTy>,
        Option<CanonRecordRow>,
        Option<CanonVariantRow>,
        EffectTail,
        bool,
    ),
    Opaque(DefId, Vec<CanonArg>),
    Extern(DefId, Vec<CanonArg>),
    Alias(DefId, Vec<CanonArg>),
    Unknown,
    Param(TypeParamId),
    Infer(TyVarId),
    Error,
    DepthCap,
}

/// Structural canonical key for a [`GenericArg`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CanonArg {
    Type(CanonTy),
    RecordRow(Vec<(Symbol, CanonTy)>, RowTail),
    VariantRow(Vec<(Symbol, Option<CanonTy>)>, RowTail),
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

    /// Determine the JS Effect ABI (ADR-0005): `WithCtx` iff `Ask`, pinned ABI, or effect row tail is present.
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
        let eff_map: FxIndexMap<TypeParamId, EffectRow> = fx_index_map();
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
                GenericArg::RowTail(tail) => {
                    rec_map.insert(tp, RecordRow::open(fx_index_map(), *tail));
                    var_map.insert(tp, VariantRow::open(fx_index_map(), *tail));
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
        match self.get(ty).clone() {
            TyKind::Unit
            | TyKind::Never
            | TyKind::Bool
            | TyKind::Int
            | TyKind::Float
            | TyKind::BigInt
            | TyKind::String
            | TyKind::Unknown
            | TyKind::Infer(_)
            | TyKind::Error => ty,
            TyKind::Param(tp) => ty_map.get(&tp).copied().unwrap_or(ty),
            TyKind::Tuple(elems) => {
                let ns = elems
                    .into_iter()
                    .map(|e| self.substitute_maps(e, ty_map, rec_map, var_map, eff_map))
                    .collect();
                self.alloc(TyKind::Tuple(ns))
            }
            TyKind::Array(elem) => {
                let ne = self.substitute_maps(elem, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Array(ne))
            }
            TyKind::Dict(k, v) => {
                let nk = self.substitute_maps(k, ty_map, rec_map, var_map, eff_map);
                let nv = self.substitute_maps(v, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Dict(nk, nv))
            }
            TyKind::Task { ok, err } => {
                let nok = self.substitute_maps(ok, ty_map, rec_map, var_map, eff_map);
                let nerr = self.substitute_maps(err, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Task { ok: nok, err: nerr })
            }
            TyKind::Record(row) => {
                let nr = self.substitute_record_row(row, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Record(nr))
            }
            TyKind::Variant(row) => {
                let nr = self.substitute_variant_row(row, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Variant(nr))
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let np = params
                    .into_iter()
                    .map(|p| self.substitute_maps(p, ty_map, rec_map, var_map, eff_map))
                    .collect();
                let nr = self.substitute_maps(ret, ty_map, rec_map, var_map, eff_map);
                let neff = self.substitute_effect_row(effects, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Fn {
                    is_async,
                    params: np,
                    ret: nr,
                    effects: neff,
                })
            }
            TyKind::Opaque { def_id, args } => {
                let nargs = self.substitute_generic_args(args, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Opaque {
                    def_id,
                    args: nargs,
                })
            }
            TyKind::Extern { def_id, args } => {
                let nargs = self.substitute_generic_args(args, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Extern {
                    def_id,
                    args: nargs,
                })
            }
            TyKind::Alias { def_id, args } => {
                let nargs = self.substitute_generic_args(args, ty_map, rec_map, var_map, eff_map);
                self.alloc(TyKind::Alias {
                    def_id,
                    args: nargs,
                })
            }
        }
    }

    pub fn substitute_effect_row(
        &mut self,
        effects: EffectRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> EffectRow {
        let mut ask = effects
            .ask
            .map(|r| self.substitute_record_row(r, ty_map, rec_map, var_map, eff_map));
        let mut throw = effects
            .throw
            .map(|v| self.substitute_variant_row(v, ty_map, rec_map, var_map, eff_map));
        let mut pinned_with_ctx = effects.pinned_with_ctx;
        let tail = match effects.tail {
            EffectTail::Param(tp) => {
                if let Some(sub) = eff_map.get(&tp) {
                    pinned_with_ctx |= sub.pinned_with_ctx;
                    if let Some(sub_ask) = &sub.ask {
                        match &mut ask {
                            Some(cur) => {
                                for (&k, &v) in &sub_ask.fields {
                                    cur.fields.entry(k).or_insert(v);
                                }
                                if cur.tail == RowTail::Closed {
                                    cur.tail = sub_ask.tail;
                                }
                            }
                            None => ask = Some(sub_ask.clone()),
                        }
                    }
                    if let Some(sub_throw) = &sub.throw {
                        match &mut throw {
                            Some(cur) => {
                                for (&k, &v) in &sub_throw.cases {
                                    cur.cases.entry(k).or_insert(v);
                                }
                                if cur.tail == RowTail::Closed {
                                    cur.tail = sub_throw.tail;
                                }
                            }
                            None => throw = Some(sub_throw.clone()),
                        }
                    }
                    sub.tail
                } else {
                    EffectTail::Param(tp)
                }
            }
            other => other,
        };
        EffectRow {
            ask,
            throw,
            tail,
            pinned_with_ctx,
        }
    }

    fn substitute_generic_args(
        &mut self,
        args: Vec<GenericArg>,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> Vec<GenericArg> {
        args.into_iter()
            .map(|a| match a {
                GenericArg::Type(t) => {
                    GenericArg::Type(self.substitute_maps(t, ty_map, rec_map, var_map, eff_map))
                }
                GenericArg::RecordRow(r) => GenericArg::RecordRow(
                    self.substitute_record_row(r, ty_map, rec_map, var_map, eff_map),
                ),
                GenericArg::VariantRow(v) => GenericArg::VariantRow(
                    self.substitute_variant_row(v, ty_map, rec_map, var_map, eff_map),
                ),
                GenericArg::RowTail(tail) => match tail {
                    RowTail::Param(tp) => {
                        if let Some(sub) = rec_map.get(&tp) {
                            if sub.fields.is_empty() {
                                GenericArg::RowTail(sub.tail)
                            } else {
                                GenericArg::RecordRow(sub.clone())
                            }
                        } else if let Some(sub) = var_map.get(&tp) {
                            if sub.cases.is_empty() {
                                GenericArg::RowTail(sub.tail)
                            } else {
                                GenericArg::VariantRow(sub.clone())
                            }
                        } else {
                            GenericArg::RowTail(RowTail::Param(tp))
                        }
                    }
                    other => GenericArg::RowTail(other),
                },
            })
            .collect()
    }

    pub fn substitute_record_row(
        &mut self,
        row: RecordRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> RecordRow {
        let mut fields = fx_index_map();
        for (k, v) in row.fields {
            fields.insert(
                k,
                self.substitute_maps(v, ty_map, rec_map, var_map, eff_map),
            );
        }
        let tail = match row.tail {
            RowTail::Param(tp) => {
                if let Some(sub) = rec_map.get(&tp) {
                    for (&k, &v) in &sub.fields {
                        fields.entry(k).or_insert(v);
                    }
                    sub.tail
                } else {
                    RowTail::Param(tp)
                }
            }
            other => other,
        };
        RecordRow { fields, tail }
    }

    pub fn substitute_variant_row(
        &mut self,
        row: VariantRow,
        ty_map: &FxIndexMap<TypeParamId, TyId>,
        rec_map: &FxIndexMap<TypeParamId, RecordRow>,
        var_map: &FxIndexMap<TypeParamId, VariantRow>,
        eff_map: &FxIndexMap<TypeParamId, EffectRow>,
    ) -> VariantRow {
        let mut cases = fx_index_map();
        for (tag, payload) in row.cases {
            let np = payload.map(|p| self.substitute_maps(p, ty_map, rec_map, var_map, eff_map));
            cases.insert(tag, np);
        }
        let tail = match row.tail {
            RowTail::Param(tp) => {
                if let Some(sub) = var_map.get(&tp) {
                    for (&tag, &p) in &sub.cases {
                        cases.entry(tag).or_insert(p);
                    }
                    sub.tail
                } else {
                    RowTail::Param(tp)
                }
            }
            other => other,
        };
        VariantRow { cases, tail }
    }

    /// Compute a depth-bounded structural canonical key for coinductive cycle detection.
    #[must_use]
    pub fn canonical_key(&self, id: TyId, max_depth: u32) -> CanonTy {
        if max_depth == 0 {
            return CanonTy::DepthCap;
        }
        let next = max_depth - 1;
        match self.get(id) {
            TyKind::Unit => CanonTy::Unit,
            TyKind::Never => CanonTy::Never,
            TyKind::Bool => CanonTy::Bool,
            TyKind::Int => CanonTy::Int,
            TyKind::Float => CanonTy::Float,
            TyKind::BigInt => CanonTy::BigInt,
            TyKind::String => CanonTy::String,
            TyKind::Tuple(elems) => {
                CanonTy::Tuple(elems.iter().map(|&e| self.canonical_key(e, next)).collect())
            }
            TyKind::Array(e) => CanonTy::Array(Box::new(self.canonical_key(*e, next))),
            TyKind::Dict(k, v) => CanonTy::Dict(
                Box::new(self.canonical_key(*k, next)),
                Box::new(self.canonical_key(*v, next)),
            ),
            TyKind::Task { ok, err } => CanonTy::Task(
                Box::new(self.canonical_key(*ok, next)),
                Box::new(self.canonical_key(*err, next)),
            ),
            TyKind::Record(row) => {
                let mut fs: Vec<(Symbol, CanonTy)> = row
                    .fields
                    .iter()
                    .map(|(&k, &v)| (k, self.canonical_key(v, next)))
                    .collect();
                fs.sort_by_key(|(k, _)| *k);
                CanonTy::Record(fs, row.tail)
            }
            TyKind::Variant(row) => {
                let mut cs: Vec<(Symbol, Option<CanonTy>)> = row
                    .cases
                    .iter()
                    .map(|(&k, &v)| (k, v.map(|t| self.canonical_key(t, next))))
                    .collect();
                cs.sort_by_key(|(k, _)| *k);
                CanonTy::Variant(cs, row.tail)
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                effects,
            } => {
                let ask_canon = effects.ask.as_ref().map(|r| {
                    let mut fs: Vec<(Symbol, CanonTy)> = r
                        .fields
                        .iter()
                        .map(|(&k, &v)| (k, self.canonical_key(v, next)))
                        .collect();
                    fs.sort_by_key(|(k, _)| *k);
                    (fs, r.tail)
                });
                let throw_canon = effects.throw.as_ref().map(|v| {
                    let mut cs: Vec<(Symbol, Option<CanonTy>)> = v
                        .cases
                        .iter()
                        .map(|(&k, &p)| (k, p.map(|t| self.canonical_key(t, next))))
                        .collect();
                    cs.sort_by_key(|(k, _)| *k);
                    (cs, v.tail)
                });
                CanonTy::Fn(
                    *is_async,
                    params
                        .iter()
                        .map(|&p| self.canonical_key(p, next))
                        .collect(),
                    Box::new(self.canonical_key(*ret, next)),
                    ask_canon,
                    throw_canon,
                    effects.tail,
                    effects.pinned_with_ctx,
                )
            }
            TyKind::Opaque { def_id, args } => {
                CanonTy::Opaque(*def_id, self.canonical_args(args, next))
            }
            TyKind::Extern { def_id, args } => {
                CanonTy::Extern(*def_id, self.canonical_args(args, next))
            }
            TyKind::Alias { def_id, args } => {
                CanonTy::Alias(*def_id, self.canonical_args(args, next))
            }
            TyKind::Unknown => CanonTy::Unknown,
            TyKind::Param(tp) => CanonTy::Param(*tp),
            TyKind::Infer(v) => CanonTy::Infer(*v),
            TyKind::Error => CanonTy::Error,
        }
    }

    fn canonical_args(&self, args: &[GenericArg], depth: u32) -> Vec<CanonArg> {
        args.iter()
            .map(|a| match a {
                GenericArg::Type(t) => CanonArg::Type(self.canonical_key(*t, depth)),
                GenericArg::RecordRow(r) => {
                    let mut fs: Vec<(Symbol, CanonTy)> = r
                        .fields
                        .iter()
                        .map(|(&k, &v)| (k, self.canonical_key(v, depth)))
                        .collect();
                    fs.sort_by_key(|(k, _)| *k);
                    CanonArg::RecordRow(fs, r.tail)
                }
                GenericArg::VariantRow(v) => {
                    let mut cs: Vec<(Symbol, Option<CanonTy>)> = v
                        .cases
                        .iter()
                        .map(|(&k, &p)| (k, p.map(|t| self.canonical_key(t, depth))))
                        .collect();
                    cs.sort_by_key(|(k, _)| *k);
                    CanonArg::VariantRow(cs, v.tail)
                }
                GenericArg::RowTail(t) => CanonArg::RowTail(*t),
            })
            .collect()
    }

    /// Expand a single head layer if `id` is a `TyKind::Alias` or a transparent `TyKind::Opaque`.
    pub fn expand_head(
        &mut self,
        mut id: TyId,
        transparent_scopes: &FxIndexSet<ScopeOwner>,
    ) -> TyId {
        let mut seen = fx_index_set();
        for _ in 0..64 {
            let key = self.canonical_key(id, 8);
            if !seen.insert(key) {
                break;
            }
            match self.get(id).clone() {
                TyKind::Alias { def_id, args } => {
                    if let Some(info) = self.alias_defs.get(&def_id).cloned() {
                        id = self.substitute(info.target, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                TyKind::Opaque { def_id, args } => {
                    if let Some(info) = self.opaque_defs.get(&def_id).cloned()
                        && transparent_scopes.contains(&info.owner)
                    {
                        id = self.substitute(info.underlying, &info.type_params, &args);
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        id
    }

    /// Format a type cleanly for diagnostic messages.
    #[must_use]
    pub fn display(&self, id: TyId, interner: &Interner) -> String {
        match self.get(id) {
            TyKind::Unit => "Unit".to_owned(),
            TyKind::Never => "Never".to_owned(),
            TyKind::Bool => "Bool".to_owned(),
            TyKind::Int => "Int".to_owned(),
            TyKind::Float => "Float".to_owned(),
            TyKind::BigInt => "BigInt".to_owned(),
            TyKind::String => "String".to_owned(),
            TyKind::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|&e| self.display(e, interner)).collect();
                format!("({})", parts.join(", "))
            }
            TyKind::Array(elem) => format!("Array<{}>", self.display(*elem, interner)),
            TyKind::Dict(k, v) => format!(
                "Dict<{}, {}>",
                self.display(*k, interner),
                self.display(*v, interner)
            ),
            TyKind::Task { ok, err } => format!(
                "Task<{}, {}>",
                self.display(*ok, interner),
                self.display(*err, interner)
            ),
            TyKind::Record(row) => {
                let mut parts: Vec<String> = row
                    .fields
                    .iter()
                    .map(|(&k, &v)| {
                        format!("{}: {}", interner.resolve(k), self.display(v, interner))
                    })
                    .collect();
                if let Some(tail_str) = self.display_tail(row.tail, interner) {
                    parts.push(tail_str);
                }
                if parts.is_empty() {
                    "{}".to_owned()
                } else {
                    format!("{{ {} }}", parts.join(", "))
                }
            }
            TyKind::Variant(row) => {
                let mut parts: Vec<String> = row
                    .cases
                    .iter()
                    .map(|(&tag, payload)| match payload {
                        Some(ty) => format!(
                            "#{}({})",
                            interner.resolve(tag),
                            self.display(*ty, interner)
                        ),
                        None => format!("#{}", interner.resolve(tag)),
                    })
                    .collect();
                if let Some(tail_str) = self.display_tail(row.tail, interner) {
                    parts.push(tail_str);
                }
                format!("[{}]", parts.join(" | "))
            }
            TyKind::Fn {
                is_async,
                params,
                ret,
                ..
            } => {
                let prefix = if *is_async { "async " } else { "" };
                let ps: Vec<String> = params.iter().map(|&p| self.display(p, interner)).collect();
                format!(
                    "{prefix}({}) -> {}",
                    ps.join(", "),
                    self.display(*ret, interner)
                )
            }
            TyKind::Opaque { def_id, args } => {
                let name = self
                    .opaque_defs
                    .get(def_id)
                    .map(|info| interner.resolve(info.name).to_owned())
                    .unwrap_or_else(|| format!("opaque#{}", def_id.0));
                self.display_named_args(&name, args, interner)
            }
            TyKind::Extern { def_id, args } => {
                let name = self
                    .extern_names
                    .get(def_id)
                    .map(|sym| interner.resolve(*sym).to_owned())
                    .unwrap_or_else(|| format!("extern#{}", def_id.0));
                self.display_named_args(&name, args, interner)
            }
            TyKind::Alias { def_id, args } => {
                let name = self
                    .alias_defs
                    .get(def_id)
                    .map(|info| interner.resolve(info.name).to_owned())
                    .unwrap_or_else(|| format!("type#{}", def_id.0));
                self.display_named_args(&name, args, interner)
            }
            TyKind::Unknown => "Unknown".to_owned(),
            TyKind::Param(tp) => self
                .type_param_names
                .get(tp)
                .map(|sym| interner.resolve(*sym).to_owned())
                .unwrap_or_else(|| format!("T{}", tp.0)),
            TyKind::Infer(v) => format!("?T{}", v.0),
            TyKind::Error => "<error>".to_owned(),
        }
    }

    fn display_tail(&self, tail: RowTail, interner: &Interner) -> Option<String> {
        match tail {
            RowTail::Closed => None,
            RowTail::Param(tp) => {
                let name = self
                    .type_param_names
                    .get(&tp)
                    .map(|sym| interner.resolve(*sym).to_owned())
                    .unwrap_or_else(|| format!("R{}", tp.0));
                Some(format!("..{name}"))
            }
            RowTail::Infer(v) => Some(format!("..?r{}", v.0)),
            RowTail::Error => Some("..<error>".to_owned()),
        }
    }

    fn display_named_args(&self, name: &str, args: &[GenericArg], interner: &Interner) -> String {
        if args.is_empty() {
            return name.to_owned();
        }
        let rendered: Vec<String> = args
            .iter()
            .map(|a| match a {
                GenericArg::Type(t) => self.display(*t, interner),
                GenericArg::RecordRow(r) => {
                    if let Some(t) = self.display_tail(r.tail, interner) {
                        t
                    } else {
                        "{}".to_owned()
                    }
                }
                GenericArg::VariantRow(v) => {
                    if let Some(t) = self.display_tail(v.tail, interner) {
                        t
                    } else {
                        "[]".to_owned()
                    }
                }
                GenericArg::RowTail(t) => self
                    .display_tail(*t, interner)
                    .unwrap_or_else(|| "..".to_owned()),
            })
            .collect();
        format!("{name}<{}>", rendered.join(", "))
    }
}
