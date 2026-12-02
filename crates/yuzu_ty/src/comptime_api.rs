//! Dependency-Inversion (DIP) contract between `yuzu_ty` and `yuzu_comptime`.
//!
//! `yuzu_ty` defines [`ComptimeEngine`], [`ComptimeValue`], [`ComptimeHost`], and [`FuelBudget`]
//! here without depending on `yuzu_comptime`. `yuzu_comptime` implements [`ComptimeEngine`] by
//! directly evaluating already type-checked TIR nodes, and `yuzu_driver` injects it.

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::{DefId, LocalId, ResolvedProject, ScopeOwner, TypeParamId};

use crate::tir::{TirConst, TirExpr, TirFn};
use crate::ty::{CanonTy, EffectAbi, EffectRow, TyId, TyInterner};

/// Canonicalize a base-10 integer string (`"-0"` / `"+000"` -> `"0"`, `"-0042"` -> `"-42"`).
#[must_use]
pub fn canonicalize_bigint_str(raw: &str) -> String {
    let s = raw.trim();
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    let digits = rest.trim_start_matches('0');
    if digits.is_empty() {
        "0".to_owned()
    } else if neg {
        format!("-{digits}")
    } else {
        digits.to_owned()
    }
}

/// Deterministic fuel and recursion limits preventing non-termination during `comptime`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct FuelBudget {
    pub remaining_steps: u64,
    pub max_call_depth: u32,
    pub max_specializations: u32,
}

impl Default for FuelBudget {
    fn default() -> Self {
        Self {
            remaining_steps: 100_000,
            max_call_depth: 256,
            max_specializations: 1_024,
        }
    }
}

impl FuelBudget {
    /// Create a budget with a custom step limit (e.g. CLI `--comptime-limit`).
    #[must_use]
    pub const fn with_step_limit(steps: u64) -> Self {
        Self {
            remaining_steps: steps,
            max_call_depth: 256,
            max_specializations: 1_024,
        }
    }

    /// Consume one evaluation step; returns `false` if fuel is exhausted (`E0501`).
    pub fn consume_step(&mut self) -> bool {
        if self.remaining_steps == 0 {
            return false;
        }
        self.remaining_steps -= 1;
        true
    }
}

/// Compile-time value produced by CTFE and `std:type` reflection.
#[derive(Clone, Debug)]
pub enum ComptimeValue {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    /// Canonical base-10 arbitrary-precision integer representation.
    BigInt(String),
    String(String),
    Tuple(Vec<ComptimeValue>),
    Array(Vec<ComptimeValue>),
    Record(FxIndexMap<Symbol, ComptimeValue>),
    Variant {
        tag: Symbol,
        payload: Option<Box<ComptimeValue>>,
    },
    /// First-class compile-time type value (`comptime T: type`, erased in JS).
    TypeVal(TyId),
    /// Metadata returned by `Type::fields(T)`.
    FieldMeta {
        name: String,
        ty: TyId,
    },
    /// Metadata returned by `Type::variants(T)`.
    VariantMeta {
        tag: String,
        has_payload: bool,
        payload_ty: Option<TyId>,
    },
}

impl PartialEq for ComptimeValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unit, Self::Unit) => true,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Float(a), Self::Float(b)) => a == b,
            (Self::BigInt(a), Self::BigInt(b)) => {
                canonicalize_bigint_str(a) == canonicalize_bigint_str(b)
            }
            (Self::String(a), Self::String(b)) => a == b,
            (Self::Tuple(a), Self::Tuple(b)) | (Self::Array(a), Self::Array(b)) => a == b,
            (Self::Record(a), Self::Record(b)) => {
                a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
            }
            (
                Self::Variant {
                    tag: t1,
                    payload: p1,
                },
                Self::Variant {
                    tag: t2,
                    payload: p2,
                },
            ) => t1 == t2 && p1 == p2,
            (Self::TypeVal(a), Self::TypeVal(b)) => a == b,
            (Self::FieldMeta { name: n1, ty: t1 }, Self::FieldMeta { name: n2, ty: t2 }) => {
                n1 == n2 && t1 == t2
            }
            (
                Self::VariantMeta {
                    tag: t1,
                    has_payload: h1,
                    payload_ty: p1,
                },
                Self::VariantMeta {
                    tag: t2,
                    has_payload: h2,
                    payload_ty: p2,
                },
            ) => t1 == t2 && h1 == h2 && p1 == p2,
            _ => false,
        }
    }
}

/// Compile-time variable and type-parameter environment active during specialization.
#[derive(Clone, Debug, Default)]
pub struct ComptimeEnv {
    pub locals: FxIndexMap<LocalId, ComptimeValue>,
    pub type_params: FxIndexMap<TypeParamId, TyId>,
}

impl ComptimeEnv {
    #[must_use]
    pub fn new() -> Self {
        Self {
            locals: fx_index_map(),
            type_params: fx_index_map(),
        }
    }
}

/// Canonical cache key for on-demand specializations managed by `yuzu_ty`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SpecializeKey {
    /// User-defined `fn<comptime T: type>(...)` specialized on concrete canonical type args per file.
    UserFn(FileId, DefId, Vec<CanonTy>),
    /// `Json::decode<T>(raw: String)` top-level entry wrapper per file and active visibility scope.
    JsonDecodeEntry(FileId, Vec<ScopeOwner>, CanonTy),
    /// `Json::decodeValue<T>(v: Json::Value)` recursive worker per file and active visibility scope.
    JsonDecodeValue(FileId, Vec<ScopeOwner>, CanonTy),
    /// `Json::encode<T>(val: T) -> String` top-level entry wrapper per file and active visibility scope.
    JsonEncodeEntry(FileId, Vec<ScopeOwner>, CanonTy),
    /// `Json::encodeValue<T>(val: T) -> Json::Value` recursive worker per file and active visibility scope.
    JsonEncodeValue(FileId, Vec<ScopeOwner>, CanonTy),
}

/// Cached signature and generated `DefId` of a specialized function (supports Tie-the-knot recursion).
#[derive(Clone, Debug)]
pub(crate) struct SpecializedFnInfo {
    pub(crate) spec_def_id: DefId,
    pub(crate) name: Symbol,
    pub(crate) params: Vec<TyId>,
    pub(crate) ret: TyId,
    pub(crate) effects: EffectRow,
    pub(crate) abi: EffectAbi,
    /// `true` until specialization and enclosing SCC effect/ABI finalization complete (Tie-the-knot and barrier guard).
    pub(crate) in_progress: bool,
    /// `true` if the template declared an explicit `! { ... }` effect clause (stub effects are exact).
    pub(crate) has_explicit_effects: bool,
}

/// Outcome of reserving a specialization slot in [`SpecializationCache`].
#[derive(Clone, Debug)]
pub(crate) enum SpecializeReserve {
    /// Already specialized (or currently in-progress for Tie-the-knot recursion).
    Hit(SpecializedFnInfo),
    /// Newly reserved slot within `max_specializations`; caller should specialize & call `record`.
    Reserved,
    /// Exceeded `max_specializations` (`E0504` diagnostic already emitted).
    LimitExceeded,
}

/// Bounded specialization memoization cache owned by `yuzu_ty::ProjectTypeState`.
#[derive(Clone, Debug)]
pub(crate) struct SpecializationCache {
    entries: FxIndexMap<SpecializeKey, SpecializedFnInfo>,
    max_specializations: u32,
}

impl SpecializationCache {
    pub(crate) fn new(max_specializations: u32) -> Self {
        Self {
            entries: fx_index_map(),
            max_specializations,
        }
    }

    pub(crate) fn reserve(
        &self,
        key: &SpecializeKey,
        span: Span,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> SpecializeReserve {
        if let Some(existing) = self.entries.get(key) {
            return SpecializeReserve::Hit(existing.clone());
        }
        let count = u32::try_from(self.entries.len()).unwrap_or(u32::MAX);
        if count >= self.max_specializations {
            diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0504,
                    format!(
                        "comptime specialization limit ({}) exceeded (possible infinite generic expansion)",
                        self.max_specializations
                    ),
                )
                .with_primary_label(span, "specialization limit exceeded here"),
            );
            return SpecializeReserve::LimitExceeded;
        }
        SpecializeReserve::Reserved
    }

    pub(crate) fn record(&mut self, key: SpecializeKey, info: SpecializedFnInfo) {
        self.entries.insert(key, info);
    }

    pub(crate) fn remove(&mut self, key: &SpecializeKey) {
        self.entries.shift_remove(key);
    }

    pub(crate) fn get(&self, key: &SpecializeKey) -> Option<SpecializedFnInfo> {
        self.entries.get(key).cloned()
    }
}

/// Host compiler context passed from `yuzu_ty::Checker` into [`ComptimeEngine`] methods.
pub struct ComptimeHost<'a> {
    pub tir_fns: &'a FxIndexMap<DefId, TirFn>,
    pub tir_consts: &'a FxIndexMap<DefId, TirConst>,
    pub def_tys: &'a FxIndexMap<DefId, TyId>,
    pub resolved: &'a ResolvedProject,
    pub tys: &'a mut TyInterner,
    pub interner: &'a mut Interner,
    pub transparent_scopes: &'a FxIndexSet<ScopeOwner>,
    pub diagnostics: &'a mut Vec<Diagnostic>,
}

impl std::fmt::Debug for ComptimeHost<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ComptimeHost").finish_non_exhaustive()
    }
}

/// Inversion-of-control trait implemented by `yuzu_comptime` and invoked on demand by `yuzu_ty`.
pub trait ComptimeEngine {
    /// Evaluate a `comptime fn` (or pure `fn`) invocation `def_id(args...)` under fuel limits.
    fn eval_comptime_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        args: &[ComptimeValue],
        call_span: Span,
    ) -> Option<ComptimeValue>;

    /// Evaluate a type-checked [`TirExpr`] deterministically under fuel limits.
    fn eval_tir(
        &mut self,
        host: &mut ComptimeHost<'_>,
        expr: &TirExpr,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue>;

    /// Speculatively evaluate a [`TirExpr`] (e.g. local `const`) without emitting diagnostics or
    /// permanently draining global fuel/node budgets if evaluation fails.
    fn eval_tir_speculative(
        &mut self,
        host: &mut ComptimeHost<'_>,
        expr: &TirExpr,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        self.eval_tir(host, expr, env, call_span)
    }

    /// Charge one fuel step (e.g. for `comptime for` unrolling); returns `false` and emits `E0501` if exhausted.
    fn consume_fuel_step(&mut self, host: &mut ComptimeHost<'_>, span: Span) -> bool;

    /// Maximum specialization entries allowed before `E0504` is emitted.
    fn max_specializations(&self) -> u32 {
        FuelBudget::default().max_specializations
    }
}

/// Fallback no-op engine used by standalone `yuzu_ty` unit tests without `yuzu_comptime`.
#[derive(Clone, Debug, Default)]
pub struct NoopComptimeEngine;

impl ComptimeEngine for NoopComptimeEngine {
    fn eval_comptime_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        _def_id: DefId,
        _args: &[ComptimeValue],
        call_span: Span,
    ) -> Option<ComptimeValue> {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0503,
                "comptime engine is not attached in standalone typecheck mode",
            )
            .with_primary_label(call_span, "cannot evaluate `comptime` without engine"),
        );
        None
    }

    fn eval_tir(
        &mut self,
        host: &mut ComptimeHost<'_>,
        _expr: &TirExpr,
        _env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        host.diagnostics.push(
            Diagnostic::error(
                ErrorCode::E0503,
                "comptime engine is not attached in standalone typecheck mode",
            )
            .with_primary_label(call_span, "cannot evaluate `comptime` expression"),
        );
        None
    }

    fn consume_fuel_step(&mut self, _host: &mut ComptimeHost<'_>, _span: Span) -> bool {
        true
    }
}
