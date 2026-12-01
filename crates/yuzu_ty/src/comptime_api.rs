//! Dependency-Inversion (DIP) contract between `yuzu_ty` and `yuzu_comptime` (ADR-0004).
//!
//! `yuzu_ty` defines [`ComptimeEngine`], [`ComptimeValue`], [`FuelBudget`], and specialization
//! cache keys here without depending on `yuzu_comptime`. `yuzu_comptime` implements
//! [`ComptimeEngine`], and `yuzu_driver` injects it at compilation time.

use yuzu_base::{FileId, FxIndexMap, FxIndexSet, Interner, Span, Symbol, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_hir::{ExprId, ModuleHir};
use yuzu_resolve::{DefId, LocalId, ResolvedProject, ScopeOwner, TypeParamId};

use crate::ty::{CanonTy, EffectAbi, EffectRow, TyId, TyInterner};

/// Deterministic fuel and recursion limits preventing non-termination during `comptime` (ADR-0004).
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

/// Compile-time value produced by CTFE and `std:type` reflection (`docs/design/comptime.md §2.1`).
#[derive(Clone, Debug, PartialEq)]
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
    /// Constant value wrapped in an `opaque type` (erased to `inner` in JS).
    Opaque {
        def_id: DefId,
        inner: Box<ComptimeValue>,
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

/// Canonical cache key for on-demand specializations (`docs/design/comptime.md §3`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SpecializeKey {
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
pub struct SpecializedFnInfo {
    pub spec_def_id: DefId,
    pub name: Symbol,
    pub params: Vec<TyId>,
    pub ret: TyId,
    pub effects: EffectRow,
    pub abi: EffectAbi,
    /// `true` while the body is still being specialized (Tie-the-knot cycle guard).
    pub in_progress: bool,
    /// `true` if the template declared an explicit `! { ... }` effect clause (stub effects are exact).
    pub has_explicit_effects: bool,
}

/// Host compiler context passed from `yuzu_ty::Checker` into [`ComptimeEngine`] methods.
pub struct ComptimeHost<'a> {
    pub hirs: &'a FxIndexMap<FileId, &'a ModuleHir>,
    pub resolved: &'a ResolvedProject,
    pub tys: &'a mut TyInterner,
    pub interner: &'a mut Interner,
    pub transparent_scopes: &'a FxIndexSet<ScopeOwner>,
    /// 1-field shorthand record expressions (`{ ident }`) disambiguated by type checking.
    pub shorthand_record_exprs: &'a FxIndexMap<(FileId, ExprId), Symbol>,
    /// Same-file `DefId`s currently being type-checked (prevents dead-branch `const_cache` poisoning).
    pub checking_defs: &'a FxIndexSet<DefId>,
    pub diagnostics: &'a mut Vec<Diagnostic>,
}

impl std::fmt::Debug for ComptimeHost<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ComptimeHost").finish_non_exhaustive()
    }
}

/// Outcome of reserving a specialization slot in [`ComptimeEngine::reserve_specialization`].
#[derive(Clone, Debug)]
pub enum SpecializeReserve {
    /// Already specialized (or currently in-progress for Tie-the-knot recursion).
    Hit(SpecializedFnInfo),
    /// Newly reserved slot within `max_specializations`; caller should specialize & call `record_specialization`.
    Reserved,
    /// Exceeded `max_specializations` (`E0504` diagnostic already emitted).
    LimitExceeded,
}

/// Inversion-of-control trait implemented by `yuzu_comptime` and invoked on demand by `yuzu_ty`.
pub trait ComptimeEngine {
    /// Evaluate a `comptime fn` invocation `def_id(args...)` deterministically under fuel limits.
    fn eval_comptime_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        args: &[ComptimeValue],
        call_span: Span,
    ) -> Option<ComptimeValue>;

    /// Evaluate a compile-time expression (e.g. `comptime if` cond, `comptime for` iter, `comptime fn` arg).
    fn eval_expr(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        expr_id: ExprId,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue>;

    /// Speculatively evaluate an expression (e.g. local `Stmt::Const`) without emitting diagnostics
    /// or permanently draining global fuel/node budgets if evaluation fails.
    fn eval_expr_speculative(
        &mut self,
        host: &mut ComptimeHost<'_>,
        file: FileId,
        expr_id: ExprId,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        self.eval_expr(host, file, expr_id, env, call_span)
    }

    /// Check specialization cache & reserve a slot (enforcing `max_specializations` -> `E0504`).
    fn reserve_specialization(
        &mut self,
        host: &mut ComptimeHost<'_>,
        key: SpecializeKey,
        span: Span,
    ) -> SpecializeReserve;

    /// Insert or update a specialization entry in cache (used for Tie-the-knot & effect fixpoint).
    fn record_specialization(&mut self, key: SpecializeKey, info: SpecializedFnInfo);

    /// Remove a failed/aborted specialization stub from cache so subsequent call sites don't get a poisoned hit.
    fn remove_specialization(&mut self, key: &SpecializeKey);

    /// Query a cached specialization without consuming specialization budget.
    fn get_specialization(&self, key: &SpecializeKey) -> Option<SpecializedFnInfo>;

    /// Charge one fuel step (e.g. for `comptime for` unrolling); returns `false` and emits `E0501` if exhausted.
    fn consume_fuel_step(&mut self, host: &mut ComptimeHost<'_>, span: Span) -> bool;

    /// Resolve `Type::callDecl(T, decl_name, ...)` against `T`'s defining module (`pub` check -> `E0511`).
    fn resolve_type_decl(
        &mut self,
        host: &mut ComptimeHost<'_>,
        target_ty: TyId,
        decl_name: &str,
        span: Span,
        emit_error: bool,
    ) -> Option<DefId>;
}

/// Fallback no-op engine used by standalone `yuzu_ty` unit tests without `yuzu_comptime`.
#[derive(Clone, Debug, Default)]
pub struct NoopComptimeEngine {
    cache: FxIndexMap<SpecializeKey, SpecializedFnInfo>,
}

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

    fn eval_expr(
        &mut self,
        host: &mut ComptimeHost<'_>,
        _file: FileId,
        _expr_id: ExprId,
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

    fn reserve_specialization(
        &mut self,
        _host: &mut ComptimeHost<'_>,
        key: SpecializeKey,
        _span: Span,
    ) -> SpecializeReserve {
        match self.cache.get(&key) {
            Some(hit) => SpecializeReserve::Hit(hit.clone()),
            None => SpecializeReserve::Reserved,
        }
    }

    fn record_specialization(&mut self, key: SpecializeKey, info: SpecializedFnInfo) {
        self.cache.insert(key, info);
    }

    fn remove_specialization(&mut self, key: &SpecializeKey) {
        self.cache.shift_remove(key);
    }

    fn get_specialization(&self, key: &SpecializeKey) -> Option<SpecializedFnInfo> {
        self.cache.get(key).cloned()
    }

    fn consume_fuel_step(&mut self, _host: &mut ComptimeHost<'_>, _span: Span) -> bool {
        true
    }

    fn resolve_type_decl(
        &mut self,
        host: &mut ComptimeHost<'_>,
        _target_ty: TyId,
        decl_name: &str,
        span: Span,
        emit_error: bool,
    ) -> Option<DefId> {
        if emit_error {
            host.diagnostics.push(
                Diagnostic::error(
                    ErrorCode::E0511,
                    format!("cannot resolve `Type::callDecl(..., \"{decl_name}\")` without comptime engine"),
                )
                .with_primary_label(span, "missing comptime engine"),
            );
        }
        None
    }
}
