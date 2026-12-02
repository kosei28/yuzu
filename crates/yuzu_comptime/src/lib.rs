//! Deterministic fuel-bounded compile-time evaluation (CTFE) over Typed IR (TIR).
//!
//! # Preconditions
//! - Depends only on `yuzu_base`, `yuzu_diagnostics`, `yuzu_hir`, `yuzu_resolve`, `yuzu_ty`, and `num-bigint`.
//! - Implements [`yuzu_ty::ComptimeEngine`] via Dependency Inversion (DIP).
//!
//! # Postconditions
//! - Always terminates within [`FuelBudget`] (`E0501` on step, depth, or memory budget exhaustion).
//! - Never leaks the underlying representation of an `opaque type` outside its defining module (`E0510`/`E0511`).

#![forbid(unsafe_code)]

mod budget;
mod builtins;
mod eval;
mod ops;
mod reflect;

use yuzu_base::{FxIndexMap, Span, fx_index_map};
use yuzu_diagnostics::ErrorCode;
use yuzu_resolve::DefId;
use yuzu_ty::{ComptimeEngine, ComptimeEnv, ComptimeHost, ComptimeValue, FuelBudget, TirExpr};

use crate::budget::{ComptimeError, EvalBudget, SpeculativeGuard};
use crate::eval::EvalFlow;

/// Default deterministic CTFE interpreter injected by `yuzu_driver`.
#[derive(Clone, Debug)]
pub struct DefaultComptimeEngine {
    pub(crate) budget: EvalBudget,
    pub(crate) const_cache: FxIndexMap<DefId, ComptimeValue>,
}

impl Default for DefaultComptimeEngine {
    fn default() -> Self {
        Self::new(FuelBudget::default())
    }
}

impl DefaultComptimeEngine {
    #[must_use]
    pub fn new(fuel: FuelBudget) -> Self {
        Self {
            budget: EvalBudget::new(fuel),
            const_cache: fx_index_map(),
        }
    }

    #[must_use]
    pub const fn fuel_budget(&self) -> FuelBudget {
        self.budget.fuel
    }
}

impl ComptimeEngine for DefaultComptimeEngine {
    fn eval_comptime_fn(
        &mut self,
        host: &mut ComptimeHost<'_>,
        def_id: DefId,
        args: &[ComptimeValue],
        call_span: Span,
    ) -> Option<ComptimeValue> {
        match self.call_tir_fn(host, def_id, args, call_span) {
            Ok(val) => Some(val),
            Err(err) => {
                err.emit(host.diagnostics);
                None
            }
        }
    }

    fn eval_tir(
        &mut self,
        host: &mut ComptimeHost<'_>,
        expr: &TirExpr,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        let mut local_env = env.clone();
        match self.eval_tir_expr(host, expr, &mut local_env, call_span) {
            Ok(EvalFlow::Value(v)) => Some(v),
            Ok(EvalFlow::Return(_)) => {
                ComptimeError::error(
                    ErrorCode::E0503,
                    "unexpected `return` in compile-time expression",
                    call_span,
                    "invalid comptime control flow",
                )
                .emit(host.diagnostics);
                None
            }
            Ok(EvalFlow::Break | EvalFlow::Continue) => {
                ComptimeError::error(
                    ErrorCode::E0503,
                    "unexpected `break`/`continue` in compile-time expression",
                    call_span,
                    "invalid comptime control flow",
                )
                .emit(host.diagnostics);
                None
            }
            Err(err) => {
                err.emit(host.diagnostics);
                None
            }
        }
    }

    fn eval_tir_speculative(
        &mut self,
        host: &mut ComptimeHost<'_>,
        expr: &TirExpr,
        env: &ComptimeEnv,
        call_span: Span,
    ) -> Option<ComptimeValue> {
        let mut guard = SpeculativeGuard::enter(self);
        let mut scratch_diags = Vec::new();
        let mut scratch_host = ComptimeHost {
            tir_fns: host.tir_fns,
            tir_consts: host.tir_consts,
            def_tys: host.def_tys,
            resolved: host.resolved,
            tys: host.tys,
            interner: host.interner,
            transparent_scopes: host.transparent_scopes,
            diagnostics: &mut scratch_diags,
        };
        let mut local_env = env.clone();
        let res = match guard.eval_tir_expr(&mut scratch_host, expr, &mut local_env, call_span) {
            Ok(EvalFlow::Value(v)) if scratch_diags.is_empty() => Some(v),
            _ => None,
        };
        if res.is_some() {
            guard.commit();
        }
        res
    }

    fn consume_fuel_step(&mut self, host: &mut ComptimeHost<'_>, span: Span) -> bool {
        match self.budget.step(span) {
            Ok(()) => true,
            Err(err) => {
                err.emit(host.diagnostics);
                false
            }
        }
    }

    fn max_specializations(&self) -> u32 {
        self.budget.fuel.max_specializations
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner};
    use yuzu_hir::{Literal, lower_file};
    use yuzu_resolve::resolve_module;
    use yuzu_syntax::parse;
    use yuzu_ty::{TirExprKind, TirItem, check_module_with_comptime};

    use super::*;

    fn check_with_ctfe(src: &str) -> (yuzu_ty::CheckOutput, Interner) {
        let mut interner = Interner::new();
        let parsed = parse(FileId::new(0), src);
        assert!(
            parsed.diagnostics().is_empty(),
            "{:?}",
            parsed.diagnostics()
        );
        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        assert!(lowered.diagnostics.is_empty(), "{:?}", lowered.diagnostics);
        let resolved = resolve_module(&lowered.hir, &interner);
        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );
        let mut engine = DefaultComptimeEngine::default();
        let checked =
            check_module_with_comptime(&lowered.hir, &resolved, &mut interner, &mut engine);
        (checked, interner)
    }

    #[test]
    fn bigint_canonical_equality_and_pattern_matching() {
        assert_eq!(
            ComptimeValue::BigInt("-0".to_owned()),
            ComptimeValue::BigInt("0".to_owned())
        );
        assert_eq!(
            ComptimeValue::BigInt("000".to_owned()),
            ComptimeValue::BigInt("+0".to_owned())
        );
        assert_eq!(
            ComptimeValue::BigInt("-00042".to_owned()),
            ComptimeValue::BigInt("-42".to_owned())
        );
        assert_ne!(
            ComptimeValue::BigInt("42".to_owned()),
            ComptimeValue::BigInt("-42".to_owned())
        );

        let (checked, _) = check_with_ctfe(
            r#"
comptime fn checkZero() -> Bool {
  let a: BigInt = -0n;
  let b: BigInt = 0n;
  a == b && match a { 0n => true, _ => false }
}
pub const OK: Bool = checkZero();
"#,
        );
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
        let TirItem::Const(c) = &checked.tir.items[0] else {
            panic!("expected const");
        };
        assert!(matches!(
            c.value.kind,
            TirExprKind::Literal(Literal::Bool(true))
        ));
    }

    #[test]
    fn tir_ctfe_evaluates_int_div_by_zero_and_shorthand_records() {
        let (checked, _) = check_with_ctfe(
            r#"
comptime fn makePair(x: Int) -> { x: Int } {
  { x, }
}

comptime fn divZeroAndForward() -> Int {
  let r = makePair(10 / 0);
  r.x + helper(21) + LATER_CONST
}

fn helper(n: Int) -> Int {
  n * 2
}

const LATER_CONST: Int = 5;

pub const RES: Int = divZeroAndForward();
"#,
        );
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
        let res_const = checked.tir.items.iter().find_map(|i| match i {
            TirItem::Const(c) if matches!(c.value.kind, TirExprKind::Literal(Literal::Int(47))) => {
                Some(c)
            }
            _ => None,
        });
        assert!(res_const.is_some(), "expected RES == 47 in TIR");
    }

    #[test]
    fn cross_file_specialization_precheck_isolates_local_ids_and_preserves_output_locals() {
        let mut interner = Interner::new();
        let file_a = FileId::new(0);
        let file_b = FileId::new(1);

        let src_a = r#"
from "std:type" use Type;

pub fn spec<comptime T: type>() -> String {
  comptime if Type::callDecl(T, "helper") == 1 {
    let s = "ok";
    s
  } else {
    "no"
  }
}
"#;
        let src_b = r#"
from "./a.yuzu" use { spec };

pub fn run() -> String {
  spec<M::T>()
}

pub mod M {
  pub opaque type T = Int;
  pub fn helper() -> Int {
    let n: Int = 1;
    n
  }
}
"#;
        let parsed_a = parse(file_a, src_a);
        let parsed_b = parse(file_b, src_b);
        assert!(
            parsed_a.diagnostics().is_empty(),
            "{:?}",
            parsed_a.diagnostics()
        );
        assert!(
            parsed_b.diagnostics().is_empty(),
            "{:?}",
            parsed_b.diagnostics()
        );

        let lowered_a = lower_file(file_a, &parsed_a.syntax(), &mut interner);
        let lowered_b = lower_file(file_b, &parsed_b.syntax(), &mut interner);
        assert!(
            lowered_a.diagnostics.is_empty(),
            "{:?}",
            lowered_a.diagnostics
        );
        assert!(
            lowered_b.diagnostics.is_empty(),
            "{:?}",
            lowered_b.diagnostics
        );

        let mut hirs = fx_index_map();
        hirs.insert(file_a, &lowered_a.hir);
        hirs.insert(file_b, &lowered_b.hir);

        let mut import_map = fx_index_map();
        import_map.insert((file_b, "./a.yuzu".to_owned()), file_a);

        let resolved =
            yuzu_resolve::resolve_project(&hirs, &[file_a, file_b], &import_map, &interner);
        assert!(
            resolved.diagnostics.is_empty(),
            "{:?}",
            resolved.diagnostics
        );

        let mut engine = DefaultComptimeEngine::default();
        let checked =
            yuzu_ty::check_project_with_comptime(&hirs, &resolved, &mut interner, &mut engine);
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);

        let mod_b = checked.modules.get(&file_b).expect("file_b TIR module");
        assert!(
            mod_b.local_tys.values().any(|&ty| ty == checked.tys.int),
            "expected prechecked `M::helper` local `n: Int` to be preserved in file_b local_tys"
        );
    }
}
