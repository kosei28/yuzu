//! Fuel, value-node memory limits, call-stack tracking, structured errors, and RAII guards.

use std::ops::{Deref, DerefMut};

use yuzu_base::Span;
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::DefId;
use yuzu_ty::{ComptimeValue, FuelBudget};

use crate::DefaultComptimeEngine;

pub(crate) const MAX_COMPTIME_VALUE_NODES: usize = 65_536;
pub(crate) const MAX_COMPTIME_TOTAL_NODES: usize = 524_288;
pub(crate) const SPECULATIVE_STEP_CAP: u64 = 10_000;

/// Structured CTFE failure ensuring every error path either carries a concrete [`Diagnostic`]
/// or explicitly acknowledges that a diagnostic was already emitted.
#[derive(Debug)]
pub(crate) enum ComptimeError {
    Diag(Box<Diagnostic>),
    AlreadyReported,
}

impl ComptimeError {
    pub(crate) fn diag(diag: Diagnostic) -> Self {
        Self::Diag(Box::new(diag))
    }

    pub(crate) fn error(code: ErrorCode, msg: impl Into<String>, span: Span, label: &str) -> Self {
        Self::diag(Diagnostic::error(code, msg).with_primary_label(span, label))
    }

    pub(crate) fn emit(self, diagnostics: &mut Vec<Diagnostic>) {
        if let Self::Diag(d) = self {
            diagnostics.push(*d);
        }
    }
}

/// Fuel, memory-node, recursion-depth, and active-const tracking for CTFE.
#[derive(Clone, Debug)]
pub(crate) struct EvalBudget {
    pub(crate) fuel: FuelBudget,
    pub(crate) allocated_nodes: usize,
    pub(crate) call_depth: u32,
    pub(crate) call_stack: Vec<(String, Span)>,
    pub(crate) eval_in_progress_consts: Vec<DefId>,
}

impl EvalBudget {
    pub(crate) fn new(fuel: FuelBudget) -> Self {
        Self {
            fuel,
            allocated_nodes: 0,
            call_depth: 0,
            call_stack: Vec::new(),
            eval_in_progress_consts: Vec::new(),
        }
    }

    pub(crate) fn step(&mut self, span: Span) -> Result<(), ComptimeError> {
        if self.fuel.consume_step() {
            return Ok(());
        }
        let mut diag = Diagnostic::error(
            ErrorCode::E0501,
            "comptime evaluation step limit exceeded (possible infinite loop)",
        );
        if let Some((_, top_call_span)) = self.call_stack.first() {
            diag = diag
                .with_primary_label(
                    *top_call_span,
                    "comptime fuel exhausted while evaluating this call",
                )
                .with_secondary_label(span, "evaluation stopped here");
        } else {
            diag = diag.with_primary_label(span, "comptime fuel exhausted here");
        }
        if !self.call_stack.is_empty() {
            let trace: Vec<String> = self.call_stack.iter().map(|(n, _)| n.clone()).collect();
            diag = diag.with_note(format!("comptime call stack: {}", trace.join(" -> ")));
        }
        Err(ComptimeError::diag(diag))
    }

    pub(crate) fn charge_value_nodes(
        &mut self,
        val: &ComptimeValue,
        span: Span,
    ) -> Result<(), ComptimeError> {
        let remaining_total = MAX_COMPTIME_TOTAL_NODES.saturating_sub(self.allocated_nodes);
        let limit = MAX_COMPTIME_VALUE_NODES.min(remaining_total);
        if let Some(count) = count_value_nodes(val, limit) {
            self.allocated_nodes = self.allocated_nodes.saturating_add(count);
            Ok(())
        } else {
            Err(ComptimeError::error(
                ErrorCode::E0501,
                "comptime value size limit exceeded (possible exponential value growth)",
                span,
                "comptime value memory budget exceeded",
            ))
        }
    }
}

pub(crate) fn count_value_nodes(val: &ComptimeValue, limit: usize) -> Option<usize> {
    let mut count = 0usize;
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        count += 1;
        if count > limit {
            return None;
        }
        match cur {
            ComptimeValue::Variant {
                payload: Some(p), ..
            } => stack.push(p),
            ComptimeValue::Tuple(xs) | ComptimeValue::Array(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ComptimeValue::Record(fields) => {
                for v in fields.values() {
                    stack.push(v);
                }
            }
            ComptimeValue::String(s) | ComptimeValue::BigInt(s) => {
                let extra = s.len() / 64;
                count = count.checked_add(extra)?;
                if count > limit {
                    return None;
                }
            }
            ComptimeValue::Unit
            | ComptimeValue::Bool(_)
            | ComptimeValue::Int(_)
            | ComptimeValue::Float(_)
            | ComptimeValue::Variant { payload: None, .. }
            | ComptimeValue::TypeVal(_)
            | ComptimeValue::FieldMeta { .. }
            | ComptimeValue::VariantMeta { .. } => {}
        }
    }
    Some(count)
}

/// RAII guard pushing a CTFE call frame and popping it automatically on drop.
pub(crate) struct CallFrameGuard<'a>(&'a mut DefaultComptimeEngine);

impl<'a> CallFrameGuard<'a> {
    pub(crate) fn enter(
        engine: &'a mut DefaultComptimeEngine,
        fn_name: String,
        call_span: Span,
    ) -> Result<Self, ComptimeError> {
        if engine.budget.call_depth >= engine.budget.fuel.max_call_depth {
            return Err(ComptimeError::error(
                ErrorCode::E0501,
                format!(
                    "comptime call depth limit ({}) exceeded (possible infinite recursion)",
                    engine.budget.fuel.max_call_depth
                ),
                call_span,
                "comptime recursion limit reached",
            ));
        }
        engine.budget.call_depth += 1;
        engine.budget.call_stack.push((fn_name, call_span));
        Ok(Self(engine))
    }
}

impl Deref for CallFrameGuard<'_> {
    type Target = DefaultComptimeEngine;

    fn deref(&self) -> &Self::Target {
        self.0
    }
}

impl DerefMut for CallFrameGuard<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
    }
}

impl Drop for CallFrameGuard<'_> {
    fn drop(&mut self) {
        self.0.budget.call_stack.pop();
        self.0.budget.call_depth -= 1;
    }
}

/// RAII guard marking a `const` `DefId` as actively evaluating to catch cycles (`E0501`).
pub(crate) struct ConstEvalGuard<'a>(&'a mut DefaultComptimeEngine);

impl<'a> ConstEvalGuard<'a> {
    pub(crate) fn enter(
        engine: &'a mut DefaultComptimeEngine,
        def_id: DefId,
        span: Span,
    ) -> Result<Self, ComptimeError> {
        if engine.budget.eval_in_progress_consts.contains(&def_id) {
            return Err(ComptimeError::error(
                ErrorCode::E0501,
                "cyclic `const` evaluation detected",
                span,
                "cyclic constant",
            ));
        }
        engine.budget.eval_in_progress_consts.push(def_id);
        Ok(Self(engine))
    }
}

impl Deref for ConstEvalGuard<'_> {
    type Target = DefaultComptimeEngine;

    fn deref(&self) -> &Self::Target {
        self.0
    }
}

impl DerefMut for ConstEvalGuard<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
    }
}

impl Drop for ConstEvalGuard<'_> {
    fn drop(&mut self) {
        self.0.budget.eval_in_progress_consts.pop();
    }
}

/// RAII guard capping fuel for speculative evaluation and rolling back budget on failure.
pub(crate) struct SpeculativeGuard<'a> {
    engine: &'a mut DefaultComptimeEngine,
    saved_steps: u64,
    saved_nodes: usize,
    cap: u64,
    committed: bool,
}

impl<'a> SpeculativeGuard<'a> {
    pub(crate) fn enter(engine: &'a mut DefaultComptimeEngine) -> Self {
        let saved_steps = engine.budget.fuel.remaining_steps;
        let saved_nodes = engine.budget.allocated_nodes;
        let cap = saved_steps.min(SPECULATIVE_STEP_CAP);
        engine.budget.fuel.remaining_steps = cap;
        Self {
            engine,
            saved_steps,
            saved_nodes,
            cap,
            committed: false,
        }
    }

    pub(crate) fn commit(mut self) {
        let used = self
            .cap
            .saturating_sub(self.engine.budget.fuel.remaining_steps);
        self.engine.budget.fuel.remaining_steps = self.saved_steps.saturating_sub(used);
        self.committed = true;
    }
}

impl Deref for SpeculativeGuard<'_> {
    type Target = DefaultComptimeEngine;

    fn deref(&self) -> &Self::Target {
        self.engine
    }
}

impl DerefMut for SpeculativeGuard<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.engine
    }
}

impl Drop for SpeculativeGuard<'_> {
    fn drop(&mut self) {
        if !self.committed {
            self.engine.budget.fuel.remaining_steps = self.saved_steps;
            self.engine.budget.allocated_nodes = self.saved_nodes;
        }
    }
}
