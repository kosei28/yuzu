//! Pattern decision tree compiler for readable JS `switch` / `if` lowering.

use yuzu_base::{FxIndexSet, Symbol, fx_index_set};
use yuzu_hir::Literal;
use yuzu_ty::{LocalId, TirMatchArm, TirPat};

use crate::exhaustiveness::LitKey;

/// Path to a sub-value extracted from the match scrutinee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AccessPath {
    Root,
    Field(Box<AccessPath>, Symbol),
    TupleIndex(Box<AccessPath>, usize),
    VariantValue(Box<AccessPath>),
}

/// Compiled decision tree for a `match` expression.
#[derive(Clone, Debug)]
pub enum DecisionTree {
    /// Matched arm `arm_index` with local variable bindings.
    /// If `has_guard` is true and the guard fails at runtime, evaluate `fallback`.
    Leaf {
        arm_index: usize,
        bindings: Vec<(LocalId, Symbol, AccessPath)>,
        has_guard: bool,
        fallback: Option<Box<DecisionTree>>,
    },
    /// Dispatch on variant `.type` tag.
    SwitchTag {
        path: AccessPath,
        cases: Vec<(Symbol, DecisionTree)>,
        default: Option<Box<DecisionTree>>,
    },
    /// Dispatch on primitive literal equality (`===`).
    SwitchLiteral {
        path: AccessPath,
        cases: Vec<(Literal, DecisionTree)>,
        default: Option<Box<DecisionTree>>,
    },
    /// Unreachable fallback (exhaustiveness guarantees this is never entered on valid programs).
    Fail,
}

#[derive(Clone, Debug)]
struct MatrixRow {
    pats: Vec<TirPat>,
    bindings: Vec<(LocalId, Symbol, AccessPath)>,
    arm_index: usize,
    has_guard: bool,
}

impl MatrixRow {
    /// Replace column `col` with `replacement` patterns and optional extra local binding.
    fn splice_col(
        &self,
        col: usize,
        replacement: impl IntoIterator<Item = TirPat>,
        extra_binding: Option<(LocalId, Symbol, AccessPath)>,
    ) -> Self {
        let rep: Vec<TirPat> = replacement.into_iter().collect();
        let mut pats = Vec::with_capacity(self.pats.len() - 1 + rep.len());
        pats.extend_from_slice(&self.pats[..col]);
        pats.extend(rep);
        pats.extend_from_slice(&self.pats[col + 1..]);
        let mut bindings = self.bindings.clone();
        if let Some(b) = extra_binding {
            bindings.push(b);
        }
        Self {
            pats,
            bindings,
            arm_index: self.arm_index,
            has_guard: self.has_guard,
        }
    }
}

/// Compile a sequence of typed `match` arms into a deterministic [`DecisionTree`].
#[must_use]
pub fn build_decision_tree(arms: &[TirMatchArm]) -> DecisionTree {
    let rows: Vec<MatrixRow> = arms
        .iter()
        .enumerate()
        .map(|(idx, arm)| MatrixRow {
            pats: vec![arm.pat.clone()],
            bindings: Vec::new(),
            arm_index: idx,
            has_guard: arm.guard.is_some(),
        })
        .collect();
    compile_matrix(rows, vec![AccessPath::Root])
}

fn splice_paths(
    paths: &[AccessPath],
    col: usize,
    replacement: impl IntoIterator<Item = AccessPath>,
) -> Vec<AccessPath> {
    let rep: Vec<AccessPath> = replacement.into_iter().collect();
    let mut out = Vec::with_capacity(paths.len() - 1 + rep.len());
    out.extend_from_slice(&paths[..col]);
    out.extend(rep);
    out.extend_from_slice(&paths[col + 1..]);
    out
}

/// Generic row specialization over column `col`: expands `Or` patterns recursively, maps
/// `Wildcard` / `Ident` to `wild_arity` wildcards (preserving `Ident` bindings), and delegates
/// constructor-specific matching to `match_ctor`.
fn specialize_row<F>(
    row: &MatrixRow,
    col: usize,
    wild_arity: usize,
    base_path: &AccessPath,
    out: &mut Vec<MatrixRow>,
    match_ctor: &F,
) where
    F: Fn(&TirPat) -> Option<Vec<TirPat>>,
{
    match &row.pats[col] {
        TirPat::Or(alts) => {
            for alt in alts {
                let mut expanded = row.clone();
                expanded.pats[col] = alt.clone();
                specialize_row(&expanded, col, wild_arity, base_path, out, match_ctor);
            }
        }
        TirPat::Wildcard => {
            out.push(row.splice_col(col, std::iter::repeat_n(TirPat::Wildcard, wild_arity), None));
        }
        TirPat::Ident(lid, sym) => {
            out.push(row.splice_col(
                col,
                std::iter::repeat_n(TirPat::Wildcard, wild_arity),
                Some((*lid, *sym, base_path.clone())),
            ));
        }
        other => {
            if let Some(sub_pats) = match_ctor(other) {
                out.push(row.splice_col(col, sub_pats, None));
            }
        }
    }
}

fn specialize_rows<F>(
    rows: &[MatrixRow],
    col: usize,
    wild_arity: usize,
    base_path: &AccessPath,
    match_ctor: F,
) -> Vec<MatrixRow>
where
    F: Fn(&TirPat) -> Option<Vec<TirPat>>,
{
    let mut out = Vec::new();
    for row in rows {
        specialize_row(row, col, wild_arity, base_path, &mut out, &match_ctor);
    }
    out
}

fn compile_matrix(mut rows: Vec<MatrixRow>, paths: Vec<AccessPath>) -> DecisionTree {
    let Some(first) = rows.first() else {
        return DecisionTree::Fail;
    };

    let test_col = first
        .pats
        .iter()
        .position(|p| !matches!(p, TirPat::Wildcard | TirPat::Ident(_, _)));

    let Some(col) = test_col else {
        let mut head = rows.remove(0);
        for (pat, path) in head.pats.into_iter().zip(&paths) {
            if let TirPat::Ident(lid, sym) = pat {
                head.bindings.push((lid, sym, path.clone()));
            }
        }
        let fallback = if head.has_guard {
            Some(Box::new(compile_matrix(rows, paths)))
        } else {
            None
        };
        return DecisionTree::Leaf {
            arm_index: head.arm_index,
            bindings: head.bindings,
            has_guard: head.has_guard,
            fallback,
        };
    };

    match rows[0].pats[col].clone() {
        TirPat::Or(alts) => {
            let row0 = rows.remove(0);
            let mut expanded = Vec::with_capacity(alts.len() + rows.len());
            for alt in alts {
                let mut r = row0.clone();
                r.pats[col] = alt;
                expanded.push(r);
            }
            expanded.extend(rows);
            compile_matrix(expanded, paths)
        }
        TirPat::Literal(Literal::Unit) => {
            // `Unit` has a single inhabitant `()`; drop the column directly without `SwitchLiteral`.
            let base_path = paths[col].clone();
            let sub_paths = splice_paths(&paths, col, []);
            let sub_rows = specialize_rows(&rows, col, 0, &base_path, |pat| {
                matches!(pat, TirPat::Literal(Literal::Unit)).then(Vec::new)
            });
            compile_matrix(sub_rows, sub_paths)
        }
        TirPat::Tuple(elems) => {
            let arity = elems.len();
            let base_path = paths[col].clone();
            let new_paths = splice_paths(
                &paths,
                col,
                (0..arity).map(|i| AccessPath::TupleIndex(Box::new(base_path.clone()), i)),
            );
            let new_rows = specialize_rows(&rows, col, arity, &base_path, |pat| match pat {
                TirPat::Tuple(es) if es.len() == arity => Some(es.clone()),
                _ => None,
            });
            compile_matrix(new_rows, new_paths)
        }
        TirPat::Record { .. } => {
            let base_path = paths[col].clone();
            let mut field_set = fx_index_set();
            for row in &rows {
                collect_record_keys(&row.pats[col], &mut field_set);
            }
            let keys: Vec<Symbol> = field_set.into_iter().collect();
            let new_paths = splice_paths(
                &paths,
                col,
                keys.iter()
                    .map(|&k| AccessPath::Field(Box::new(base_path.clone()), k)),
            );
            let new_rows = specialize_rows(&rows, col, keys.len(), &base_path, |pat| match pat {
                TirPat::Record { fields, .. } => Some(
                    keys.iter()
                        .map(|k| {
                            fields
                                .iter()
                                .find(|(fk, _)| fk == k)
                                .map(|(_, p)| p.clone())
                                .unwrap_or(TirPat::Wildcard)
                        })
                        .collect(),
                ),
                _ => None,
            });
            compile_matrix(new_rows, new_paths)
        }
        TirPat::Variant { .. } => {
            let base_path = paths[col].clone();
            let mut tag_order: Vec<(Symbol, bool)> = Vec::new();
            for row in &rows {
                collect_variant_tags(&row.pats[col], &mut tag_order);
            }

            let mut cases = Vec::with_capacity(tag_order.len());
            for (tag, has_payload) in tag_order {
                let sub_paths = splice_paths(
                    &paths,
                    col,
                    has_payload.then(|| AccessPath::VariantValue(Box::new(base_path.clone()))),
                );
                let sub_rows =
                    specialize_rows(&rows, col, usize::from(has_payload), &base_path, |pat| {
                        match pat {
                            TirPat::Variant { tag: t, payload } if *t == tag => {
                                Some(if has_payload {
                                    vec![payload.as_deref().cloned().unwrap_or(TirPat::Wildcard)]
                                } else {
                                    Vec::new()
                                })
                            }
                            _ => None,
                        }
                    });
                cases.push((tag, compile_matrix(sub_rows, sub_paths)));
            }

            let def_paths = splice_paths(&paths, col, []);
            let def_rows = specialize_rows(&rows, col, 0, &base_path, |_| None);
            let default =
                (!def_rows.is_empty()).then(|| Box::new(compile_matrix(def_rows, def_paths)));

            DecisionTree::SwitchTag {
                path: base_path,
                cases,
                default,
            }
        }
        TirPat::Literal(_) => {
            let base_path = paths[col].clone();
            let mut lits: Vec<(LitKey, Literal)> = Vec::new();
            for row in &rows {
                collect_literals(&row.pats[col], &mut lits);
            }

            let sub_paths = splice_paths(&paths, col, []);
            let mut cases = Vec::with_capacity(lits.len());
            for (target_key, lit) in lits {
                let sub_rows = specialize_rows(&rows, col, 0, &base_path, |pat| match pat {
                    TirPat::Literal(l) if LitKey::from_literal(l) == target_key => Some(Vec::new()),
                    _ => None,
                });
                cases.push((lit, compile_matrix(sub_rows, sub_paths.clone())));
            }

            let def_rows = specialize_rows(&rows, col, 0, &base_path, |_| None);
            let default =
                (!def_rows.is_empty()).then(|| Box::new(compile_matrix(def_rows, sub_paths)));

            DecisionTree::SwitchLiteral {
                path: base_path,
                cases,
                default,
            }
        }
        TirPat::Wildcard | TirPat::Ident(_, _) => DecisionTree::Fail,
    }
}

fn collect_record_keys(pat: &TirPat, out: &mut FxIndexSet<Symbol>) {
    match pat {
        TirPat::Record { fields, .. } => {
            for (k, _) in fields {
                out.insert(*k);
            }
        }
        TirPat::Or(alts) => {
            for a in alts {
                collect_record_keys(a, out);
            }
        }
        _ => {}
    }
}

fn collect_variant_tags(pat: &TirPat, out: &mut Vec<(Symbol, bool)>) {
    match pat {
        TirPat::Variant { tag, payload } => {
            if let Some(entry) = out.iter_mut().find(|(t, _)| t == tag) {
                if payload.is_some() {
                    entry.1 = true;
                }
            } else {
                out.push((*tag, payload.is_some()));
            }
        }
        TirPat::Or(alts) => {
            for a in alts {
                collect_variant_tags(a, out);
            }
        }
        _ => {}
    }
}

fn collect_literals(pat: &TirPat, out: &mut Vec<(LitKey, Literal)>) {
    match pat {
        TirPat::Literal(l) => {
            let key = LitKey::from_literal(l);
            if !out.iter().any(|(existing, _)| *existing == key) {
                out.push((key, l.clone()));
            }
        }
        TirPat::Or(alts) => {
            for a in alts {
                collect_literals(a, out);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use yuzu_base::{FileId, Interner, Span, TextRange};
    use yuzu_ty::{TirExpr, TirExprKind, TyInterner};

    use super::*;

    fn dummy_arm(pat: TirPat, has_guard: bool) -> TirMatchArm {
        let tys = TyInterner::new();
        let span = Span::new(FileId::new(0), TextRange::empty(0.into()));
        let dummy = TirExpr {
            ty: tys.unit,
            span,
            kind: TirExprKind::Literal(Literal::Unit),
        };
        TirMatchArm {
            pat,
            guard: has_guard.then(|| dummy.clone()),
            body: dummy,
            span,
        }
    }

    #[test]
    fn unit_pattern_compiles_directly_to_leaf_without_switch_literal() {
        let arms = vec![dummy_arm(TirPat::Literal(Literal::Unit), false)];
        let tree = build_decision_tree(&arms);
        assert!(matches!(
            tree,
            DecisionTree::Leaf {
                arm_index: 0,
                has_guard: false,
                ..
            }
        ));
    }

    #[test]
    fn float_neg_zero_and_bigint_canonical_deduplicate_in_switch_literal() {
        let arms = vec![
            dummy_arm(TirPat::Literal(Literal::Float(-0.0)), false),
            dummy_arm(TirPat::Literal(Literal::Float(0.0)), false),
            dummy_arm(TirPat::Wildcard, false),
        ];
        let tree = build_decision_tree(&arms);
        let DecisionTree::SwitchLiteral { cases, default, .. } = tree else {
            panic!("expected SwitchLiteral");
        };
        assert_eq!(
            cases.len(),
            1,
            "-0.0 and 0.0 must share one SwitchLiteral case"
        );
        assert!(default.is_some());

        let big_arms = vec![
            dummy_arm(TirPat::Literal(Literal::BigInt("-0".to_owned())), false),
            dummy_arm(TirPat::Literal(Literal::BigInt("00".to_owned())), false),
            dummy_arm(TirPat::Wildcard, false),
        ];
        let DecisionTree::SwitchLiteral {
            cases: big_cases, ..
        } = build_decision_tree(&big_arms)
        else {
            panic!("expected SwitchLiteral");
        };
        assert_eq!(
            big_cases.len(),
            1,
            "-0n and 00n must share one SwitchLiteral case"
        );
    }

    #[test]
    fn nested_tuple_variant_and_or_specialization_preserves_bindings() {
        let mut interner = Interner::new();
        let some = interner.intern("Some");
        let none = interner.intern("None");
        let x_sym = interner.intern("x");
        let arms = vec![
            dummy_arm(
                TirPat::Tuple(vec![
                    TirPat::Variant {
                        tag: some,
                        payload: Some(Box::new(TirPat::Ident(LocalId(1), x_sym))),
                    },
                    TirPat::Or(vec![
                        TirPat::Literal(Literal::Int(1)),
                        TirPat::Literal(Literal::Int(2)),
                    ]),
                ]),
                false,
            ),
            dummy_arm(
                TirPat::Tuple(vec![
                    TirPat::Variant {
                        tag: none,
                        payload: None,
                    },
                    TirPat::Wildcard,
                ]),
                false,
            ),
            dummy_arm(TirPat::Wildcard, false),
        ];
        let DecisionTree::SwitchTag {
            path,
            cases,
            default,
        } = build_decision_tree(&arms)
        else {
            panic!("expected SwitchTag on tuple index 0");
        };
        assert_eq!(path, AccessPath::TupleIndex(Box::new(AccessPath::Root), 0));
        assert_eq!(cases.len(), 2);
        assert!(default.is_some());
        let DecisionTree::SwitchLiteral {
            cases: int_cases, ..
        } = &cases[0].1
        else {
            panic!("expected SwitchLiteral for OR ints");
        };
        assert_eq!(int_cases.len(), 2);
        let DecisionTree::Leaf {
            arm_index: 0,
            bindings,
            ..
        } = &int_cases[0].1
        else {
            panic!("expected Leaf for arm 0");
        };
        assert_eq!(
            bindings,
            &vec![(
                LocalId(1),
                x_sym,
                AccessPath::VariantValue(Box::new(AccessPath::TupleIndex(
                    Box::new(AccessPath::Root),
                    0
                )))
            )]
        );
    }
}
