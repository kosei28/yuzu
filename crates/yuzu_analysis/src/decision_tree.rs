//! Pattern decision tree compiler for readable JS `switch` / `if` lowering.

use yuzu_base::{Symbol, fx_index_set};
use yuzu_hir::Literal;
use yuzu_ty::{LocalId, TirMatchArm, TirPat};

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

fn compile_matrix(mut rows: Vec<MatrixRow>, paths: Vec<AccessPath>) -> DecisionTree {
    let Some(first) = rows.first() else {
        return DecisionTree::Fail;
    };

    // Find first column in row 0 that requires a structural test or expansion
    let test_col = first
        .pats
        .iter()
        .position(|p| !matches!(p, TirPat::Wildcard | TirPat::Ident(_, _)));

    let Some(col) = test_col else {
        // Row 0 matches unconditionally!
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
            // Expand OR pattern in row 0 into separate rows preserving exact arm priority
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
        TirPat::Tuple(elems) => {
            let arity = elems.len();
            let base_path = paths[col].clone();
            let mut new_paths = Vec::with_capacity(paths.len() - 1 + arity);
            new_paths.extend_from_slice(&paths[..col]);
            for i in 0..arity {
                new_paths.push(AccessPath::TupleIndex(Box::new(base_path.clone()), i));
            }
            new_paths.extend_from_slice(&paths[col + 1..]);

            let mut new_rows = Vec::new();
            for row in rows {
                expand_row_tuple(row, col, arity, &base_path, &mut new_rows);
            }
            compile_matrix(new_rows, new_paths)
        }
        TirPat::Record { .. } => {
            let base_path = paths[col].clone();
            let mut field_set = fx_index_set();
            for row in &rows {
                collect_record_keys(&row.pats[col], &mut field_set);
            }
            let keys: Vec<Symbol> = field_set.into_iter().collect();

            let mut new_paths = Vec::with_capacity(paths.len() - 1 + keys.len());
            new_paths.extend_from_slice(&paths[..col]);
            for &k in &keys {
                new_paths.push(AccessPath::Field(Box::new(base_path.clone()), k));
            }
            new_paths.extend_from_slice(&paths[col + 1..]);

            let mut new_rows = Vec::new();
            for row in rows {
                expand_row_record(row, col, &keys, &base_path, &mut new_rows);
            }
            compile_matrix(new_rows, new_paths)
        }
        TirPat::Variant { .. } => {
            let base_path = paths[col].clone();
            // Collect all distinct variant tags appearing in column `col` (with payload presence)
            let mut tag_order: Vec<(Symbol, bool)> = Vec::new();
            for row in &rows {
                collect_variant_tags(&row.pats[col], &mut tag_order);
            }

            let mut cases = Vec::with_capacity(tag_order.len());
            for (tag, has_payload) in tag_order {
                let mut sub_paths = Vec::with_capacity(paths.len());
                sub_paths.extend_from_slice(&paths[..col]);
                if has_payload {
                    sub_paths.push(AccessPath::VariantValue(Box::new(base_path.clone())));
                }
                sub_paths.extend_from_slice(&paths[col + 1..]);

                let mut sub_rows = Vec::new();
                for row in &rows {
                    specialize_row_variant(row, col, tag, has_payload, &base_path, &mut sub_rows);
                }
                cases.push((tag, compile_matrix(sub_rows, sub_paths)));
            }

            let mut def_paths = Vec::with_capacity(paths.len() - 1);
            def_paths.extend_from_slice(&paths[..col]);
            def_paths.extend_from_slice(&paths[col + 1..]);
            let mut def_rows = Vec::new();
            for row in &rows {
                specialize_row_default(row, col, &base_path, &mut def_rows);
            }
            let default = if def_rows.is_empty() {
                None
            } else {
                Some(Box::new(compile_matrix(def_rows, def_paths)))
            };

            DecisionTree::SwitchTag {
                path: base_path,
                cases,
                default,
            }
        }
        TirPat::Literal(_) => {
            let base_path = paths[col].clone();
            let mut lits: Vec<Literal> = Vec::new();
            for row in &rows {
                collect_literals(&row.pats[col], &mut lits);
            }

            let mut sub_paths = Vec::with_capacity(paths.len() - 1);
            sub_paths.extend_from_slice(&paths[..col]);
            sub_paths.extend_from_slice(&paths[col + 1..]);

            let mut cases = Vec::with_capacity(lits.len());
            for lit in lits {
                let mut sub_rows = Vec::new();
                for row in &rows {
                    specialize_row_lit(row, col, &lit, &base_path, &mut sub_rows);
                }
                cases.push((lit, compile_matrix(sub_rows, sub_paths.clone())));
            }

            let mut def_rows = Vec::new();
            for row in &rows {
                specialize_row_default(row, col, &base_path, &mut def_rows);
            }
            let default = if def_rows.is_empty() {
                None
            } else {
                Some(Box::new(compile_matrix(def_rows, sub_paths)))
            };

            DecisionTree::SwitchLiteral {
                path: base_path,
                cases,
                default,
            }
        }
        TirPat::Wildcard | TirPat::Ident(_, _) => DecisionTree::Fail,
    }
}

fn expand_row_tuple(
    row: MatrixRow,
    col: usize,
    arity: usize,
    base_path: &AccessPath,
    out: &mut Vec<MatrixRow>,
) {
    match row.pats[col].clone() {
        TirPat::Or(alts) => {
            for alt in alts {
                let mut r = row.clone();
                r.pats[col] = alt;
                expand_row_tuple(r, col, arity, base_path, out);
            }
        }
        TirPat::Tuple(elems) if elems.len() == arity => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + arity);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend(elems);
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Wildcard => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + arity);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend(std::iter::repeat_n(TirPat::Wildcard, arity));
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Ident(lid, sym) => {
            let mut bindings = row.bindings;
            bindings.push((lid, sym, base_path.clone()));
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + arity);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend(std::iter::repeat_n(TirPat::Wildcard, arity));
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        _ => {}
    }
}

fn collect_record_keys(pat: &TirPat, out: &mut yuzu_base::FxIndexSet<Symbol>) {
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

fn expand_row_record(
    row: MatrixRow,
    col: usize,
    keys: &[Symbol],
    base_path: &AccessPath,
    out: &mut Vec<MatrixRow>,
) {
    match row.pats[col].clone() {
        TirPat::Or(alts) => {
            for alt in alts {
                let mut r = row.clone();
                r.pats[col] = alt;
                expand_row_record(r, col, keys, base_path, out);
            }
        }
        TirPat::Record { fields, .. } => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + keys.len());
            new_pats.extend_from_slice(&row.pats[..col]);
            for k in keys {
                let sub = fields
                    .iter()
                    .find(|(fk, _)| fk == k)
                    .map(|(_, p)| p.clone())
                    .unwrap_or(TirPat::Wildcard);
                new_pats.push(sub);
            }
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Wildcard => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + keys.len());
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend(std::iter::repeat_n(TirPat::Wildcard, keys.len()));
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Ident(lid, sym) => {
            let mut bindings = row.bindings;
            bindings.push((lid, sym, base_path.clone()));
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1 + keys.len());
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend(std::iter::repeat_n(TirPat::Wildcard, keys.len()));
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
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

fn specialize_row_variant(
    row: &MatrixRow,
    col: usize,
    target_tag: Symbol,
    has_payload: bool,
    base_path: &AccessPath,
    out: &mut Vec<MatrixRow>,
) {
    match &row.pats[col] {
        TirPat::Or(alts) => {
            for alt in alts {
                let mut r = row.clone();
                r.pats[col] = alt.clone();
                specialize_row_variant(&r, col, target_tag, has_payload, base_path, out);
            }
        }
        TirPat::Variant { tag, payload } if *tag == target_tag => {
            let mut new_pats = Vec::with_capacity(row.pats.len());
            new_pats.extend_from_slice(&row.pats[..col]);
            if has_payload {
                new_pats.push(payload.as_deref().cloned().unwrap_or(TirPat::Wildcard));
            }
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings.clone(),
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Wildcard => {
            let mut new_pats = Vec::with_capacity(row.pats.len());
            new_pats.extend_from_slice(&row.pats[..col]);
            if has_payload {
                new_pats.push(TirPat::Wildcard);
            }
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings.clone(),
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Ident(lid, sym) => {
            let mut bindings = row.bindings.clone();
            bindings.push((*lid, *sym, base_path.clone()));
            let mut new_pats = Vec::with_capacity(row.pats.len());
            new_pats.extend_from_slice(&row.pats[..col]);
            if has_payload {
                new_pats.push(TirPat::Wildcard);
            }
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        _ => {}
    }
}

fn float_pat_bits(f: f64) -> u64 {
    // JS `===` treats `-0.0 === 0.0` as `true`; canonicalize `-0.0` to `+0.0`
    if f == 0.0 {
        0.0_f64.to_bits()
    } else {
        f.to_bits()
    }
}

fn lit_eq(a: &Literal, b: &Literal) -> bool {
    match (a, b) {
        (Literal::Unit, Literal::Unit) => true,
        (Literal::Bool(x), Literal::Bool(y)) => x == y,
        (Literal::Int(x), Literal::Int(y)) => x == y,
        (Literal::Float(x), Literal::Float(y)) => float_pat_bits(*x) == float_pat_bits(*y),
        (Literal::BigInt(x), Literal::BigInt(y)) => x == y,
        (Literal::String(x), Literal::String(y)) => x == y,
        _ => false,
    }
}

fn collect_literals(pat: &TirPat, out: &mut Vec<Literal>) {
    match pat {
        TirPat::Literal(l) => {
            if !out.iter().any(|existing| lit_eq(existing, l)) {
                out.push(l.clone());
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

fn specialize_row_lit(
    row: &MatrixRow,
    col: usize,
    target_lit: &Literal,
    base_path: &AccessPath,
    out: &mut Vec<MatrixRow>,
) {
    match &row.pats[col] {
        TirPat::Or(alts) => {
            for alt in alts {
                let mut r = row.clone();
                r.pats[col] = alt.clone();
                specialize_row_lit(&r, col, target_lit, base_path, out);
            }
        }
        TirPat::Literal(l) if lit_eq(l, target_lit) => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings.clone(),
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Wildcard => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings.clone(),
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Ident(lid, sym) => {
            let mut bindings = row.bindings.clone();
            bindings.push((*lid, *sym, base_path.clone()));
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        _ => {}
    }
}

fn specialize_row_default(
    row: &MatrixRow,
    col: usize,
    base_path: &AccessPath,
    out: &mut Vec<MatrixRow>,
) {
    match &row.pats[col] {
        TirPat::Or(alts) => {
            for alt in alts {
                let mut r = row.clone();
                r.pats[col] = alt.clone();
                specialize_row_default(&r, col, base_path, out);
            }
        }
        TirPat::Wildcard => {
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings: row.bindings.clone(),
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        TirPat::Ident(lid, sym) => {
            let mut bindings = row.bindings.clone();
            bindings.push((*lid, *sym, base_path.clone()));
            let mut new_pats = Vec::with_capacity(row.pats.len() - 1);
            new_pats.extend_from_slice(&row.pats[..col]);
            new_pats.extend_from_slice(&row.pats[col + 1..]);
            out.push(MatrixRow {
                pats: new_pats,
                bindings,
                arm_index: row.arm_index,
                has_guard: row.has_guard,
            });
        }
        _ => {}
    }
}
