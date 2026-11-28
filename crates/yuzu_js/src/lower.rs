//! Destination-Driven TIR-to-JS-AST lowering.

use yuzu_base::{FxIndexMap, FxIndexSet, Interner, fx_index_map, fx_index_set};
use yuzu_hir::{Literal, Visibility};
use yuzu_ty::{
    DefId, ResolvedBinOp, ResolvedUnaryOp, TirExpr, TirExprKind, TirFn, TirItem, TirModule, TirPat,
    TirStmt,
};

use crate::ast::*;
use crate::hygiene::{HygieneScope, sanitize_ident};
use crate::printer::print_module;

/// Result of lowering and printing a [`TirModule`] to ES Module JavaScript.
#[derive(Clone, Debug)]
pub struct EmitOutput {
    pub code: String,
    pub needs_runtime: bool,
    pub needs_core: bool,
}

/// Emit readable ES Module JavaScript for `module`.
#[must_use]
pub fn emit_module(module: &TirModule, interner: &Interner) -> EmitOutput {
    let mut emitter = Emitter {
        interner,
        def_names: fx_index_map(),
        runtime_imports: fx_index_set(),
        core_imports: fx_index_set(),
        hygiene: HygieneScope::new(),
    };

    // Pre-assign mangled JS binding names for all top-level and inline-mod items
    emitter.collect_def_names(&module.items, &[]);

    let mut stmts = Vec::new();
    emitter.emit_items(&module.items, &mut stmts, true);
    for reexp in &module.reexports {
        let local = emitter.def_name(reexp.target);
        let exported = emitter.interner.resolve(reexp.alias).to_owned();
        stmts.push(JsStmt::ExportAlias { local, exported });
    }

    let mut imports = Vec::new();
    if !emitter.runtime_imports.is_empty() {
        imports.push(JsImport {
            specifiers: emitter.runtime_imports.iter().cloned().collect(),
            from: "./_std/runtime.mjs".to_owned(),
        });
    }
    if !emitter.core_imports.is_empty() {
        imports.push(JsImport {
            specifiers: emitter.core_imports.iter().cloned().collect(),
            from: "./_std/core.mjs".to_owned(),
        });
    }

    let needs_runtime = !emitter.runtime_imports.is_empty();
    let needs_core = !emitter.core_imports.is_empty();
    let code = print_module(&JsModule { imports, stmts });

    EmitOutput {
        code,
        needs_runtime,
        needs_core,
    }
}

#[derive(Clone, Debug)]
enum EmitTarget {
    Return,
    Assign(String),
    Discard,
}

struct Emitter<'a> {
    interner: &'a Interner,
    def_names: FxIndexMap<DefId, String>,
    runtime_imports: FxIndexSet<String>,
    core_imports: FxIndexSet<String>,
    hygiene: HygieneScope,
}

impl Emitter<'_> {
    fn collect_def_names(&mut self, items: &[TirItem], prefix: &[String]) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    let seg = self.interner.resolve(m.name).to_owned();
                    let full = if prefix.is_empty() {
                        sanitize_ident(&seg)
                    } else {
                        format!("{}__{seg}", prefix.join("__"))
                    };
                    self.def_names.insert(m.def_id, full);
                    let mut next_prefix = prefix.to_vec();
                    next_prefix.push(seg);
                    self.collect_def_names(&m.items, &next_prefix);
                }
                TirItem::Fn(f) => {
                    let seg = self.interner.resolve(f.name).to_owned();
                    let full = if prefix.is_empty() {
                        sanitize_ident(&seg)
                    } else {
                        format!("{}__{seg}", prefix.join("__"))
                    };
                    self.def_names.insert(f.def_id, full);
                }
                TirItem::Const(c) => {
                    let seg = self.interner.resolve(c.name).to_owned();
                    let full = if prefix.is_empty() {
                        sanitize_ident(&seg)
                    } else {
                        format!("{}__{seg}", prefix.join("__"))
                    };
                    self.def_names.insert(c.def_id, full);
                }
            }
        }
    }

    fn emit_items(&mut self, items: &[TirItem], out: &mut Vec<JsStmt>, is_root: bool) {
        for item in items {
            match item {
                TirItem::Mod(m) => {
                    // Emit inner items flattened, then expose namespace object for `mod`
                    self.emit_items(&m.items, out, false);
                    let mut props = Vec::new();
                    for sub in &m.items {
                        match sub {
                            TirItem::Fn(f) if f.visibility == Visibility::Public => {
                                let pub_name = self.interner.resolve(f.name).to_owned();
                                let js_name = self.def_name(f.def_id);
                                props.push(JsObjProp::KeyValue(pub_name, JsExpr::Ident(js_name)));
                            }
                            TirItem::Const(c) if c.visibility == Visibility::Public => {
                                let pub_name = self.interner.resolve(c.name).to_owned();
                                let js_name = self.def_name(c.def_id);
                                props.push(JsObjProp::KeyValue(pub_name, JsExpr::Ident(js_name)));
                            }
                            TirItem::Mod(sub_m) if sub_m.visibility == Visibility::Public => {
                                let pub_name = self.interner.resolve(sub_m.name).to_owned();
                                let js_name = self.def_name(sub_m.def_id);
                                props.push(JsObjProp::KeyValue(pub_name, JsExpr::Ident(js_name)));
                            }
                            _ => {}
                        }
                    }
                    let mod_name = self.def_name(m.def_id);
                    out.push(JsStmt::VarDecl {
                        is_export: is_root && m.visibility == Visibility::Public,
                        is_const: true,
                        pat: JsPat::Ident(mod_name),
                        init: Some(JsExpr::Object(props)),
                    });
                }
                TirItem::Const(c) => {
                    let fresh = self.new_fn_hygiene();
                    let prev_hygiene = std::mem::replace(&mut self.hygiene, fresh);
                    let mut init_stmts = Vec::new();
                    let val = self.lower_expr_to_value(&c.value, &mut init_stmts);
                    out.extend(init_stmts);
                    let name = self.def_name(c.def_id);
                    out.push(JsStmt::VarDecl {
                        is_export: is_root && c.visibility == Visibility::Public,
                        is_const: true,
                        pat: JsPat::Ident(name),
                        init: Some(val),
                    });
                    self.hygiene = prev_hygiene;
                }
                TirItem::Fn(f) => {
                    self.emit_fn(f, out, is_root);
                }
            }
        }
    }

    fn new_fn_hygiene(&self) -> HygieneScope {
        HygieneScope::with_reserved(self.def_names.values().map(String::as_str))
    }

    fn emit_fn(&mut self, f: &TirFn, out: &mut Vec<JsStmt>, is_root: bool) {
        let fresh = self.new_fn_hygiene();
        let prev_hygiene = std::mem::replace(&mut self.hygiene, fresh);
        let params: Vec<String> = f
            .params
            .iter()
            .map(|&(lid, sym, _)| self.hygiene.bind_local(lid, self.interner.resolve(sym)))
            .collect();
        let mut body = Vec::new();
        self.lower_expr_into(&f.body, &EmitTarget::Return, &mut body);
        let name = self.def_name(f.def_id);
        out.push(JsStmt::FnDecl {
            is_export: is_root && f.visibility == Visibility::Public,
            is_async: f.is_async,
            name,
            params,
            body,
        });
        self.hygiene = prev_hygiene;
    }

    fn def_name(&self, id: DefId) -> String {
        self.def_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("$def_{}", id.0))
    }

    fn lower_expr_into(&mut self, expr: &TirExpr, target: &EmitTarget, out: &mut Vec<JsStmt>) {
        match &expr.kind {
            TirExprKind::Block { stmts, tail } => {
                for stmt in stmts {
                    self.lower_stmt(stmt, out);
                }
                if let Some(t) = tail {
                    self.lower_expr_into(t, target, out);
                } else {
                    match target {
                        EmitTarget::Return => out.push(JsStmt::Return(None)),
                        EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                            target: var.clone(),
                            value: JsExpr::Undefined,
                        }),
                        EmitTarget::Discard => {}
                    }
                }
            }
            TirExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_js = self.lower_expr_to_value(cond, out);
                let mut then_body = Vec::new();
                self.lower_expr_into(then_branch, target, &mut then_body);
                let else_body = else_branch.as_ref().map(|eb| {
                    let mut eb_stmts = Vec::new();
                    self.lower_expr_into(eb, target, &mut eb_stmts);
                    eb_stmts
                });
                out.push(JsStmt::If {
                    cond: cond_js,
                    then_body,
                    else_body,
                });
            }
            _ => {
                let val = self.lower_expr_to_value(expr, out);
                match target {
                    EmitTarget::Return => out.push(JsStmt::Return(Some(val))),
                    EmitTarget::Assign(var) => out.push(JsStmt::Assign {
                        target: var.clone(),
                        value: val,
                    }),
                    EmitTarget::Discard => {
                        if !matches!(val, JsExpr::Undefined) {
                            out.push(JsStmt::Expr(val));
                        }
                    }
                }
            }
        }
    }

    fn lower_expr_to_value(&mut self, expr: &TirExpr, stmts: &mut Vec<JsStmt>) -> JsExpr {
        match &expr.kind {
            TirExprKind::Literal(lit) => match lit {
                Literal::Unit => JsExpr::Undefined,
                Literal::Bool(b) => JsExpr::Bool(*b),
                Literal::Int(n) => JsExpr::Number(n.to_string()),
                Literal::Float(f) => {
                    let s = f.to_string();
                    JsExpr::Number(s)
                }
                Literal::BigInt(raw) => JsExpr::BigInt(raw.clone()),
                Literal::String(s) => JsExpr::String(s.clone()),
            },
            TirExprKind::Local(lid) => JsExpr::Ident(self.hygiene.get_local(*lid)),
            TirExprKind::DefRef(did) => JsExpr::Ident(self.def_name(*did)),
            TirExprKind::StdBuiltin(builtin) => {
                let sym = builtin.js_export_name().to_owned();
                self.core_imports.insert(sym.clone());
                JsExpr::Ident(sym)
            }
            TirExprKind::Tuple(elems) | TirExprKind::Array(elems) => {
                let items = elems
                    .iter()
                    .map(|e| JsArrayElem::Expr(self.lower_expr_to_value(e, stmts)))
                    .collect();
                JsExpr::Array(items)
            }
            TirExprKind::Record { spread, fields } => {
                let mut props = Vec::new();
                if let Some(sp) = spread {
                    props.push(JsObjProp::Spread(self.lower_expr_to_value(sp, stmts)));
                }
                for (name, val) in fields {
                    let key = self.interner.resolve(*name).to_owned();
                    let v = self.lower_expr_to_value(val, stmts);
                    props.push(JsObjProp::KeyValue(key, v));
                }
                JsExpr::Object(props)
            }
            TirExprKind::Field { base, field } => {
                let obj = self.lower_expr_to_value(base, stmts);
                JsExpr::Member {
                    object: Box::new(obj),
                    property: self.interner.resolve(*field).to_owned(),
                }
            }
            TirExprKind::Unary { op, expr } => {
                let inner = self.lower_expr_to_value(expr, stmts);
                let js_op = match op {
                    ResolvedUnaryOp::BoolNot => "!",
                    ResolvedUnaryOp::IntNeg
                    | ResolvedUnaryOp::FloatNeg
                    | ResolvedUnaryOp::BigIntNeg => "-",
                };
                JsExpr::Unary {
                    op: js_op,
                    expr: Box::new(inner),
                }
            }
            TirExprKind::Binary { op, lhs, rhs } => {
                // Preserve strict short-circuit semantics for `&&` / `||` when RHS needs statements
                if matches!(op, ResolvedBinOp::BoolAnd | ResolvedBinOp::BoolOr) {
                    let l = self.lower_expr_to_value(lhs, stmts);
                    let mut rhs_stmts = Vec::new();
                    let r = self.lower_expr_to_value(rhs, &mut rhs_stmts);
                    if rhs_stmts.is_empty() {
                        let js_op = if *op == ResolvedBinOp::BoolAnd {
                            "&&"
                        } else {
                            "||"
                        };
                        return JsExpr::Binary {
                            op: js_op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        };
                    }
                    let tmp = self.hygiene.fresh_temp();
                    stmts.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: false,
                        pat: JsPat::Ident(tmp.clone()),
                        init: Some(l),
                    });
                    let cond = if *op == ResolvedBinOp::BoolAnd {
                        JsExpr::Ident(tmp.clone())
                    } else {
                        JsExpr::Unary {
                            op: "!",
                            expr: Box::new(JsExpr::Ident(tmp.clone())),
                        }
                    };
                    rhs_stmts.push(JsStmt::Assign {
                        target: tmp.clone(),
                        value: r,
                    });
                    stmts.push(JsStmt::If {
                        cond,
                        then_body: rhs_stmts,
                        else_body: None,
                    });
                    return JsExpr::Ident(tmp);
                }
                let l = self.lower_expr_to_value(lhs, stmts);
                let r = self.lower_expr_to_value(rhs, stmts);
                match op {
                    ResolvedBinOp::ArrayConcat => {
                        JsExpr::Array(vec![JsArrayElem::Spread(l), JsArrayElem::Spread(r)])
                    }
                    ResolvedBinOp::StructEq => {
                        self.runtime_imports.insert("$yuzuEq".to_owned());
                        JsExpr::Call {
                            callee: Box::new(JsExpr::Ident("$yuzuEq".to_owned())),
                            args: vec![l, r],
                        }
                    }
                    ResolvedBinOp::StructNeq => {
                        self.runtime_imports.insert("$yuzuEq".to_owned());
                        JsExpr::Unary {
                            op: "!",
                            expr: Box::new(JsExpr::Call {
                                callee: Box::new(JsExpr::Ident("$yuzuEq".to_owned())),
                                args: vec![l, r],
                            }),
                        }
                    }
                    _ => {
                        let js_op = match op {
                            ResolvedBinOp::IntAdd
                            | ResolvedBinOp::FloatAdd
                            | ResolvedBinOp::BigIntAdd
                            | ResolvedBinOp::StrConcat => "+",
                            ResolvedBinOp::IntSub
                            | ResolvedBinOp::FloatSub
                            | ResolvedBinOp::BigIntSub => "-",
                            ResolvedBinOp::IntMul
                            | ResolvedBinOp::FloatMul
                            | ResolvedBinOp::BigIntMul => "*",
                            ResolvedBinOp::FloatDiv => "/",
                            ResolvedBinOp::PrimEq => "===",
                            ResolvedBinOp::PrimNeq => "!==",
                            ResolvedBinOp::Lt => "<",
                            ResolvedBinOp::LtEq => "<=",
                            ResolvedBinOp::Gt => ">",
                            ResolvedBinOp::GtEq => ">=",
                            ResolvedBinOp::BoolAnd => "&&",
                            ResolvedBinOp::BoolOr => "||",
                            ResolvedBinOp::ArrayConcat
                            | ResolvedBinOp::StructEq
                            | ResolvedBinOp::StructNeq => "===",
                        };
                        JsExpr::Binary {
                            op: js_op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        }
                    }
                }
            }
            TirExprKind::Call { callee, args } => {
                let c = self.lower_expr_to_value(callee, stmts);
                let js_args = args
                    .iter()
                    .map(|a| self.lower_expr_to_value(a, stmts))
                    .collect();
                JsExpr::Call {
                    callee: Box::new(c),
                    args: js_args,
                }
            }
            TirExprKind::Closure {
                is_async,
                params,
                body,
            } => {
                let js_params: Vec<String> = params
                    .iter()
                    .map(|&(lid, sym, _)| self.hygiene.bind_local(lid, self.interner.resolve(sym)))
                    .collect();
                let mut js_body = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Return, &mut js_body);
                JsExpr::Arrow {
                    is_async: *is_async,
                    params: js_params,
                    body: js_body,
                }
            }
            TirExprKind::Block { .. } | TirExprKind::If { .. } => {
                // Hoist into a clean temporary variable before the enclosing expression
                let tmp = self.hygiene.fresh_temp();
                stmts.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: false,
                    pat: JsPat::Ident(tmp.clone()),
                    init: None,
                });
                self.lower_expr_into(expr, &EmitTarget::Assign(tmp.clone()), stmts);
                JsExpr::Ident(tmp)
            }
            TirExprKind::Error => JsExpr::Undefined,
        }
    }

    fn lower_stmt(&mut self, stmt: &TirStmt, out: &mut Vec<JsStmt>) {
        match stmt {
            TirStmt::Let { is_mut, pat, value } => {
                // When binding a simple ident to an `if`/block, assign directly without extra temp!
                if let TirPat::Ident(lid, sym) = pat
                    && matches!(
                        value.kind,
                        TirExprKind::If { .. } | TirExprKind::Block { .. }
                    )
                {
                    let name = self.hygiene.bind_local(*lid, self.interner.resolve(*sym));
                    out.push(JsStmt::VarDecl {
                        is_export: false,
                        is_const: false,
                        pat: JsPat::Ident(name.clone()),
                        init: None,
                    });
                    self.lower_expr_into(value, &EmitTarget::Assign(name), out);
                    return;
                }
                let val = self.lower_expr_to_value(value, out);
                let js_pat = self.lower_pat(pat);
                out.push(JsStmt::VarDecl {
                    is_export: false,
                    is_const: !is_mut,
                    pat: js_pat,
                    init: Some(val),
                });
            }
            TirStmt::Assign { target, value } => {
                let val = self.lower_expr_to_value(value, out);
                let name = self.hygiene.get_local(*target);
                out.push(JsStmt::Assign {
                    target: name,
                    value: val,
                });
            }
            TirStmt::For { pat, iter, body } => {
                let iter_js = self.lower_expr_to_value(iter, out);
                let pat_js = self.lower_pat(pat);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                out.push(JsStmt::ForOf {
                    pat: pat_js,
                    iter: iter_js,
                    body: body_stmts,
                });
            }
            TirStmt::While { cond, body } => {
                let mut cond_prelude = Vec::new();
                let cond_js = self.lower_expr_to_value(cond, &mut cond_prelude);
                let mut body_stmts = Vec::new();
                self.lower_expr_into(body, &EmitTarget::Discard, &mut body_stmts);
                if cond_prelude.is_empty() {
                    out.push(JsStmt::While {
                        cond: cond_js,
                        body: body_stmts,
                    });
                } else {
                    let mut loop_body = cond_prelude;
                    loop_body.push(JsStmt::If {
                        cond: JsExpr::Unary {
                            op: "!",
                            expr: Box::new(cond_js),
                        },
                        then_body: vec![JsStmt::Break],
                        else_body: None,
                    });
                    loop_body.extend(body_stmts);
                    out.push(JsStmt::While {
                        cond: JsExpr::Bool(true),
                        body: loop_body,
                    });
                }
            }
            TirStmt::Return(expr) => {
                if let Some(e) = expr {
                    self.lower_expr_into(e, &EmitTarget::Return, out);
                } else {
                    out.push(JsStmt::Return(None));
                }
            }
            TirStmt::Break => out.push(JsStmt::Break),
            TirStmt::Continue => out.push(JsStmt::Continue),
            TirStmt::Expr(e) => self.lower_expr_into(e, &EmitTarget::Discard, out),
        }
    }

    fn lower_pat(&mut self, pat: &TirPat) -> JsPat {
        match pat {
            TirPat::Wildcard => JsPat::Ident(self.hygiene.fresh_temp()),
            TirPat::Ident(lid, sym) => {
                JsPat::Ident(self.hygiene.bind_local(*lid, self.interner.resolve(*sym)))
            }
            TirPat::Tuple(elems) => JsPat::Array(elems.iter().map(|p| self.lower_pat(p)).collect()),
            TirPat::Record(fields) => JsPat::Object(
                fields
                    .iter()
                    .map(|(k, p)| (self.interner.resolve(*k).to_owned(), self.lower_pat(p)))
                    .collect(),
            ),
        }
    }
}
