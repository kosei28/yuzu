//! Human-readable ES Module JavaScript pretty printer.

use std::fmt::Write as _;

use crate::ast::*;

/// Pretty-print a [`JsModule`] into formatted ES Module JavaScript source.
#[must_use]
pub fn print_module(module: &JsModule) -> String {
    let mut p = Printer {
        out: String::new(),
        indent: 0,
    };

    for imp in &module.imports {
        match &imp.kind {
            JsImportKind::Named(specs) => {
                let parts: Vec<String> = specs
                    .iter()
                    .map(|(orig, local)| {
                        if orig == local {
                            orig.clone()
                        } else {
                            format!("{orig} as {local}")
                        }
                    })
                    .collect();
                let _ = write!(p.out, "import {{ {} }} from ", parts.join(", "));
                write_escaped_js_string(&mut p.out, &imp.from);
                p.out.push_str(";\n");
            }
            JsImportKind::Namespace(alias) => {
                let _ = write!(p.out, "import * as {alias} from ");
                write_escaped_js_string(&mut p.out, &imp.from);
                p.out.push_str(";\n");
            }
        }
    }
    if !module.imports.is_empty() && !module.stmts.is_empty() {
        p.out.push('\n');
    }

    for (idx, stmt) in module.stmts.iter().enumerate() {
        if idx > 0 {
            p.out.push('\n');
        }
        p.print_stmt(stmt);
    }
    p.out
}

struct Printer {
    out: String,
    indent: usize,
}

impl Printer {
    fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("  ");
        }
    }

    fn print_stmt(&mut self, stmt: &JsStmt) {
        match stmt {
            JsStmt::FnDecl {
                is_export,
                is_async,
                name,
                params,
                body,
            } => {
                self.write_indent();
                if *is_export {
                    self.out.push_str("export ");
                }
                if *is_async {
                    self.out.push_str("async ");
                }
                let _ = writeln!(self.out, "function {name}({}) {{", params.join(", "));
                self.indent += 1;
                for s in body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            JsStmt::VarDecl {
                is_export,
                is_const,
                pat,
                init,
            } => {
                self.write_indent();
                if *is_export {
                    self.out.push_str("export ");
                }
                self.out.push_str(if *is_const { "const " } else { "let " });
                self.print_pat(pat);
                if let Some(expr) = init {
                    self.out.push_str(" = ");
                    self.print_expr(expr);
                }
                self.out.push_str(";\n");
            }
            JsStmt::Assign { target, value } => {
                self.write_indent();
                let _ = write!(self.out, "{target} = ");
                self.print_expr(value);
                self.out.push_str(";\n");
            }
            JsStmt::AssignProp {
                object,
                property,
                value,
            } => {
                self.write_indent();
                self.print_expr(&JsExpr::Member {
                    object: Box::new(JsExpr::Ident(object.clone())),
                    property: property.clone(),
                });
                self.out.push_str(" = ");
                self.print_expr(value);
                self.out.push_str(";\n");
            }
            JsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.write_indent();
                self.out.push_str("if (");
                self.print_expr(cond);
                self.out.push_str(") {\n");
                self.indent += 1;
                for s in then_body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                if let Some(eb) = else_body {
                    self.out.push_str("} else {\n");
                    self.indent += 1;
                    for s in eb {
                        self.print_stmt(s);
                    }
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                } else {
                    self.out.push_str("}\n");
                }
            }
            JsStmt::Switch { discr, cases } => {
                self.write_indent();
                self.out.push_str("switch (");
                self.print_expr(discr);
                self.out.push_str(") {\n");
                self.indent += 1;
                for (label, body) in cases {
                    self.write_indent();
                    if let Some(lbl) = label {
                        self.out.push_str("case ");
                        self.print_expr(lbl);
                        self.out.push_str(": {\n");
                    } else {
                        self.out.push_str("default: {\n");
                    }
                    self.indent += 1;
                    for s in body {
                        self.print_stmt(s);
                    }
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            JsStmt::Block(body) => {
                self.write_indent();
                self.out.push_str("{\n");
                self.indent += 1;
                for s in body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            JsStmt::While { label, cond, body } => {
                self.write_indent();
                if let Some(lbl) = label {
                    let _ = write!(self.out, "{lbl}: ");
                }
                self.out.push_str("while (");
                self.print_expr(cond);
                self.out.push_str(") {\n");
                self.indent += 1;
                for s in body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            JsStmt::ForOf {
                label,
                pat,
                iter,
                body,
            } => {
                self.write_indent();
                if let Some(lbl) = label {
                    let _ = write!(self.out, "{lbl}: ");
                }
                self.out.push_str("for (const ");
                self.print_pat(pat);
                self.out.push_str(" of ");
                self.print_expr(iter);
                self.out.push_str(") {\n");
                self.indent += 1;
                for s in body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            JsStmt::TryCatch {
                try_body,
                catch_param,
                catch_body,
            } => {
                self.write_indent();
                self.out.push_str("try {\n");
                self.indent += 1;
                for s in try_body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                let _ = writeln!(self.out, "}} catch ({catch_param}) {{");
                self.indent += 1;
                for s in catch_body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            JsStmt::Throw(expr) => {
                self.write_indent();
                self.out.push_str("throw ");
                self.print_expr(expr);
                self.out.push_str(";\n");
            }
            JsStmt::Return(expr) => {
                self.write_indent();
                if let Some(e) = expr {
                    self.out.push_str("return ");
                    self.print_expr(e);
                    self.out.push_str(";\n");
                } else {
                    self.out.push_str("return;\n");
                }
            }
            JsStmt::Break(label) => {
                self.write_indent();
                if let Some(lbl) = label {
                    let _ = writeln!(self.out, "break {lbl};");
                } else {
                    self.out.push_str("break;\n");
                }
            }
            JsStmt::Continue(label) => {
                self.write_indent();
                if let Some(lbl) = label {
                    let _ = writeln!(self.out, "continue {lbl};");
                } else {
                    self.out.push_str("continue;\n");
                }
            }
            JsStmt::Expr(expr) => {
                self.write_indent();
                let needs_parens = expr_starts_with_brace(expr);
                if needs_parens {
                    self.out.push('(');
                }
                self.print_expr(expr);
                if needs_parens {
                    self.out.push(')');
                }
                self.out.push_str(";\n");
            }
            JsStmt::ExportAlias { local, exported } => {
                self.write_indent();
                if local == exported {
                    let _ = writeln!(self.out, "export {{ {local} }};");
                } else {
                    let _ = writeln!(self.out, "export {{ {local} as {exported} }};");
                }
            }
        }
    }

    fn print_pat(&mut self, pat: &JsPat) {
        match pat {
            JsPat::Ident(name) => self.out.push_str(name),
            JsPat::Array(elems) => {
                self.out.push('[');
                for (idx, e) in elems.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str(", ");
                    }
                    self.print_pat(e);
                }
                self.out.push(']');
            }
            JsPat::Object(fields) => {
                self.out.push_str("{ ");
                for (idx, (k, p)) in fields.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str(", ");
                    }
                    match p {
                        JsPat::Ident(v) if v == k => self.out.push_str(k),
                        _ => {
                            let _ = write!(self.out, "{k}: ");
                            self.print_pat(p);
                        }
                    }
                }
                self.out.push_str(" }");
            }
        }
    }

    fn print_expr(&mut self, expr: &JsExpr) {
        match expr {
            JsExpr::Undefined => self.out.push_str("undefined"),
            JsExpr::Bool(b) => self.out.push_str(if *b { "true" } else { "false" }),
            JsExpr::Number(n) => self.out.push_str(n),
            JsExpr::BigInt(raw) => {
                self.out.push_str(raw);
                self.out.push('n');
            }
            JsExpr::String(s) => write_escaped_js_string(&mut self.out, s),
            JsExpr::Ident(name) => self.out.push_str(name),
            JsExpr::Array(elems) => {
                self.out.push('[');
                for (idx, e) in elems.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str(", ");
                    }
                    match e {
                        JsArrayElem::Expr(x) => self.print_expr(x),
                        JsArrayElem::Spread(x) => {
                            self.out.push_str("...");
                            self.print_expr(x);
                        }
                    }
                }
                self.out.push(']');
            }
            JsExpr::Object(props) => {
                if props.is_empty() {
                    self.out.push_str("{}");
                    return;
                }
                self.out.push_str("{ ");
                for (idx, prop) in props.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str(", ");
                    }
                    match prop {
                        JsObjProp::Spread(e) => {
                            self.out.push_str("...");
                            self.print_expr(e);
                        }
                        JsObjProp::KeyValue(k, v) => {
                            if k == "__proto__" {
                                // Computed key defines an own data property instead of invoking [[SetPrototypeOf]]
                                self.out.push_str("[\"__proto__\"]: ");
                            } else {
                                let _ = write!(self.out, "{k}: ");
                            }
                            self.print_expr(v);
                        }
                    }
                }
                self.out.push_str(" }");
            }
            JsExpr::Member { object, property } => {
                let needs_parens = matches!(
                    object.as_ref(),
                    JsExpr::Binary { .. }
                        | JsExpr::Unary { .. }
                        | JsExpr::Await(_)
                        | JsExpr::Arrow { .. }
                        | JsExpr::Number(_)
                );
                if needs_parens {
                    self.out.push('(');
                }
                self.print_expr(object);
                if needs_parens {
                    self.out.push(')');
                }
                self.out.push('.');
                self.out.push_str(property);
            }
            JsExpr::Index { object, index } => {
                let needs_parens = matches!(
                    object.as_ref(),
                    JsExpr::Binary { .. }
                        | JsExpr::Unary { .. }
                        | JsExpr::Await(_)
                        | JsExpr::Arrow { .. }
                        | JsExpr::Number(_)
                );
                if needs_parens {
                    self.out.push('(');
                }
                self.print_expr(object);
                if needs_parens {
                    self.out.push(')');
                }
                self.out.push('[');
                self.print_expr(index);
                self.out.push(']');
            }
            JsExpr::Call { callee, args } => {
                let needs_parens = matches!(
                    callee.as_ref(),
                    JsExpr::Arrow { .. }
                        | JsExpr::Await(_)
                        | JsExpr::Binary { .. }
                        | JsExpr::Unary { .. }
                        | JsExpr::Object(_)
                        | JsExpr::Number(_)
                );
                if needs_parens {
                    self.out.push('(');
                }
                self.print_expr(callee);
                if needs_parens {
                    self.out.push(')');
                }
                self.out.push('(');
                for (idx, arg) in args.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str(", ");
                    }
                    self.print_expr(arg);
                }
                self.out.push(')');
            }
            JsExpr::Unary { op, expr } => {
                self.out.push_str(op);
                let needs_parens = match expr.as_ref() {
                    JsExpr::Binary { .. }
                    | JsExpr::Unary { .. }
                    | JsExpr::Await(_)
                    | JsExpr::Arrow { .. } => true,
                    JsExpr::Number(s) | JsExpr::BigInt(s) => s.starts_with('-'),
                    _ => false,
                };
                if needs_parens {
                    self.out.push('(');
                }
                self.print_expr(expr);
                if needs_parens {
                    self.out.push(')');
                }
            }
            JsExpr::Await(expr) => {
                self.out.push_str("await ");
                let needs_parens = matches!(
                    expr.as_ref(),
                    JsExpr::Binary { .. }
                        | JsExpr::Unary { .. }
                        | JsExpr::Await(_)
                        | JsExpr::Arrow { .. }
                );
                if needs_parens {
                    self.out.push('(');
                }
                self.print_expr(expr);
                if needs_parens {
                    self.out.push(')');
                }
            }
            JsExpr::Binary { op, lhs, rhs } => {
                self.out.push('(');
                self.print_expr(lhs);
                let _ = write!(self.out, " {op} ");
                self.print_expr(rhs);
                self.out.push(')');
            }
            JsExpr::Arrow {
                is_async,
                params,
                body,
            } => {
                if *is_async {
                    self.out.push_str("async ");
                }
                let _ = write!(self.out, "({}) => ", params.join(", "));
                if body.len() == 1
                    && let JsStmt::Return(Some(ret_expr)) = &body[0]
                {
                    let wrap = expr_starts_with_brace(ret_expr);
                    if wrap {
                        self.out.push('(');
                    }
                    self.print_expr(ret_expr);
                    if wrap {
                        self.out.push(')');
                    }
                    return;
                }
                self.out.push_str("{\n");
                self.indent += 1;
                for s in body {
                    self.print_stmt(s);
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push('}');
            }
        }
    }
}

fn expr_starts_with_brace(expr: &JsExpr) -> bool {
    match expr {
        JsExpr::Object(_) => true,
        JsExpr::Member { object, .. } | JsExpr::Index { object, .. } => {
            expr_starts_with_brace(object)
        }
        JsExpr::Call { callee, .. } => expr_starts_with_brace(callee),
        _ => false,
    }
}

fn write_escaped_js_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\u0000"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_line_separators_proto_keys_and_defensive_call_callees() {
        let module = JsModule {
            imports: Vec::new(),
            stmts: vec![
                JsStmt::VarDecl {
                    is_export: true,
                    is_const: true,
                    pat: JsPat::Ident("s".to_owned()),
                    init: Some(JsExpr::String("a\u{2028}b\u{2029}c\n\"\\".to_owned())),
                },
                JsStmt::VarDecl {
                    is_export: true,
                    is_const: true,
                    pat: JsPat::Ident("obj".to_owned()),
                    init: Some(JsExpr::Object(vec![JsObjProp::KeyValue(
                        "__proto__".to_owned(),
                        JsExpr::Number("1".to_owned()),
                    )])),
                },
                JsStmt::Expr(JsExpr::Call {
                    callee: Box::new(JsExpr::Binary {
                        op: "||",
                        lhs: Box::new(JsExpr::Ident("a".to_owned())),
                        rhs: Box::new(JsExpr::Ident("b".to_owned())),
                    }),
                    args: vec![JsExpr::Number("42".to_owned())],
                }),
            ],
        };
        let printed = print_module(&module);
        assert!(printed.contains(r#""a\u2028b\u2029c\n\"\\""#), "{printed}");
        assert!(printed.contains(r#"{ ["__proto__"]: 1 }"#), "{printed}");
        assert!(printed.contains("((a || b))(42);"), "{printed}");
    }
}
