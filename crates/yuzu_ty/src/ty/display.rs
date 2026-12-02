//! Diagnostic formatting for [`TyId`], rows, and generic arguments.

use yuzu_base::Interner;

use crate::ty::{EffectTail, GenericArg, RowTail, TyId, TyInterner, TyKind};

impl TyInterner {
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
                GenericArg::RecordRow(r) => self
                    .display_tail(r.tail, interner)
                    .unwrap_or_else(|| "{}".to_owned()),
                GenericArg::VariantRow(v) => self
                    .display_tail(v.tail, interner)
                    .unwrap_or_else(|| "[]".to_owned()),
                GenericArg::EffectRow(e) | GenericArg::VariantAndEffect(_, e) => match e.tail {
                    EffectTail::Param(tp) => format!(
                        "..{}",
                        self.type_param_names
                            .get(&tp)
                            .map_or("E", |s| interner.resolve(*s))
                    ),
                    EffectTail::Infer(ev) => format!("..?e{}", ev.0),
                    EffectTail::Closed => "{}".to_owned(),
                    EffectTail::Error => "..<error>".to_owned(),
                },
                GenericArg::RowTail(t) => self
                    .display_tail(*t, interner)
                    .unwrap_or_else(|| "..".to_owned()),
            })
            .collect();
        format!("{name}<{}>", rendered.join(", "))
    }
}
