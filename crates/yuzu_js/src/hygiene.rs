//! JavaScript reserved-word escaping and deterministic local shadowing disambiguation.

use yuzu_base::{FxIndexMap, FxIndexSet, fx_index_map, fx_index_set};
use yuzu_ty::LocalId;

/// Return `true` if `ident` is a JavaScript reserved word, strict-mode restricted identifier,
/// or non-writable global value property (`Infinity`, `NaN`, `undefined`) emitted as bare
/// identifiers by codegen.
#[must_use]
pub fn is_js_reserved(ident: &str) -> bool {
    matches!(
        ident,
        "Infinity"
            | "NaN"
            | "arguments"
            | "await"
            | "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "enum"
            | "eval"
            | "export"
            | "extends"
            | "false"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "implements"
            | "import"
            | "in"
            | "instanceof"
            | "interface"
            | "let"
            | "new"
            | "null"
            | "package"
            | "private"
            | "protected"
            | "public"
            | "return"
            | "static"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "undefined"
            | "var"
            | "void"
            | "while"
            | "with"
            | "yield"
    )
}

/// Escape a JS identifier binding name if it collides with JS reserved words or internal `$` prefix.
#[must_use]
pub fn sanitize_ident(raw: &str) -> String {
    if is_js_reserved(raw)
        || raw.starts_with("$yuzu")
        || raw.starts_with("$tmp")
        || raw.starts_with("$imp")
    {
        format!("${raw}")
    } else {
        raw.to_owned()
    }
}

/// Per-function scope hygiene table assigning collision-free JS identifiers to [`LocalId`]s.
#[derive(Clone, Debug, Default)]
pub struct HygieneScope {
    used: FxIndexSet<String>,
    locals: FxIndexMap<LocalId, String>,
    temp_counter: u32,
}

impl HygieneScope {
    #[must_use]
    pub fn new() -> Self {
        Self {
            used: fx_index_set(),
            locals: fx_index_map(),
            temp_counter: 0,
        }
    }

    /// Create a [`HygieneScope`] pre-seeded with outer/top-level JS names so local bindings
    /// never shadow them (preventing JS TDZ crashes and accidental capture across flattened blocks).
    #[must_use]
    pub fn with_reserved<'a>(names: impl IntoIterator<Item = &'a str>) -> Self {
        let mut scope = Self::new();
        for name in names {
            scope.used.insert(name.to_owned());
        }
        scope
    }

    /// Register a [`LocalId`] with its Yuzu source name, disambiguating shadows deterministically.
    pub fn bind_local(&mut self, id: LocalId, raw_name: &str) -> String {
        let base = sanitize_ident(raw_name);
        let candidate = if self.used.insert(base.clone()) {
            base
        } else {
            let mut n = 1u32;
            loop {
                let next = format!("{base}${n}");
                if self.used.insert(next.clone()) {
                    break next;
                }
                n += 1;
            }
        };
        self.locals.insert(id, candidate.clone());
        candidate
    }

    /// Resolve a previously bound [`LocalId`].
    #[must_use]
    pub fn get_local(&self, id: LocalId) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("$local_{}", id.0))
    }

    /// Snapshot only the `LocalId -> String` mapping (preserving monotonic `used` / `temp_counter`).
    #[must_use]
    pub fn snapshot_locals(&self) -> FxIndexMap<LocalId, String> {
        self.locals.clone()
    }

    /// Restore a previously snapshotted `LocalId -> String` mapping without freeing used names.
    pub fn restore_locals(&mut self, locals: FxIndexMap<LocalId, String>) {
        self.locals = locals;
    }

    /// Allocate a fresh temporary variable name (`$tmp0`, `$tmp1`, ...).
    pub fn fresh_temp(&mut self) -> String {
        loop {
            let name = format!("$tmp{}", self.temp_counter);
            self.temp_counter += 1;
            if self.used.insert(name.clone()) {
                return name;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_js_reserved_words_including_super_and_disambiguates_shadows() {
        let mut scope = HygieneScope::new();
        assert_eq!(scope.bind_local(LocalId(0), "super"), "$super");
        assert_eq!(scope.bind_local(LocalId(1), "class"), "$class");
        assert_eq!(scope.bind_local(LocalId(2), "x"), "x");
        assert_eq!(scope.bind_local(LocalId(3), "x"), "x$1");
        assert_eq!(scope.bind_local(LocalId(4), "x"), "x$2");
        assert_eq!(scope.bind_local(LocalId(5), "Infinity"), "$Infinity");
        assert_eq!(scope.bind_local(LocalId(6), "NaN"), "$NaN");
        assert_eq!(scope.bind_local(LocalId(7), "undefined"), "$undefined");
        assert_eq!(sanitize_ident("Infinity"), "$Infinity");
        assert_eq!(sanitize_ident("NaN"), "$NaN");
        assert_eq!(sanitize_ident("undefined"), "$undefined");
    }
}
