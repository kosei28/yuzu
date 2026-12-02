//! Embedded `_std/*.mjs` JavaScript runtime helper sources.

use yuzu_std::StdRuntimeFile;

pub const RUNTIME_MJS: &str = include_str!("../../../std/runtime/runtime.mjs");
pub const CORE_MJS: &str = include_str!("../../../std/runtime/core.mjs");
pub const ASYNC_MJS: &str = include_str!("../../../std/runtime/async.mjs");
pub const JSON_BRIDGE_MJS: &str = include_str!("../../../std/runtime/json_bridge.mjs");

/// Return the embedded ES Module source for a [`StdRuntimeFile`].
#[must_use]
pub const fn runtime_source(file: StdRuntimeFile) -> &'static str {
    match file {
        StdRuntimeFile::Runtime => RUNTIME_MJS,
        StdRuntimeFile::Core => CORE_MJS,
        StdRuntimeFile::Async => ASYNC_MJS,
        StdRuntimeFile::Json => JSON_BRIDGE_MJS,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_runtime_assets_are_present_and_export_core_helpers() {
        for &file in StdRuntimeFile::all() {
            assert!(
                !runtime_source(file).is_empty(),
                "{file:?} must be non-empty"
            );
        }
        assert!(RUNTIME_MJS.contains("export function $yuzuFromPromise("));
        assert!(RUNTIME_MJS.contains("export function $yuzuEq("));
        assert!(CORE_MJS.contains("export function $yuzu_Int_div("));
        assert!(ASYNC_MJS.contains("export function $yuzu_Async_all("));
        assert!(JSON_BRIDGE_MJS.contains("export function $yuzu_Json_parseRaw("));
    }
}
