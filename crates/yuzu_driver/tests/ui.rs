//! Automatic UI test runner for all `tests/ui/**/*.yuzu` fixtures.

use std::fs;
use std::path::{Path, PathBuf};

use yuzu_driver::compile_source;
use yuzu_test_harness::{UiTestMode, parse_ui_spec, verify_ui_diagnostics};

fn collect_yuzu_files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(dir)? {
        entries.push(entry?.path());
    }
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_yuzu_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("yuzu") {
            out.push(path);
        }
    }
    Ok(())
}

#[test]
fn all_ui_fixtures_match_expectations() -> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let ui_root = manifest_dir.join("../../tests/ui");
    let mut fixtures = Vec::new();
    collect_yuzu_files(&ui_root, &mut fixtures)?;
    assert!(!fixtures.is_empty(), "expected at least one UI fixture");

    for path in fixtures {
        let source = fs::read_to_string(&path)?;
        let spec = parse_ui_spec(&source)
            .unwrap_or_else(|err| panic!("invalid UI spec in {}: {err}", path.display()));
        let emit_js = spec.mode == UiTestMode::BuildPass;
        let result = compile_source(path.display().to_string(), source, emit_js);
        verify_ui_diagnostics(&spec, &result.file, &result.diagnostics)
            .unwrap_or_else(|err| panic!("UI test failed for {}: {err}", path.display()));
        if emit_js {
            assert!(
                result.emitted.is_some(),
                "expected JS output for build-pass fixture {}",
                path.display()
            );
        }
    }
    Ok(())
}
