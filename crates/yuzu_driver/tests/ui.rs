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

    let mut failures = Vec::new();
    for path in fixtures {
        let source = fs::read_to_string(&path)?;
        let spec = match parse_ui_spec(&source) {
            Ok(s) => s,
            Err(err) => {
                failures.push(format!("{}: invalid UI spec: {err}", path.display()));
                continue;
            }
        };
        let emit_js = spec.mode == UiTestMode::BuildPass;
        let result = compile_source(path.display().to_string(), source, emit_js);
        if let Err(err) = verify_ui_diagnostics(&spec, &result.file, &result.diagnostics) {
            failures.push(format!("{}:\n  {err}", path.display()));
            continue;
        }
        if emit_js && result.emitted.is_none() {
            failures.push(format!(
                "{}: expected JS output for build-pass fixture",
                path.display()
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "{} UI fixture(s) failed:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
    Ok(())
}
