//! Shared Node.js E2E harness utilities: RAII temp directories and `pathToFileURL` ESM execution.

use std::fs;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use yuzu_driver::build_file;

/// Temporary test directory automatically removed on drop (including on panic).
pub struct TestTempDir(PathBuf);

impl TestTempDir {
    pub fn new(test_name: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let path = std::env::temp_dir().join("yuzu_e2e_tests").join(format!(
            "{}_{}",
            std::process::id(),
            test_name
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }
}

impl AsRef<Path> for TestTempDir {
    fn as_ref(&self) -> &Path {
        &self.0
    }
}

impl Deref for TestTempDir {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Drop for TestTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Execute an inline ES Module script under `node --unhandled-rejections=throw`.
pub fn run_node_esm(script: &str) -> Result<Output, Box<dyn std::error::Error>> {
    Ok(Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            script,
        ])
        .output()?)
}

/// Import `mjs_path` via `pathToFileURL`, await `m.main()`, and parse stdout as JSON.
pub fn run_mjs_main(mjs_path: &Path) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let runner = format!(
        "import {{ pathToFileURL }} from 'node:url'; const m = await import(pathToFileURL({}).href); const res = await m.main(); console.log(JSON.stringify(res));",
        serde_json::to_string(&mjs_path.to_string_lossy())?
    );
    let output = run_node_esm(&runner)?;
    assert!(
        output.status.success(),
        "node failed for `{}`:\nstdout: {}\nstderr: {}\njs:\n{}",
        mjs_path.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(mjs_path).unwrap_or_default()
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    Ok(serde_json::from_str(stdout.trim())?)
}

/// Compile a single `.yuzu` source file into an isolated temp directory and run its `main()` on Node.js.
pub fn run_yuzu_e2e(
    test_name: &str,
    source: &str,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new(test_name)?;
    let src_path = tmp.join(format!("{test_name}.yuzu"));
    let out_dir = tmp.join("dist");
    fs::write(&src_path, source)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected compile errors in `{test_name}`: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs path")?;
    run_mjs_main(&mjs_path)
}
