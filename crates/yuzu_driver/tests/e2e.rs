//! End-to-end tests compiling `.yuzu` -> `.mjs` and executing on real Node.js ESM.

use std::fs;
use std::process::Command;

use yuzu_driver::build_file;

fn run_yuzu_e2e(
    test_name: &str,
    source: &str,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir().join("yuzu_e2e_tests").join(format!(
        "{}_{}",
        std::process::id(),
        test_name
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;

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

    let runner = format!(
        "import * as m from {}; const res = await m.main(); console.log(JSON.stringify(res));",
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;

    assert!(
        output.status.success(),
        "node failed for `{test_name}`:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );

    let stdout = String::from_utf8_lossy(&output.stdout);
    let parsed: serde_json::Value = serde_json::from_str(stdout.trim())?;
    let _ = fs::remove_dir_all(&tmp);
    Ok(parsed)
}

#[test]
fn e2e_core_language_features_execute_on_nodejs() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
const BASE: Int = 10;

pub mod Calc {
  fn helper(x: Int) -> Int {
    x + BASE
  }

  pub fn scale(x: Int, factor: Int) -> Int {
    helper(x) * factor
  }
}

fn apply(v: Int, f: (Int) -> Int) -> Int {
  f(v)
}

pub fn main() -> {
  piped: Int,
  sum: Int,
  label: String,
  eqRecord: Bool,
  neqArray: Bool,
  concatArrLen: Int,
  strContains: Bool,
  jsReservedOk: Int,
  shadowOk: Int,
} {
  let piped = 5 |> apply((n) => n + 2) |> Calc::scale(3);

  let mut sum = 0;
  for x in [1, 2, 3, 4, 5] {
    sum = sum + x;
  }

  let mut countdown = 3;
  while countdown > 0 {
    countdown = countdown - 1;
    sum = sum + 1;
  }

  let label = if sum > 15 {
    "hi" ++ "_" ++ "yuzu"
  } else {
    "small"
  };

  let r1 = { a: 1, b: "ok" };
  let r2 = { ...r1, a: 2 };
  let eqRecord = r2 == { a: 2, b: "ok" };
  let neqArray = [1, 2] != [1, 3];
  let merged = [1, 2] ++ [3, 4, 5];
  let concatArrLen = Array::len(merged);
  let strContains = String::contains("hello@yuzu.dev", "@");

  // JS reserved words (`super`, `class`, `default`) must be hygienically escaped
  let super = 20;
  let class = 22;
  let jsReservedOk = super + class;

  // Local variable shadowing must not collide in JS `const`
  let x = 1;
  let x = x + 10;
  let x = x * 2;
  let shadowOk = x;

  {
    piped,
    sum,
    label,
    eqRecord,
    neqArray,
    concatArrLen,
    strContains,
    jsReservedOk,
    shadowOk,
  }
}
"#;

    let res = run_yuzu_e2e("core_features", src)?;
    assert_eq!(res["piped"], 51);
    assert_eq!(res["sum"], 18);
    assert_eq!(res["label"], "hi_yuzu");
    assert_eq!(res["eqRecord"], true);
    assert_eq!(res["neqArray"], true);
    assert_eq!(res["concatArrLen"], 5);
    assert_eq!(res["strContains"], true);
    assert_eq!(res["jsReservedOk"], 42);
    assert_eq!(res["shadowOk"], 22);
    Ok(())
}

#[test]
fn e2e_int_div_and_rem_avoid_nan_on_zero() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
pub fn main() -> {
  divOk: Option<Int>,
  divZero: Option<Int>,
  remOk: Option<Int>,
  remZero: Option<Int>,
  arrOk: Option<Int>,
  arrOob: Option<Int>,
} {
  {
    divOk: Int::div(17, 5),
    divZero: Int::div(17, 0),
    remOk: Int::rem(17, 5),
    remZero: Int::rem(17, 0),
    arrOk: Array::get([10, 20, 30], 1),
    arrOob: Array::get([10, 20, 30], 9),
  }
}
"#;
    let res = run_yuzu_e2e("safe_ops", src)?;
    assert_eq!(
        res["divOk"],
        serde_json::json!({ "type": "Some", "value": 3 })
    );
    assert_eq!(res["divZero"], serde_json::json!({ "type": "None" }));
    assert_eq!(
        res["remOk"],
        serde_json::json!({ "type": "Some", "value": 2 })
    );
    assert_eq!(res["remZero"], serde_json::json!({ "type": "None" }));
    assert_eq!(
        res["arrOk"],
        serde_json::json!({ "type": "Some", "value": 20 })
    );
    assert_eq!(res["arrOob"], serde_json::json!({ "type": "None" }));
    Ok(())
}

#[test]
fn e2e_reviewer_regressions_execute_cleanly_on_nodejs() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
type OutInt = AliasInt;
type AliasInt = Int;

const BASE: OutInt = 10;

fn foo(n: Int) -> Int {
  n * 3
}

mod internal {
  pub fn doubleIt(x: Int) -> Int {
    x * 2
  }
}

pub use internal::{doubleIt as exportedDouble};

fn earlyRet(x: Int) -> Int {
  if (x < 0) {
    return -1;
  }
  x * 2
}

pub fn main() -> {
  parenIf: Int,
  parenWhile: Int,
  localConst: Int,
  shortCircuit: Int,
  shadowBase: Int,
  noTdz: Int,
  doubleNeg: Int,
  earlyNeg: Int,
  reexported: Int,
} {
  // Parenthesized control-flow headers
  let parenIf = if (BASE > 5) { 100 } else { 0 };
  let mut w = 0;
  while (w < 3) {
    w = w + 1;
  }
  let parenWhile = w;

  // Local const statement
  const LOCAL_K: Int = 7;
  let localConst = LOCAL_K + 1;

  // Short-circuit `&&` and `||` with side-effecting block RHS
  let mut sideEffect = 0;
  let _a = false && {
    sideEffect = sideEffect + 1;
    true
  };
  let _b = true || {
    sideEffect = sideEffect + 10;
    false
  };
  let shortCircuit = sideEffect;

  // Shadowing top-level const/fn inside flattened block must not capture or TDZ
  let shadowBase = {
    let BASE = 99;
    BASE
  } + BASE;

  let firstCall = foo(4);
  let foo = 5;
  let noTdz = firstCall + foo;

  // `-(-1)` must not emit `--1`, and statement-position record must be parenthesized
  let doubleNeg = -(-1) + -(-4);
  { a: 1, b: 2 };

  let earlyNeg = earlyRet(-5);
  let reexported = exportedDouble(21);

  {
    parenIf,
    parenWhile,
    localConst,
    shortCircuit,
    shadowBase,
    noTdz,
    doubleNeg,
    earlyNeg,
    reexported,
  }
}
"#;

    let res = run_yuzu_e2e("reviewer_regressions", src)?;
    assert_eq!(res["parenIf"], 100);
    assert_eq!(res["parenWhile"], 3);
    assert_eq!(res["localConst"], 8);
    assert_eq!(res["shortCircuit"], 0);
    assert_eq!(res["shadowBase"], 109);
    assert_eq!(res["noTdz"], 17);
    assert_eq!(res["doubleNeg"], 5);
    assert_eq!(res["earlyNeg"], -1);
    assert_eq!(res["reexported"], 42);
    Ok(())
}
