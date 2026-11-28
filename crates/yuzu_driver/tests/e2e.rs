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

#[test]
fn e2e_rows_variants_match_opaque_recursive_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
pub type JsonValue = [
  | #Null
  | #Bool(Bool)
  | #Num(Float)
  | #Str(String)
  | #Arr(Array<JsonValue>)
  | #Obj(Dict<String, JsonValue>)
];

fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } {
  { ...rec, updatedAt: now }
}

fn unwrapOrSkip<T, ..Rest>(state: [#Idle | #Ready(T) | ..Rest]) -> Option<[..Rest]> {
  match state {
    #Idle     => #None,
    #Ready(_) => #None,
    other     => #Some(other),
  }
}

pub mod Email {
  pub opaque type T = String;

  pub fn make(raw: String) -> T {
    raw
  }

  pub fn toStr(e: T) -> String {
    e
  }

  pub fn eq(a: T, b: T) -> Bool {
    a == b
  }
}

pub fn default() -> Int {
  77
}

fn classify(resp: [#Ok({ name: String, score: Int }) | #Err([#NotFound | #Forbidden]) | #Pending]) -> String {
  match resp {
    #Ok({ name, .. }) if name != "" => "Hello, " ++ name,
    #Ok(_)                          => "Hello, anonymous",
    #Err(#NotFound | #Forbidden)    => "Access denied",
    #Pending                        => "Waiting",
  }
}

fn findFirstBreak(xs: Array<[#Stop | #Skip | #Keep(Int)]>) -> Int {
  let mut sum = 0;
  for item in xs {
    match item {
      #Stop    => { break; }
      #Skip    => (),
      #Keep(n) => { sum = sum + n; }
    }
  }
  sum
}

pub fn main() -> {
  auditSum: Int,
  narrowed: String,
  greetNamed: String,
  greetAnon: String,
  denied: String,
  waiting: String,
  loopBreakSum: Int,
  emailSame: Bool,
  jsonEq: Bool,
  unitPayloadHasValue: Bool,
  zeroArgHasNoValue: Bool,
  reservedExport: Int,
} {
  let r = attachAudit({ id: 10 }, 32);
  let auditSum = r.id + r.updatedAt;

  let rem: Option<[#Failed(String)]> = unwrapOrSkip(#Failed("timeout"));
  let narrowed = match rem {
    #Some(#Failed(msg)) => msg,
    #None               => "none",
  };

  let greetNamed = classify(#Ok({ name: "Yuzu", score: 10 }));
  let greetAnon = classify(#Ok({ name: "", score: 0 }));
  let denied = classify(#Err(#Forbidden));
  let waiting = classify(#Pending);
  let loopBreakSum = findFirstBreak([#Keep(3), #Skip, #Keep(4), #Stop, #Keep(100)]);

  let e1 = Email::make("a@b.dev");
  let e2 = Email::make("a@b.dev");
  let emailSame = Email::eq(e1, e2);

  let j1: JsonValue = #Arr([#Null, #Str("ok"), #Bool(true)]);
  let j2: JsonValue = #Arr([#Null, #Str("ok"), #Bool(true)]);
  let jsonEq = j1 == j2;

  let unitTag: [#UnitTag(Unit)] = #UnitTag(());
  let zeroTag: [#ZeroTag] = #ZeroTag;
  let unitPayloadHasValue = match unitTag {
    #UnitTag(()) => true,
  };
  let zeroArgHasNoValue = match zeroTag {
    #ZeroTag => true,
  };

  let reservedExport = default();

  {
    auditSum,
    narrowed,
    greetNamed,
    greetAnon,
    denied,
    waiting,
    loopBreakSum,
    emailSame,
    jsonEq,
    unitPayloadHasValue,
    zeroArgHasNoValue,
    reservedExport,
  }
}
"#;

    let res = run_yuzu_e2e("m2_rows_variants_opaque", src)?;
    assert_eq!(res["auditSum"], 42);
    assert_eq!(res["narrowed"], "timeout");
    assert_eq!(res["greetNamed"], "Hello, Yuzu");
    assert_eq!(res["greetAnon"], "Hello, anonymous");
    assert_eq!(res["denied"], "Access denied");
    assert_eq!(res["waiting"], "Waiting");
    assert_eq!(res["loopBreakSum"], 7);
    assert_eq!(res["emailSame"], true);
    assert_eq!(res["jsonEq"], true);
    assert_eq!(res["unitPayloadHasValue"], true);
    assert_eq!(res["zeroArgHasNoValue"], true);
    assert_eq!(res["reservedExport"], 77);
    Ok(())
}

#[test]
fn e2e_multifile_project_opaque_boundary_and_cycle_detection()
-> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let projects_root = manifest_dir.join("../../tests/projects");

    // 1. Build and execute multi-file `opaque_boundary` project on Node.js
    let entry = projects_root.join("opaque_boundary/src/main.yuzu");
    let out_dir = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_opaque_proj", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);

    let (res, mjs_path) = build_file(&entry, &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected errors in opaque_boundary/main.yuzu: {:?}",
        res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing entry .mjs")?;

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
        "node failed for opaque_boundary:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["ok"], "alice@yuzu.dev");
    assert_eq!(val["missing"], true);
    assert_eq!(val["sub"], "bob@yuzu.dev");
    let _ = fs::remove_dir_all(&out_dir);

    // 2. Verify cross-file opaque violation fails with E0320
    let bad_entry = projects_root.join("opaque_boundary/src/bad.yuzu");
    let bad_res = yuzu_driver::compile_project_entry(&bad_entry, false)?;
    assert!(
        bad_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0320),
        "expected E0320, got {:?}",
        bad_res.diagnostics
    );

    // 3. Verify circular file import fails with E0201
    let cycle_entry = projects_root.join("cycle_error/src/a.yuzu");
    let cycle_res = yuzu_driver::compile_project_entry(&cycle_entry, false)?;
    assert!(
        cycle_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0201),
        "expected E0201, got {:?}",
        cycle_res.diagnostics
    );
    Ok(())
}

#[test]
fn e2e_m2_reviewer_codegen_and_recursive_regressions_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
pub type List<T> = [#Nil | #Cons((T, List<T>))];

fn twoMatches(x: Int, y: Int) -> Int {
  let a = match x { v => v + 1 };
  let b = match y { v => v + 2 };
  a + b
}

fn noSwitchFallthrough(tag: [#A | #B | #C], flag: Bool) -> Int {
  let mut side = 0;
  let helper = (t: [#A | #B | #C]) -> Unit {
    match t {
      #A => if flag { side = side + 10; },
      #B => { side = side + 100; },
      #C => (),
    }
  };
  helper(tag);
  side
}

fn idInt(x: Int) -> Int {
  x
}

fn breakInsideCallInMatch(xs: Array<[#A | #B | #C]>) -> Int {
  let mut count = 0;
  for x in xs {
    let _ = match x {
      #A => idInt({ break; 0 }),
      #B => { count = count + 1; 1 },
      #C => { count = count + 10; 2 },
    };
  }
  count
}

fn divergingIf(c: Bool) -> Int {
  let x = if c { return 99; } else { 42 };
  x
}

pub fn main() -> {
  twoM: Int,
  noFall: Int,
  breakCall: Int,
  divIf: Int,
  listEq: Bool,
} {
  let l1: List<Int> = #Cons((1, #Cons((2, #Nil))));
  let l2: List<Int> = #Cons((1, #Cons((2, #Nil))));
  {
    twoM: twoMatches(10, 20),
    noFall: noSwitchFallthrough(#A, false),
    breakCall: breakInsideCallInMatch([#B, #C, #A, #B]),
    divIf: divergingIf(false),
    listEq: l1 == l2,
  }
}
"#;
    let res = run_yuzu_e2e("m2_reviewer_regressions", src)?;
    assert_eq!(res["twoM"], 33);
    assert_eq!(res["noFall"], 0);
    assert_eq!(res["breakCall"], 11);
    assert_eq!(res["divIf"], 42);
    assert_eq!(res["listEq"], true);
    Ok(())
}

#[test]
fn e2e_effects_ask_provide_throw_try_and_poly_hof_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
fn readBase() -> Int ! { Ask<{ base: Int }> } {
  let { base } = perform Ask();
  base
}

fn readFactor() -> Int ! { Ask<{ factor: Int }> } {
  let { factor } = perform Ask();
  factor
}

fn compute(x: Int) -> Int ! {
  Ask<{ base: Int, factor: Int }>,
  Throw<[#Negative(Int) | #TooBig]>
} {
  if x < 0 {
    throw #Negative(x);
  }
  if x > 100 {
    throw #TooBig;
  }
  (x + readBase()) * readFactor()
}

fn mapArray<T, U, ..E>(xs: Array<T>, f: (T) -> U ! { ..E }) -> Array<U> ! { ..E } {
  let mut out: Array<U> = [];
  for x in xs {
    out = out ++ [f(x)];
  }
  out
}

fn double(x: Int) -> Int {
  x * 2
}

fn partialCatch(x: Int) -> Int ! { Ask<{ base: Int, factor: Int }>, Throw<[#TooBig]> } {
  try {
    compute(x)
  } catch _ {
    #Negative(n) => -n,
  }
}

pub fn main() -> {
  pureMapped: Array<Int>,
  closureMapped: Array<Int>,
  askMapped: Array<Int>,
  nestedProvide: Int,
  caughtNeg: Int,
  caughtBig: Int,
  throwInHof: Int,
} {
  let pureMapped = mapArray([1, 2, 3], double);
  let closureMapped = mapArray([1, 2, 3], (n) => n + 10);

  let (askMapped, nestedProvide, caughtNeg, caughtBig) = provide { base: 5, factor: 2 } {
    let am = mapArray([1, 2, 3], (n) => n * readFactor());
    // Partial inner provide overrides `factor` while inheriting `base` from outer `$ctx`
    let np = provide { factor: 10 } {
      try {
        compute(3)
      } catch _ {
        _ => -1,
      }
    };
    let cn = try {
      partialCatch(-7)
    } catch _ {
      #TooBig => 999,
    };
    let cb = try {
      partialCatch(200)
    } catch _ {
      #TooBig => 999,
    };
    (am, np, cn, cb)
  };

  let throwInHof = try {
    let _ = mapArray([1, -4, 3], (n) => {
      if n < 0 {
        throw #BadItem(n);
      }
      n
    });
    0
  } catch _ {
    #BadItem(v) => v * 10,
  };

  {
    pureMapped,
    closureMapped,
    askMapped,
    nestedProvide,
    caughtNeg,
    caughtBig,
    throwInHof,
  }
}
"#;
    // Also verify ADR-0005 3-tier ABI: pure `double` takes no `$ctx`, while `mapArray` takes `$ctx`
    let compiled = yuzu_driver::compile_source("effects_abi.yuzu", src, true);
    assert!(
        !compiled.has_errors(),
        "unexpected errors: {:?}",
        compiled.diagnostics
    );
    let js = &compiled.emitted.as_ref().ok_or("no js")?.code;
    assert!(
        js.contains("function double(x)"),
        "pure fn `double` must not take $ctx:\n{js}"
    );
    assert!(
        js.contains("function mapArray($ctx, xs, f)"),
        "effect-poly `mapArray` must take $ctx:\n{js}"
    );

    let res = run_yuzu_e2e("m3_effects_and_poly_hof", src)?;
    assert_eq!(res["pureMapped"], serde_json::json!([2, 4, 6]));
    assert_eq!(res["closureMapped"], serde_json::json!([11, 12, 13]));
    assert_eq!(res["askMapped"], serde_json::json!([2, 4, 6]));
    assert_eq!(res["nestedProvide"], 80);
    assert_eq!(res["caughtNeg"], 7);
    assert_eq!(res["caughtBig"], 999);
    assert_eq!(res["throwInHof"], -40);
    Ok(())
}

#[test]
fn e2e_async_concurrency_unhandled_rejection_guard_all_and_detach()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:async" use Async;

async fn fetchUser(id: String) -> String ! { Ask<{ prefix: String }>, Throw<[#NotFound]> } {
  let { prefix } = perform Ask();
  if id == "bad" {
    throw #NotFound;
  }
  prefix ++ id
}

async fn fetchCart(id: String) -> Int ! { Throw<[#CartError]> } {
  if id == "bad" {
    throw #CartError;
  }
  42
}

async fn fetchNum(n: Int) -> Int {
  n
}

async fn loadDashboard(id: String) -> { user: String, cart: Int, userAgain: String } ! {
  Ask<{ prefix: String }>,
  Throw<[#NotFound | #CartError]>
} {
  // Concurrent launch: if `userTask` rejects while `cartTask` ALSO rejects,
  // `$yuzuSpawn` MUST prevent Node.js `--unhandled-rejections=throw` crash!
  let userTask = fetchUser(id);
  let cartTask = fetchCart(id);
  let user = await userTask;
  let userAgain = await userTask;
  let cart = await cartTask;
  { user, cart, userAgain }
}

pub async fn main() -> {
  okUser: String,
  okCart: Int,
  okAgain: String,
  earlyFailTag: String,
  allNums: Array<Int>,
} {
  provide { prefix: "user:" } {
    let ok = try {
      await loadDashboard("alice")
    } catch _ {
      #NotFound  => { user: "none", cart: 0, userAgain: "none" },
      #CartError => { user: "err", cart: -1, userAgain: "err" },
    };

    // Both userTask and cartTask reject concurrently; userTask is awaited first
    let earlyFailTag = try {
      let _ = await loadDashboard("bad");
      "unexpected"
    } catch _ {
      #NotFound  => "NotFound",
      #CartError => "CartError",
    };

    let allNums = await Async::all([fetchNum(10), fetchNum(20), fetchNum(12)]);

    detach {
      try {
        let _ = await fetchUser("bad");
      } catch _ {
        _ => (),
      };
    };

    {
      okUser: ok.user,
      okCart: ok.cart,
      okAgain: ok.userAgain,
      earlyFailTag,
      allNums,
    }
  }
}
"#;
    let res = run_yuzu_e2e("m3_async_concurrency", src)?;
    assert_eq!(res["okUser"], "user:alice");
    assert_eq!(res["okCart"], 42);
    assert_eq!(res["okAgain"], "user:alice");
    assert_eq!(res["earlyFailTag"], "NotFound");
    assert_eq!(res["allNums"], serde_json::json!([10, 20, 12]));
    Ok(())
}

#[test]
fn e2e_extern_npm_ffi_success_and_js_error_catching() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_m3_extern_npm", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out_dir = tmp.join("dist");
    let pkg_dir = out_dir.join("node_modules/mock-pg");
    fs::create_dir_all(&pkg_dir)?;

    fs::write(
        pkg_dir.join("package.json"),
        r#"{ "name": "mock-pg", "type": "module", "exports": "./index.mjs" }"#,
    )?;
    fs::write(
        pkg_dir.join("index.mjs"),
        r#"
export async function query(sql) {
  if (sql.includes("BOOM")) {
    throw new Error("db connection lost");
  }
  return "rows:" + sql;
}

export function parsePositive(raw) {
  const n = Number(raw);
  if (!Number.isInteger(n) || n <= 0) {
    throw new RangeError("not positive");
  }
  return n;
}
"#,
    )?;

    let src = r#"
from "std:ffi" use Unknown;

from "npm:mock-pg" extern {
  async fn query(sql: String) -> String ! { Throw<[#JsError(Unknown)]> };
  fn parsePositive(raw: String) -> Int ! { Throw<[#JsError(Unknown)]> };
}

pub async fn main() -> {
  okQuery: String,
  caughtAsync: String,
  okSync: Int,
  caughtSync: Int,
} {
  let okQuery = try {
    await query("SELECT 1")
  } catch _ {
    #JsError(_) => "err",
  };

  let caughtAsync = try {
    await query("BOOM")
  } catch _ {
    #JsError(_) => "caught-async-js-error",
  };

  let okSync = try {
    parsePositive("42")
  } catch _ {
    #JsError(_) => -1,
  };

  let caughtSync = try {
    parsePositive("-5")
  } catch _ {
    #JsError(_) => -99,
  };

  { okQuery, caughtAsync, okSync, caughtSync }
}
"#;
    let src_path = tmp.join("main.yuzu");
    fs::write(&src_path, src)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in extern FFI test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;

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
        "node failed for extern FFI:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["okQuery"], "rows:SELECT 1");
    assert_eq!(val["caughtAsync"], "caught-async-js-error");
    assert_eq!(val["okSync"], 42);
    assert_eq!(val["caughtSync"], -99);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_m3_reviewer_abi_caught_eq_and_extern_regressions() -> Result<(), Box<dyn std::error::Error>>
{
    let src = r#"
fn idFn<..E>(f: (Int) -> Int ! { ..E }) -> (Int) -> Int ! { ..E } {
  f
}

fn mapArray<T, U, ..E>(xs: Array<T>, f: (T) -> U ! { ..E }) -> Array<U> ! { ..E } {
  let mut out: Array<U> = [];
  for x in xs {
    out = out ++ [f(x)];
  }
  out
}

fn double(x: Int) -> Int {
  x * 2
}

fn runMapper(m: (Array<Int>, (Int) -> Int) -> Array<Int>) -> Array<Int> {
  m([1, 2], (x) => x + 1)
}

fn pureFn(x: Int) -> Int {
  x + 1
}

fn callRec(r: { f: (Int) -> Int ! { Ask<{ k: Int }> } }) -> Int ! { Ask<{ k: Int }> } {
  r.f(10)
}

pub fn main() -> {
  idRes: Int,
  runMapperRes: Array<Int>,
  localAliasRes: Array<Int>,
  inlineRecRes: Int,
  caughtEq: Bool,
  caughtVal: [#A(Int)],
} {
  let f = idFn((x) => x + 1);
  let idRes = f(10);

  let runMapperRes = runMapper(mapArray);

  let m = mapArray;
  let _ = m([1], double);
  let localAliasRes = m([2], double);

  let inlineRecRes = provide { k: 5 } {
    callRec({ f: pureFn })
  };

  let caughtVal: [#A(Int)] = try {
    throw #A(42);
    #A(0)
  } catch _ {
    other => other,
  };
  let caughtEq = caughtVal == #A(42);

  {
    idRes,
    runMapperRes,
    localAliasRes,
    inlineRecRes,
    caughtEq,
    caughtVal,
  }
}
"#;
    let res = run_yuzu_e2e("m3_reviewer_abi_and_eq", src)?;
    assert_eq!(res["idRes"], 11);
    assert_eq!(res["runMapperRes"], serde_json::json!([2, 3]));
    assert_eq!(res["localAliasRes"], serde_json::json!([4]));
    assert_eq!(res["inlineRecRes"], 11);
    assert_eq!(res["caughtEq"], true);
    assert_eq!(
        res["caughtVal"],
        serde_json::json!({ "type": "A", "value": 42 })
    );
    Ok(())
}

#[test]
fn e2e_extern_without_jserror_preserves_raw_js_exception_and_no_double_wrap()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_m3_extern_passthrough", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out_dir = tmp.join("dist");
    let pkg_dir = out_dir.join("node_modules/mock-cb");
    fs::create_dir_all(&pkg_dir)?;

    fs::write(
        pkg_dir.join("package.json"),
        r#"{ "name": "mock-cb", "type": "module", "exports": "./index.mjs" }"#,
    )?;
    fs::write(
        pkg_dir.join("index.mjs"),
        r#"
export function crashRaw() {
  throw new TypeError("raw-js-crash");
}

export function invokeCb(cb) {
  return cb(7);
}
"#,
    )?;

    let src = r#"
from "std:ffi" use Unknown;

from "npm:mock-cb" extern {
  fn crashRaw() -> Int;
  fn invokeCb(cb: (Int) -> Int ! { Throw<[#YuzuBoom(Int)]> }) -> Int ! { Throw<[#JsError(Unknown) | #YuzuBoom(Int)]> };
}

pub fn triggerRawCrash() -> Int {
  try {
    crashRaw()
  } catch _ {
    _ => 999,
  }
}

pub fn callbackYuzuThrow() -> Int {
  try {
    invokeCb((n) => {
      throw #YuzuBoom(n);
    })
  } catch _ {
    #YuzuBoom(v) => v * 10,
    #JsError(_)  => -1,
  }
}
"#;
    let src_path = tmp.join("main.yuzu");
    fs::write(&src_path, src)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in extern passthrough test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;

    let runner = format!(
        r#"
import * as m from {};
let rawEscaped = false;
try {{
  m.triggerRawCrash();
}} catch (e) {{
  rawEscaped = (e instanceof TypeError) && e.message === "raw-js-crash";
}}
const cbRes = m.callbackYuzuThrow();
console.log(JSON.stringify({{ rawEscaped, cbRes }}));
"#,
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
        "node failed for extern passthrough:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["rawEscaped"], true);
    assert_eq!(val["cbRes"], 70);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
