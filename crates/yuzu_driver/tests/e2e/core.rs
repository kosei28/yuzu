use crate::common::{TestTempDir, run_mjs_main, run_node_esm, run_yuzu_e2e};
use std::fs;
use yuzu_driver::build_file;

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
fn e2e_frontend_literals_and_resolver_scoping() -> Result<(), Box<dyn std::error::Error>> {
    // Frontend parsing (comparison vs generic call, match guards) and lexical/std scoping:
    // 1. Parser lookahead `a < b && c > (1 + 2)` parsed as comparison (not generic call).
    // 2. Match guard `y if (y) => 1` & `y if flag && (y) => 1` parsed cleanly while still allowing
    //    real closures inside nested calls/parens (`y if apply((z) => z, y) => 1`).
    // 3. Runtime locals/params with same name as a type (`fn make(User: Int) -> User`) do not
    //    shadow module-level type names in type annotations.
    // 4. Multi-file `pub from "std:*" use ...` re-exports (module, type, fn), non-module
    //    intermediate segment rejection (`E0200`), and private std import enforcement (`E0203`).
    let single_src = r#"
from "std:type" use Type;
from "std:json" use Json;
from "std:async" use { all };

type User = { id: Int };
type Inner = String;
type Payload = String;
type FieldTy = String;

fn makeUser(User: Int) -> User {
  let u: User = { id: User };
  u
}

fn runtimeTyFieldNoShadow(r: { ty: Int }) -> Int {
  let User = r.ty;
  let u: User = { id: User };
  let { ty: User } = r;
  let u2: User = { id: User + 1 };
  u.id + u2.id
}

fn unwrapComptimeLocalShadow<comptime T: type>(v: Int) -> Int {
  let Inner = Type::inner(T);
  let x: Inner = v;
  x
}

fn variantPayloadTyShadow<comptime T: type>(v: Int) -> Int {
  let mut out = 0;
  comptime for variant in Type::variants(T) {
    comptime if variant.hasPayload {
      let Payload = variant.payloadTy;
      let tmp: Payload = v;
      out = out + tmp;
    }
  }
  out
}

fn recordFieldTyShadow<comptime T: type>(v: Int) -> Int {
  let mut out = 0;
  comptime for f in Type::fields(T) {
    let FieldTy = f.ty;
    let tmp: FieldTy = v;
    out = out + tmp;
  }
  out
}

mod InnerShadowStd {
  pub mod Json {
    pub type Value = Int;
    pub fn decode(x: Int) -> Int {
      x + 1
    }
  }
  pub fn testJson(v: Json::Value) -> Int {
    Json::decode(v)
  }

  fn all(x: Int) -> Int {
    x + 2
  }
  pub fn testAll() -> Int {
    all(40)
  }
}

fn idGeneric<T>(x: T) -> T {
  x
}

fn applyBool(f: (Bool) -> Bool, b: Bool) -> Bool {
  f(b)
}

fn guardParen(x: Bool) -> Int {
  match x {
    y if (y) => 10,
    _ => 20,
  }
}

fn guardAndParen(flag: Bool, x: Bool) -> Int {
  match x {
    y if flag && (y) => 30,
    _ => 40,
  }
}

fn guardWithNestedClosure(x: Bool) -> Int {
  match x {
    y if applyBool((z: Bool) => z, y) => 50,
    _ => 60,
  }
}

fn guardNestedMatchClosure(x: Bool) -> Int {
  match x {
    y if match y { true => (z: Bool) => z, false => (z: Bool) => !z } |> applyBool(y) => 70,
    _ => 80,
  }
}

fn guardMatchScrutineeClosure(x: Bool) -> Int {
  match x {
    y if match (z: Bool) => z { f => f(y) } => 110,
    _ => 120,
  }
}

fn headerNestedMatchBraceClosure(x: Bool) -> Int {
  if match x { true => (z: Bool) { z }, false => (z: Bool) { !z } } |> applyBool(x) {
    90
  } else {
    91
  }
}

pub fn main() -> {
  cmpOk: Bool,
  cmpFalse: Bool,
  recCmpX: Bool,
  recCmpY: Bool,
  genCall: Int,
  userId: Int,
  runtimeTyNoShadow: Int,
  comptimeLocalShadow: Int,
  payloadTyShadow: Int,
  fieldTyShadow: Int,
  shadowStdJson: Int,
  shadowStdAll: Int,
  g1True: Int,
  g1False: Int,
  g2True: Int,
  g2False: Int,
  g3True: Int,
  g3False: Int,
  g4Nested: Int,
  g5ScrutineeClosureTrue: Int,
  g5ScrutineeClosureFalse: Int,
  headerNested: Int,
} {
  let a = 1;
  let b = 2;
  let c = 5;
  let cmpOk = a < b && c > (1 + 2);
  let cmpFalse = a < b && c > (3 + 4);
  let recCmp = { x: a < b, y: c > (1 + 2) };
  let genCall = idGeneric<Int>(77);
  let u = makeUser(42);
  {
    cmpOk,
    cmpFalse,
    recCmpX: recCmp.x,
    recCmpY: recCmp.y,
    genCall,
    userId: u.id,
    runtimeTyNoShadow: runtimeTyFieldNoShadow({ ty: 20 }),
    comptimeLocalShadow: unwrapComptimeLocalShadow<Option<Int>>(55),
    payloadTyShadow: variantPayloadTyShadow<[#None | #Some(Int)]>(33),
    fieldTyShadow: recordFieldTyShadow<{ a: Int, b: Int }>(15),
    shadowStdJson: InnerShadowStd::testJson(40),
    shadowStdAll: InnerShadowStd::testAll(),
    g1True: guardParen(true),
    g1False: guardParen(false),
    g2True: guardAndParen(true, true),
    g2False: guardAndParen(false, true),
    g3True: guardWithNestedClosure(true),
    g3False: guardWithNestedClosure(false),
    g4Nested: guardNestedMatchClosure(false),
    g5ScrutineeClosureTrue: guardMatchScrutineeClosure(true),
    g5ScrutineeClosureFalse: guardMatchScrutineeClosure(false),
    headerNested: headerNestedMatchBraceClosure(false),
  }
}
"#;
    let res = run_yuzu_e2e("frontend_and_resolver_single", single_src)?;
    assert_eq!(res["cmpOk"], true);
    assert_eq!(res["cmpFalse"], false);
    assert_eq!(res["recCmpX"], true);
    assert_eq!(res["recCmpY"], true);
    assert_eq!(res["genCall"], 77);
    assert_eq!(res["userId"], 42);
    assert_eq!(res["runtimeTyNoShadow"], 41);
    assert_eq!(res["comptimeLocalShadow"], 55);
    assert_eq!(res["payloadTyShadow"], 33);
    assert_eq!(res["fieldTyShadow"], 30);
    assert_eq!(res["shadowStdJson"], 41);
    assert_eq!(res["shadowStdAll"], 42);
    assert_eq!(res["g1True"], 10);
    assert_eq!(res["g1False"], 20);
    assert_eq!(res["g2True"], 30);
    assert_eq!(res["g2False"], 40);
    assert_eq!(res["g3True"], 50);
    assert_eq!(res["g3False"], 60);
    assert_eq!(res["g4Nested"], 70);
    assert_eq!(res["g5ScrutineeClosureTrue"], 110);
    assert_eq!(res["g5ScrutineeClosureFalse"], 120);
    assert_eq!(res["headerNested"], 90);

    // Multi-file tests: `pub from "std:*" use ...` re-exports, non-module segment E0200, private std E0203
    let tmp = TestTempDir::new("frontend_resolver_multifile")?;
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "std_reexport_multi", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/std_reexp.yuzu"),
        r#"
pub from "std:json" use Json;
pub from "std:ffi" use Unknown;
pub from "std:async" use { all };
from "std:json" use Json as PrivateJson;

pub fn notAMod() -> Int {
  1
}

pub mod StdBox {
  pub from "std:json" use Json;
  pub from "std:ffi" use Unknown;
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "./std_reexp.yuzu" use { Json, Unknown, all, StdBox };

async fn work(n: Int) -> Int {
  n * 2
}

fn acceptUnknown(_x: Unknown) -> Int {
  9
}

pub async fn main() -> {
  encoded: String,
  decoded: Int,
  allSum: Int,
  boxDecoded: Int,
} {
  let encoded = Json::encode<Int>(42);
  let decoded = try {
    Json::decode<Int>(encoded)
  } catch _ {
    _ => -1,
  };
  let boxDecoded = try {
    StdBox::Json::decode<Int>("99")
  } catch _ {
    _ => -1,
  };
  let xs = await all([work(3), work(4)]);
  let mut allSum = 0;
  for v in xs {
    allSum = allSum + v;
  }
  {
    encoded,
    decoded,
    allSum,
    boxDecoded,
  }
}
"#,
    )?;
    let out_dir = tmp.join("dist");
    let (proj_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !proj_res.has_errors(),
        "unexpected errors in multi-file std reexport project: {:?}",
        proj_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let val = run_mjs_main(&mjs_path)?;
    assert_eq!(val["encoded"], "42");
    assert_eq!(val["decoded"], 42);
    assert_eq!(val["allSum"], 14);
    assert_eq!(val["boxDecoded"], 99);

    // Negative test 1: `from "./std_reexp.yuzu" use notAMod::notAMod;` must reject non-module segment with E0200
    fs::write(
        tmp.join("src/bad_seg.yuzu"),
        r#"
from "./std_reexp.yuzu" use notAMod::notAMod;
pub fn main() -> Int { 0 }
"#,
    )?;
    let bad_seg_res = yuzu_driver::compile_project_entry(&tmp.join("src/bad_seg.yuzu"), false)?;
    assert!(
        bad_seg_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0200),
        "expected E0200 for non-module intermediate segment in `from ... use a::b`, got: {:?}",
        bad_seg_res.diagnostics
    );

    // Negative test 2: importing private `from "std:json" use Json as PrivateJson` must fail with E0203
    fs::write(
        tmp.join("src/bad_priv_std.yuzu"),
        r#"
from "./std_reexp.yuzu" use { PrivateJson };
pub fn main() -> Int { 0 }
"#,
    )?;
    let bad_priv_res =
        yuzu_driver::compile_project_entry(&tmp.join("src/bad_priv_std.yuzu"), false)?;
    assert!(
        bad_priv_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0203),
        "expected E0203 for private std import re-access, got: {:?}",
        bad_priv_res.diagnostics
    );

    Ok(())
}

#[test]
fn e2e_pragmatic_main_throw_task_discard_and_int_div() -> Result<(), Box<dyn std::error::Error>> {
    // 1. Gleam-style `Int / Int` (truncating toward zero, division by 0 yields 0) in CTFE & runtime.
    // 2. Plain identifier usability for `detach`.
    // 3. Unawaited `Task<T, E>` compiles and runs without unhandled rejection crashes.
    // 4. `pub async fn main` declares its `Throw` effect explicitly (unhandled `Throw` is only
    //    permitted in file-root top-level statements).
    // 5. `Option<Option<Int>>`, `Option<Json::Value>`, and `Option<Float>` with NaN JSON round-trips.
    let src = r#"
from "std:json" use Json;

const CT_POS: Int = 7 / 2;
const CT_NEG_A: Int = -7 / 2;
const CT_NEG_B: Int = 7 / -2;
const CT_NEG_BOTH: Int = -7 / -2;
const CT_NEG_ZERO: Int = -1 / 2;
const CT_DIV_ZERO: Int = 42 / 0;

async fn bgWork(x: Int) -> Int ! { Throw<[#BgFail]> } {
  if x < 0 {
    throw #BgFail;
  }
  x + 1
}

fn divRt(a: Int, b: Int) -> Int {
  a / b
}

pub async fn main() -> {
  ctPos: Int,
  ctNegA: Int,
  ctNegB: Int,
  ctNegBoth: Int,
  ctNegZero: Int,
  ctDivZero: Int,
  rtPos: Int,
  rtNegA: Int,
  rtNegB: Int,
  rtNegBoth: Int,
  rtNegZero: Int,
  rtDivZero: Int,
  detachIdent: Int,
  optOptJson: String,
  optOptDecodedSome: Int,
  optOptDecodedNull: Bool,
  optJsonValEnc: String,
  optFloatNanIsNone: Bool,
  mainUnhandledDecode: Int,
} ! { Throw<[#InvalidJson | #TypeMismatch(String)]> } {
  // Unawaited tasks (including throwing background tasks) compile and do not crash Node.js
  bgWork(1);
  let _ = bgWork(-1);
  let _unawaited = bgWork(2);

  // `detach` is an ordinary identifier
  let detach = 123;

  // `Option<Option<Int>>` and `Option<Json::Value>` JSON encode/decode work without null-collision error
  let optOptJson = Json::encode<Option<Option<Int>>>(#Some(#Some(9)));
  let decodedSome = Json::decode<Option<Option<Int>>>("9");
  let optOptDecodedSome = match decodedSome {
    #Some(#Some(n)) => n,
    _ => -1,
  };
  let decodedNull = Json::decode<Option<Option<Int>>>("null");
  let optOptDecodedNull = match decodedNull {
    #None => true,
    _ => false,
  };
  let optJsonValEnc = Json::encode<Option<Json::Value>>(#Some(#Num(3.5)));

  // Non-finite Float encodes to JSON `null` per JS JSON.stringify
  let nanEnc = Json::encode<Option<Float>>(#Some(0.0 / 0.0));
  let optFloatNanIsNone = match Json::decode<Option<Float>>(nanEnc) {
    #None => true,
    #Some(_) => false,
  };

  // Declared Throw in `pub async fn main`
  let mainUnhandledDecode = Json::decode<Int>("77");

  {
    ctPos: CT_POS,
    ctNegA: CT_NEG_A,
    ctNegB: CT_NEG_B,
    ctNegBoth: CT_NEG_BOTH,
    ctNegZero: CT_NEG_ZERO,
    ctDivZero: CT_DIV_ZERO,
    rtPos: divRt(7, 2),
    rtNegA: divRt(-7, 2),
    rtNegB: divRt(7, -2),
    rtNegBoth: divRt(-7, -2),
    rtNegZero: divRt(-1, 2),
    rtDivZero: divRt(42, 0),
    detachIdent: detach,
    optOptJson,
    optOptDecodedSome,
    optOptDecodedNull,
    optJsonValEnc,
    optFloatNanIsNone,
    mainUnhandledDecode,
  }
}
"#;
    let res = run_yuzu_e2e("pragmatic_type_safety", src)?;
    assert_eq!(res["ctPos"], 3);
    assert_eq!(res["ctNegA"], -3);
    assert_eq!(res["ctNegB"], -3);
    assert_eq!(res["ctNegBoth"], 3);
    assert_eq!(res["ctNegZero"], 0);
    assert_eq!(res["ctDivZero"], 0);
    assert_eq!(res["rtPos"], 3);
    assert_eq!(res["rtNegA"], -3);
    assert_eq!(res["rtNegB"], -3);
    assert_eq!(res["rtNegBoth"], 3);
    assert_eq!(res["rtNegZero"], 0);
    assert_eq!(res["rtDivZero"], 0);
    assert_eq!(res["detachIdent"], 123);
    assert_eq!(res["optOptJson"], "9");
    assert_eq!(res["optOptDecodedSome"], 9);
    assert_eq!(res["optOptDecodedNull"], true);
    assert_eq!(res["optJsonValEnc"], "3.5");
    assert_eq!(res["optFloatNanIsNone"], true);
    assert_eq!(res["mainUnhandledDecode"], 77);
    Ok(())
}

#[test]
fn e2e_top_level_execution_await_and_no_implicit_main_invocation()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = TestTempDir::new("top_level_exec")?;
    let src_dir = dir.join("src");
    let out_dir = dir.join("dist");
    fs::create_dir_all(&src_dir)?;

    fs::write(
        src_dir.join("io.mjs"),
        "export const events = []; export function record(msg) { events.push(msg); }\n",
    )?;

    // 1. Defining `pub fn main` without calling it at top level must NOT execute `main`.
    let silent_entry = src_dir.join("silent.yuzu");
    fs::write(
        &silent_entry,
        r#"
from "./io.mjs" extern {
  fn record(msg: String) -> Unit;
}

pub fn main() -> Unit {
  record("should_not_run");
}
"#,
    )?;
    let (silent_res, silent_mjs) = yuzu_driver::build_file(&silent_entry, &out_dir)?;
    assert!(!silent_res.has_errors(), "{:?}", silent_res.diagnostics);
    let silent_mjs = silent_mjs.ok_or("silent build failed")?;
    let io_mjs = out_dir.join("io.mjs");
    let silent_out = run_node_esm(&format!(
        "import {{ pathToFileURL }} from 'node:url'; \
         await import(pathToFileURL({silent}).href); \
         const io = await import(pathToFileURL({io}).href); \
         console.log(JSON.stringify(io.events));",
        silent = serde_json::to_string(&silent_mjs.to_string_lossy())?,
        io = serde_json::to_string(&io_mjs.to_string_lossy())?,
    ))?;
    assert!(
        silent_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&silent_out.stderr)
    );
    let check_silent: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&silent_out.stdout).trim())?;
    assert_eq!(check_silent, serde_json::json!([]));

    // 2. Top-level statements run in order, supporting top-level `let`, `provide`, `await`,
    //    and calling `Throw`-declaring functions without `try ... catch`.
    let active_entry = src_dir.join("active.yuzu");
    fs::write(
        &active_entry,
        r#"
from "./io.mjs" extern {
  fn record(msg: String) -> Unit;
}

fn mayFail(ok: Bool) -> String ! { Throw<[#Boom]> } {
  if !ok {
    throw #Boom;
  }
  "sync_ok"
}

async fn asyncWork(n: Int) -> String ! { Ask<{ prefix: String }>, Throw<[#AsyncFail]> } {
  let { prefix } = perform Ask();
  if n < 0 {
    throw #AsyncFail;
  }
  if n == 42 {
    prefix ++ "42"
  } else {
    prefix ++ "other"
  }
}

let first = mayFail(true);
record(first);

provide { prefix: "async_" } {
  let second = await asyncWork(42);
  record(second);
}

let caught = try {
  mayFail(false)
} catch _ {
  #Boom => "caught_top_level",
};
record(caught);
"#,
    )?;
    let (res, active_mjs) = yuzu_driver::build_file(&active_entry, &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected top-level compile errors: {:?}",
        res.diagnostics
    );
    let active_mjs = active_mjs.ok_or("active build failed")?;
    let active_out = run_node_esm(&format!(
        "import {{ pathToFileURL }} from 'node:url'; \
         await import(pathToFileURL({active}).href); \
         const io = await import(pathToFileURL({io}).href); \
         console.log(JSON.stringify(io.events));",
        active = serde_json::to_string(&active_mjs.to_string_lossy())?,
        io = serde_json::to_string(&io_mjs.to_string_lossy())?,
    ))?;
    assert!(
        active_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&active_out.stderr)
    );
    let check_active: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&active_out.stdout).trim())?;
    assert_eq!(
        check_active,
        serde_json::json!(["sync_ok", "async_42", "caught_top_level"])
    );

    // 3. Top-level hygiene with `const` block initializers, sequential `let` shadowing,
    //    shadowing module item names, and cross-file specialization referencing a private helper.
    fs::write(
        src_dir.join("spec_lib.yuzu"),
        r#"
from "std:type" use Type;

fn privateTag() -> String {
  "priv_spec"
}

pub fn describe<comptime T: type>() -> String {
  comptime if Type::isPrimitive(T) {
    privateTag()
  } else {
    "other"
  }
}
"#,
    )?;
    let hygiene_entry = src_dir.join("hygiene_and_spec.yuzu");
    fs::write(
        &hygiene_entry,
        r#"
from "./io.mjs" extern {
  fn record(msg: String) -> Unit;
}
from "./spec_lib.yuzu" use { describe };

const x: Int = {
  let tmp = if true { 10 } else { 20 };
  tmp + 1
};

fn base() -> Int {
  x
}

let x = base();
let x = if x == 11 { "shadow_ok" } else { "shadow_bad" };
let base = describe<Int>();
record(x);
record(base);
"#,
    )?;
    let (h_res, h_mjs) = yuzu_driver::build_file(&hygiene_entry, &out_dir)?;
    assert!(
        !h_res.has_errors(),
        "unexpected hygiene/spec compile errors: {:?}",
        h_res.diagnostics
    );
    let h_mjs = h_mjs.ok_or("hygiene build failed")?;
    let h_out = run_node_esm(&format!(
        "import {{ pathToFileURL }} from 'node:url'; \
         await import(pathToFileURL({entry}).href); \
         const io = await import(pathToFileURL({io}).href); \
         console.log(JSON.stringify(io.events));",
        entry = serde_json::to_string(&h_mjs.to_string_lossy())?,
        io = serde_json::to_string(&io_mjs.to_string_lossy())?,
    ))?;
    assert!(
        h_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&h_out.stderr)
    );
    let check_h: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&h_out.stdout).trim())?;
    assert_eq!(check_h, serde_json::json!(["shadow_ok", "priv_spec"]));
    Ok(())
}

#[test]
fn e2e_syntax_and_resolve_edge_cases() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:type" use Type;

const X: Int = 1;
type T = Int;

mod ShadowUse {
  mod A {
    pub const X: Int = 2;
  }
  use X as Y;
  use A::X;
  pub fn getY() -> Int { Y }
}

mod OuterUseFallback {
  use X as Z;
  pub fn getZ() -> Int { Z }
}

mod ShadowPrim {
  type String = Int;
  pub fn addShadowed(a: String, b: String) -> String { a + b }
}

fn localShadowPrim<comptime S: type>(v: Int) -> Int {
  let String = Type::inner(S);
  let x: String = v;
  x + 1
}

fn localShadowTypeParam<T, comptime U: type>(_v: T, n: Int) -> Int {
  let T = Type::inner(U);
  let x: T = n;
  x + 2
}

fn blockThenUnaryNeg(flag: Bool, n: Int) -> Int {
  let mut acc = n;
  if flag {
    acc = acc + 5;
  }
  -acc
}

fn matchTypedBraceClosure() -> Int {
  match (y: Int) { y } {
    f => f(7),
  }
}

fn closureParamTypeBeforeBinding() -> Int {
  let f = (T: Int, x: T) => x + T;
  f(10, 5)
}

fn tailThrowAndClosureEffectNoArrow(flag: Bool) -> Int {
  let caught = try {
    if flag {
      10
    } else {
      throw #Boom(4)
    }
  } catch _ {
    #Boom(n) => n,
  };
  let pureFn = () ! {} => 3;
  let askFn = (x: Int) ! { Ask<{ k: Int }> } => {
    let env = perform Ask();
    x + env.k
  };
  let withAsk = provide { k: 5 } {
    askFn(caught + pureFn())
  };
  withAsk
}

pub fn main() -> {
  shadowY: Int,
  fallbackZ: Int,
  shadowPrimMod: Int,
  shadowPrimLocal: Int,
  shadowTypeParamLocal: Int,
  blockNegTrue: Int,
  blockNegFalse: Int,
  matchClosure: Int,
  closureParamScope: Int,
  tailThrowTrue: Int,
  tailThrowFalse: Int,
} {
  {
    shadowY: ShadowUse::getY(),
    fallbackZ: OuterUseFallback::getZ(),
    shadowPrimMod: ShadowPrim::addShadowed(3, 4),
    shadowPrimLocal: localShadowPrim<Option<Int>>(19),
    shadowTypeParamLocal: localShadowTypeParam<String, Option<Int>>("ignored", 23),
    blockNegTrue: blockThenUnaryNeg(true, 4),
    blockNegFalse: blockThenUnaryNeg(false, 4),
    matchClosure: matchTypedBraceClosure(),
    closureParamScope: closureParamTypeBeforeBinding(),
    tailThrowTrue: tailThrowAndClosureEffectNoArrow(true),
    tailThrowFalse: tailThrowAndClosureEffectNoArrow(false),
  }
}
"#;
    let res = run_yuzu_e2e("syntax_and_resolve_edge_cases", src)?;
    assert_eq!(res["shadowY"], 2);
    assert_eq!(res["fallbackZ"], 1);
    assert_eq!(res["shadowPrimMod"], 7);
    assert_eq!(res["shadowPrimLocal"], 20);
    assert_eq!(res["shadowTypeParamLocal"], 25);
    assert_eq!(res["blockNegTrue"], -9);
    assert_eq!(res["blockNegFalse"], -4);
    assert_eq!(res["matchClosure"], 7);
    assert_eq!(res["closureParamScope"], 15);
    assert_eq!(res["tailThrowTrue"], 18);
    assert_eq!(res["tailThrowFalse"], 12);
    Ok(())
}
