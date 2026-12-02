use crate::common::{TestTempDir, run_node_esm, run_yuzu_e2e};
use std::fs;
use yuzu_driver::build_file;

#[test]
fn e2e_hygiene_shadowing_and_control_flow_lowering() -> Result<(), Box<dyn std::error::Error>> {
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

    let res = run_yuzu_e2e("hygiene_and_control_flow", src)?;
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
fn e2e_codegen_eval_order_and_recursive_lowering() -> Result<(), Box<dyn std::error::Error>> {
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
    let res = run_yuzu_e2e("codegen_eval_order_and_recursive", src)?;
    assert_eq!(res["twoM"], 33);
    assert_eq!(res["noFall"], 0);
    assert_eq!(res["breakCall"], 11);
    assert_eq!(res["divIf"], 42);
    assert_eq!(res["listEq"], true);
    Ok(())
}

#[test]
fn e2e_runtime_proto_printer_const_order_and_mod_mangling() -> Result<(), Box<dyn std::error::Error>>
{
    let tmp = TestTempDir::new("runtime_proto_const_order")?;
    let out_dir = tmp.join("dist");
    let pkg_dir = out_dir.join("node_modules/mock-nums");
    fs::create_dir_all(&pkg_dir)?;

    fs::write(
        pkg_dir.join("package.json"),
        r#"{ "name": "mock-nums", "type": "module", "exports": "./index.mjs" }"#,
    )?;
    fs::write(
        pkg_dir.join("index.mjs"),
        r#"
export function badNaN() { return NaN; }
export function badInf() { return Infinity; }
export function badNegInf() { return -Infinity; }
export function badFloat() { return 1.5; }
"#,
    )?;

    let src = r#"
from "std:json" use Json;

from "npm:mock-nums" extern {
  fn badNaN() -> Int;
  fn badInf() -> Int;
  fn badNegInf() -> Int;
  fn badFloat() -> Int;
}

const FORWARD_A: Int = FORWARD_B + 1;
const FORWARD_B: Int = 41;

const VIA_FN_A: Int = readViaFnB() + 2;
fn readViaFnB() -> Int {
  VIA_FN_B
}
const VIA_FN_B: Int = 40;

fn applyThunk(f: () -> Int) -> Int {
  f()
}
const HOF_FORWARD_B: Int = 77;

fn factFn(n: Int) -> Int {
  if n == 0 { 1 } else { n * factFn(n - 1) }
}
const FACT_5: Int = factFn(5);

const BOX_TARGET: Int = 55;
const CURRIED_TARGET: Int = 66;
const CONST_APPLY_TARGET: Int = 88;
const PROVIDE_FORWARD_TARGET: Int = 91;

pub mod M1 {
  pub const X: Int = M2::Y + 1;
}

pub mod M2 {
  pub const Y: Int = 9;
}

pub mod A {
  pub fn b() -> Int { 10 }
  pub const c: Int = 20;

  pub mod B {
    pub fn d() -> Int { 50 }
  }

  pub fn B__d() -> Int { 60 }
}

pub fn A__b() -> Int { 30 }
pub const A__c: Int = 40;

pub mod KeyMod {
  pub opaque type Key = String;

  pub fn lookup(raw: String) -> Int {
    let k: Key = raw;
    let d: Dict<Key, Int> = Dict::set(Dict::empty(), k, 99);
    match Dict::get(d, k) {
      #Some(v) => v,
      #None => -1,
    }
  }
}

pub type ProtoRec = { __proto__: String, a: Int };
pub type ProtoObjRec = { __proto__: { tag: String }, a: Int };

pub fn main() -> {
  arrNanNone: Bool,
  arrInfNone: Bool,
  arrNegInfNone: Bool,
  arrFloatNone: Bool,
  arrOobNone: Bool,
  arrValid: Int,
  protoRec: ProtoRec,
  protoObjRec: ProtoObjRec,
  protoField: String,
  protoDestruct: String,
  protoEqSame: Bool,
  protoEqDiff: Bool,
  protoSpreadKeep: String,
  protoSpreadOverride: String,
  protoJsonRoundTrip: Bool,
  stmtAndArrowObj: Int,
  dictPrimOk: Bool,
  dictOpaqueInternal: Int,
  forwardA: Int,
  viaFnA: Int,
  hofForwardA: Int,
  fact5: Int,
  boxCall: Int,
  curriedCall: Int,
  constApplyCall: Int,
  provideForwardCall: Int,
  crossModConst: Int,
  modMangleAll: Array<Int>,
} {
  let xs = [10, 20];
  let arrNanNone = match Array::get(xs, badNaN()) { #None => true, #Some(_) => false };
  let arrInfNone = match Array::get(xs, badInf()) { #None => true, #Some(_) => false };
  let arrNegInfNone = match Array::get(xs, badNegInf()) { #None => true, #Some(_) => false };
  let arrFloatNone = match Array::get(xs, badFloat()) { #None => true, #Some(_) => false };
  let arrOobNone = match Array::get(xs, -1) { #None => true, #Some(_) => false }
    && match Array::get(xs, 2) { #None => true, #Some(_) => false };
  let arrValid = match Array::get(xs, 1) { #Some(v) => v, #None => -1 };

  let protoRec: ProtoRec = { __proto__: "hello", a: 1 };
  let protoObjRec: ProtoObjRec = { __proto__: { tag: "nested" }, a: 1 };
  let protoField = protoRec.__proto__;
  let { __proto__: protoDestruct, a: _ } = protoRec;
  let protoEqSame = protoRec == { __proto__: "hello", a: 1 };
  let protoEqDiff = protoRec != { __proto__: "world", a: 1 };
  let protoSpreadKeep = { ...protoRec, a: 2 }.__proto__;
  let protoSpreadOverride = { ...protoRec, __proto__: "next" }.__proto__;
  let encoded = Json::encode(protoRec);
  let protoJsonRoundTrip = try {
    let decoded = Json::decode<ProtoRec>(encoded);
    decoded == protoRec && decoded.__proto__ == "hello"
  } catch _ {
    _ => false,
  };

  // Statement-position and concise-arrow expressions starting with `{`
  { a: 1 }.a;
  { f: (x: Int) => x + 1 }.f(5);
  let arrowField = () => { a: 11 }.a;
  let arrowObj = () => { a: 31 };
  let stmtAndArrowObj = arrowField() + arrowObj().a;

  let dInt = Dict::set(Dict::empty(), 7, "seven");
  let dBig = Dict::set(Dict::empty(), 9n, true);
  let dictPrimOk = match Dict::get(dInt, 7) { #Some(s) => s == "seven", #None => false }
    && match Dict::get(dBig, 9n) { #Some(b) => b, #None => false };
  let dictOpaqueInternal = KeyMod::lookup("ok");

  let hofForwardA = applyThunk(() => HOF_FORWARD_B);
  let boxThunk: { f: () -> Int } = { f: () => BOX_TARGET };
  let boxCall = boxThunk.f();
  let curriedThunk: () -> () -> Int = () => () => CURRIED_TARGET;
  let curriedCall = curriedThunk()();
  let constApply: (() -> Int) -> Int = (f: () -> Int) => f();
  let constApplyCall = constApply(() => CONST_APPLY_TARGET);
  let provideForwardCall = provide { f: () => PROVIDE_FORWARD_TARGET } {
    (perform Ask()).f()
  };

  {
    arrNanNone,
    arrInfNone,
    arrNegInfNone,
    arrFloatNone,
    arrOobNone,
    arrValid,
    protoRec,
    protoObjRec,
    protoField,
    protoDestruct,
    protoEqSame,
    protoEqDiff,
    protoSpreadKeep,
    protoSpreadOverride,
    protoJsonRoundTrip,
    stmtAndArrowObj,
    dictPrimOk,
    dictOpaqueInternal,
    forwardA: FORWARD_A,
    viaFnA: VIA_FN_A,
    hofForwardA,
    fact5: FACT_5,
    boxCall,
    curriedCall,
    constApplyCall,
    provideForwardCall,
    crossModConst: M1::X,
    modMangleAll: [A::b(), A::c, A__b(), A__c, A::B::d(), A::B__d()],
  }
}
"#;
    let src_path = tmp.join("main.yuzu");
    fs::write(&src_path, src)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in runtime proto/const-order test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;

    let runner = format!(
        r#"
import {{ pathToFileURL }} from 'node:url';
const m = await import(pathToFileURL({}).href);
const res = m.main();
const protoIntact = Object.getPrototypeOf(res.protoRec) === Object.prototype;
const protoOwn = Object.prototype.hasOwnProperty.call(res.protoRec, "__proto__");
const protoObjIntact = Object.getPrototypeOf(res.protoObjRec) === Object.prototype;
const protoObjOwn = Object.prototype.hasOwnProperty.call(res.protoObjRec, "__proto__");
const protoObjNoLeak = res.protoObjRec.tag === undefined && res.protoObjRec.__proto__.tag === "nested";
console.log(JSON.stringify({{ ...res, protoIntact, protoOwn, protoObjIntact, protoObjOwn, protoObjNoLeak }}));
"#,
        serde_json::to_string(&mjs_path.to_string_lossy())?
    );
    let output = run_node_esm(&runner)?;
    assert!(
        output.status.success(),
        "node failed for runtime proto/const-order test:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["arrNanNone"], true);
    assert_eq!(val["arrInfNone"], true);
    assert_eq!(val["arrNegInfNone"], true);
    assert_eq!(val["arrFloatNone"], true);
    assert_eq!(val["arrOobNone"], true);
    assert_eq!(val["arrValid"], 20);
    assert_eq!(val["protoIntact"], true);
    assert_eq!(val["protoOwn"], true);
    assert_eq!(val["protoObjIntact"], true);
    assert_eq!(val["protoObjOwn"], true);
    assert_eq!(val["protoObjNoLeak"], true);
    assert_eq!(val["protoField"], "hello");
    assert_eq!(val["protoDestruct"], "hello");
    assert_eq!(val["protoEqSame"], true);
    assert_eq!(val["protoEqDiff"], true);
    assert_eq!(val["protoSpreadKeep"], "hello");
    assert_eq!(val["protoSpreadOverride"], "next");
    assert_eq!(val["protoJsonRoundTrip"], true);
    assert_eq!(val["stmtAndArrowObj"], 42);
    assert_eq!(val["dictPrimOk"], true);
    assert_eq!(val["dictOpaqueInternal"], 99);
    assert_eq!(val["forwardA"], 42);
    assert_eq!(val["viaFnA"], 42);
    assert_eq!(val["hofForwardA"], 77);
    assert_eq!(val["fact5"], 120);
    assert_eq!(val["boxCall"], 55);
    assert_eq!(val["curriedCall"], 66);
    assert_eq!(val["constApplyCall"], 88);
    assert_eq!(val["provideForwardCall"], 91);
    assert_eq!(val["crossModConst"], 10);
    assert_eq!(
        val["modMangleAll"],
        serde_json::json!([10, 20, 30, 40, 50, 60])
    );
    Ok(())
}

#[test]
fn e2e_codegen_runtime_reexports_and_driver_emission() -> Result<(), Box<dyn std::error::Error>> {
    // 1. EffectAdapt eager hoisting (await Member, side-effecting Member, let mut Local, try/catch).
    // 2. Local `pub use FileMod` (root + inline mod + transitive re-export).
    // 3. Left-to-right evaluation order (Binary, Call, Tuple, Array, Record).
    // 4. Nested `while` condition `break` & `continue` targeting outer `while` / `for`.
    // 5. `extern fn` wrapper `JsError` soundness (undeclared $yuzuThrow wrapped, declared passed through).
    // 6. Inline `mod` forward/parent/cyclic `pub use` (no driver stack overflow, no JS TDZ, no `Object` shadow).
    // 7. `$yuzuEq` NaN referential transparency (`xs == xs` false for `[NaN]`, `{ x: NaN }`, `Dict`).
    let single_src = r#"
// 6. Forward, parent, and mutually cyclic inline `mod` `pub use`, plus `Object` shadowing
pub const Object: Int = 99;

pub mod FwdA {
  pub use FwdB;
}
pub mod FwdB {
  pub fn hi() -> Int {
    11
  }
}

pub mod Parent {
  pub fn hi() -> Int {
    22
  }
  pub mod Inner {
    pub use Parent;
  }
}

pub mod CycA {
  pub use CycB;
  pub fn a() -> Int {
    3
  }
}
pub mod CycB {
  pub use CycA;
  pub fn b() -> Int {
    4
  }
}

async fn makeFnBox() -> { f: (Int) -> Int } {
  { f: (x: Int) => x + 5 }
}

fn failFnBox() -> { f: (Int) -> Int } ! { Throw<[#BoxErr]> } {
  throw #BoxErr;
}

fn failFirst() -> Int ! { Throw<[#First]> } {
  throw #First;
}

fn add2(a: Int, b: Int) -> Int {
  a + b
}

pub async fn main() -> {
  adaptAwait: Int,
  adaptOnceCount: Int,
  adaptMutLocal: Int,
  adaptTryEager: Int,
  evalBin: Int,
  evalBinThrowFirst: Int,
  evalCallArg: Int,
  evalCallCallee: Int,
  evalTuple: Int,
  evalArray: Int,
  evalRecord: Int,
  evalSpread: Int,
  whileCondContinue: Int,
  whileCondBreak: Int,
  forWhileMixed: Int,
  nestedWhileCondBreak: Int,
  modSum: Int,
  nanArrSelfEq: Bool,
  nanArrSelfNeq: Bool,
  nanRecSelfEq: Bool,
  nanDictSelfEq: Bool,
  negZeroArrEq: Bool,
} {
  // 1a. `await` inside Member expression adapted by EffectAdapt
  let adaptedFromAwait: (Int) -> Int ! { Ask<{ k: Int }> } = (await makeFnBox()).f;
  let adaptAwait = provide { k: 1 } { adaptedFromAwait(10) };

  // 1b. Side-effecting Member expression evaluated ONCE (not per call!)
  let mut sideCount = 0;
  let mkBox = () => {
    sideCount = sideCount + 1;
    { f: (x: Int) => x + 1 }
  };
  let adaptedOnce: (Int) -> Int ! { Ask<{ k: Int }> } = (mkBox()).f;
  let _ = provide { k: 1 } { adaptedOnce(1) + adaptedOnce(2) + adaptedOnce(3) };
  let adaptOnceCount = sideCount;

  // 1c. `let mut` local hoisted eagerly before mutation
  let mut fnVar = (x: Int) => x + 1;
  let adaptedMut: (Int) -> Int ! { Ask<{ k: Int }> } = fnVar;
  fnVar = (x: Int) => x + 100;
  let adaptMutLocal = provide { k: 1 } { adaptedMut(1) };

  // 1d. Throwing Member expression evaluated eagerly inside `try`
  let adaptTryEager = try {
    let g: (Int) -> Int ! { Ask<{ k: Int }> } = (failFnBox()).f;
    provide { k: 1 } { g(1) }
  } catch _ {
    #BoxErr => 77,
  };

  // 3. Left-to-right evaluation order
  let mut x1 = 1;
  let evalBin = x1 + { x1 = 10; 2 };

  let evalBinThrowFirst = try {
    failFirst() + { throw #Second; 1 }
  } catch _ {
    #First => 1,
    #Second => 2,
  };

  let mut x2 = 1;
  let evalCallArg = add2(x2, { x2 = 10; 2 });

  let mut cf = (v: Int) => v + 10;
  let evalCallCallee = cf({ cf = (v: Int) => v + 100; 5 });

  let mut x3 = 1;
  let (t0, t1) = (x3, { x3 = 10; 2 });
  let evalTuple = t0 * 10 + t1;

  let mut x4 = 1;
  let arr = [x4, { x4 = 10; 2 }];
  let evalArray = match arr {
    _ => {
      let mut s = 0;
      for v in arr {
        s = s * 10 + v;
      }
      s
    }
  };

  let mut x5 = 1;
  let rec = { a: x5, b: { x5 = 10; 2 } };
  let evalRecord = rec.a * 10 + rec.b;

  let mut baseRec = { a: 1, b: 2 };
  let spRec = { ...baseRec, a: { baseRec = { a: 99, b: 88 }; 5 } };
  let evalSpread = spRec.a * 10 + spRec.b;

  // 4. Nested `while` condition `break` & `continue`
  let mut sumCont = 0;
  let mut ic = 0;
  while ic < 3 {
    ic = ic + 1;
    while {
      if ic == 2 {
        continue;
      }
      false
    } {
      sumCont = sumCont + 100;
    }
    sumCont = sumCont + ic;
  }

  let mut sumBrk = 0;
  let mut ib = 0;
  while ib < 5 {
    ib = ib + 1;
    while {
      if ib == 2 {
        break;
      }
      false
    } {
      sumBrk = sumBrk + 100;
    }
    sumBrk = sumBrk + ib;
  }

  // Mixed: outer `for`, inner `while` with outer `continue` in cond AND inner `continue` in body
  let mut mixedAcc = 0;
  for ox in [1, 2, 3] {
    let mut j = 0;
    while {
      if ox == 2 && j == 1 {
        continue;
      }
      j < 2
    } {
      j = j + 1;
      if ox == 1 && j == 1 {
        continue;
      }
      mixedAcc = mixedAcc + ox * 10 + j;
    }
    mixedAcc = mixedAcc + 1;
  }
  // ox=1: j=1 inner-continue, j=2 adds 12, after while adds 1 => 13
  // ox=2: j=1 adds 21, cond on j=1 outer-continues (skips +1!) => 34
  // ox=3: j=1 adds 31, j=2 adds 32, after while adds 1 => 98

  // Doubly nested `while` cond breaking outer `for`
  let mut dblSum = 0;
  for dx in [1, 2, 3] {
    while {
      while {
        if dx == 2 {
          break;
        }
        false
      } {}
      false
    } {}
    dblSum = dblSum + dx;
  }

  // 7. `$yuzuEq` NaN referential transparency
  let nan = 0.0 / 0.0;
  let nanArr = [nan];
  let nanRec = { v: nan };
  let nanDict = Dict::set(Dict::empty(), "k", nan);
  let zArr = [1.0, -0.0];

  {
    adaptAwait,
    adaptOnceCount,
    adaptMutLocal,
    adaptTryEager,
    evalBin,
    evalBinThrowFirst,
    evalCallArg,
    evalCallCallee,
    evalTuple,
    evalArray,
    evalRecord,
    evalSpread,
    whileCondContinue: sumCont,
    whileCondBreak: sumBrk,
    forWhileMixed: mixedAcc,
    nestedWhileCondBreak: dblSum,
    modSum: FwdA::FwdB::hi() + Parent::Inner::Parent::hi() + CycA::CycB::CycA::a() + CycB::CycA::CycB::b() + Object,
    nanArrSelfEq: nanArr == nanArr,
    nanArrSelfNeq: nanArr != nanArr,
    nanRecSelfEq: nanRec == nanRec,
    nanDictSelfEq: nanDict == nanDict,
    negZeroArrEq: zArr == [1.0, 0.0],
  }
}
"#;
    let res = run_yuzu_e2e("codegen_runtime_single", single_src)?;
    assert_eq!(res["adaptAwait"], 15);
    assert_eq!(res["adaptOnceCount"], 1);
    assert_eq!(res["adaptMutLocal"], 2);
    assert_eq!(res["adaptTryEager"], 77);
    assert_eq!(res["evalBin"], 3);
    assert_eq!(res["evalBinThrowFirst"], 1);
    assert_eq!(res["evalCallArg"], 3);
    assert_eq!(res["evalCallCallee"], 15);
    assert_eq!(res["evalTuple"], 12);
    assert_eq!(res["evalArray"], 12);
    assert_eq!(res["evalRecord"], 12);
    assert_eq!(res["evalSpread"], 52);
    assert_eq!(res["whileCondContinue"], 4);
    assert_eq!(res["whileCondBreak"], 1);
    assert_eq!(res["forWhileMixed"], 98);
    assert_eq!(res["nestedWhileCondBreak"], 1);
    assert_eq!(res["modSum"], 139);
    assert_eq!(res["nanArrSelfEq"], false);
    assert_eq!(res["nanArrSelfNeq"], true);
    assert_eq!(res["nanRecSelfEq"], false);
    assert_eq!(res["nanDictSelfEq"], false);
    assert_eq!(res["negZeroArrEq"], true);

    // Multi-file project testing:
    // - #2: local `pub use FileMod` (root + inline mod + transitive re-export + direct ESM import)
    // - #5: `extern fn` wrapper JsError soundness (undeclared $yuzuThrow wrapped vs declared tag pass-through)
    // - #6: cross-file cyclic inline `mod` export table (no stack overflow, no JS TDZ)
    let tmp = TestTempDir::new("codegen_runtime_multifile")?;
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "codegen_runtime_multi", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/a.yuzu"),
        r#"
pub fn hi() -> Int {
  7
}

pub mod CycX {
  pub use CycY;
  pub fn x() -> Int {
    10
  }
}

pub mod CycY {
  pub use CycX;
  pub fn y() -> Int {
    20
  }
}
"#,
    )?;
    fs::write(
        tmp.join("src/b.yuzu"),
        r#"
from "./a.yuzu" use A;
pub use A as ReA;

pub mod Wrap {
  pub use A;
}
"#,
    )?;
    fs::write(
        tmp.join("src/c.yuzu"),
        r#"
pub from "./b.yuzu" use { ReA };
"#,
    )?;
    let out_dir = tmp.join("dist");
    fs::create_dir_all(&out_dir)?;
    fs::write(
        tmp.join("src/ffi_helper.mjs"),
        r#"
export function throwUndeclaredYuzu() {
  throw Object.defineProperty({ type: "Boom" }, "$yuzuThrow", { value: true, enumerable: false });
}
export function invokeCb(cb) {
  return cb();
}
export function invokePolyWithJsErr(cb) {
  return cb();
}
export function throwRawJsError(_cb) {
  throw new TypeError("unexpected JS bug");
}
export function throwRawWithJsErr(_cb) {
  throw new TypeError("unexpected JS bug");
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use Unknown;
from "./b.yuzu" use { ReA, Wrap };
from "./c.yuzu" use { ReA as ReA2 };

from "./ffi_helper.mjs" extern {
  fn throwUndeclaredYuzu() -> Int ! { Throw<[#JsError(Unknown)]> };
  fn invokeCb(cb: () -> Int ! { Throw<[#Allowed]> }) -> Int ! { Throw<[#JsError(Unknown) | #Allowed]> };
  fn throwRawJsError<..V>(cb: () -> Int ! { Throw<[..V]> }) -> Int ! { Throw<[..V]> };
  fn invokePolyWithJsErr<..V>(cb: () -> Int ! { Throw<[..V]> }) -> Int ! { Throw<[#JsError(Unknown) | ..V]> };
  fn throwRawWithJsErr<..V>(cb: () -> Int ! { Throw<[..V]> }) -> Int ! { Throw<[#JsError(Unknown) | ..V]> };
}

pub fn callPolyNoJsErr() -> Int {
  try {
    throwRawJsError(() => { throw #MyErr; 0 })
  } catch _ {
    #MyErr => 42,
  }
}

pub fn main() -> {
  reexpSum: Int,
  cycSum: Int,
  undeclaredCaughtAsJsErr: Int,
  declaredPassedThrough: Int,
  polyWithJsErrCatchesJs: Int,
  polyWithJsErrPassesYuzu: Int,
} {
  let reexpSum = ReA::hi() + Wrap::A::hi() + ReA2::hi();
  let cycSum = ReA::CycX::x() + Wrap::A::CycY::CycX::CycY::y();
  let undeclaredCaughtAsJsErr = try {
    throwUndeclaredYuzu()
  } catch _ {
    #JsError(_) => 101,
  };
  let declaredPassedThrough = try {
    invokeCb(() => { throw #Allowed; 0 })
  } catch _ {
    #Allowed => 202,
    #JsError(_) => -1,
  };
  let polyWithJsErrCatchesJs = try {
    throwRawWithJsErr(() => { throw #MyErr; 0 })
  } catch _ {
    #JsError(_) => 303,
    #MyErr => -1,
  };
  let polyWithJsErrPassesYuzu = try {
    invokePolyWithJsErr(() => { throw #MyErr; 0 })
  } catch _ {
    #MyErr => 404,
    #JsError(_) => -1,
  };
  {
    reexpSum,
    cycSum,
    undeclaredCaughtAsJsErr,
    declaredPassedThrough,
    polyWithJsErrCatchesJs,
    polyWithJsErrPassesYuzu,
  }
}
"#,
    )?;
    let (proj_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !proj_res.has_errors(),
        "unexpected errors in codegen_runtime multi-file project: {:?}",
        proj_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let b_mjs_path = out_dir.join("b.mjs");
    let runner = format!(
        "import {{ pathToFileURL }} from 'node:url'; const {{ main, callPolyNoJsErr }} = await import(pathToFileURL({}).href); const {{ ReA, Wrap }} = await import(pathToFileURL({}).href); let rawErrName = null; try {{ callPolyNoJsErr(); }} catch (e) {{ rawErrName = e instanceof TypeError && e.$yuzuThrow !== true ? e.name : String(e); }} console.log(JSON.stringify({{ main: main(), directReA: ReA.hi(), directWrapA: Wrap.A.hi(), rawErrName }}));",
        serde_json::to_string(&mjs_path.to_string_lossy())?,
        serde_json::to_string(&b_mjs_path.to_string_lossy())?,
    );
    let output = run_node_esm(&runner)?;
    assert!(
        output.status.success(),
        "node failed for codegen_runtime multi-file:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let multi_val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(multi_val["main"]["reexpSum"], 21);
    assert_eq!(multi_val["main"]["cycSum"], 30);
    assert_eq!(multi_val["main"]["undeclaredCaughtAsJsErr"], 101);
    assert_eq!(multi_val["main"]["declaredPassedThrough"], 202);
    assert_eq!(multi_val["main"]["polyWithJsErrCatchesJs"], 303);
    assert_eq!(multi_val["main"]["polyWithJsErrPassesYuzu"], 404);
    assert_eq!(multi_val["rawErrName"], "TypeError");
    assert_eq!(multi_val["directReA"], 7);
    assert_eq!(multi_val["directWrapA"], 7);
    Ok(())
}

#[test]
fn e2e_runtime_neg_zero_promise_shadowing_reexport_async_and_async_all_deps()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("runtime_and_reexport_async")?;
    fs::create_dir_all(tmp.join("src"))?;

    // Part 1: `const Promise = 1` shadowing + sync `extern -> Task` + `Int::div`/`rem` -0 normalization
    // + `$yuzuEq` symmetric Array/Map guards.
    fs::write(
        tmp.join("src/host.mjs"),
        r#"
export function resolveLater(n) { return Promise.resolve(n * 3); }
export function rejectLater() { return Promise.reject(new Error("boom")); }
export function isPositiveZero(opt) { return opt.type === "Some" && Object.is(opt.value, 0); }
"#,
    )?;
    fs::write(
        tmp.join("src/a.yuzu"),
        r#"
pub async fn greet(name: String) -> String {
  "hi " ++ name
}
"#,
    )?;
    fs::write(
        tmp.join("src/b.yuzu"),
        r#"
pub from "./a.yuzu" use { greet };

mod Hidden {
  pub async fn compute(x: Int) -> Int {
    x + 10
  }
}

pub use Hidden::compute as publicCompute;
"#,
    )?;
    fs::write(
        tmp.join("src/async_only.yuzu"),
        r#"
from "std:async" use Async;

pub fn combineAll(tasks: Array<Task<Int, Never>>) -> Task<Array<Int>, Never> {
  Async::all(tasks)
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use { Unknown };
from "./host.mjs" extern {
  fn resolveLater(n: Int) -> Task<Int, Never>;
  fn rejectLater() -> Task<Int, [#JsError(Unknown)]>;
  fn isPositiveZero(opt: Option<Int>) -> Bool;
}
from "./b.yuzu" use { greet, publicCompute };

pub const Promise: Int = 1;

pub async fn main() -> {
  promiseVal: Int,
  resolved: Int,
  rejectedCaught: Bool,
  divZeroPos: Bool,
  remZeroPos: Bool,
  yuzuGreet: String,
  yuzuCompute: Int,
} {
  let resolved = await resolveLater(14);
  let rejectedCaught = try {
    let _ = await rejectLater();
    false
  } catch _e {
    #JsError(_) => true,
  };
  let divZeroPos = isPositiveZero(Int::div(-1, 2));
  let remZeroPos = isPositiveZero(Int::rem(-2, 2));
  let yuzuGreet = await greet("yuzu");
  let yuzuCompute = await publicCompute(32);
  {
    promiseVal: Promise,
    resolved,
    rejectedCaught,
    divZeroPos,
    remZeroPos,
    yuzuGreet,
    yuzuCompute,
  }
}
"#,
    )?;

    let out_dir = tmp.join("dist");
    let (res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(!res.has_errors(), "diagnostics: {:?}", res.diagnostics);
    let mjs_path = mjs_path.expect("entry mjs");
    let b_mjs = out_dir.join("b.mjs");
    let rt_mjs = out_dir.join("_std/runtime.mjs");

    // Verify `Async::all`-only module emits `_std/runtime.mjs` alongside `_std/async.mjs`.
    let async_out_dir = tmp.join("dist_async_only");
    let (ares, amjs) = build_file(&tmp.join("src/async_only.yuzu"), &async_out_dir)?;
    assert!(!ares.has_errors(), "diagnostics: {:?}", ares.diagnostics);
    let amjs = amjs.expect("async_only mjs");
    assert!(async_out_dir.join("_std/async.mjs").is_file());
    let async_rt_mjs = async_out_dir.join("_std/runtime.mjs");
    assert!(
        async_rt_mjs.is_file(),
        "Async::all-only module must emit _std/runtime.mjs dependency"
    );

    let runner = format!(
        r#"
import {{ pathToFileURL }} from 'node:url';
const mainMod = await import(pathToFileURL({}).href);
const bMod = await import(pathToFileURL({}).href);
const rtMod = await import(pathToFileURL({}).href);
const asyncOnlyMod = await import(pathToFileURL({}).href);
const asyncRtMod = await import(pathToFileURL({}).href);

const res = await mainMod.main();
const extGreet = await bMod.greet('js');
const extCompute = await bMod.publicCompute(5);
const eqObjArr = rtMod.$yuzuEq({{}}, []);
const eqArrObj = rtMod.$yuzuEq([], {{}});
const eqObjMap = rtMod.$yuzuEq({{}}, new Map([['a', 1]]));
const eqMapObj = rtMod.$yuzuEq(new Map([['a', 1]]), {{}});
const combined = await asyncRtMod.$yuzuPromise(asyncOnlyMod.combineAll([
  asyncRtMod.$yuzuFromPromise(Promise.resolve(1)),
  asyncRtMod.$yuzuFromPromise(Promise.resolve(2)),
]));
console.log(JSON.stringify({{
  res,
  extGreet,
  extCompute,
  eqObjArr,
  eqArrObj,
  eqObjMap,
  eqMapObj,
  combined: asyncRtMod.$yuzuUnbox(combined),
}}));
"#,
        serde_json::to_string(&mjs_path.to_string_lossy())?,
        serde_json::to_string(&b_mjs.to_string_lossy())?,
        serde_json::to_string(&rt_mjs.to_string_lossy())?,
        serde_json::to_string(&amjs.to_string_lossy())?,
        serde_json::to_string(&async_rt_mjs.to_string_lossy())?,
    );
    let output = run_node_esm(&runner)?;
    assert!(
        output.status.success(),
        "Node.js failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(parsed["res"]["promiseVal"], 1);
    assert_eq!(parsed["res"]["resolved"], 42);
    assert_eq!(parsed["res"]["rejectedCaught"], true);
    assert_eq!(parsed["res"]["divZeroPos"], true);
    assert_eq!(parsed["res"]["remZeroPos"], true);
    assert_eq!(parsed["res"]["yuzuGreet"], "hi yuzu");
    assert_eq!(parsed["res"]["yuzuCompute"], 42);
    assert_eq!(parsed["extGreet"], "hi js");
    assert_eq!(parsed["extCompute"], 15);
    assert_eq!(parsed["eqObjArr"], false);
    assert_eq!(parsed["eqArrObj"], false);
    assert_eq!(parsed["eqObjMap"], false);
    assert_eq!(parsed["eqMapObj"], false);
    assert_eq!(parsed["combined"], serde_json::json!([1, 2]));
    Ok(())
}

#[test]
fn e2e_int_neg_zero_normalization_and_inline_mod_async_dual_export()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("int_neg_zero_and_inline_mod_async")?;
    fs::create_dir_all(tmp.join("src"))?;
    let out_dir = tmp.join("dist");

    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "neg_zero_mod_async", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/api.yuzu"),
        r#"
pub mod Users {
  pub async fn get(id: Int) -> { id: Int } {
    { id, }
  }

  pub fn getTask(id: Int) -> Task<Int, Never> {
    let inner = async (n: Int) => n * 2;
    inner(id)
  }

  pub async fn getThenable() -> { then: (Int) -> Int } {
    { then: (x) => x + 1 }
  }
}

pub mod Outer {
  pub mod Inner {
    pub async fn ping() -> String {
      "pong"
    }
  }
}

mod PrivateMod {
  pub async fn hidden(x: Int) -> Int {
    x * 3
  }
}

pub mod ReexportMod {
  pub use PrivateMod::hidden as pubHidden;
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:json" use Json;
from "./api.yuzu" use { Users, Outer, ReexportMod };

pub fn computeNegZeroCases(z: Int, neg: Int) -> {
  negZ: Int,
  mulZ: Int,
  largeNeg: Int,
  largeMul: Int,
  decInt: Int,
  decFloat: Float,
} {
  let negZ = -z;
  let mulZ = neg * z;
  let largeNeg = -9007199254740991;
  let largeMul = 1000000000 * 1000000;
  let decInt = try { Json::decode<Int>("-0") } catch _ { _ => -1 };
  let decFloat = try { Json::decode<Float>("-0") } catch _ { _ => 1.0 };
  { negZ, mulZ, largeNeg, largeMul, decInt, decFloat }
}

pub async fn runYuzuCallers() -> {
  userId: Int,
  taskVal: Int,
  thenableVal: Int,
  nestedPing: String,
  reexportedVal: Int,
} {
  let user = await Users::get(7);
  let taskVal = await Users::getTask(5);
  let thenable = await Users::getThenable();
  let thenableVal = thenable.then(41);
  let nestedPing = await Outer::Inner::ping();
  let reexportedVal = await ReexportMod::pubHidden(4);
  { userId: user.id, taskVal, thenableVal, nestedPing, reexportedVal }
}
"#,
    )?;

    let (result, main_mjs) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors: {:?}",
        result.diagnostics
    );
    let main_mjs = main_mjs.ok_or("missing main.mjs")?;
    let api_mjs = out_dir.join("api.mjs");

    let runner = format!(
        r#"
import {{ pathToFileURL }} from 'node:url';
const mainMod = await import(pathToFileURL({main}).href);
const apiMod = await import(pathToFileURL({api}).href);

const zc = mainMod.computeNegZeroCases(0, -5);
const yuzuRes = await mainMod.runYuzuCallers();

const pGet = apiMod.Users.get(7);
const pTask = apiMod.Users.getTask(5);
const pPing = apiMod.Outer.Inner.ping();
const pHidden = apiMod.ReexportMod.pubHidden(4);

const jsChecks = {{
  getIsPromise: pGet instanceof Promise,
  taskIsPromise: pTask instanceof Promise,
  pingIsPromise: pPing instanceof Promise,
  hiddenIsPromise: pHidden instanceof Promise,
  getVal: await pGet,
  taskVal: await pTask,
  pingVal: await pPing,
  hiddenVal: await pHidden,
}};

console.log(JSON.stringify({{
  negZPos: Object.is(zc.negZ, 0),
  mulZPos: Object.is(zc.mulZ, 0),
  decIntPos: Object.is(zc.decInt, 0),
  decFloatNegZero: Object.is(zc.decFloat, -0),
  largeNeg: zc.largeNeg,
  largeMul: zc.largeMul,
  yuzuRes,
  jsChecks,
}}));
"#,
        main = serde_json::to_string(&main_mjs.to_string_lossy())?,
        api = serde_json::to_string(&api_mjs.to_string_lossy())?,
    );
    let output = run_node_esm(&runner)?;
    assert!(
        output.status.success(),
        "Node.js failed:\nstdout: {}\nstderr: {}\napi.mjs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&api_mjs).unwrap_or_default()
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(parsed["negZPos"], true);
    assert_eq!(parsed["mulZPos"], true);
    assert_eq!(parsed["decIntPos"], true);
    assert_eq!(parsed["decFloatNegZero"], true);
    assert_eq!(parsed["largeNeg"], -9007199254740991i64);
    assert_eq!(parsed["largeMul"], 1_000_000_000_000_000i64);
    assert_eq!(parsed["yuzuRes"]["userId"], 7);
    assert_eq!(parsed["yuzuRes"]["taskVal"], 10);
    assert_eq!(parsed["yuzuRes"]["thenableVal"], 42);
    assert_eq!(parsed["yuzuRes"]["nestedPing"], "pong");
    assert_eq!(parsed["yuzuRes"]["reexportedVal"], 12);
    assert_eq!(parsed["jsChecks"]["getIsPromise"], true);
    assert_eq!(parsed["jsChecks"]["taskIsPromise"], true);
    assert_eq!(parsed["jsChecks"]["pingIsPromise"], true);
    assert_eq!(parsed["jsChecks"]["hiddenIsPromise"], true);
    assert_eq!(parsed["jsChecks"]["getVal"]["id"], 7);
    assert_eq!(parsed["jsChecks"]["taskVal"], 10);
    assert_eq!(parsed["jsChecks"]["pingVal"], "pong");
    assert_eq!(parsed["jsChecks"]["hiddenVal"], 12);
    Ok(())
}
