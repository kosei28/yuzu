use std::fs;

use crate::common::{TestTempDir, run_mjs_main, run_yuzu_e2e};
use yuzu_driver::build_file;

#[test]
fn e2e_comptime_ctfe_reflection_and_json_roundtrip_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:type" use Type;
from "std:json" use Json;

pub mod Port {
  pub opaque type T = Int;

  pub comptime fn lit(n: Int) -> T {
    if n < 1 || n > 65535 {
      Compile::error("Port out of range");
    }
    n
  }

  pub fn toInt(p: T) -> Int {
    p
  }
}

pub const HTTP_PORT: Port::T = Port::lit(8080);

pub mod Tag {
  pub opaque type T = String;

  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#BadTag]> } {
    match v {
      #Str(s) if String::len(s) > 0 => s,
      _ => throw #BadTag,
    }
  }

  pub fn toJson(t: T) -> Json::Value {
    #Str(t)
  }

  pub fn toStr(t: T) -> String {
    t
  }
}

type Tree = [#Leaf(Int) | #Node({ left: Tree, right: Tree })];

type Profile = {
  tag: Tag::T,
  scores: Array<Int>,
  pair: (String, Bool),
  note: Option<String>,
  meta: Dict<String, Int>,
  tree: Tree,
};

fn fieldNames<comptime T: type>() -> Array<String> {
  comptime if Type::isRecord(T) {
    let mut out: Array<String> = [];
    comptime for f in Type::fields(T) {
      let label = f.name;
      out = out ++ [label];
    }
    out
  } else {
    Compile::error("expected record")
  }
}

fn parseViaReflection<comptime T: type>(v: Json::Value) -> T {
  comptime if Type::hasDecl(T, "parseJson") {
    Type::callDecl(T, "parseJson", v)
  } else {
    Compile::error("missing parseJson")
  }
}

pub fn main() -> {
  port: Int,
  fields: Array<String>,
  tagViaRefl: String,
  roundTripEq: Bool,
  missingOptIsNone: Bool,
  badTagCaught: Bool,
  nonIntRejected: Bool,
  jsonValRoundTrip: Bool,
} {
  let port = Port::toInt(HTTP_PORT);
  let fields = fieldNames<Profile>();

  let tagViaRefl = try {
    let t = parseViaReflection<Tag::T>(#Str("alpha"));
    Tag::toStr(t)
  } catch _ {
    #BadTag => "err",
  };

  let raw = "{\"tag\":\"yuzu\",\"scores\":[1,2,3],\"pair\":[\"ok\",true],\"meta\":{\"a\":10,\"b\":20},\"tree\":{\"type\":\"Node\",\"value\":{\"left\":{\"type\":\"Leaf\",\"value\":1},\"right\":{\"type\":\"Leaf\",\"value\":2}}}}";
  let (roundTripEq, missingOptIsNone) = try {
    let p = Json::decode<Profile>(raw);
    let encoded = Json::encode<Profile>(p);
    let p2 = Json::decode<Profile>(encoded);
    let isNone = match p.note {
      #None    => true,
      #Some(_) => false,
    };
    let eq = (Tag::toStr(p.tag) == Tag::toStr(p2.tag))
      && (p.scores == p2.scores)
      && (p.pair == p2.pair)
      && (p.note == p2.note)
      && (p.meta == p2.meta)
      && (p.tree == p2.tree);
    (eq, isNone)
  } catch _ {
    _ => (false, false),
  };

  let badTagCaught = try {
    let _ = Json::decode<Tag::T>("\"\"");
    false
  } catch _ {
    #BadTag => true,
    _       => false,
  };

  let nonIntRejected = try {
    let _ = Json::decode<Int>("3.14");
    false
  } catch _ {
    #TypeMismatch(_) => true,
    _                => false,
  };

  let jsonValRoundTrip = try {
    let jv = Json::decode<Json::Value>("[1,null,\"x\",true]");
    let s = Json::encode<Json::Value>(jv);
    s == "[1,null,\"x\",true]"
  } catch _ {
    _ => false,
  };

  {
    port,
    fields,
    tagViaRefl,
    roundTripEq,
    missingOptIsNone,
    badTagCaught,
    nonIntRejected,
    jsonValRoundTrip,
  }
}
"#;
    // Verify zero-cost comptime erasure: `HTTP_PORT = 8080` and `lit` is erased from emitted JS!
    let compiled = yuzu_driver::compile_source("comptime_erasure.yuzu", src, true);
    assert!(
        !compiled.has_errors(),
        "unexpected errors: {:?}",
        compiled.diagnostics
    );
    let js = &compiled.emitted.as_ref().ok_or("missing js")?.code;
    assert!(
        js.contains("export const HTTP_PORT = 8080;"),
        "Port::lit(8080) must be folded to literal 8080:\n{js}"
    );
    assert!(
        !js.contains("function lit("),
        "comptime fn `lit` must be erased from JS output:\n{js}"
    );

    let res = run_yuzu_e2e("comptime_json_roundtrip", src)?;
    assert_eq!(res["port"], 8080);
    assert_eq!(
        res["fields"],
        serde_json::json!(["tag", "scores", "pair", "note", "meta", "tree"])
    );
    assert_eq!(res["tagViaRefl"], "alpha");
    assert_eq!(res["roundTripEq"], true);
    assert_eq!(res["missingOptIsNone"], true);
    assert_eq!(res["badTagCaught"], true);
    assert_eq!(res["nonIntRejected"], true);
    assert_eq!(res["jsonValRoundTrip"], true);
    Ok(())
}

#[test]
fn e2e_ctfe_shorthand_record_recursion_and_non_finite_floats()
-> Result<(), Box<dyn std::error::Error>> {
    // Shorthand records, recursion, and non-finite floats in CTFE:
    // 1. `comptime fn` returning 1-field shorthand `{ x, }` called BEFORE its own definition
    //    must materialize a real JS object `{ x: 42 }`.
    // 2. Transitive CTFE dependencies: same-file `const` initializers (`B`) and pure `fn` helpers
    //    (`helper`) declared AFTER a CTFE caller or referenced inside `comptime if` MUST be
    //    pre-checked before CTFE evaluation.
    // 3. Recursive `comptime fn` (`fact(6)`) typechecks and folds to `720` with zero runtime fn.
    // 4. Non-finite `Float` CTFE results (`1.0 / 0.0`, `-1.0 / 0.0`, `0.0 / 0.0`, `-0.0`)
    //    emit valid JS (`Infinity`, `-Infinity`, `NaN`, `-0`) and cannot be shadowed by user
    //    bindings named `Infinity` or `NaN`.
    let src = r#"
const x: Int = 42;
pub const BEFORE_DEF: { x: Int } = makeBox(42);
pub const CONST_DEP_EQ: Bool = checkB();
pub const HELPER_DEP_EQ: Bool = checkWrap();
pub const COMPTIME_IF_DEP: Int = pickFromB();
pub const B: { x: Int } = { x, };
pub const FACT_6: Int = fact(6);
pub const POS_INF: Float = divF(1.0, 0.0);
pub const NEG_INF: Float = divF(-1.0, 0.0);
pub const NOT_NUM: Float = divF(0.0, 0.0);
pub const NEG_ZERO: Float = -0.0;
pub const NaN: String = "hijacked";
pub const STILL_NAN: Float = divF(0.0, 0.0);

pub comptime fn makeBox(x: Int) -> { x: Int } {
  { x, }
}

pub comptime fn checkB() -> Bool {
  B == { x: 42 }
}

pub comptime fn checkWrap() -> Bool {
  helper(42) == { x: 42 }
}

pub comptime fn pickFromB() -> Int {
  comptime if B == { x: 42 } { 1 } else { 2 }
}

fn helper(x: Int) -> { x: Int } {
  { x, }
}

pub comptime fn fact(n: Int) -> Int {
  if n <= 1 {
    1
  } else {
    n * fact(n - 1)
  }
}

pub comptime fn divF(a: Float, b: Float) -> Float {
  a / b
}

pub fn shadowInfParam(Infinity: String) -> Float {
  let _keep = Infinity;
  divF(1.0, 0.0)
}

pub fn main() -> {
  boxX: Int,
  constDepEq: Bool,
  helperDepEq: Bool,
  comptimeIfDep: Int,
  fact6: Int,
  posInfGt: Bool,
  negInfLt: Bool,
  nanNeqSelf: Bool,
  stillNanNeqSelf: Bool,
  shadowInfGt: Bool,
  nanConstStr: String,
  negZeroIsZero: Bool,
} {
  let infVal = shadowInfParam("not-a-float");
  {
    boxX: BEFORE_DEF.x,
    constDepEq: CONST_DEP_EQ,
    helperDepEq: HELPER_DEP_EQ,
    comptimeIfDep: COMPTIME_IF_DEP,
    fact6: FACT_6,
    posInfGt: POS_INF > 1000000.0,
    negInfLt: NEG_INF < -1000000.0,
    nanNeqSelf: NOT_NUM != NOT_NUM,
    stillNanNeqSelf: STILL_NAN != STILL_NAN,
    shadowInfGt: infVal > 1000000.0,
    nanConstStr: NaN,
    negZeroIsZero: NEG_ZERO == 0.0,
  }
}
"#;
    let compiled = yuzu_driver::compile_source("ctfe_soundness.yuzu", src, true);
    assert!(
        !compiled.has_errors(),
        "unexpected errors: {:?}",
        compiled.diagnostics
    );
    let js = &compiled.emitted.as_ref().ok_or("missing js")?.code;
    assert!(
        js.contains("export const BEFORE_DEF = { x: 42 };"),
        "1-field shorthand record in comptime fn must emit object literal:\n{js}"
    );
    assert!(
        js.contains("export const CONST_DEP_EQ = true;"),
        "forward const dependency with shorthand record must fold to true:\n{js}"
    );
    assert!(
        js.contains("export const HELPER_DEP_EQ = true;"),
        "forward pure helper fn with shorthand record must fold to true:\n{js}"
    );
    assert!(
        js.contains("export const COMPTIME_IF_DEP = 1;"),
        "comptime if referencing forward const with shorthand record must fold to 1:\n{js}"
    );
    assert!(
        js.contains("export const FACT_6 = 720;"),
        "recursive comptime fn must fold to 720:\n{js}"
    );
    assert!(
        js.contains("export const POS_INF = Infinity;"),
        "positive infinity must emit `Infinity`:\n{js}"
    );
    assert!(
        js.contains("export const NEG_INF = -Infinity;"),
        "negative infinity must emit `-Infinity`:\n{js}"
    );
    assert!(
        js.contains("export const NOT_NUM = NaN;"),
        "NaN must emit `NaN`:\n{js}"
    );
    assert!(
        js.contains("const $NaN = \"hijacked\";") && js.contains("export { $NaN as NaN };"),
        "top-level `pub const NaN` must be escaped locally and re-exported as `NaN`:\n{js}"
    );
    assert!(
        js.contains("export function shadowInfParam($Infinity)"),
        "parameter named `Infinity` must be escaped to `$Infinity`:\n{js}"
    );

    let res = run_yuzu_e2e("ctfe_shorthand_and_floats", src)?;
    assert_eq!(res["boxX"], 42);
    assert_eq!(res["constDepEq"], true);
    assert_eq!(res["helperDepEq"], true);
    assert_eq!(res["comptimeIfDep"], 1);
    assert_eq!(res["fact6"], 720);
    assert_eq!(res["posInfGt"], true);
    assert_eq!(res["negInfLt"], true);
    assert_eq!(res["nanNeqSelf"], true);
    assert_eq!(res["stillNanNeqSelf"], true);
    assert_eq!(res["shadowInfGt"], true);
    assert_eq!(res["nanConstStr"], "hijacked");
    assert_eq!(res["negZeroIsZero"], true);
    Ok(())
}

#[test]
fn e2e_comptime_if_cond_shorthand_short_circuit_and_inside_opaque_mod()
-> Result<(), Box<dyn std::error::Error>> {
    // `comptime if` condition record shorthand, short-circuit reflection, and opaque transparency:
    // 1. Explicit 1-field shorthand `{ x, }` in `comptime if` conditions works cleanly, while
    //    `{ x }` is unambiguously a scalar block expression.
    // 2. Short-circuit `&&` / `||` with `std:type` reflection (`Type::isArray(T) && Type::isPrimitive(Type::inner(T))`)
    //    still works cleanly when `T = Int` (does NOT evaluate `Type::inner(Int)`).
    // 3. `comptime if Secret::VAL == 42` is permitted INSIDE `mod Secret` (transparent scope),
    //    while `Compile::error` inside a `comptime fn` called from `comptime if` fires exactly once.
    let src = r#"
from "std:type" use Type;

const x: Int = 42;
const B: { x: Int } = { x, };

comptime fn checkBox(b: { x: Int }) -> Bool {
  b.x == 42
}

pub mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
  pub const INSIDE_OK: Int = comptime if VAL == 42 { 7 } else { 0 };
}

pub const SHORTHAND_LHS: Int = comptime if { x, } == { x: 42 } { 1 } else { 2 };
pub const SHORTHAND_RHS: Int = comptime if B == { x, } { 10 } else { 20 };
pub const SHORTHAND_CALL: Int = comptime if checkBox({ x, }) { 100 } else { 200 };
pub const BLOCK_SCALAR: Int = comptime if { x } == 42 { 5 } else { 0 };
pub const NON_EMPTY_CONST_A: Int = comptime if true { let v = 3; v + 1 } else { 0 };
pub const NON_EMPTY_CONST_B: Int = comptime if true { let v = 4; v + 2 } else { 0 };

fn classify<comptime T: type>() -> String {
  comptime if Type::isArray(T) && Type::isPrimitive(Type::inner(T)) {
    "prim-array"
  } else comptime if !Type::isArray(T) || Type::isRecord(Type::inner(T)) {
    "non-array-or-rec-array"
  } else {
    "other-array"
  }
}

// Specialization triggered inside `comptime if` condition must not emit an erased `comptime fn` call.
comptime fn magic() -> Int {
  42
}

fn specWithComptimeFn<comptime T: type>() -> Int {
  magic()
}

pub const SPEC_NOT_POISONED: Int = comptime if (if false { specWithComptimeFn<Int>() == 0 } else { true }) {
  specWithComptimeFn<Int>()
} else {
  0
};

// Explicit `{ x, }` record shorthand vs `{ x }` scalar block across specializations.
fn polyShorthand<comptime T: type>() -> Int {
  comptime if Type::isRecord(T) {
    comptime if { x: 42 } == { x, } { 1 } else { 2 }
  } else {
    comptime if 42 == { x } { 1 } else { 2 }
  }
}

pub const POLY_SHORTHAND_REC: Int = polyShorthand<{ x: Int }>();
pub const POLY_SHORTHAND_INT: Int = polyShorthand<Int>();

pub fn main() -> {
  shorthandLhs: Int,
  shorthandRhs: Int,
  shorthandCall: Int,
  blockScalar: Int,
  nonEmptyA: Int,
  nonEmptyB: Int,
  insideOpaque: Int,
  specNotPoisoned: Int,
  polyShorthandRec: Int,
  polyShorthandInt: Int,
  clsInt: String,
  clsArrInt: String,
  clsArrRec: String,
  clsArrArr: String,
} {
  {
    shorthandLhs: SHORTHAND_LHS,
    shorthandRhs: SHORTHAND_RHS,
    shorthandCall: SHORTHAND_CALL,
    blockScalar: BLOCK_SCALAR,
    nonEmptyA: NON_EMPTY_CONST_A,
    nonEmptyB: NON_EMPTY_CONST_B,
    insideOpaque: Secret::INSIDE_OK,
    specNotPoisoned: SPEC_NOT_POISONED,
    polyShorthandRec: POLY_SHORTHAND_REC,
    polyShorthandInt: POLY_SHORTHAND_INT,
    clsInt: classify<Int>(),
    clsArrInt: classify<Array<Int>>(),
    clsArrRec: classify<Array<{ a: Int }>>(),
    clsArrArr: classify<Array<Array<Int>>>(),
  }
}
"#;
    let res = run_yuzu_e2e("comptime_if_cond_shorthand", src)?;
    assert_eq!(res["shorthandLhs"], 1);
    assert_eq!(res["shorthandRhs"], 10);
    assert_eq!(res["shorthandCall"], 100);
    assert_eq!(res["blockScalar"], 5);
    assert_eq!(res["nonEmptyA"], 4);
    assert_eq!(res["nonEmptyB"], 6);
    assert_eq!(res["insideOpaque"], 7);
    assert_eq!(res["specNotPoisoned"], 42);
    assert_eq!(res["polyShorthandRec"], 1);
    assert_eq!(res["polyShorthandInt"], 1);
    assert_eq!(res["clsInt"], "non-array-or-rec-array");
    assert_eq!(res["clsArrInt"], "prim-array");
    assert_eq!(res["clsArrRec"], "non-array-or-rec-array");
    assert_eq!(res["clsArrArr"], "other-array");

    // Verify `Compile::error` inside a `comptime fn` called in `comptime if` fires EXACTLY ONCE
    let boom_src = r#"
comptime fn boom() -> Bool {
  Compile::error("only-once")
}
pub const X: Int = comptime if boom() { 1 } else { 2 };
"#;
    let boom_res = yuzu_driver::compile_source("comptime_if_boom.yuzu", boom_src, false);
    let e0502_count = boom_res
        .diagnostics
        .iter()
        .filter(|d| d.code == yuzu_diagnostics::ErrorCode::E0502)
        .count();
    assert_eq!(
        e0502_count, 1,
        "expected exactly 1 E0502 diagnostic, got: {:?}",
        boom_res.diagnostics
    );
    Ok(())
}

#[test]
fn e2e_comptime_for_composite_values_opaque_preservation_and_closure_return()
-> Result<(), Box<dyn std::error::Error>> {
    // `comptime for` with composite values, opaque preservation, and closure returns:
    // 1. `comptime for` over composite values (records, tuples, nested arrays, variants)
    //    materializes every iteration cleanly with zero unbound `LocalId` ReferenceErrors.
    // 2. `comptime for` over `[Secret::VAL]` preserves nominal `Secret::T` so passing to
    //    `Secret::toInt(s)` works without breaking opaque encapsulation.
    // 3. Unannotated closures with explicit `return` infer their return type accurately.
    let src = r#"
pub mod Secret {
  pub opaque type T = Int;
  pub const A: T = 10;
  pub const B: T = 32;
  pub fn toInt(s: T) -> Int { s }
}

const OPTS: Array<Option<Int>> = [#None, #Some(7), #Some(5)];

pub fn main() -> {
  recordSum: Int,
  nested2dSum: Int,
  opaqueSum: Int,
  variantSum: Int,
  closureEarlyRet: Int,
  closureAlwaysRet: Int,
} {
  let mut recordSum = 0;
  comptime for r in [{ a: 1, b: 2 }, { a: 10, b: 20 }] {
    recordSum = recordSum + r.a + r.b;
  }

  let mut nested2dSum = 0;
  comptime for row in [[1, 2], [3, 4]] {
    comptime for n in row {
      nested2dSum = nested2dSum + n;
    }
  }

  let mut opaqueSum = 0;
  comptime for s in [Secret::A, Secret::B] {
    opaqueSum = opaqueSum + Secret::toInt(s);
  }

  let mut variantSum = 0;
  comptime for v in OPTS {
    match v {
      #Some(n) => { variantSum = variantSum + n; },
      #None    => (),
    }
  }

  let f1 = (x: Int) => {
    if x > 0 {
      return x * 2;
    }
    0
  };
  let f2 = (x: Int) => {
    return x + 100;
  };

  {
    recordSum,
    nested2dSum,
    opaqueSum,
    variantSum,
    closureEarlyRet: f1(9),
    closureAlwaysRet: f2(23),
  }
}
"#;
    let res = run_yuzu_e2e("comptime_for_composite_values", src)?;
    assert_eq!(res["recordSum"], 33);
    assert_eq!(res["nested2dSum"], 10);
    assert_eq!(res["opaqueSum"], 42);
    assert_eq!(res["variantSum"], 12);
    assert_eq!(res["closureEarlyRet"], 18);
    assert_eq!(res["closureAlwaysRet"], 123);
    Ok(())
}

#[test]
fn e2e_bigint_canonical_and_nested_json_scc_soundness() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:json" use Json;

const HEX_PLUS: BigInt = 0x10n + 1n;
const OCT_EQ: Bool = 01n == 1n;
const ZERO_PAD: BigInt = 0007n;
const HEX_UPPER: BigInt = 0X100n;
const NEG_HEX: BigInt = -0x10n;

pub mod CtxOpaque {
  pub opaque type T = Int;

  pub fn parseJson(v: Json::Value) -> T ! { Ask<{ offset: Int }>, Throw<[#Bad]> } {
    let { offset } = perform Ask();
    match v {
      #Num(_) => offset + 1,
      _ => { throw #Bad; },
    }
  }

  pub fn get(t: T) -> Int {
    t
  }
}

type Node = { val: CtxOpaque::T, next: Option<Node> };

fn decodeNested<comptime Dummy: type>(raw: String) -> Int ! { Ask<{ offset: Int }>, Throw<[#InvalidJson | #TypeMismatch(String) | #Bad]> } {
  let first = Json::decode<Node>(raw);
  let later = (s: String) => Json::decode<Option<Node>>(s);
  let second = later("null");
  let bonus = match second {
    #Some(n) => CtxOpaque::get(n.val),
    #None    => 0,
  };
  CtxOpaque::get(first.val) + bonus
}

fn explicitRecInClosure<comptime T: type>(n: Int) -> Int ! { Ask<{ offset: Int }> } {
  if n == 0 {
    let f = () => explicitRecInClosure<T>(1);
    f()
  } else {
    let { offset } = perform Ask();
    offset
  }
}

pub fn main() -> {
  hexOk: Bool,
  octEq: Bool,
  zeroPadOk: Bool,
  hexUpperOk: Bool,
  negHexOk: Bool,
  runtimeOctOk: Bool,
  nestedJsonVal: Int,
  explicitRecVal: Int,
} {
  let rt = 01n + 0x0fn;
  let nestedJsonVal = provide { offset: 41 } {
    try {
      decodeNested<Int>("{\"val\": 1, \"next\": null}")
    } catch _ {
      _ => -1,
    }
  };
  let explicitRecVal = provide { offset: 99 } {
    explicitRecInClosure<Int>(0)
  };
  {
    hexOk: HEX_PLUS == 17n,
    octEq: OCT_EQ,
    zeroPadOk: ZERO_PAD == 7n,
    hexUpperOk: HEX_UPPER == 256n,
    negHexOk: NEG_HEX == -16n,
    runtimeOctOk: rt == 16n,
    nestedJsonVal,
    explicitRecVal,
  }
}
"#;
    let res = run_yuzu_e2e("bigint_json_scc", src)?;
    assert_eq!(res["hexOk"], true);
    assert_eq!(res["octEq"], true);
    assert_eq!(res["zeroPadOk"], true);
    assert_eq!(res["hexUpperOk"], true);
    assert_eq!(res["negHexOk"], true);
    assert_eq!(res["runtimeOctOk"], true);
    assert_eq!(res["nestedJsonVal"], 42);
    assert_eq!(res["explicitRecVal"], 99);
    Ok(())
}

#[test]
fn e2e_comptime_ctfe_and_json_opaque_hooks() -> Result<(), Box<dyn std::error::Error>> {
    // Opaque nominal preservation, UTF-16 string ordering in CTFE, local `const`,
    // `Type::callDecl` inside `comptime if`, and O(N) `Json::decode`/`encode`.
    let src = r#"
from "std:json" use Json;
from "std:type" use Type;

comptime fn doubleCt(n: Int) -> Int {
  n * 2
}

fn inspectAndEncode<comptime T: type>(v: T) -> { isOpaque: Bool, encoded: String, ver: Int } {
  let isOpaque = comptime if Type::isOpaque(T) { true } else { false };
  let ver = comptime if Type::hasDecl(T, "version") && Type::callDecl(T, "version") == 2 {
    200
  } else {
    -1
  };
  let encoded = Json::encode<T>(v);
  { isOpaque, encoded, ver }
}

pub mod ApiKey {
  pub opaque type T = String;

  pub comptime fn version() -> Int {
    2
  }

  pub fn make(s: String) -> T {
    s
  }

  pub fn toJson(_v: T) -> Json::Value {
    #Str("REDACTED")
  }

  pub fn selfInspect(k: T) -> { isOpaque: Bool, encoded: String, ver: Int } {
    // Inside ApiKey's defining module, inferred `T` must stay `ApiKey::T` (not expand to `String`)
    inspectAndEncode(k)
  }
}

// UTF-16 ordering: U+1F600 (0xD83D 0xDE00) < U+FF21 (0xFF21), even though scalar 0x1F600 > 0xFF21.
const CT_UTF16_LT: Bool = "😀" < "Ａ";
const CT_UTF16_LE: Bool = "😀" <= "Ａ";
const CT_UTF16_GT: Bool = "😀" > "Ａ";
const CT_UTF16_GE: Bool = "😀" >= "Ａ";

fn rtStrLt(a: String, b: String) -> Bool {
  a < b
}

// Transparent local `const` of opaque type inside defining module.
pub mod LocalConstOpaque {
  pub opaque type Secret = Int;

  pub fn testTransparentConst() -> Int {
    const S: Secret = 42;
    const N: Int = S;
    comptime if S == 42 { N + 1 } else { 0 }
  }
}

// Dead-branch infinite-loop local `const` must not starve comptime fuel.
fn spinForever() -> Int {
  let mut k = 0;
  while true {
    k = k + 1;
  }
  k
}

// Forward-declared normal `fn` with 1-field `{ x }` shorthand and block-local `Type::callDecl`.
fn inspectForward<comptime T: type>() -> Int {
  comptime if Type::callDecl(T, "makeRec") == { x: 1 }
    && {
      let y = 1 + 1;
      Type::callDecl(T, "add1", y) == 3
    }
  {
    777
  } else {
    0
  }
}

pub fn main() -> {
  inferredOpaque: Bool,
  inferredEncoded: String,
  inferredVer: Int,
  ctUtf16Lt: Bool,
  ctUtf16Le: Bool,
  ctUtf16Gt: Bool,
  ctUtf16Ge: Bool,
  rtUtf16Lt: Bool,
  localConstBranch: Int,
  localConstCtfe: Int,
  opaqueLocalConst: Int,
  afterDeadSpin: Int,
  forwardCallDecl: Int,
  arrLen: Int,
  arrSum: Int,
  dictHit: Int,
} ! { Throw<[#InvalidJson | #TypeMismatch(String)]> } {
  let k = ApiKey::make("super-secret");
  let info = ApiKey::selfInspect(k);

  // Local `const` in `comptime if` and `comptime fn`.
  const BASE: Int = 5;
  const SCALED: Int = BASE + 3;
  let localConstBranch = comptime if SCALED == 8 { 80 } else { 0 };
  let localConstCtfe = doubleCt(SCALED);

  // Transparent local const, pruned `comptime if false` const isolation, and forward `Type::callDecl`.
  let opaqueLocalConst = LocalConstOpaque::testTransparentConst();
  comptime if false {
    const DEAD: Int = spinForever();
    let _ = DEAD;
  }
  let afterDeadSpin = comptime if 1 + 1 == 2 { 99 } else { 0 };
  let forwardCallDecl = inspectForward<ForwardMeta::T>();

  // O(N) Array & Dict JSON decode/encode (N = 2000).
  let mut i = 0;
  let mut arrJson = "[";
  let mut dictJson = "{";
  while i < 2000 {
    if i > 0 {
      arrJson = arrJson ++ ",";
      dictJson = dictJson ++ ",";
    }
    // Keep building small strings via JSON encode of Int
    let s = Json::encode<Int>(i);
    arrJson = arrJson ++ s;
    dictJson = dictJson ++ "\"k" ++ s ++ "\":" ++ s;
    i = i + 1;
  }
  arrJson = arrJson ++ "]";
  dictJson = dictJson ++ "}";

  let decodedArr = Json::decode<Array<Int>>(arrJson);
  let reencodedArr = Json::encode<Array<Int>>(decodedArr);
  let decodedArr2 = Json::decode<Array<Int>>(reencodedArr);
  let mut arrSum = 0;
  for x in decodedArr2 {
    arrSum = arrSum + x;
  }

  let decodedDict = Json::decode<Dict<String, Int>>(dictJson);
  let reencodedDict = Json::encode<Dict<String, Int>>(decodedDict);
  let decodedDict2 = Json::decode<Dict<String, Int>>(reencodedDict);
  let dictHit = match Dict::get(decodedDict2, "k1999") {
    #Some(v) => v,
    #None => -1,
  };

  {
    inferredOpaque: info.isOpaque,
    inferredEncoded: info.encoded,
    inferredVer: info.ver,
    ctUtf16Lt: CT_UTF16_LT,
    ctUtf16Le: CT_UTF16_LE,
    ctUtf16Gt: CT_UTF16_GT,
    ctUtf16Ge: CT_UTF16_GE,
    rtUtf16Lt: rtStrLt("😀", "Ａ"),
    localConstBranch,
    localConstCtfe,
    opaqueLocalConst,
    afterDeadSpin,
    forwardCallDecl,
    arrLen: Array::len(decodedArr2),
    arrSum,
    dictHit,
  }
}

pub mod ForwardMeta {
  pub opaque type T = String;

  pub fn makeRec() -> { x: Int } {
    let x = 1;
    { x, }
  }

  pub comptime fn add1(n: Int) -> Int {
    n + 1
  }
}
"#;
    let res = run_yuzu_e2e("comptime_ctfe_and_json_opaque", src)?;
    assert_eq!(res["inferredOpaque"], true);
    assert_eq!(res["inferredEncoded"], "\"REDACTED\"");
    assert_eq!(res["inferredVer"], 200);
    assert_eq!(res["ctUtf16Lt"], true);
    assert_eq!(res["ctUtf16Le"], true);
    assert_eq!(res["ctUtf16Gt"], false);
    assert_eq!(res["ctUtf16Ge"], false);
    assert_eq!(res["rtUtf16Lt"], true);
    assert_eq!(res["localConstBranch"], 80);
    assert_eq!(res["localConstCtfe"], 16);
    assert_eq!(res["opaqueLocalConst"], 43);
    assert_eq!(res["afterDeadSpin"], 99);
    assert_eq!(res["forwardCallDecl"], 777);
    assert_eq!(res["arrLen"], 2000);
    assert_eq!(res["arrSum"], 1_999_000);
    assert_eq!(res["dictHit"], 1999);
    Ok(())
}

#[test]
fn e2e_ctfe_or_backtrack_spec_ctfe_mixed_row_scc_and_opt_chain_json()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:json" use Json;
from "std:type" use Type;

// 1. Guarded OR-pattern backtracking in CTFE (top-level, nested, and lazy 2^20 tuple)
comptime fn ctOrGuard() -> Int {
  match (1, 2) {
    (x, _) | (_, x) if x == 2 => x,
    _ => 0,
  }
}

comptime fn ctNestedOrGuard() -> Int {
  match (#A(1), #B(2)) {
    (#A(x), _) | (_, #B(x)) if x == 2 => x + 10,
    _ => 0,
  }
}

// Lazy DFS short-circuits on the very first match without materializing 2^20 candidates
comptime fn ctLazyOrTuple() -> Int {
  match (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) {
    (0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _, 0 | _) if true => 55,
    _ => 0,
  }
}

const CT_OR_GUARD: Int = ctOrGuard();
const CT_NESTED_OR_GUARD: Int = ctNestedOrGuard();
const CT_LAZY_OR_TUPLE: Int = ctLazyOrTuple();

fn rtOrGuard() -> Int {
  match (1, 2) {
    (x, _) | (_, x) if x == 2 => x,
    _ => 0,
  }
}

// 2. Specialized `fn<comptime T: type>` registered in `ctfe_fns` and callable from `comptime fn`
type User = { id: Int, name: String, active: Bool };

fn fieldCount<comptime T: type>() -> Int {
  comptime if Type::isRecord(T) {
    let mut n = 0;
    comptime for _f in Type::fields(T) {
      n = n + 1;
    }
    n
  } else {
    0
  }
}

comptime fn ctUserFields() -> Int {
  fieldCount<User>()
}

const USER_FIELDS: Int = ctUserFields();

// 3. SCC effect propagation respects `provide` / `try` barriers and explicit-effect callees
fn innerAsk<comptime T: type>(x: T) -> Int ! { Ask<{ k: Int }> } {
  let _ = x;
  (perform Ask()).k
}

fn innerThrow<comptime T: type>(x: T) -> Int ! { Throw<[#InnerErr(Int)]> } {
  let _ = x;
  throw #InnerErr(77);
}

fn outerBarrier<comptime T: type>(x: T) -> Int {
  let a = provide { k: 13 } {
    innerAsk<T>(x)
  };
  let b = try {
    innerThrow<T>(x)
  } catch _ {
    #InnerErr(v) => v,
  };
  a + b
}

// 4. Mixed `fn<comptime T: type, ..E>` / `fn<comptime T: type, ..R>` specialization
fn logAndRun<comptime T: type, ..E>(x: T, f: () -> Int ! { ..E }) -> Int ! { ..E } {
  let bonus = comptime if Type::isPrimitive(T) { 100 } else { 0 };
  let _ = x;
  bonus + f()
}

fn withTagged<comptime T: type, ..R>(x: T, r: { ..R }) -> { tag: Int, ..R } {
  let tag = comptime if Type::isRecord(T) { 9 } else { 3 };
  let _ = x;
  { ...r, tag }
}

fn applyPoly<comptime T: type, ..E>(x: T, f: (T) -> T ! { ..E }) -> T ! { ..E } {
  f(x)
}

async fn asyncSpecThrow<comptime T: type>(x: T) -> Int {
  let _ = x;
  throw #AsyncBoom(33);
}

fn spawnAsyncSpec<comptime T: type>(x: T) -> Task<Int, [#AsyncBoom(Int)]> {
  asyncSpecThrow<T>(x)
}

fn pureFive() -> Int { 5 }
fn askSeven() -> Int ! { Ask<{ v: Int }> } { (perform Ask()).v }

// 5. Recursive `Option<OptChain>` JSON decode has no phantom `#TypeMismatch`
type OptChain = Option<OptChain>;

fn decodeOptChain(raw: String) -> Bool ! { Throw<[#InvalidJson]> } {
  let parsed = Json::decode<OptChain>(raw);
  match parsed {
    #None => true,
    #Some(_) => false,
  }
}

// Normal recursive type still propagates `#TypeMismatch` via SCC fixpoint
type IntList = [#Nil | #Cons((Int, IntList))];

fn decodeIntListMismatch(raw: String) -> Bool ! { Throw<[#InvalidJson]> } {
  try {
    let _ = Json::decode<IntList>(raw);
    false
  } catch _ {
    #TypeMismatch(_) => true,
  }
}

pub async fn main() -> {
  ctOrGuard: Int,
  rtOrGuard: Int,
  ctNestedOrGuard: Int,
  ctLazyOrTuple: Int,
  userFields: Int,
  barrierPure: Int,
  mixedInferredPure: Int,
  mixedInferredAsk: Int,
  mixedExplicitAsk: Int,
  mixedRowTag: Int,
  mixedRowExtra: Int,
  applyBidirPure: Int,
  applyBidirAsk: Int,
  spawnedAsyncErr: Int,
  optChainNull: Bool,
  intListMismatch: Bool,
} ! { Throw<[#InvalidJson]> } {
  let barrierPure = outerBarrier<Int>(1);
  let mixedInferredPure = logAndRun(1, pureFive);
  let mixedInferredAsk = provide { v: 7 } { logAndRun(1, askSeven) };
  let mixedExplicitAsk = provide { v: 8 } { logAndRun<Int>(1, askSeven) };
  let tagged = withTagged({ a: 1 }, { extra: 42 });
  let applyBidirPure = applyPoly(21, (n) => n + n);
  let applyBidirAsk = provide { k: 5 } { applyPoly(10, (n) => n + (perform Ask()).k) };
  let task = spawnAsyncSpec<Int>(1);
  let spawnedAsyncErr = try {
    await task
  } catch _ {
    #AsyncBoom(v) => v,
  };
  let optChainNull = decodeOptChain("null");
  let intListMismatch = decodeIntListMismatch("123");
  {
    ctOrGuard: CT_OR_GUARD,
    rtOrGuard: rtOrGuard(),
    ctNestedOrGuard: CT_NESTED_OR_GUARD,
    ctLazyOrTuple: CT_LAZY_OR_TUPLE,
    userFields: USER_FIELDS,
    barrierPure,
    mixedInferredPure,
    mixedInferredAsk,
    mixedExplicitAsk,
    mixedRowTag: tagged.tag,
    mixedRowExtra: tagged.extra,
    applyBidirPure,
    applyBidirAsk,
    spawnedAsyncErr,
    optChainNull,
    intListMismatch,
  }
}
"#;
    let res = run_yuzu_e2e("ctfe_or_spec_mixed_and_json_scc", src)?;
    assert_eq!(res["ctOrGuard"], 2);
    assert_eq!(res["rtOrGuard"], 2);
    assert_eq!(res["ctNestedOrGuard"], 12);
    assert_eq!(res["ctLazyOrTuple"], 55);
    assert_eq!(res["userFields"], 3);
    assert_eq!(res["barrierPure"], 90);
    assert_eq!(res["mixedInferredPure"], 105);
    assert_eq!(res["mixedInferredAsk"], 107);
    assert_eq!(res["mixedExplicitAsk"], 108);
    assert_eq!(res["mixedRowTag"], 9);
    assert_eq!(res["mixedRowExtra"], 42);
    assert_eq!(res["applyBidirPure"], 42);
    assert_eq!(res["applyBidirAsk"], 15);
    assert_eq!(res["spawnedAsyncErr"], 33);
    assert_eq!(res["optChainNull"], true);
    assert_eq!(res["intListMismatch"], true);
    Ok(())
}

#[test]
fn e2e_explicit_pure_spec_recursion_and_external_library_reflection_visibility()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("ext_lib_reflection_visibility")?;
    let src_dir = tmp.join("src");
    let out_dir = tmp.join("dist");
    fs::create_dir_all(&src_dir)?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "ext-lib-reflect", "version": "0.1.0", "srcDir": "src", "outDir": "dist" }"#,
    )?;

    // External library implementing a custom decoder using `std:type`, identical in visibility
    // semantics to `std:json`, plus recursive explicitly-pure `! {}` specialized templates.
    fs::write(
        src_dir.join("codec.yuzu"),
        r#"
from "std:type" use Type;

pub fn decodeWith<comptime T: type>(n: Int) -> T {
  comptime if Type::hasDecl(T, "fromInt") {
    Type::callDecl(T, "fromInt", n)
  } else {
    Compile::error("no accessible fromInt declaration")
  }
}

pub fn hasHook<comptime T: type>() -> Bool {
  comptime if Type::hasDecl(T, "fromInt") { true } else { false }
}

pub fn recPureViaClosure<comptime T: type>(n: Int) -> Int ! {} {
  if n <= 0 {
    0
  } else {
    let step = () ! {} => recPureViaClosure<T>(n - 1);
    n + step()
  }
}

pub async fn recPureAsync<comptime T: type>(n: Int) -> Int ! {} {
  if n <= 0 {
    0
  } else {
    n + (await recPureAsync<T>(n - 1))
  }
}
"#,
    )?;

    fs::write(
        src_dir.join("models.yuzu"),
        r#"
from "std:json" use Json;

pub mod PublicToken {
  pub opaque type T = Int;
  pub fn fromInt(n: Int) -> T { n + 100 }
  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#Bad]> } {
    match v {
      #Num(_) => 100,
      _ => throw #Bad,
    }
  }
  pub fn get(t: T) -> Int { t }
}

mod HiddenToken {
  pub opaque type T = Int;
  pub fn fromInt(n: Int) -> T { n + 999 }
  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#Bad]> } {
    match v {
      #Num(_) => 999,
      _ => throw #Bad,
    }
  }
  pub fn get(t: T) -> Int { t }
}

pub use HiddenToken::{T as HiddenT, get as getHidden};
"#,
    )?;

    fs::write(
        src_dir.join("main.yuzu"),
        r#"
from "std:json" use Json;
from "./codec.yuzu" use { decodeWith, hasHook, recPureViaClosure, recPureAsync };
from "./models.yuzu" use { PublicToken, HiddenT };

mod LocalPrivFn {
  pub opaque type T = Int;
  fn fromInt(n: Int) -> T { n * 3 }
  fn parseJson(v: Json::Value) -> T ! { Throw<[#Bad]> } {
    match v {
      #Num(_) => 33,
      _ => throw #Bad,
    }
  }
  pub fn decodeInside() -> Int ! { Throw<[#InvalidJson | #Bad]> } {
    let a: T = decodeWith<T>(7);
    let b: T = Json::decode<T>("1");
    a + b
  }
  pub fn hasInside() -> Bool {
    hasHook<T>()
  }
}

mod LocalPubFn {
  pub opaque type T = Int;
  pub fn fromInt(n: Int) -> T { n * 5 }
  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#Bad]> } {
    match v {
      #Num(_) => 55,
      _ => throw #Bad,
    }
  }
  pub fn get(t: T) -> Int { t }
}

pub async fn main() -> {
  localPrivInside: Int,
  localPrivHasInside: Bool,
  localPrivHasOutside: Bool,
  localPubOutside: Int,
  crossPubCodec: Int,
  crossPubJson: Int,
  crossHiddenHas: Bool,
  recPureClosure: Int,
  recPureAsyncVal: Int,
} ! { Throw<[#InvalidJson | #Bad]> } {
  let localPrivInside = LocalPrivFn::decodeInside();
  let localPrivHasInside = LocalPrivFn::hasInside();
  let localPrivHasOutside = hasHook<LocalPrivFn::T>();

  let lpA = LocalPubFn::get(decodeWith<LocalPubFn::T>(4));
  let lpB = LocalPubFn::get(Json::decode<LocalPubFn::T>("1"));
  let localPubOutside = lpA + lpB;

  let crossPubCodec = PublicToken::get(decodeWith<PublicToken::T>(5));
  let crossPubJson = PublicToken::get(Json::decode<PublicToken::T>("1"));
  let crossHiddenHas = hasHook<HiddenT>();

  let recPureClosure = recPureViaClosure<Int>(5);
  let recPureAsyncVal = await recPureAsync<Int>(6);

  {
    localPrivInside,
    localPrivHasInside,
    localPrivHasOutside,
    localPubOutside,
    crossPubCodec,
    crossPubJson,
    crossHiddenHas,
    recPureClosure,
    recPureAsyncVal,
  }
}
"#,
    )?;

    let (res, mjs_path) = build_file(&src_dir.join("main.yuzu"), &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected compile errors: {:?}",
        res.diagnostics
    );
    let val = run_mjs_main(&mjs_path.ok_or("missing main.mjs")?)?;
    assert_eq!(val["localPrivInside"], 54);
    assert_eq!(val["localPrivHasInside"], true);
    assert_eq!(val["localPrivHasOutside"], false);
    assert_eq!(val["localPubOutside"], 75);
    assert_eq!(val["crossPubCodec"], 105);
    assert_eq!(val["crossPubJson"], 100);
    assert_eq!(val["crossHiddenHas"], false);
    assert_eq!(val["recPureClosure"], 15);
    assert_eq!(val["recPureAsyncVal"], 21);

    // Cross-file `Json::decode<HiddenT>` and `decodeWith<HiddenT>` MUST both fail because
    // `HiddenToken` is a private `mod` in `models.yuzu`.
    let bad_path = src_dir.join("bad_hidden.yuzu");
    fs::write(
        &bad_path,
        r#"
from "std:json" use Json;
from "./codec.yuzu" use { decodeWith };
from "./models.yuzu" use { HiddenT };

pub fn badCodec() -> HiddenT {
  decodeWith<HiddenT>(1)
}

pub fn badJson() -> HiddenT ! { Throw<[#InvalidJson | #Bad]> } {
  Json::decode<HiddenT>("1")
}
"#,
    )?;
    let (bad_res, _) = build_file(&bad_path, &out_dir)?;
    assert!(
        bad_res
            .diagnostics
            .iter()
            .filter(|d| d.code == yuzu_diagnostics::ErrorCode::E0502)
            .count()
            >= 2,
        "expected E0502 for both external codec and Json::decode on cross-file private mod: {:?}",
        bad_res.diagnostics
    );
    Ok(())
}
