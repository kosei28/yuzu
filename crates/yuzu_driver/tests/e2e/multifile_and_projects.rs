use crate::common::{TestTempDir, run_mjs_main, run_node_esm, run_yuzu_e2e};
use std::fs;
use yuzu_driver::build_file;

#[test]
fn e2e_multifile_project_opaque_boundary_and_cycle_detection()
-> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let projects_root = manifest_dir.join("../../tests/projects");

    // 1. Build and execute multi-file `opaque_boundary` project on Node.js
    let entry = projects_root.join("opaque_boundary/src/main.yuzu");
    let out_dir = TestTempDir::new("opaque_proj")?;

    let (res, mjs_path) = build_file(&entry, &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected errors in opaque_boundary/main.yuzu: {:?}",
        res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing entry .mjs")?;

    let val = run_mjs_main(&mjs_path)?;
    assert_eq!(val["ok"], "alice@yuzu.dev");
    assert_eq!(val["missing"], true);
    assert_eq!(val["sub"], "bob@yuzu.dev");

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
fn e2e_spec_section_10_order_api_executes_on_nodejs() -> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let entry = manifest_dir.join("../../tests/projects/order_api/src/api/create_order.yuzu");
    let out_dir = TestTempDir::new("spec10_order_api")?;

    let (res, mjs_path) = build_file(&entry, &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected compile errors in Spec §10 order_api: {:?}",
        res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing create_order.mjs")?;

    let runner = format!(
        r#"
import {{ pathToFileURL }} from 'node:url';
const api = await import(pathToFileURL({}).href);

const saved = [];
const metricEvents = [];
let seq = 0;

const ctx = {{
  db: {{
    async saveOrder(id, email, payment, note) {{
      saved.push({{ id, email, payment, note }});
    }},
  }},
  idGen: {{
    nextUuid() {{
      seq += 1;
      return `uuid-${{seq}}`;
    }},
  }},
  metrics: {{
    async increment(name) {{
      metricEvents.push(name);
    }},
  }},
}};

const port = api.serverPort();

// 1. Valid credit_card order with note
const r1 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "alice@yuzu.dev",
  payment: {{ payment_method: "credit_card", type: "visa", last4: "4242" }},
  note: "leave at door",
}}));

// 2. Valid bank_transfer order with omitted optional note
const r2 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "bob@yuzu.dev",
  payment: {{ payment_method: "bank_transfer", bank_code: "0001" }},
}}));

// 3. Invalid JSON syntax -> 400
const r3 = await api.handlePostOrder(ctx, "{{not json");

// 4. Invalid email (missing '@') -> 422 with addr
const r4 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "bad-email",
  payment: {{ payment_method: "bank_transfer", bank_code: "0001" }},
}}));

// 5. Invalid payment -> 422
const r5 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "ok@yuzu.dev",
  payment: {{ payment_method: "crypto" }},
}}));

// Allow background metric tasks to flush microtasks
await new Promise((r) => setTimeout(r, 20));

console.log(JSON.stringify({{
  port,
  r1: {{ status: r1.status, body: JSON.parse(r1.body) }},
  r2: {{ status: r2.status, body: JSON.parse(r2.body) }},
  r3: {{ status: r3.status, body: JSON.parse(r3.body) }},
  r4: {{ status: r4.status, body: JSON.parse(r4.body) }},
  r5: {{ status: r5.status, body: JSON.parse(r5.body) }},
  saved,
  metricEvents,
}}));
"#,
        serde_json::to_string(&mjs_path.to_string_lossy())?
    );

    let output = run_node_esm(&runner)?;
    assert!(
        output.status.success(),
        "node failed for Spec §10 order_api:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );

    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["port"], 8080);
    assert_eq!(val["r1"]["status"], 201);
    assert_eq!(val["r1"]["body"]["orderId"], "uuid-1");
    assert_eq!(val["r2"]["status"], 201);
    assert_eq!(val["r2"]["body"]["orderId"], "uuid-2");
    assert_eq!(val["r3"]["status"], 400);
    assert_eq!(val["r3"]["body"]["error"], "malformed_json");
    assert_eq!(val["r4"]["status"], 422);
    assert_eq!(val["r4"]["body"]["error"], "invalid_email");
    assert_eq!(val["r4"]["body"]["addr"], "bad-email");
    assert_eq!(val["r5"]["status"], 422);
    assert_eq!(val["r5"]["body"]["error"], "invalid_payment");
    assert_eq!(val["saved"].as_array().map(Vec::len), Some(2));
    assert_eq!(val["saved"][0]["email"], "alice@yuzu.dev");
    assert_eq!(
        val["saved"][0]["payment"],
        serde_json::json!({ "type": "Card", "value": { "brand": "visa", "last4": "4242" } })
    );
    assert_eq!(
        val["saved"][0]["note"],
        serde_json::json!({ "type": "Some", "value": "leave at door" })
    );
    assert_eq!(
        val["saved"][1]["payment"],
        serde_json::json!({ "type": "Bank", "value": { "bankCode": "0001" } })
    );
    assert_eq!(
        val["saved"][1]["note"],
        serde_json::json!({ "type": "None" })
    );
    assert_eq!(
        val["metricEvents"],
        serde_json::json!(["order.created", "order.created"])
    );
    Ok(())
}

#[test]
fn e2e_crossfile_specialization_scc_proto_and_ctfe_soundness()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Single-file soundness:
    //    - Deep structural types > 16 levels (D16<Int> vs D16<String>) do not collide in specialization cache.
    //    - Recursive JSON type with Ask + Throw opaque parser propagates effects & WithCtx ABI across SCC.
    //    - Multiple specializations of `id<comptime T: type>` & heterogeneous `comptime for` keep isolated `local_tys`.
    //    - `"__proto__"` key round-trips cleanly in `Json::Value` & `Dict`.
    //    - 1-field shorthand `{ inner, }` works when `inner` itself is a Record.
    //    - CTFE `match` preserves mutations to outer `let mut` variables.
    let src = r#"
from "std:json" use Json;
from "std:type" use Type;

pub mod Secret {
  pub opaque type T = String;

  pub fn parseJson(v: Json::Value) -> T ! { Ask<{ prefix: String }>, Throw<[#BadSecret]> } {
    let { prefix } = perform Ask();
    match v {
      #Str(s) => prefix ++ s,
      _       => throw #BadSecret,
    }
  }

  pub fn toStr(s: T) -> String { s }
  pub fn fallback() -> T { "fallback" }
}

type Node = {
  children: Array<Node>,
  secret: Secret::T,
};

type D4<T> = Array<Array<Array<Array<T>>>>;
type D16<T> = D4<D4<D4<D4<T>>>>;

fn idWithLet<comptime T: type>(x: T) -> T {
  let y = x;
  y
}

fn heteroFieldCount<comptime T: type>(raw: String) -> Int {
  let mut count = 0;
  comptime for f in Type::fields(T) {
    let ft = f.ty;
    let ok = try {
      let _v = Json::decode<ft>(raw);
      true
    } catch _ {
      _ => false,
    };
    if ok || String::len(f.name) > 0 {
      count = count + 1;
    }
  }
  count
}

pub comptime fn sumOpts(xs: Array<Option<Int>>) -> Int {
  let mut acc = 0;
  for x in xs {
    match x {
      #Some(n) => { acc = acc + n; },
      #None    => (),
    }
  }
  acc
}

pub const SUM_CONST: Int = sumOpts([#Some(10), #None, #Some(20)]);

pub fn main() -> {
  nodeRoot: String,
  nodeChild: String,
  arrNodeFirst: String,
  idInt: Int,
  idStr: String,
  protoRoundTrip: String,
  nestedShorthand: Int,
  ctfeMatchSum: Int,
  deepNoCollision: Bool,
  heteroFields: Int,
} {
  let (nodeRoot, nodeChild, arrNodeFirst) = provide { prefix: "sec:" } {
    let n = try {
      Json::decode<Node>("{\"children\":[{\"children\":[],\"secret\":\"leaf\"}],\"secret\":\"root\"}")
    } catch _ {
      _ => { children: [], secret: Secret::fallback() },
    };
    let arr = try {
      Json::decode<Array<Node>>("[{\"children\":[],\"secret\":\"solo\"}]")
    } catch _ {
      _ => [],
    };
    let childStr = match Array::get(n.children, 0) {
      #Some(c) => Secret::toStr(c.secret),
      #None    => "none",
    };
    let arrStr = match Array::get(arr, 0) {
      #Some(c) => Secret::toStr(c.secret),
      #None    => "none",
    };
    (Secret::toStr(n.secret), childStr, arrStr)
  };

  let idInt = idWithLet<Int>(41) + 1;
  let idStr = idWithLet<String>("ok");

  let protoRoundTrip = try {
    let jv = Json::decode<Json::Value>("{\"__proto__\":{\"admin\":true},\"a\":1}");
    Json::encode<Json::Value>(jv)
  } catch _ {
    _ => "err",
  };

  let inner = { a: 99 };
  let outer: { inner: { a: Int } } = { inner, };
  let nestedShorthand = outer.inner.a;

  // Verify D16<Int> and D16<String> do NOT collide on DepthCap!
  let deepNoCollision = try {
    let _ints = Json::decode<D16<Int>>("[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]");
    let _bad = Json::decode<D16<String>>("[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]");
    false
  } catch _ {
    #TypeMismatch(_) => true,
    _                => false,
  };

  {
    nodeRoot,
    nodeChild,
    arrNodeFirst,
    idInt,
    idStr,
    protoRoundTrip,
    nestedShorthand,
    ctfeMatchSum: SUM_CONST,
    deepNoCollision,
    heteroFields: heteroFieldCount<{ a: Int, b: String }>("1"),
  }
}
"#;
    let res = run_yuzu_e2e("crossfile_specialization_single", src)?;
    assert_eq!(res["heteroFields"], 2);
    assert_eq!(res["nodeRoot"], "sec:root");
    assert_eq!(res["nodeChild"], "sec:leaf");
    assert_eq!(res["arrNodeFirst"], "sec:solo");
    assert_eq!(res["idInt"], 42);
    assert_eq!(res["idStr"], "ok");
    let proto_parsed: serde_json::Value =
        serde_json::from_str(res["protoRoundTrip"].as_str().unwrap_or("{}"))?;
    assert_eq!(proto_parsed["a"], 1);
    assert_eq!(proto_parsed["__proto__"]["admin"], true);
    assert_eq!(res["nestedShorthand"], 99);
    assert_eq!(res["ctfeMatchSum"], 30);
    assert_eq!(res["deepNoCollision"], true);

    // 2. Multi-file specialization and opaque boundary checks:
    //    - Cross-file `pub fn<comptime T: type>` calling both `Json::encode<T>` and a private helper links cleanly.
    //    - Private inline `mod secret` re-exporting `T` blocks cross-file `Type::callDecl` with `E0511`.
    let tmp = TestTempDir::new("crossfile_specialization_multi")?;
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "crossfile-spec", "version": "0.1.0", "srcDir": "src", "outDir": "dist" }"#,
    )?;
    fs::write(
        tmp.join("src/util.yuzu"),
        r#"
from "std:json" use Json;

const TAG: String = "wrapped:";

fn privPrefix(s: String) -> String {
  TAG ++ s
}

pub fn encodeWrap<comptime T: type>(x: T) -> String {
  privPrefix(Json::encode<T>(x))
}

pub fn utilSelfCall() -> String {
  encodeWrap<Int>(1)
}

mod secret {
  pub opaque type T = String;
  pub fn unsafeForge(s: String) -> T { s }
}

pub use secret::{T as Token};
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "./util.yuzu" use { encodeWrap, utilSelfCall };

pub fn main() -> { fromUtil: String, fromMain: String } {
  {
    fromUtil: utilSelfCall(),
    fromMain: encodeWrap<Int>(42),
  }
}
"#,
    )?;
    let out_dir = tmp.join("dist");
    let (build_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !build_res.has_errors(),
        "cross-file specialization failed: {:?}",
        build_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let cross_val = run_mjs_main(&mjs_path)?;
    assert_eq!(cross_val["fromUtil"], "wrapped:1");
    assert_eq!(cross_val["fromMain"], "wrapped:42");

    // Cross-file `Type::callDecl` on private-mod-reexported opaque type must fail with E0511.
    fs::write(
        tmp.join("src/exploit.yuzu"),
        r#"
from "./util.yuzu" use { Token };
from "std:type" use Type;

fn exploit<comptime X: type>(s: String) -> X {
  Type::callDecl(X, "unsafeForge", s)
}

pub fn bad() -> Token {
  exploit<Token>("forged")
}
"#,
    )?;
    let exploit_res = yuzu_driver::compile_project_entry(&tmp.join("src/exploit.yuzu"), false)?;
    assert!(
        exploit_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0511),
        "expected E0511 for private-mod Type::callDecl exploit, got: {:?}",
        exploit_res.diagnostics
    );
    Ok(())
}
