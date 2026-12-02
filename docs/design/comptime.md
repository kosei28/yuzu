# コンパイル時評価・特殊化設計（`yuzu_comptime`）

本ドキュメントは、Yuzu の単一言語コンパイル時計算（`comptime fn`、`const`、`comptime T: type`、`comptime if` / `comptime for`、`std:type` リフレクション、`std:json` 展開）の詳細設計を定義します。  
対応仕様：[`language-spec.md` §7, §8.2](../spec/language-spec.md)

> **設計根拠（オンデマンド協調と DIP）**: `Json::decode<T>` やユーザー定義 `comptime T: type` 関数が内部の `Type::callDecl` 経由で送出する `Throw`/`Ask` エフェクトは特殊化を展開して初めて確定し、呼び出し元の `try ... catch` 型検査・網羅性検査に影響します。そのため「型検査後に一括展開」する直列パイプラインではなく、`yuzu_ty` が `trait ComptimeEngine` を定義し `yuzu_comptime` が実装する DIP 構成で型検査と特殊化をオンデマンド協調させます。

---

## 1. Comptime の 2 つの役割と設計原則

Yuzu の `comptime` は、複雑なマクロ構文や型レベル専用言語を導入せずに、以下の 2 つを通常の Yuzu 構文だけで統一実現します。

1. **CTFE（Compile-Time Function Evaluation / 定数評価）**:
   - `const` 初期化式および `comptime fn`（例：`Port::lit(8080)`）をコンパイル時に決定論的に実行し、定数値へ畳み込む。条件違反時は `Compile::error(msg)` で呼び出し元スパンを指すコンパイルエラーを発行する。
2. **型リフレクション付き部分評価・特殊化（Monomorphization / Specialization）**:
   - `comptime T: type` パラメータを持つ関数（例：`Json::decode<CreateOrderInput>(rawBody)`）を、具体的な型 `T` に対して特殊化し、`comptime if` / `comptime for` / `std:type` 呼び出しを展開して通常の具体的な関数（TIR）を生成する。

### 絶対に守るべき 4 つの不変条件
- **完全決定論**: ネットワーク・ファイルシステム・時刻・乱数・FFI・`async` は `comptime` 内で一切禁止。同一入力は常に同一結果になる。
- **必ず終了する（Termination）**: ステップ数上限（燃料制）・再帰深度上限・特殊化深度上限により、無限ループや無限型展開でコンパイラがハングしない。
- **不透明型の完全保護**: `std:type` リフレクションは不透明型の定義モジュール外から基底型や内部構造を絶対に覗けない（公開規約関数 `hasDecl` / `callDecl` のみ許可）。
- **型検査との協調（Interleaving）**: 特殊化で生成されたコードが持つ `Throw<E>` / `Ask<R>` エフェクトは、呼び出し元の型検査へ正確に返却される。

---

## 2. 値評価エンジン（CTFE）

### 2.1 `ComptimeValue` 表現（`yuzu_ty::comptime_api`）

```rust
#[derive(Clone, Debug)]
pub enum ComptimeValue {
    Unit,
    Bool(bool),
    Int(i64),                        // 安全整数範囲 -(2^53 - 1)..=(2^53 - 1) を厳密検査
    Float(f64),
    BigInt(String),                  // 10 進文字列表現（比較・パターン照合時は正規化して同値判定）
    String(String),
    Tuple(Vec<ComptimeValue>),
    Array(Vec<ComptimeValue>),
    Record(FxIndexMap<Symbol, ComptimeValue>),
    Variant {
        tag: Symbol,
        payload: Option<Box<ComptimeValue>>,
    },
    /// 型リフレクション用の第一級型値（実行時値としては消去される）
    TypeVal(TyId),
    /// Type::fields が返すメタデータ
    FieldMeta { name: String, ty: TyId },
    /// Type::variants が返すメタデータ
    VariantMeta {
        tag: String,
        has_payload: bool,
        payload_ty: Option<TyId>,
    },
}
```

### 2.2 モジュール構成と TIR 直接評価（`yuzu_comptime`）

`yuzu_comptime` は HIR を再解釈せず、型検査済みの **TIR（`TirExpr` / `TirStmt` / `TirPat` / `TirFn` / `TirConst`）を直接評価**します。これにより演算子オーバーロード解決・レコード shorthand 展開・`Int`/`Float`/`BigInt` 数値型判別・`ComptimeValue` への型整合性検証がすべて `yuzu_ty` に一元化されます。

- `budget.rs`: `EvalBudget`、値ノード割り当て上限、呼び出しスタック追跡、構造化エラー `ComptimeError`、および RAII ガード（`CallFrameGuard` / `ConstEvalGuard`）
- `eval.rs`: ゼロコピー TIR インタプリタ（式・文・ガード付き OR パターン遅延 DFS バックトラック照合・`comptime fn` 呼び出し）と `LocalBindingsGuard`
- `ops.rs`: `ResolvedUnaryOp` / `ResolvedBinOp` の決定論的評価（安全整数範囲検査、Gleam 風整数除算 `b == 0 => 0`、`BigInt` 65,536-bit 上限、UTF-16 文字列比較）
- `builtins.rs`: `Compile::error`・`Int::div`/`rem`・`String::len`/`contains`・`Array::len`/`get`・`Type::*` 組み込み関数評価
- `reflect.rs`: `yuzu_ty::reflect` への委譲と `FieldMeta` / `VariantMeta` フィールドアクセス
- `lib.rs`: `DefaultComptimeEngine` と `ComptimeEngine` 実装

### 2.3 燃料管理（`FuelBudget`）

```rust
pub struct FuelBudget {
    pub remaining_steps: u64,        // デフォルト: 100_000（CLI --comptime-limit で上書き可）
    pub max_call_depth: u32,         // デフォルト: 256
    pub max_specializations: u32,    // デフォルト: 1_024（1 モジュールあたり）
}
```

- 各式評価・ループ反復・関数呼び出しごとに `consume_step()` を呼び出し、0 に達したら「コンパイル時評価のステップ上限を超過しました（無限ループの可能性があります）」エラー（`E0501`）を**評価スタックトレース付き**で報告する。
- モジュールレベルおよびローカル `const` 宣言は常に必須のコンパイル時評価（CTFE）を行い、評価結果へ折り畳む（非定数式・オーバーフロー・燃料切れは実行時フォールバックせず `E0501`/`E0502`/`E0503` でエラーとする）。
- `comptime fn` 自体は純粋同期関数であることを宣言時に検証する（`async`・`Ask`・`Throw`・`extern` 呼び出しを禁止）。
- `Compile::error(msg)` が実行されると、評価を即中断し、`msg` をメッセージ本文・呼び出し元（例：`Port::lit(99999)`）をプライマリスパン・`Compile::error` 位置をセカンダリラベルとした診断 `E0502` を発行する。

### 2.4 定数の JS 出力への置換
`const HTTP_PORT: Port::T = Port::lit(8080);` のように `comptime fn` が評価成功した場合：
- 評価済み `ComptimeValue::Int(8080)` を返却し、`yuzu_ty` が呼び出し元の期待型 `Port::T` を付与した TIR リテラルへ置換する。
- 生成 JS には `const HTTP_PORT = 8080;` のみが残る（`Port::lit` 関数自体は JS に出力されない完全ゼロコスト消去）。

---

## 3. `comptime T: type` 特殊化と型検査の協調フロー

`Json::decode<CreateOrderInput>(rawBody)` のような型リフレクション関数の処理フローを示します。

```mermaid
sequenceDiagram
    participant TC as TypeChecker (yuzu_ty)
    participant Cache as SpecializationCache (yuzu_ty)
    participant CT as ComptimeEngine (yuzu_comptime)

    TC->>TC: 呼び出し式 Json::decode<CreateOrderInput>(rawBody) を検出
    TC->>TC: 型引数 T = CreateOrderInput が具体型（未解決 ?T なし）であることを確認
    TC->>Cache: (DefId, CanonicalKey(CreateOrderInput)) を検索
    alt キャッシュヒット（または再帰型の展開中スタブ）
        Cache-->>TC: 既存の SpecializedFnId & Signature
    else キャッシュミス
        TC->>Cache: 先行登録（Tie-the-knot 用スタブ）
        TC->>CT: comptime if / comptime for 条件・反復式を TIR 評価依頼
        CT-->>TC: 確定 ComptimeValue（std:type は yuzu_ty::reflect 経由）
        TC->>TC: 展開済み本体を型検査・エフェクト推論し TirFn を確定
        TC->>Cache: 確定結果をキャッシュ保存
    end
    TC->>TC: 呼び出し元の AmbientEffects に確定 Throw/Ask を合流
```

> **責務境界**: `SpecializationCache` と特殊化展開・型検査ループは `yuzu_ty` 内部が所有し、`std:type` の型リフレクション述語・フィールド/バリアント抽出ロジックも純粋関数モジュール `yuzu_ty::reflect` に集約されています。`ComptimeEngine`（`yuzu_comptime`）は TIR 式・`comptime fn` の決定論的値評価と燃料管理に専念します。

### 3.1 `comptime if` と `comptime for` の部分評価規則

1. **`comptime if cond { then_branch } else { else_branch }`**（`else if` 連鎖可）:
   - 構文解析（CST）は両枝に対して行う。
   - `cond` をコンパイル時評価し、`ComptimeValue::Bool(b)` を得る（コンパイル時定数でなければエラー `E0503`）。
   - `b == true` なら `then_branch` のみを展開し、`else_branch` は**破棄し型検査・特殊化・コード生成を行わない**。
   - これにより `comptime if Type::isRecord(T) { ... Type::fields(T) ... }` のような型分岐が、`T = Int` のときでも `Type::fields(Int)` のエラーを起こさず安全に動作する。
2. **`comptime for item in iter_expr { body }`**:
   - `iter_expr` をコンパイル時評価し、`ComptimeValue::Array(elements)`（例：`Type::fields(T)` の結果配列）を得る。
   - 各要素 `elem` に対して `item` をコンパイル時定数環境へ束縛し、`body` を複製・展開（ループアンロール）して連結する。
   - アンロール中に `elem.name`（`String`）はレコードフィールド参照やキー比較のリテラルへ、`elem.ty`（`TypeVal`）は再帰呼び出し `decodeValue<elem.ty>(...)` の型引数へ直接埋め込まれる。
3. **混合ジェネリクス（`fn<comptime T: type, U, ..R>`）の特殊化**:
   - `comptime T: type` パラメータは通常の型／行パラメータより前に宣言しなければならない（順序違反は宣言時に `E0301`）。呼び出し箇所で `comptime` 型引数を確定したうえで残りの型／行パラメータを単一化・推論して特殊化する（先頭プレフィックスの `comptime` 型引数のみ明示して後続の通常型引数を省略することも可能）。
   - 特殊化キャッシュ（`SpecializeKey::UserFn`）はファイル・定義・呼び出し元のリフレクション可視性スコープ・正規化型引数組をキーとし、特殊化本体は定義モジュールの不透明境界（`transparent_scopes`）を保ちつつ呼び出し元の可視性スコープ（`reflect_caller_scopes`）を継承する。
   - エフェクト節を省略した `fn<comptime T: type>` は本体からエフェクトを推論し、`! {}` を明示した場合は純粋関数として検査する。明示的エフェクト節を持たない再帰的特殊化が `async` やエフェクト境界を跨ぐ場合は `E0503` で拒否する。

### 3.2 `std:type` リフレクション API と不透明型セキュリティ境界

| 組み込み関数 | 動作 | 不透明型 `T`（定義モジュール外）での挙動 |
| :--- | :--- | :--- |
| `Type::isOpaque(T)` | 不透明型なら `true` | `true` を返す（安全） |
| `Type::isRecord(T)` | レコード型なら `true` | **`false` を返す**（基底型がレコードでも漏洩させない） |
| `Type::fields(T)` | `Array<{ name: String, ty: type }>` を返す | レコード以外（外部不透明型含む）はコンパイルエラー `E0510` |
| `Type::isVariant(T)` | 多相バリアント型なら `true` | **`false` を返す** |
| `Type::variants(T)` | `Array<{ tag: String, hasPayload: Bool, payloadTy: type }>` | バリアント以外（外部不透明型含む）はコンパイルエラー `E0510` |
| `Type::isOption(T)` / `Type::inner(T)` | `Option<U>` 判定および `Option<U>` / `Array<U>` の内部型 `U` の取得 | `false`（不透明型の内部を覗かない） |
| `Type::isPrimitive(T)` / `Type::isTuple(T)` / `Type::isArray(T)` / `Type::isDict(T)` | プリミティブ・タプル・配列・辞書の判定 | `false` |
| `Type::hasDecl(T, name)` | 呼び出し元からアクセス可能な宣言 `name` が `T` の定義モジュールにあるか | 通常の可視性規則に従い `Bool` を返す（定義モジュール内は非公開も可、他ファイルからは公開到達可能な `pub` 宣言のみ） |
| `Type::callDecl(T, name, args...)` | 呼び出し元からアクセス可能な `T` の定義モジュールの関数 `<name>(args...)` への直接呼び出しノードへ展開 | 通常の可視性規則を満たす関数のみ展開。未定義・アクセス不可の場合はエラー `E0511` |

> **設計の要点**: `Type::callDecl(Email::T, "parseJson", val)` は、特殊化フェーズで通常の関数呼び出し TIR へと直接展開されます。そのため、`Email::parseJson` の引数型・戻り値型・`Throw<[#InvalidEmail(String) | #ExpectedString]>` はすべて既存の型チェッカによって自動検証・自動伝播されます。

### 3.3 再帰型（`Json::Value` や木構造）に対する Tie-the-Knot 特殊化

例えば `type Tree = [#Leaf | #Node({ left: Tree, right: Tree })]` に対して `Json::decode<Tree>(raw)` を呼んだ場合：

1. `(Json::decode, Tree)` の特殊化開始時に、内部値デコーダスタブ（`$yuzu_json_dec_val_<id>`、ユーザー定義特殊化関数は `$spec_<name>_<id>`）を純粋な初期エフェクト `EffectRow::pure()` でキャッシュに先行登録する。
2. 展開中に `Tree` のフィールド型として再び `Tree` が出現し、同じ値デコーダが再帰呼び出しされる。
3. キャッシュヒットにより無限展開を防ぎ、そのまま先行登録済み関数への直接再帰呼び出しを生成する。
4. 関数本体の型検査時に SCC 単位で再帰関数のエフェクト不動点（Fixpoint）を計算する：
   - 初期推定 `Throw = Empty` で本体を検査し、新規タグが増えなくなるまで反復（有限タグ集合のため通常 1〜2 回で収束）。
   - 仕様上、再帰的な `comptime` 特殊化で非有限に型が成長するケース（例：`Wrap<T>` が `Wrap<Array<T>>` を呼び続ける等）は `max_specializations` / 型サイズ上限で確実に検知してエラー `E0504` とする。

---

## 4. `std:json` の動作トレース（仕様 §10 との整合確認）

`Json::decode<T>` / `Json::encode<T>` は `yuzu_ty::json_spec/{decode,encode}.rs` が型構造に応じて専用 TIR 関数（`$yuzu_json_decode_<id>` / `$yuzu_json_encode_<id>`）を直接合成します。`Json::decode<CreateOrderInput>(rawBody)` の展開は以下の通りです：

1. `CreateOrderInput` は `{ email: Email::T, payment: Payment::T, note: Option<String> }`（レコード型）。
2. 生文字列を `std/runtime/json_bridge.mjs` 経由で `Json::Value` へパースし、レコード型の 3 フィールドを検証・変換する TIR を合成する：
   - `email`: 外部不透明型 `Email::T` に対し `resolve_type_decl` で `Email::parseJson` を解決し呼び出しを合成（`Throw` に `#InvalidEmail(String) | #ExpectedString` が合流）。
   - `payment`: 外部不透明型 `Payment::T` に対し `Payment::parseJson` を解決し呼び出しを合成（`Throw` に `#InvalidPayment` が合流）。
   - `note`: `Option<String>` に対し `#Null => #None`、その他は `String` としてデコード（`#Some(s)`）を合成（`Option<Option<T>>`・`Option<Json::Value>` や非有限 `Float` も型安全性を損なわないためコンパイルエラーとしない）。
3. 外部不透明型に `parseJson`（または `encode` 時の `toJson`）が未定義だった場合は `E0502` エラーを発行し、仕様 §9 の「未定義時はコンパイルエラー」を満たす。
4. 最終的に `create_order.mjs` 内へ、`CreateOrderInput` 専用の高速・人間可読なデコード関数が 1 つ生成される。
