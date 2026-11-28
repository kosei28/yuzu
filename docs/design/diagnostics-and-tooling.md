# 診断エラー・CLI・プロジェクト設定・ツール拡張設計

本ドキュメントは、開発者体験（DX）と長期保守性の柱となる診断システム（`yuzu_diagnostics`）、`yuzu.json` プロジェクト設定、CLI（`yuzu_cli`）、組み込み標準ライブラリ配布（`yuzu_std`）、および将来のフォーマッタ・LSP 拡張設計を定義します。

---

## 1. 診断システム設計（`yuzu_diagnostics`）

保守性の高いコンパイラでは、エラーメッセージ自体を「ユーザー向け API」として設計します。

### 1.1 表示層非依存のデータモデル

```rust
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: ErrorCode,             // 例: E0310, W0410
    pub severity: Severity,          // Error | Warning | Note
    pub message: String,             // 簡潔な 1 行要約
    pub labels: Vec<Label>,          // 複数ファイル対応のプライマリ / セカンダリスパン
    pub notes: Vec<String>,          // 型展開の補足・因果説明
    pub suggestions: Vec<Suggestion>,// 機械適用可能な修正候補（LSP Quick Fix 用）
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Label {
    pub span: Span,                  // FileId + TextRange
    pub style: LabelStyle,           // Primary | Secondary
    pub message: String,
}
```

### 1.2 エラーコード体系（フェーズ別プレフィックス）

コード帯域をクレート責務と 1 対 1 に対応させ、エラーの発生源を即座に特定できるようにします。

| 帯域 | 担当クレート | カテゴリ例 |
| :--- | :--- | :--- |
| `E0001`–`E0099` | `yuzu_driver` | `yuzu.json` 設定不正、ファイル読み込み失敗、モジュール指定子形式不正 |
| `E0100`–`E0199` | `yuzu_syntax`, `yuzu_hir` | 字句エラー（未終端コメント・文字列）、構文エラー、安全整数範囲超過 |
| `E0200`–`E0299` | `yuzu_resolve` | 循環インポート（`E0201`）、未定義識別子、重複定義、可視性違反、Private-in-Public（`E0208`） |
| `E0300`–`E0399` | `yuzu_ty` | 型不一致、レコード行不足/余剰（`E0310`）、Lacks 制約違反、不透明型境界違反（`E0320`）、無ガード再帰型（`E0330`）、演算子型曖昧（`E0340`） |
| `E0400`–`E0499` | `yuzu_ty`, `yuzu_analysis` | 未宣言 `Ask`/`Throw`（`E0401`/`E0402`）、`match` 非網羅（`E0410`）、`await` 文脈違反（`E0420`）、`detach` 未捕捉エラー（`E0421`）、`Task` Must-Use 違反（`E0430`） |
| `E0500`–`E0599` | `yuzu_comptime` | ステップ上限超過（`E0501`）、`Compile::error`（`E0502`）、非定数条件、リフレクション対象外（`E0510`）、`callDecl` 対象不在（`E0511`） |
| `W0xxx` | 全クレート | 未使用変数、到達不能 `match` アーム（`W0410`）、未使用 `Ask` 宣言等 |

### 1.3 行多相・エフェクト・不透明型で特に丁寧にする診断ポイント
- **行の差分表示**: 巨大レコード全体を比較表示するのではなく、「不足フィールド: `updatedAt: Int`」「余剰フィールド: `legacyId`」「型不一致フィールド `email`: 期待 `Email::T`, 実際 `String`」のように構造化差分を表示する。
- **不透明型のヒント**: 基底型との不一致時は、不透明型の定義箇所をセカンダリラベルで指し、定義モジュール側の関数経由で変換すべきことを `note` に明記する。
- **Comptime スタックトレース**: `Json::decode<CreateOrderInput>` 内部で `Compile::error` や型エラーが発生した場合、「呼び出し元 → 特殊化 `Json::decode<CreateOrderInput>` → フィールド `email: Email::T`」の展開経路を `notes` として添付する。

---

## 2. プロジェクト設定ファイル（`yuzu.json`）

仕様 §6.4 の `"#/*.yuzu"` 解決および出力先指定を担う**最小スキーマ**を定義します。モジュール解決モードや型検査挙動を切り替える分岐設定は `yuzu.json` に一切持たせず、プロジェクト間の言語方言化を防ぎます。

```json
{
  "name": "my-yuzu-app",
  "version": "0.1.0",
  "srcDir": "src",
  "outDir": "dist"
}
```

| フィールド | 必須 | デフォルト | 説明 |
| :--- | :---: | :--- | :--- |
| `name` | 必須 | — | プロジェクト識別名 |
| `version` | 必須 | — | プロジェクトバージョン（SemVer） |
| `srcDir` | 任意 | `"src"` | `"#/*.yuzu"` の基準ディレクトリ（ソースルート） |
| `outDir` | 任意 | `"dist"` | `.mjs` / `.mjs.map` / `_std/` の出力先ディレクトリ |

- 上記 4 フィールド以外の未知キーはスキーマ検証エラー（`E0002`）とする（タイポ・意図しない設定拡張の防止）。
- `yuzu.json` が存在しない単一ファイル実行（例：`yuzu check foo.yuzu`）もシームレスにサポートする（`"./"`, `"../"`, `"std:"`, `"npm:"` が利用可能、`"#/"` 参照時のみ `yuzu.json` 不在エラー）。

---

## 3. CLI インターフェース設計（`yuzu_cli`）

```text
yuzu build   [path] [--out-dir <dir>] [--no-source-map] [--comptime-limit <n>] [--strict-warnings] [--jobs <n>] [--message-format human|json]
yuzu check   [path] [--comptime-limit <n>] [--strict-warnings] [--message-format human|json]
yuzu run     <file.yuzu> [-- <args...>]               # 一時ディレクトリへビルドし Node.js で直接実行
yuzu init    [dir]                                    # 最小の yuzu.json + src/main.yuzu 生成
yuzu fmt     [path] [--check]                         # （M5）Lossless CST ベースのコード整形
yuzu explain <E0xxx>                                  # エラーコードの詳細解説・修正例を表示
```

### 終了コード規約
- `0`: 成功（警告のみ含む、`--strict-warnings` 未指定時）
- `1`: コンパイルエラー（ソースコード側の問題）
- `2`: CLI 引数エラー・`yuzu.json` 破損・I/O エラー
- `101`: 内部コンパイラエラー（ICE — バグ報告テンプレート付きで表示）

---

## 4. 組み込み標準ライブラリ設計（`yuzu_std`）

- `std/` 配下の `.yuzu` ソースおよび最小 JS ブリッジ（`std/runtime/*.mjs`）を `include_str!` でコンパイラバイナリへ埋め込む（外部ファイル配置ミスによる動作不良をゼロにする）。
- コンパイラ起動時、`std:prelude`, `std:core`, `std:async`, `std:ffi`, `std:json`, `std:type` を仮想 `FileId` として登録し、通常のユーザーファイルと同じフロントエンド・型チェッカを通過させる（ドッグフーディングによる品質保証！）。
  - ※ 起動高速化のため、ビルド時（または初回起動時）に標準ライブラリのパース済み結果・`ModuleInterface` をキャッシュする。
- `std:json` 自体は Yuzu の `comptime T: type` と `std:type` を用いて Yuzu で実装し、生の JSON 文字列 ⇔ `Json::Value` 変換部分のみ極小 `extern`（`std/runtime/json_bridge.mjs`）に委譲する。

---

## 5. 将来のツール拡張性（Formatter / Doc / LSP）

初期アーキテクチャで以下を組み込んでいるため、言語コアを書き換えることなくエコシステムを拡張できます。

1. **フォーマッタ（`yuzu_fmt`）**:
   - `yuzu_syntax` の Lossless CST を直接読み、コメント（`//`, `/* */`, `///`）を 1 文字も失わずに Wadler-Lindig 系の Doc レイアウトアルゴリズムで整形する。
2. **ドキュメント生成（`yuzu_doc`）**:
   - `yuzu_hir` に保持された `ItemDoc`（`///`）と `ModuleInterface` の公開シグネチャから HTML / Markdown API リファレンスを生成する。
3. **Language Server（`yuzu_lsp`）**:
   - `yuzu_driver::CompilerDb` にインメモリファイルオーバーレイ（`vfs.set_file_text(file_id, text)`）を差し込むだけで、リアルタイム診断・ホバー型/エフェクト表示・定義ジャンプ・不透明型の公開関数補完を提供できる。
   - クエリ粒度をさらに細かくする必要が生じた段階で、`CompilerDb` の内部実装のみを `salsa` へ段階移行可能（[ADR-0001](../adr/0001-multi-crate-query-ready-architecture.md)）。
