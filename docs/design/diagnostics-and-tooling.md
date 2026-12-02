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
| `E0400`–`E0499` | `yuzu_ty`, `yuzu_analysis` | 未宣言 `Ask`/`Throw`（`E0401`/`E0402`）、`match` 非網羅（`E0410`）、`catch` 不正タグ（`E0411`）、`await` 文脈違反（`E0420`） |
| `E0500`–`E0599` | `yuzu_comptime`, `yuzu_ty`, `yuzu_analysis` | ステップ上限超過・循環 `const` 初期化（`E0501`）、`Compile::error`（`E0502`）、非定数条件（`E0503`）、特殊化上限超過（`E0504`）、リフレクション対象外（`E0510`）、`callDecl` 対象不在（`E0511`） |
| `W0xxx` | `yuzu_ty`, `yuzu_analysis` | 未使用 `Ask` 宣言（`W0401`）、未使用 `Throw` 宣言（`W0402`）、到達不能 `match`/`catch` アーム（`W0410`） |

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
| `outDir` | 任意 | `"dist"` | `.mjs` / `_std/` の出力先ディレクトリ |

- 上記 4 フィールド以外の未知キー、および `name`・`version`・`srcDir`・`outDir` の空文字／空白のみ指定はスキーマ検証エラー（`E0002`）とする（タイポ・意図しない設定拡張の防止）。
- `yuzu.json` が存在しない単一ファイル実行（例：`yuzu check foo.yuzu`）もシームレスにサポートする（`"./"`, `"../"`, `"std:"`, `"npm:"` が利用可能、`"#/"` 参照時のみ `yuzu.json` 不在エラー）。

---

## 3. CLI・ドライバ構成（`yuzu_driver` / `yuzu_cli`）

### 3.1 `yuzu_driver` モジュール構成
- `lib.rs`: 単一ファイル・プロジェクト全体のコンパイル統括 API（`compile_source*`, `compile_project_entry*`, `build_file*`）
- `manifest.rs`: `yuzu.json` 探索・パース・未知フィールド検証（`E0002`）
- `graph.rs`: `ModuleGraph` による推移的 `.yuzu` インポート探索（BFS）と統一パス正規化
- `emit_fs.rs`: 出力パス境界検証（`outDir` 脱出・`_std/` 予約パス衝突・コンパイル済み `.mjs` 衝突の `E0003` および相対 `extern` ファイル不在の `E0001` を `check`/`build` 共通で検出）と `.mjs` / `extern` / `_std/*.mjs` ファイル書き出し

### 3.2 `yuzu_cli` モジュール構成とコマンド
- `main.rs`: `clap` ベースのサブコマンド解析、`yuzu run` 実行（プロジェクトルート／エントリディレクトリ配下の自動回収一時ディレクトリへビルドして `node_modules` を解決、Node.js 終了コード伝播・起動エラーコンテキスト付与）
- `render.rs`: ゼロコピー `MultiFileCache<'src>` による `ariadne` マルチファイル診断描画と `--message-format json` 出力

```text
yuzu check   <file.yuzu> [--comptime-limit <n>] [--message-format human|json]
yuzu build   <file.yuzu> [--out-dir <dir>] [--comptime-limit <n>] [--message-format human|json]
yuzu run     <file.yuzu> [--comptime-limit <n>]       # 一時ディレクトリへビルドし Node.js で直接実行
yuzu explain <E0xxx|W0xxx>                            # エラーコードの概要を表示
```

### 終了コード規約
- `0`: 成功（警告のみ含む）
- `1`: コンパイルエラー（ソースコード側の問題）
- `2`: CLI 引数エラー・不明なエラーコード・I/O エラー
- `yuzu run` 実行時: 生成した `.mjs` をそのまま Node.js で実行し（トップレベル文を実行）、Node.js プロセスが非 0 で終了した場合はその終了コードをそのまま伝播する

---

## 4. 組み込み標準ライブラリ設計（`yuzu_std` / `yuzu_js::runtime_assets`）

- `yuzu_std` はインポート可能な標準モジュール（`std:async`, `std:ffi`, `std:json`, `std:type`）・組み込み型（`Unknown`, `Json::Value`）・プリリュード／標準組み込み関数メタデータ（`StdBuiltinFn` / `StdBuiltinMeta` / `BuiltinArity`）・ランタイムファイル依存関係（`StdRuntimeFile::deps()`）を提供する純粋メタデータクレートとして保つ。
- 最小 JS ランタイム補助（`std/runtime/*.mjs`）のソース埋め込みは `yuzu_js::runtime_assets` が所有し、ランタイム変更時の再ビルド範囲を最小化する。
- `std:json` の `Json::decode<T>` / `Json::encode<T>` は `yuzu_ty::json_spec` で型構造に応じた TIR へ特殊化し、生の JSON 文字列 ⇔ `Json::Value` 変換部分のみ `std/runtime/json_bridge.mjs` に委譲する。

---

## 5. 将来のツール拡張性（Formatter / Doc / LSP）

クレート依存 DAG を単方向に固定しているため、言語コアを書き換えることなくエコシステムを拡張できます。

1. **フォーマッタ（`yuzu_fmt`）**:
   - `yuzu_syntax` の Lossless CST を直接読み、コメント（`//`, `/* */`, `///`）を 1 文字も失わずに整形できる。
2. **ドキュメント生成（`yuzu_doc`）**:
   - `yuzu_hir` に保持されたドキュメントコメントと公開宣言から API リファレンスを生成できる。
3. **Language Server（`yuzu_lsp`）**:
   - フロントエンド〜型検査クレートが純粋なインメモリ入力（`&str` / `SourceFile`）で動作するため、リアルタイム診断・ホバー表示・定義ジャンプ・補完を `yuzu_driver` 上位層として追加できる。
