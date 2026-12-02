# Yuzu

Yuzu（拡張子 `.yuzu`）は、ECMAScript Modules（`.mjs`）へ直接コンパイルされる静的型付けプログラミング言語です。  
小さな直交する言語コア（行多相・多相バリアント・不透明型・透過エフェクト・`async`/`Task`・`comptime`）から、実用的な型健全性と JavaScript 親和性を両立します。

コンパイラおよびツールチェーンは **Rust** で実装し、**長期的な保守性・健全性の検証容易性・ツール拡張性**を最優先に設計しています。

## 設計原則

1. **実用的な型健全性（Pragmatic Type Soundness）**: すべての値・関数・例外・非同期処理に正確な型を与え、暗黙の型変換や暗黙の `null`/`undefined` を排除する。ルート `pub (async) fn main` での未処理 `Throw` や未消費 `Task` は許容しつつ、安全にハンドリングしたい箇所では網羅的かつ型安全に記述できる。
2. **単一化ベースの明示的型推論**: 暗黙の部分型付けを持たず、パラメトリック多相と行多相（レコード・バリアント・エフェクト）の単一化で型を決定する。
3. **モジュール境界による明確な責務分離**: コンパイラ内部も言語自体も小さく直交する部品の合成として構成し、各フェーズの不変条件を型とテストで固定する。
4. **ゼロコスト消去と人間可読な ESM 出力**: 型情報や不透明型を完全消去し、大規模ランタイムなしで動作する 1 ファイル 1 モジュールの `.mjs` を生成する。

## ドキュメント

すべての仕様・アーキテクチャ・設計・開発運用ドキュメントは [`docs/`](./docs/README.md) に整理されています。

| カテゴリ | エントリーポイント | 内容 |
| :--- | :--- | :--- |
| **全体索引** | [`docs/README.md`](./docs/README.md) | ドキュメント構成、読み順、保守・更新ルール |
| **言語仕様** | [`docs/spec/language-spec.md`](./docs/spec/language-spec.md) | Yuzu 言語仕様書（正本） |
| **アーキテクチャ** | [`docs/architecture/overview.md`](./docs/architecture/overview.md) | パイプライン、IR 階層、技術選定と設計根拠 |
| **ディレクトリ構造** | [`docs/architecture/directory-structure.md`](./docs/architecture/directory-structure.md) | Cargo ワークスペース、クレート依存規則、リポジトリ構成 |
| **詳細設計** | [`docs/design/`](./docs/README.md#詳細設計docsdesign) | フロントエンド、型システム、エフェクト、Comptime、JS 生成、診断/CLI |
| **AI エージェント規約** | [`AGENTS.md`](./AGENTS.md) | AI 駆動開発の行動契約・禁止事項・必須検証コマンド・参照マップ |
| **開発・品質・テスト** | [`workflow.md`](./docs/contributing/workflow.md) / [`standards.md`](./docs/contributing/standards.md) / [`testing.md`](./docs/contributing/testing.md) | Conventional Commits、GitHub Issues 運用、ガードレール、ドキュメント＆コメント規約、テスト戦略（入口：[`CONTRIBUTING.md`](./CONTRIBUTING.md)） |

## ライセンス

本プロジェクトは、以下のいずれかのライセンスの下でデュアルライセンスされています：

- [MIT License](./LICENSE-MIT)
- [Apache License, Version 2.0](./LICENSE-APACHE)

利用者およびコントリビュータは、目的に応じてどちらか一方のライセンスを選択できます。
