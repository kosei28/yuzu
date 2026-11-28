# Architecture Decision Records (ADR)

本ディレクトリには、Yuzu コンパイラ設計における**不可逆性が高く、長期的な保守性に大きく影響するアーキテクチャ上の意思決定**を記録します。

## 運用ルール

1. **記録対象**: クレート境界、IR 構成、型システムアルゴリズム、ランタイム ABI、主要依存ライブラリの採用・変更。
2. **不変性（Append-Only）**: 採用済みの ADR は後から書き換えず、方針を変更する場合は新しい連番 ADR を起票し、旧 ADR のステータスを `Superseded by ADR-XXXX` に更新する。
3. **記述項目**: 「背景（Context）」「決定（Decision）」「比較した代替案（Alternatives）」「結果・トレードオフ（Consequences）」を必ず明記する。

## ADR 一覧

| 番号 | タイトル | ステータス | 概要 |
| :--- | :--- | :--- | :--- |
| [ADR-0001](./0001-multi-crate-query-ready-architecture.md) | マルチクレート分割とクエリ指向ドライバ設計 | Accepted | 初期から Salsa に密結合せず、DAG 分割 + `ModuleInterface` ハッシュ + `CompilerDb` 境界を採用 |
| [ADR-0002](./0002-lossless-cst-with-arena-hir.md) | Lossless CST（`rowan`）と Arena HIR の二層フロントエンド | Accepted | 手書きパーサで `rowan` CST を構築しつつ、意味解析以降は `la-arena` HIR で純粋処理 |
| [ADR-0003](./0003-remy-row-unification-with-lacks.md) | Rémy 方式の行多相単一化と Lacks 制約の採用 | Accepted | JS オブジェクトのキー一意性と健全性を守るため、Scoped Labels ではなく Lacks 制約を採用 |
| [ADR-0004](./0004-interleaved-comptime-specialization.md) | 型検査と Comptime 特殊化の協調（オンデマンド特殊化） | Accepted | `Json::decode<T>` 等の `Throw` エフェクト伝播を健全に扱うため、`ComptimeEngine` 経由で協調実行 |
| [ADR-0005](./0005-effect-abi-and-js-runtime-strategy.md) | エフェクト呼び出し規約（ABI）と最小 JS ランタイム戦略 | Accepted | Pure / `Ask` / Effect-Polymorphic の明示 ABI と、`$yuzuSpawn`・極小 `_std/` ランタイム構成 |
