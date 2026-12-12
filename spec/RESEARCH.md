# 調査メモ（一次情報のみ、確認日 2026-12-12）

- Lean 4: 依存型理論に基づく定理証明系であり、証明項を検査する
  最小カーネルを持つ。Apache-2.0。
  出典: https://lean-lang.org/doc/reference/4.36.0/ および
  https://lean-lang.org/theorem_proving_in_lean4/Introduction/
  本プロジェクトへの含意: 言語・仕様・証明を同一基盤に置ける。
  ただしカーネルと仕様定義はTCBに残る（TRUST_BOUNDARY.md）。
- seL4: 抽象仕様からC実装までの機能正当性証明を持つマイクロカーネル。
  権限は capability（偽造不能トークン）で与えられる。64bit RISC-V
  構成にもバイナリまでの機能正当性証明とセキュリティ証明がある旨が
  公式FAQにある。カーネルはGPLv2（ユーザーレベルは緩いライセンス）。
  出典: https://www.sel4.com/About/FAQ.html および
  https://cacm.acm.org/research/sel4-formal-verification-of-an-operating-system-kernel/
  本プロジェクトへの含意: (1) capability 方式はM3の参照点として妥当。
  (2) seL4自体はGPLv2のため、Apache-2.0で出す本OSへコードを取り込む
  ことはせず、設計参照に留める。(3) 証明範囲は「仕様への一致」で
  あって仕様の妥当性そのものではない点は本プロジェクトも同じ。

未調査（次回以降）: CakeML、CompCert、F*/Low*、WebAssembly の
検証済み実行系、TLA+ の役割分担。未確認のまま主張しない。
