# カーネル仕様（M3: スケジューラ＋Capability＋IPCモデル）

レーン2（VM・カーネル）担当。実装は `src/AxiomVM/Kernel.lean`（Lean 4）。
本書は設計仕様であり、証明済み・未証明・未実装を混同しない。

## 位置づけと信頼境界上の扱い

- ロードマップ M3「仮想 OS: プロセス・IPC・Capability・決定論的
  スケジューラ」の第一スライス。プロセスと決定論的ラウンドロビン
  スケジューラ、Capability の非増幅（attenuation のみ）をモデル化した。
- **これはモデルであり、言語・Proof Gate への執行機構の組み込みでは
  ない。** 権限モデルは信頼境界であるため、本モデルを Proof Gate や
  言語の効果系へ組み込む変更は、クエストスレッドで根拠付き提案を出し
  人間の承認を待つ（AGENTS.md 絶対条件）。現時点で既存の権限モデルは
  存在しないので、本スライスは既存機構の改変ではない。
- 意味保存の基準は引き続き `AxiomLang.Expr.eval` と VM の `exec`
  （`spec/VM.md`）。カーネルは VM 命令列を実行する層であり、言語意味論
  を変更しない。

## モデル

- `Cap`: `send chan` / `recv chan` / `spawn` / `emitLog`。
  チャネル名を持つが、IPC（送受信そのもの）は未実装。
- `Process`: pid、VM 命令列、プロセス私有の環境・スタック、
  スタック上限、Capability リスト。環境・スタックはプロセスごとの
  値であり、他プロセスのメモリを名指しする手段はモデル内にない。
- `KernelState`: ready キュー（スケジュール順）、finished
  （pid, 最終スタック）、trapped（pid, trap）の記録。
- `execPartial`: 最大 quantum 命令だけ実行し、サスペンド時は残り
  命令列を保持して再開可能にする（既存 `exec` は `outOfFuel` で残り
  コードを捨てるため再開できない）。
- `tick`: ready 先頭を 1 quantum 実行し、サスペンドなら末尾へ回し
  （コード・スタックのみ前進、pid・環境・Capability・スタック上限は
  不変）、完了・trap ならそれぞれの記録へ移す。決定論的であることは
  純粋関数であることによる構成上の性質で、独立の定理としては主張
  しない。
- `spawn`: 親が `spawn` Capability を持ち、子の Capability が親の
  部分集合である場合のみ子を ready 末尾に追加する。
- `attenuate`: 既存プロセスの Capability を部分集合へ落とす操作。
  増やす操作はモデル内に存在しない。
- IPC（M3第二スライス）: `Mailboxes` はチャネル→FIFOキュー（`Value` の
  リスト）の連想リスト。`sendMsg` は `Cap.send chan`、`recvMsg` は
  `Cap.recv chan` を当該チャネルについて要求し、なければ `none`。
  送信は末尾追加、受信は先頭を取り出し（空なら `none`、非ブロッキング）。
  メッセージは `Value` のみで Capability を運べない（譲渡は未モデル化）。
  キュー長は無制限（上限は未実装、資源境界として残課題）。

## 証明済み（2026-12-12、M3第一スライス）

`src/AxiomVM/Kernel.lean`、`sorry` / `admit` / 未承認公理なし。
検証は `./scripts/verify.sh`。

1. **quantum 上限**（`execPartial_used_le`）: 実行命令数は fuel 以下。
2. **再開の正確性**（`execPartial_suspended_suffix`）: サスペンド時の
   残りコードは元コードの接尾辞で、実行済み接頭辞長＝used。
   再実行も読み飛ばしもない。
3. **既存 `exec` との一致**（`execPartial_done_exec`）: 完了時の最終
   スタックは `exec` と同じで、残燃料は fuel − used。
4. **スタック上限保存**（`execPartial_stack_bound`）。
5. **スケジュールによる権限不変**（`tick_caps_preserved`）: tick 後の
   ready プロセスはすべて tick 前の ready プロセスに対応し、pid と
   Capability リストが同一。スケジューラは権限を変更できない。
6. **プロセス数の保存**（`tick_count_preserved` /
   `runTicks_count_preserved`）: ready＋finished＋trapped の総数は
   スケジュールで増減しない。
7. **spawn の非増幅**（`spawn_caps_subset` / `spawn_no_amplify`）:
   成功した spawn の子の Capability は親の部分集合であり、追加される
   のはその子だけ。親が `spawn` を持つことも必要条件として証明。
8. **attenuation の部分集合性**（`attenuate_subset`）。

ビルド時 example: quantum 1 で先頭がサスペンドして末尾へ回り
Capability が不変であること、増幅 spawn の拒否と減衰 spawn の受理。

## 証明済み（2026-12-12、M3第二スライス: IPC）

9. **送受信の権限必要条件**（`sendMsg_requires_cap` /
   `recvMsg_requires_cap`、対偶形 `sendMsg_no_cap` / `recvMsg_no_cap`）:
   当該チャネルの Capability なしでは送受信できない。
10. **FIFO正確性**（`sendMsg_queue` / `recvMsg_fifo` /
    `sendMsg_recvMsg_empty`）: 送信は末尾追加、受信は先頭＋残りは
    ちょうど tail。空チャネルへの送信→受信は送った値を返し空に戻る
    （複製・喪失なし）。
11. **他チャネル不変**（`sendMsg_other_unchanged`、`recvMsg_fifo` の
    第三成分）: 送受信は対象チャネル以外を変更しない。
12. **空受信**（`recvMsg_empty`）: 空キューからの受信は `none`。

ビルド時 example: 権限ある送受信の往復、他チャネル権限しかない
プロセスの送受信拒否。

## 未検証・未実装（正直な列挙）

- IPC のブロッキング受信・待機キュー、チャネル所有権の生成/破棄、
  キュー長上限（資源境界）: 未実装（非ブロッキングFIFOモデルのみ）
- 実行中プロセス間の Capability 譲渡・失効（revocation）: 未実装
- 公平性（ラウンドロビン順序以上の保証、飢餓回避の定理）: 未証明
- 優先度・期限・実時間スケジューリング: 未実装
- ヒープ上限、プロセスごとの総燃料予算（生涯予算）: 未実装
  （quantum あたりの上限のみ証明済み）
- 言語側の効果・Capability 導入（`ite` のジャンプ方式移行を含む）:
  未実装。効果導入前にジャンプ方式へ移行する条件は `spec/VM.md` の
  通りで、本スライスでは未実施
- Proof Gate への本モデルの組み込み: 未実施（人間の承認待ちの提案）
- QEMU RISC-V ベアメタル起動: 未実装（M4）

## 参照点

以下は主張の根拠ではなく、設計上の参照点として挙げるのみである。

- seL4: https://sel4.systems/
- WebAssembly 仕様: https://webassembly.github.io/spec/core/
