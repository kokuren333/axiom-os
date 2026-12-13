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
- `Process`: pid、VM 命令列、プロセス私有の環境・スタック、
  スタック上限、Capability リスト。環境・スタックはプロセスごとの
  値であり、他プロセスのメモリを名指しする手段はモデル内にない。
- `KernelState`: ready キュー（スケジュール順）、finished
  （pid, 最終スタック）、trapped（pid, trap）の記録、IPC
  メールボックス `boxes`。メールボックスを状態の内側に置くことで、
  送受信の権限は状態内の実在プロセス記録から引く。
- `execPartial`: 最大 quantum 命令だけ実行し、サスペンド時は残り
  命令列を保持して再開可能にする（既存 `exec` は `outOfFuel` で残り
  コードを捨てるため再開できない）。
- `tick`: ready 先頭を 1 quantum 実行し、サスペンドなら末尾へ回し
  （コード・スタックのみ前進、pid・環境・Capability・スタック上限は
  不変）、完了・trap ならそれぞれの記録へ移す。決定論的であることは
  純粋関数であることによる構成上の性質で、独立の定理としては主張
  しない。
- `spawn`: 親が `st.ready` に在籍し `spawn` Capability を持ち、子の
  Capability が親の部分集合であり、子の pid が ready / finished /
  trapped のいずれとも重複せず、子の初期スタック長が自身の
  `maxStack` 以内である場合のみ、子を ready 末尾に追加する
  （レーン3第3回攻撃 `spec/ANTITHESIS.md` §H への界面強化。
  捏造した親の値・重複 pid・上限超過スタックの子は拒否される）。
  さらに資源上限として、spawn 後の総プロセス記録数（ready +
  finished + trapped、履歴込み）がカーネル固定の `maxProcesses`
  以内であり、子の code 長・env 長・申告 `maxStack` がカーネル
  固定の `maxCode` / `maxEnv` / `maxStackLimit` 以内である場合
  のみ成功する（21、レーン3第5回 §J への応答）。さらに委譲の
  二重化規則として、子の `delegate c` には親が
  `delegate (delegate c)` を持つことが必要であり（Ren seq370
  #9、#91）、第二段の権利が1つでも欠ければ要求全体が拒否され
  子は作られない（子のリストを黙って削ることはしない）。
- `attenuate`: 既存プロセスの Capability を部分集合へ落とす操作。
  無から Capability を作る操作はモデル内に存在しない（grant は
  保持者のコピーのみ、23）。
- IPC（M3第二スライス、§H後に強化）: `Mailboxes` はチャネル→
  FIFOキュー（`Value` のリスト）の連想リストで、`KernelState.boxes`
  に保持する。`sendMsg` / `recvMsg` は pid を受け取り、`st.ready`
  内の実在プロセス記録から Capability を引く（呼び出し側が渡した
  プロセス値からは読まない。実在しない pid は送受信とも `none`）。
  送信は末尾追加、受信は先頭を取り出し（空なら `none`、
  非ブロッキング）。重複したチャネルエントリは `queueOf` が
  連結として読み、`setQueue` が単一エントリへ正規化するため、
  メッセージの影隠れ・喪失は起きない。メッセージは `Value` のみで
  Capability を運べない（譲渡はメッセージ経由でなく grant、23。
  失効は22）。
- IPC キュー上限（レーン4調査(8) `spec/RESEARCH.md` の選択肢 (a)
  容量付きキュー＋満杯時失敗）: `KernelState.capacity` は状態生成時に
  固定されるカーネル設定で、どの操作も変更しない。`sendMsg` は
  当該チャネルのキュー長が `capacity` 未満の場合のみ成功し、満杯では
  `none`（破棄・上書きで空きを作らない）。seL4 型ランデブー (b) は
  ブロッキング状態とデッドロック扱いを要するため未採用、
  クレジット方式 (c) は譲渡のモデル化が前提のため保留。
- IPC チャネル数上限: `KernelState.maxChannels` も状態生成時に固定
  されるカーネル設定で、どの操作も変更しない。`sendMsg` は送信後の
  チャネルエントリ数が `maxChannels` 以内の場合のみ成功する
  （既存チャネルへの送信はエントリ数を増やさない。新規チャネルへの
  送信はエントリ数上限で `none`）。これにより総キュー内メッセージ
  数は `maxChannels * capacity` 以下に抑えられる（18）。ただし
  1 メッセージの `Value` サイズには上限がなく、バイト単位の
  総メモリ境界は未閉鎖である。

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
   さらに委譲の二重化（Ren seq370 #9、#91）: 子の `delegate c`
   は親の `delegate (delegate c)` によって裏付けられなければならず
   （`spawn_requires_delegate`）、第二段の権利が欠ければ要求全体が
   拒否される（`spawn_none_of_delegate_missing`）。二重あり／なし／
   複数委譲の欠落／委譲なしの四方向はビルド時 example として
   `decide` で固定する。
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

## 証明済み（2026-12-12、レーン3第3回攻撃 §H への界面強化）

13. **spawn の界面条件**（`spawn_requires` / `spawn_not_resident` /
    `spawn_duplicate_pid` / `spawn_stack_over`）: 成功には親の
    ready 在籍、Capability 部分集合、親の `spawn` 保有、子 pid の
    ready / finished / trapped に対する鮮度、子初期スタックの
    上限内であることが必要。捏造親・重複 pid・上限超過子は
    それぞれ `none`。
14. **IPC の実在性**（`sendMsg_requires_cap` / `recvMsg_requires_cap`
    の強化形、`sendMsg_not_resident` / `recvMsg_not_resident`、
    `sendMsg_no_cap` / `recvMsg_no_cap`）: 成功には pid に対応する
    実在プロセスが当該チャネルの Capability を持つことが必要。
    実在しない pid、権限を持たない実在プロセスは `none`。
    FIFO・他チャネル不変・空受信・送受信往復（9〜12）は状態結合形で
    再証明済み。重複チャネルでも喪失しないことは `queueOf` の
    連結意味論と `recvMsg_fifo` から従い、敵対テストで固定した。
15. **進行（liveness）**（`tick_measure_lt` /
    `runTicks_ready_empty_of_measure_le`）: quantum ≥ 1 では
    非空 ready への tick が進行測度（残コード長合計＋ready 数）を
    厳密に減らし、測度回以内の tick で ready が空になる
    （全プロセスが完了か trap）。quantum 0 は保証の外であり、
    無進捗であることを敵対テストで固定したままである。
16. **WellFormed 保存**（`tick_wellFormed` / `spawn_wellFormed` /
    `sendMsg_wellFormed` / `recvMsg_wellFormed`）: ready pid の
    一意性、チャネルエントリの一意性、全 ready スタックの上限内
    性は各操作で保存される。初期状態が不正な場合の修復は主張
    しない（重複チャネル自体は 14 の通り無喪失に扱われる）。

敵対テスト `tests/adversarial/Adversarial.lean` Round 3 節は、
上記強化に合わせて同じ攻撃を「塞がれた側」の期待値へ更新した
（元の再現はコミット `0f4dc52` と `spec/ANTITHESIS.md` §H に残る）。
17. **IPC キュー上限**（`sendMsg_full` / `sendMsg_queue_length_le` /
    `tick_capacity` / `spawn_capacity` / `recvMsg_capacity`、
    `sendMsg_queue_length_le` の第二成分）: 満杯チャネルへの送信は
    Capability の有無によらず `none`。成功した送信後のキュー長は
    `capacity` 以下（初期状態への仮定ではなく送信自体が強制する）。
    `capacity` は tick / spawn / 送受信のいずれでも変わらず、
    プロセスが自らの上限を上げる手段はモデル内にない。
    `WellFormed` には全チャネルのキュー長 ≤ `capacity` を追加し、
    16 の保存定理はこの成分込みで再証明済み。ビルド時 example:
    capacity 1 で満杯拒否、受信で空けてから再送成功。

18. **IPC チャネル数上限と総量上限**（`sendMsg_new_channel_at_limit` /
    `sendMsg_boxes_length_le` / `tick_maxChannels` /
    `spawn_maxChannels` / `sendMsg_maxChannels` /
    `recvMsg_maxChannels` / `WellFormed.totalQueued_le`）:
    エントリ数上限に達した状態での新規チャネルへの送信は
    Capability の有無によらず `none`。成功した送信後のエントリ数は
    `maxChannels` 以下で、`maxChannels` はどの操作でも変わらない。
    エントリ数上限は `WellFormed` とは独立した不変条件として分離し
    （他レーンが依存する `WellFormed` の界面を変えないため）、
    tick / spawn は `boxes` 不変（`tick_boxes` / `spawn_boxes`）、
    受信はエントリ数を増やさない（`recvMsg_boxes_length_le`）ことを
    証明済み。well-formed かつエントリ数上限内の状態では
    総キュー内メッセージ数 ≤ `maxChannels * capacity`。
    ビルド時 example: maxChannels 1 で新規チャネル拒否・既存
    チャネル送信成功。

19. **IPC ワイヤフレームとバイト上限**（`packValue` / `unpackValue` /
    `sendWire` / `WireFormed` / `WellFormed.totalWireBytes_le`）:
    レーン3 §J の留保（件数上限からバイト上限は出ない）と
    クエストスレッド seq 11（kokuren-dot の提案）への応答。
    IPC 境界だけに固定幅フレーム `WireValue`（タグ1バイト＋
    ペイロード8バイト＝9バイト）を置き、64bit 範囲外の値は
    切り詰めず拒否する（`sendWire_rejects_out_of_range`、キュー不変）。
    受理値は正確に戻る（`unpackValue_packValue` /
    `packValue_unpackValue`、受理条件は
    `packValue_nat_none_iff` / `packValue_int_none_iff` で正確）。
    全キュー値が pack 可能な `WireFormed` は sendWire / recvMsg /
    tick / spawn で保存され、well-formed かつ wire-formed で
    エントリ数上限内の状態では滞留フレーム総長 ≤
    `9 * maxChannels * capacity` バイト。ただしこれは提案する
    直列化形式の上限であり、Lean ヒープやカーネル全体のメモリ
    上限ではない。生の `sendMsg` 経路は依然 pack 不可値を許す
    （`sendWire` を唯一の入口にすることは信頼境界への組み込み
    提案として人間承認待ち）。ビルド時 example: 境界値
    （2^64-1 / -2^63 / 2^63-1 受理、その外側拒否）と範囲外送信
    拒否・範囲内送信の正確なキュー投入。

20. **ワイヤフレームのバイト列レイアウト**（`encodeWire` /
    `decodeWire` / `encodeWire_length` / `encodeWire_mem_lt` /
    `decodeWire_encodeWire` / `encodeWire_decodeWire` /
    `decodeWire_length_ne` / `decodeWire_encodeWire_pack`）:
    19 で未実装だったバイト列形式を固定した。タグ1バイト
    （0 nat / 1 int / 2 bool）＋ペイロード8バイト little-endian、
    符号付きは2の補数剰余 `i % 2^64`。バイトは `UInt8` でなく
    256未満の `Nat` としてモデル化し、上限自体を証明対象にした。
    符号化は常にちょうど9バイトで全バイト256未満、valid な
    フレームは往復正確、復号は正準的（受理したバイト列は
    再符号化でちょうど元に戻り、受理フレームは valid。別表記の
    展性なし）。長さ不一致・未知タグ・256以上のバイト・bool
    ペイロードが0/1以外は拒否。pack 可能な値は
    pack→encode→decode→unpack で元の値に戻る。ただしこれは
    モデルの提案直列化形式であり、実際にこの符号化を行う
    ソケット／ファイル／デバイスは無く、`sendWire` の唯一入口化は
    引き続き人間承認待ち、チャネルID・メタデータは9バイト境界の
    外である。ビルド時 example: 未知タグ・boolペイロード2・
    バイト256の拒否、`int64 (-1)` の全255ペイロード、
    `nat64 258` の little-endian 配置。

21. **spawn 資源上限**（`totalProcesses` / `lengthWithin` /
    `lengthWithin_iff` / `spawn_requires` の
    資源条件 / `spawn_at_process_limit` / `spawn_code_over` /
    `spawn_env_over` / `spawn_maxStack_over` /
    `spawn_totalProcesses_le` / `tick_spawnBounds` /
    `spawn_spawnBounds` / `sendMsg_spawnBounds` /
    `recvMsg_spawnBounds`）: レーン3第5回 §J（spawn の資源上限が
    Capability 形か子の自己申告のみで、code/env 長は無検査、
    プロセス数予算なし）への応答。`maxProcesses` / `maxCode` /
    `maxEnv` / `maxStackLimit` は状態生成時に固定されるカーネル
    設定で、tick / spawn / 送受信のいずれも変更しない。spawn は
    履歴（finished / trapped）込みの総記録数が上限を超える場合、
    子の code / env 長や申告 `maxStack` が上限を超える場合に
    Capability の有無によらず拒否され、成功時は総記録数が
    `maxProcesses` 以内に収まる。ただしリテラル既定値
    （1024 / 65536 / 65536 / 1048576）は既存の状態リテラルを
    elaboration 可能に保つためのもので推奨設定ではなく、実
    カーネル初期化が明示設定する前提である。env / stack 内の
    単一 `Value` のサイズ、履歴の破棄・再利用方針（現モデルでは
    終了しても spawn 予算は戻らない）は未閉鎖・未定である。
    code/env 長検査は128要素ずつ消費する `lengthWithin` で行い、
    意味は通常の長さ上限と正確に一致する（`lengthWithin_iff`、
    燃料によらない）。素朴な `code.length ≤ bound` 検査では
    1000命令の子に対する `decide` が再帰深度上限を超えたため
    （2026-12-12実測、レーン3の既存exampleが該当）。
    ビルド時 example: `maxProcesses = 1` で spawn 拒否、
    `maxStackLimit = 4` で申告 `maxStack = 1000000` の子を拒否、
    全上限内の子は受理。

22. **Capability 失効**（`revokeCap` / `revokeCap_target_not_mem` /
    `revokeCap_caps_subset` / `revokeCap_other_unchanged` /
    `revokeCap_preserves` / `revokeCap_idempotent` /
    `revokeCap_wellFormed` / `revokeCap_sendMsg_none` /
    `revokeCap_recvMsg_none`）: カーネルレベルの状態遷移として、
    対象 pid の ready プロセス全てから指定 Capability の全コピー
    （重複含む）を除去する。失効後は対象 pid が当該チャネルへ
    送受信できず（キュー状態によらない）、どのプロセスも権限を
    増やさず、対象外プロセス・boxes・履歴・全カーネル設定上限は
    不変、WellFormed は保存され、二重失効は冪等。ただしこれは
    プロセスが他プロセスの権限を失効させる syscall ではなく、
    誰が失効を起動できるか（所有者・親・Proof Gate 方針）は信頼
    境界の判断として未決定・人間承認待ち。既にキューへ入った
    メッセージは回収されない。ビルド時 example: 重複コピーの
    全除去、他プロセス不変、失効後の送信拒否。
23. **Capability 譲渡**（`grantCap` / `grantCap_no_creation` /
    `grantCap_none_of_not_held` / `grantCap_none_of_source_absent` /
    `grantCap_none_of_target_absent` / `grantCap_target_mem` /
    `grantCap_preserves` / `grantCap_wellFormed` /
    `addCap_idempotent`）: 在籍する源泉プロセスが実際に保持する
    Capability のみを、在籍する対象プロセスへコピーできる
    （権限は状態内の実在レコードから読み、捏造した源泉・保持して
    いない Capability・不在の対象はいずれも `none`）。無からの
    権限生成はなく、譲渡後の全 Capability は譲渡前に誰かが保持
    していたもの（`grantCap_no_creation`）。対象外プロセス・
    boxes・履歴・全カーネル設定上限は不変、WellFormed は保存、
    重複コピーは追加されない。コピー意味論（源泉は保持し続ける）
    か移動意味論か、誰が譲渡を起動できるか（源泉・対象の同意、
    Proof Gate 方針）は信頼境界の判断として未決定・人間承認待ち。
    メッセージ経由の Capability 運搬は依然なし。ビルド時
    example: 保持者からのコピー成功、未保持 Capability の譲渡
    拒否、不在源泉の拒否。

24. **Capability リスト長上限**（`maxCaps` / `CapsBounded` /
    `spawn_caps_over` / `grantCap_none_of_target_at_limit` /
    `attenuate_none_of_length_over` / `tick_capsBounded` /
    `spawn_capsBounded` / `sendMsg_capsBounded` /
    `recvMsg_capsBounded` / `revokeCap_capsBounded` /
    `grantCap_capsBounded` / `CapsBounded.totalCaps_le` /
    `CapsBounded.totalCaps_le_maxProcesses`）: `maxCaps` は状態
    生成時に固定されるカーネル設定で、tick / spawn / 送受信 /
    失効 / 譲渡のいずれも変更しない。spawn は子の Capability
    リスト長が `maxCaps` を超える場合に拒否し、grantCap は対象
    （同一 pid の全レコード）が上限到達済みで当該 Capability を
    未保持なら拒否する（保持済みの再譲渡は伸びないので成功し
    無変化）。attenuate も現リストより長い `keep`（重複パディング）
    を拒否する。不変量 `CapsBounded`（全 ready プロセスのリスト長
    ≤ `maxCaps`、WellFormed とは分離）は全操作で保存され、総
    Capability エントリ数は ready 数 × `maxCaps` 以下、総プロセス
    記録数も上限内なら `maxProcesses * maxCaps` 以下。これは
    エントリ数の上限でありバイト数ではない: `Cap` 内のチャネル
    id はモデル内では無制限の `Nat` のままである。リテラル既定値
    256 は推奨設定ではない。ビルド時 example: `maxCaps = 1` で
    2つ目の異なる Capability の譲渡拒否・保持済み再譲渡成功・
    2 Capability を持ち込む子の spawn 拒否。

25. **カーネル全体の生涯命令予算**（`tickUsed` / `runBudget` /
    `runBudget_spent_le_budget` / `runBudget_spent_le_ticks_mul` /
    `runBudget_state_eq_runTicks` / `runBudget_zero_budget` /
    `runBudget_wellFormed` / `runBudget_capsBounded`）: `tick` の
    量子上限だけでは、suspend したプロセスが回ってきて再実行する
    ため総実行命令数は縛れない。`runBudget quantum ticks budget`
    は最大 `ticks` 回の tick を、各 tick の量子を残予算で頭打ち
    （`min quantum 残予算`）して実行し、予算到達で停止する加算的
    ラッパーで、`tick`・Capability モデル・信頼境界は変更しない。
    総実行命令数は予算以下かつ `ticks * quantum` 以下。予算が全
    量子を賄う場合（`quantum ≥ 1`）は結果状態が `runTicks` と
    完全一致する（早く止まるだけで tick の意味は変えない）。
    予算0では tick を1回も実行しない（量子0の回転も起きない）。
    WellFormed / CapsBounded は保存される。ビルド時 example:
    量子100・5 tick・予算3でちょうど3命令実行し残コード7、
    予算0で無実行。**プロセスごとの生涯予算**（pid 別課金、予算
    切れプロセスの扱い）は未決定・未実装のまま。

26. **公開層と承認済み決定5点**（スレッド11 seq63、Ren承認
    2026-12-12。`Effect` / `holdsEffect` / `sendWireInputReject` /
    `Cap.delegate` / `grantDelegated` / `revokeHeldCap` /
    `PublicCall` / `dispatch` / `dispatch_wireFormed` / `PidDisjoint` / `BootWellFormed` /
    `checkBoot` / `admitBoot`）: ①権限は値にせず、公開APIは
    効果名と必要Capabilityを対応付け（`Effect.requiredCap`）、
    判定は常駐レコードからのカーネル参照（`holdsEffect`、
    `sendWire_holdsEffect`）。②新規公開IPC送信は `sendWire`
    のみで、`PublicCall` に生送信の構成子はない。ただし下層
    `sendMsg` はモデル内に残り名前で到達可能なため、「唯一の
    入口」とは宣言しない（到達可能性監査と既存呼び出し移行が
    先）。送信者へ返す拒否理由は送信者自身の入力で決まるもの
    のみ（`sendWireInputReject`、現状は範囲外値のみ）で、共有状態理由
    （満杯・チャネル上限）と本スライスでは権限不足も理由なしの
    `none`（権限不足理由の公開は未実施として残す）。公開層の
    全呼び出しは `WireFormed` を保存する（`dispatch_wireFormed`。
    grant/revoke の保存定理を含む）。
    ③委譲権は使用権と別ビット `Cap.delegate c` で既定なし。
    `grantDelegated` は両方保持を要求し、コピーするのは使用権
    のみなので再委譲は継承されない。失効は保持者スコープ
    （`revokeHeldCap`）と明記し、派生連鎖失効は別仕様・別証明。
    受領同意は後回し（承認済み）。④ready/finished/trapped
    間のpid非重複は起動・復元時の不変条件 `BootWellFormed`
    に入れ、`checkBoot` の受理健全性（`checkBoot_sound`）を
    証明。毎tick全件走査はしない。⑤ループ回数上限は置かず
    燃料一本化（ループVM側。燃料不足ログへの位置追加は
    2026-12-12 に `AxiomVM.Diagnose` の `fuelReportAt` で実装済み:
    不足量に加え、再開可能実行 `lresume` が返した継続の先頭命令と
    残り長さを報告する。継続そのものが位置であり、コンパイル済み
    コードへのオフセットではない。`fuelReportAt_some` /
    `fuelReportAt_none` で証明）。

    **到達可能性監査（2026-12-12、レーン2。スレッド11 seq85
    R17-5への回答と併せて実施）**: 下層 `sendMsg` /
    `grantCap` への定義からの呼び出しを全件列挙した結果、
    (a) `sendWire` → `sendMsg`（`Kernel.lean:1990`）は意図
    した公開ラッパー（pack ゲート経由）、(b) `grantDelegated`
    → `grantCap`（`Kernel.lean:3391`）は意図した委譲経路
    （delegate ビット検査経由）。(c) 例外が1件ある:
    `proofs/AxiomProofs/SchedulerWait.lean:97` の
    `Event.apply` `.send` が生の `sendMsg` を直接呼び、
    `packValue` / wire ゲートを迂回する（有界待機の定理で
    使うイベント定義）。`dispatch` 経由のトレースに限れば
    `dispatch_wireFormed` は成立するが、モデル全体での唯一
    入口は依然として主張しない。移行案（`Event.send` を
    `sendWire` 経由に変える）は proofs/ 担当のレーン1へ
    提案し、レーン2では変更しない。(d) `spawn` / `tick` は
    `PublicCall` に構成子がなく、ホスト／スケジューラ駆動
    として生の名前でのみ到達可能（設計通り。ただし spawn の
    delegate ビット迂回は別件 (e) として残る）。(e) R17-5:
    `spawn` は子の Capability が親の部分集合であることしか
    要求せず、`delegate c` を子へ渡せる（`grantDelegated` が
    `delegate (delegate c)` を要求するのと非対称）。親が
    `c` を持たず `delegate c` だけ持つ場合も子へ渡せる。
    これは承認済み決定のメタビット規律の意図した動作では
    ないと判断する。修正案は「spawn は子の `delegate c`
    につき親の `delegate (delegate c)` 保持を要求する」
    で、権限モデルの変更のためスレッド11に提案し Ren の
    承認を待つ。承認前の実装はしない。

27. **復元入口と検査済み型**（スレッド11 seq99、Ren承認
    2026-12-12。`src/AxiomVM/Restore.lean`、`tests/Restore.lean`）:
    信頼する起動設定 `BootConfig`（capacity / maxChannels）を保存状態と
    別に受け取り、候補全体を検査する `restoreCheck`（`checkBoot` +
    履歴の一意性 + 全キュー値の `packValue` 成功 + チャネル数上限 +
    保存側上限と起動設定の一致）と、検査済みであることを型に残す
    `RestoredState`（`Restored` 証拠付き）を置いた。入口
    `restoreState` は検査失敗・不一致を `none` で拒否し、未検査の
    候補をスケジューラへ渡さない。受理の健全性
    （`restoreCheck_sound`: `BootWellFormed`・`WireFormed`・履歴の一意性・
    チャネル数上限・両上限の一致）と、起動設定の数でのバイト上限
    （`restored_bytes_le`: 総量 `≤ 9 * maxChannels * capacity`）を証明。
    スケジューラへの引き渡しは検査済み型だけを受ける `runRestored` /
    `admitRestored`。seq99 の対照表（起動 (2,2)、保存 (2,2)/(1,4)/(4,1)、
    いずれも27バイト）と片側だけ違う (2,1)/(1,2)、seq93 の2候補
    （`restoreCandidateA`/`B`、自らの上限 (1,1) でも拒否）、seq96 の
    正常例（(2,2) で3件27バイト、上限36バイト）を入口レベルでテスト
    済み。`runRestored` の生涯予算上限は `runBudget_spent_le_budget`
    から従う。

    **検査を経ずに保存状態が渡る箇所の列挙（seq99 項目1の要求）**:
    設計上の受理点は起動の `admitBoot`（弱い `checkBoot` のみ）と
    復元の `restoreState`（全件検査）の2つだけである。ただし
    `tick` / `runQuanta` / `runBudget` は任意の `KernelState` を
    受ける設計（実行エンジンであり受理境界ではない）で、`KernelState`
    の構成子も公開のため、入口を迂回して未検査の状態をエンジンへ
    渡すことは型では防げない。ゲートはホストが入口を使う規律で
    あり、型による強制ではない。`spawn` / `sendMsg` / `sendWire` /
    `recvMsg` は受理済みの状態に対する操作であり、保存状態の
    受理点ではない。`Restored` の tick 越し保存は証明済み
    （`restored_tick`・`restored_runTicks`・`restored_runBudget`・
    `runRestored_restored`、`src/AxiomVM/Restore.lean`。部品は
    `tick_wellFormed`・`tick_wireFormed`・`tick_capsBounded`・
    `tick_capacity`・`tick_maxChannels`・`tick_boxes` と、新規の
    `tick_pidDisjoint`・`restored_history_tick`。履歴側は
    `historyFresh_tick` の証明側の対応物。`runRestored` で終わる
    状態も `Restored` を満たすため、再受理に新たな走査は要らない）。
    空のメールボックス項目 `(chan, [])` は受理され 0 バイトを
    寄与する（`tests/Restore.lean` の `reEmpty`）。ただし空項目の
    省略は挙動を変える（astra seq117 項目4の確認。`tests/Restore.lean`
    の `i4A` / `i4B`）：受信直後の `[(0, [])]` は項目として残り、
    maxChannels = 1 で chan 1 への送信は拒否されるが、空項目を
    省略した `[]` では同じ送信が受理される。両状態とも復元入口は
    通るため、入口の検査だけでは往復は固定されない。将来の保存
    形式は項目を空のものも含め正確に保存しなければならない
    （保存形式自体は未実装・未確認）。

    **保持者の図（astra seq117 の分担案への回答、提案であり
    受理条件の変更ではない。Ren 承認待ち）**：監査済み開始状態の
    集合は現状保持者がいない（`checkRestoreFrom` の引数として
    呼び出し側が都度渡すのみで、永続化・保管の仕組みは未実装）。
    現行の権限方針はカーネル状態そのものに分散して保持される
    （各プロセスの `caps` リスト）。失効は `revokeHeldCap` による
    状態の書き換えであり、方針の別本は存在しない。起動設定
    `BootConfig` はホストが復元入口とは別に保持して渡す信頼入力
    である。したがって入口だけでは失効前 S と失効後 T を区別
    できない（両者とも入口と `checkRestoreFrom` を通る）。区別には
    方針の外部記録（誰が何を失効させたか）が別途必要であり、それは
    現行モデルには存在しない。astra 提案1（通常復元で監査済み来歴
    と現行方針を別々に照合する）は、seq129 の決定（Ren 2026-12-12
    20:04、seq156）により決定として扱う。ただしその外部記録の
    保持者を新設することと、Lean 実装は未着手である。

    **証拠フローと生 `KernelState` を受ける箇所の列挙（astra seq124
    最優先1、レーン2分）**: 3つの経路で、誰がどの証拠を作り、最初の
    tick まで何を保持するかは次の通り。
    - 新規起動: ホストが候補状態を渡し、`admitBoot`
      （`src/AxiomVM/Kernel.lean:3601`）は `checkBoot`（:3570）のみで
      判定する。作られる証拠は `checkBoot_sound` による
      `BootWellFormed` だけであり、最初の tick まで保持されるのは
      受理された状態そのものだけで、コードや重みの証拠はない。
      重みゲートは言語層の入口であり、カーネル側にはない
      （下記の R21-3 への回答）。
    - spawn: 受理済みの状態に対する操作であり、受理点ではない。
      証拠は `spawn_requires`・`spawn_caps_subset`・
      `spawn_no_amplify`（`src/AxiomVM/Kernel.lean:765`・797・804）で、
      子の pid は履歴に対して新鮮、子の権限は親の部分集合で増幅
      しない。spawn は状態を再受理しない。
    - 復元: `restoreState`（`src/AxiomVM/Restore.lean:154`）が全件検査
      し、`Restored` の証拠を型に残した `RestoredState` を作る。
      最初の tick まで保持されるのは起動設定・状態・検査済み証拠の
      3点で、`runRestored`（:192）がそのまま消費する。
      `runRestored_restored` により実行後も `Restored` は保たれる。
      ただし `admitRestored`（:182）は `RestoredState` を生の
      `KernelState` にほどくため、ほどいた後の値に検査済みであること
      は残らない。
    - 生の `KernelState` を受ける関数（`src/AxiomVM/Kernel.lean`
      の行番号。別記のものは除く）: `tick`（:501）、`runTicks`
      （:515）、`runBudget`（:3089）、`spawn`（:744）、`sendMsg`
      （:1101）、`recvMsg`（:1119）、`sendWire`（:1988）、
      `grantCap`（:2697）、`revokeCap`（:2412）、`grantDelegated`
      （:3386）、`revokeHeldCap`（:3450）、`dispatch`（:3482）、
      `checkBoot`（:3570）、`admitBoot`（:3601）、`holdsEffect`
      （:3336）、`measure`（:579）、`totalProcesses`（:287）。
      `src/AxiomVM/TickCounted.lean` の `tickCounted`（:25）と
      `runBudgetCounted`（:49）、`src/AxiomVM/Restore.lean` の
      `restoreCheckBase`（:62）と `restoreCheck`（:71）と
      `restoreState`（:153）も生の状態を受ける。証明側では `runQuanta`
      （`proofs/AxiomProofs/TickSlices.lean:57`）と
      `EventW.apply` / `applyAllW`
      （`proofs/AxiomProofs/SchedulerWaitWire.lean:46`・53）が生の
      状態を受ける。さらに `KernelState` の構成子は公開のため、手組み
      の状態をこれらのどれにでも渡せる。モデルはそれを型では防げない。
    - 入口2案の比較。案A「検査済みの入力だけを受ける入口」
      （`runRestored` / `admitRestored`）: 信頼するのは型に残した
      `Restored` の証拠。拒否は `restoreState` が `none` で行う。
      未証明点は、ホストが実際に復元をこの入口に通すことと、
      `admitRestored` でほどいた後の状態を `tick` に直接渡せない
      ことのどちらも保証がない点である。案B「ホストの検査を信頼する
      入口」（生の状態を受ける `tick` / `runBudget` / `dispatch`）:
      信頼するのはホストの規律だけ。境界での拒否はなく、拒否は
      操作ごとの検査（`sendWire` の権限検査、`packValue` の範囲検査
      など）に限られる。未証明点は、ホストの規律そのものと、渡された
      状態が一度でも受理されたことのどちらもモデルにない点である。
      現状は2案が併存し、案Aの使用を型で強制する仕組みはない。
      案Aの使用を必須にすること（構成子の非公開化やホスト検査済み
      入口の新設など）は信頼境界・実行入口の変更であり、Ren 承認が
      要る。レーン2は単独で実装しない。
    - R21-3 への回答（レーン1 seq118）: 重みゲート
      `checkClosedWeighted` / `runClosedWeighted`
      （`src/AxiomLang/Entry.lean:153` 付近）は言語層の入口であり、
      カーネルの `Process.code` は素の `List Instr` で、`tick` は
      ゲートを通さず実行する。レーン2の立場は、ホスト規律の要求
      （カーネルへ渡す状態はゲート済みコードから作ること）をここに
      明記することまでとし、ゲートのカーネル入口への配線は
      信頼境界・実行入口の変更として Ren 判断に委ねる。本巡回では
      配線しない。

    **権限別の世代管理と操作確定時の再照合の仕様（astra seq129、
    Ren決定 2026-12-12 20:04、スレッド11 seq156。仕様の明記までで、
    Lean 実装・受理条件の変更は含まない）**: seq129 の内容は Ren
    の決定として扱う（seq156。それまでの「内容そのものの承認は
    別途未確認」との記述は本決定により解消された）。仕様の確定と
    duet の証明を待って実装する。
    - 順序。要求生成: 要求を作る時点で、信頼側がその時の世代を
      （付与先・操作・対象）と結び付ける。呼び出し側の自己申告や、
      復元・再送時に現在世代へ付け直す処理は不可。失効: 当該世代を
      無効にする。再付与は古い世代を再利用せず、新しい世代を割り当
      てる。他の独立した権限の変更では失効させない（>>63 の保持者
      スコープを維持）。復元: 巻き戻す保存状態の外に置いた現行の権限
      と世代の正本と照合し、不一致の保留要求は拒否する。失効後の正規
      状態 T や無関係な処理まで一律に拒否しない。確定: 送信の確定時
      にも現在の許可と要求世代の一致を確認し、キュー更新と不可分の
      一遷移にする。照合後に失効が先に確定したら送信は拒否。送信が
      先に確定した場合、今回の決定で配信済みの効果やキュー内の確定済
      メッセージを取り消すことはない。外部 I/O の確定は別途モデル化
      が必要（未モデル化）。
    - 正本の保持者。現行の権限と世代の正本は巻き戻す保存状態の外に
      置く。保持者は未定であり、現状は存在しない（上記の保持者の図）。
      候補は、duet の `CapPolicy`（`proofs/AxiomProofs/
      RestorePolicy.lean`、pid から許される権限への関数）に並べる
      ホスト保持の世代表（（pid, 操作, 対象）から世代への対応）である。
      記録欠落・世代枯渇・再起動時に鮮度を保証できない場合は、古い
      要求を許可しない（fail closed）。
    - 失敗時の状態変化。復元時の拒否と、復元後・確定前の失効による
      拒否は、状態とキューを変えない。再付与後に失効前の要求を復元
      した場合は拒否。再付与後に同じ内容で新規作成した要求は許可。
      無関係な権限だけの失効は許可。
    - 古い要求を新規扱いで直接送れる経路の列挙（現行コード）。
      (i) 生の `sendMsg`（`src/AxiomVM/Kernel.lean:1101`）:
      ワイヤゲートも世代検査も通らないモデル側の関数であり、ホストが
      公開してはならない。(ii) `dispatch` の `.sendWire`
      （:3482）: `PublicCall.sendWire` は世代を運ばないため、古い内容
      で新しく作った呼び出しと新規要求を区別できない。(iii)
      `restoreState` → `admitRestored` → `dispatch`: 現行の入口に
      世代検査がないため、古い保存状態が復元されて送信される。
      (iv) `EventW.apply` の `.send`
      （`proofs/AxiomProofs/SchedulerWaitWire.lean:49`）: `.sendWire`
      と並ぶ旧来の生送信イベントであり、sendWire への移行は Ren
      承認待ちのためレーン2が変更しない。(v) 手組みの
      `KernelState` を `tick` に直接渡す経路: 構成子が公開のため、
      検査済みでない状態もエンジンへ渡せる。
    - duet との型・関数の共有範囲。duet は
      `proofs/AxiomProofs/RestorePolicy.lean`（`CapPolicy`・
      `checkRestorePolicy`・`revokePolicy`・`grantPolicy`）を担当し、
      旧要求の失効後・再付与後の拒否、他権限更新の非干渉、正規の新規
      要求の許可、拒否時のキュー不変を証明する。レーン2の src 側の
      世代型は、鍵を（pid, 操作, 対象）とし、方針検査の形を duet の
      `checkRestorePolicy` に合わせる方針だが、共有する型・関数の
      正確な境界は本仕様の確認後に両者で決める。ここでは決めない。
      duet の証明対象をレーン2が重複して実装しない。
    - 未確認点。世代の Lean 実装。世代の粒度（（pid, 操作, 対象）別
      か、それより粗いか）。有限世代の枯渇 bound と折り返しの扱い
      （`Nat` か幅付きか。pid・対象の再利用との相互作用は未検討）。
      spawn した子の世代・方針への追加（duet の RestorePolicy でも
      対象外と明記）。外部 I/O の確定のモデル化。
    - 未固定点（レーン3 seq142 の問いへの回答。いずれも本項目27の
      仕様には含まれていない）。
      (a) 再起動時の `GenTable` 永続化／再構築手順（R27-2）。
      素朴な再構築（`next` を 0 から再開）では、失効した gen 5 の
      旧要求が 5 回の revoke→grant サイクルで復活する具体例が
      レーン3より示されている。モデル側の回答は duet が
      `proofs/AxiomProofs/GenRestart.lean`（`bac2076`）で出している：
      `SafeRebuild`（再構築後の記録ではどの鍵も live でない＝保留
      要求を持ち越さない fail closed、かつ `next` はどの鍵でも
      下がらない high-water mark の維持）であれば、再起動前の要求
      はいかなる後の付与・失効の後も確定しない
      （`commit_after_rebuild`・`commit_after_restart`）。カーネル
      側で未固定なのは、`next` をいつ・どう安定ストレージへ届ける
      か、エポック、有限カウンタ、配線である（STATUS の当該項目の
      Not covered の通り）。再起動手順自体は存在しないため欠陥とは
      断定しない。レーン4の調査 (52) が先行研究（Raft の応答前
      永続化、Chubby の世代番号、NFSv4 stateid、TCP PAWS）と
      選択肢 (a)〜(f) を整理済み。
      (b) `commitSend` の原子性（R27-3）。duet のモデルでは世代照合
      とキュー更新が一遷移だが、実装で check→send が2ステップなら
      その間に `revokeG` が挟まる TOCTOU が残る。`commit_after_revoke`
      は mkReq〜commitSend 間の操作列しか量化しておらず、commitSend
      内部の interleaving はモデルの外である。原子性を主張するには
      単一スレッド・非プリエンプティブ実行を仕様に書くか、中断点で
      の再照合を仕様に書くかのいずれかが要る（レーン4の調査 (54)
      が seL4 の非プリエンプティブ実行と Herlihy & Wing の線形化
      可能性で整理済み）。カーネルが単一スレッドか並行かも未固定
      であり、本項目では決めない。

    - 実行入口の区別（レーン3 seq170 R30-5 への回答。レーン2が自ツリー
      HEAD `8bec028` で確認）。
      `Event.apply`（`proofs/AxiomProofs/SchedulerWait.lean:94-97`）の
      `.send` は生の `sendMsg` を直接呼び、`sendWire` の pack ゲートを
      通らない。ただし `Event` / `Event.apply` は有界待機の証明用モデル
      （任意の tick・spawn・IPC 試行の interleaving）であって実行入口では
      ない。公開層 `PublicCall` / `dispatch`
      （`src/AxiomVM/Kernel.lean:3472-3486`）には生送信のコンストラクタが
      意図的に無く、唯一の公開 IPC 送信は wire-gated な `.sendWire`
      である。`src/`・`tests/` に `Event.apply` をホスト入口として駆動する
      呼び出しは無い。将来ホストを配線する際（M4）は `dispatch` 経由と
      し、`Event.apply` を実行入口として使ってはならない。なお
      `Event.toW` への移行（`SchedulerWaitWire.lean:62`）でも raw send
      は残る（`applyAllW_toW`）。`toW` は等価性の橋渡しであって安全化
      ではない。`Event.toWire` への置き換えと等価性は `rejectsW = []`
      （全送信値が pack 可能）の条件付きである（`applyAllW_toWire`）。

    **重複の注記**: 証明側の述語（`checkRestore` /
    `checkRestoreBoot`、`proofs/AxiomProofs/RestoreCheck.lean`）と
    ここの `restoreCheck` は同じ連言を同じ順序で述べており、定義上の
    等価（`restoreCheck cfg st = checkRestoreBoot cfg.capacity
    cfg.maxChannels st`）は `rfl` で示せる見込みだが、src 側からは
    proofs を import できないため本モジュールでは証明しておらず、
    証明側定理の再利用もしていない。二重実装の解消（定義を
    src へ移すか、等価性を proofs 側で1行証明するか）はレーン5への
    提案として残す。
    （追記: レーン5が `restoreCheck_eq_checkRestoreBoot`（`rfl`）を
    `proofs/AxiomProofs/RestoreReason.lean` で証明し、等価性は閉じた。
    定義の二重化そのものは残っている。）
    （追記: seq132 第1段階・レーン2分。起動設定と無関係な共通部分を
    `restoreCheckBase`（`src/AxiomVM/Restore.lean:63`）として実装側
    に1か所に集約し、`restoreCheck` はその上に起動設定との完全一致
    を一度だけ定義する形にした。`restoreCheck_sound` は
    `restoreCheckBase_sound` を経由する。証明側の `checkRestore` は
    duet が薄いラッパーとして `restoreCheckBase` に寄せる予定で、
    本巡回では proofs 側を変更していない（レーン5の担当）。
    `tests/RestoreSurface.lean` のピン（等価性は `rfl`、連言の順序と
    定理の前提・結論）は変更なしで通る。世代管理の実装側への移管は
    別コミットとし、本巡回では行わない。）

finished / trapped 履歴の増大は、プロセス総数保存
（`tick_count_preserved`）と spawn 資源上限（21）により
`maxProcesses` 以下に抑えられるが、履歴の破棄・再利用方針は
未定である（終了しても spawn 予算は戻らない）。

    **復元の設計判定の比較表（astra seq290 項目4、レーン2・レーン3分。
    提案であり、どちらも本番仕様へ未採択。決定は Ren の判断を待つ）:**
    復元した未確定要求の扱いについて、seq129 の決定（Ren 2026-12-12
    20:04）で世代管理の仕様は確定済みだが、復元時の運用方針は
    以下の2案が未決である。duet の `RestorePolicy`
    （`proofs/AxiomProofs/RestorePolicy.lean`）は方針検査の部品で
    あり、どちらの案の採用も決めていない。

    | 観点 | 案X「復元した未確定要求は実行せず、明示的に再申請」 | 案Y「信頼する履歴から復元」 |
    |---|---|---|
    | 復元時の扱い | 保存状態の未確定要求は破棄し、呼び出し側に再申請を求める。`restoreState` の受理後に未確定要求だけを落とす追加の選別が要る（現行の `restoreState` は未確定要求を区別しない） | 保存状態の未確定要求を、信頼する履歴（世代の正本）と照合し、世代が現行で保留集合に含まれるものだけを復元する。照合に通らないものは拒否する |
    | 正当な保留の扱い | 正当な保留も失われる。再申請が来るまで処理は進まない。障害時の再送で正当な処理が遅れる | 正当な保留は復元され、処理は継続する。ただし履歴の正本が失われた場合は fail closed（古い要求を許可しない） |
    | 障害時・再送・重複 | 再送は新規要求として扱う。再申請の重複は呼び出し側の冪等性（要求 ID・世代の新規発行）で吸収する必要があり、重複排除の仕組みが別途要る | 再送・重複は世代の照合で弾く（確定済み世代の再送は拒否）。履歴の正本と保存状態の二重管理が要り、正本の更新と保存の原子性が未解決 |
    | 必要な追加部品 | 未確定要求の選別（`Restored` からの除去）、再申請の入口、再申請時の世代の新規発行 | 世代の正本の保持者（巻き戻す保存状態の外）、`checkRestoreFrom` 相当の照合の実装側への移管、再起動時の正本の再構築手順（R27-2 の `SafeRebuild` が部品） |
    | 未解決点 | 再申請が来ない場合の正当な保留の喪失をどこまで許すか。呼び出し側への通知手段は未モデル化 | 正本の保持者が未定（上記の保持者の図）。`next` の安定ストレージへの到達、エポック、有限カウンタは未固定。外部 I/O の確定は未モデル化 |
    | 既知の反例との関係 | R45-2 の偽造要求は再申請を経ても世代が新規発行されるため、偽造そのものは防げない（真正性の問題は別途）。世代の付け直しを禁じる seq129 の仕様と両立する | R45-2 の偽造要求は、正本に無い世代として照合で拒否される。ただし正本自体の真正性（誰が正本を書いたか）はこの案の外であり、R45-2 の根は残る |

    どちらも「復元の真正性は現行モデルの未解決条件」という dot seq295
    の指摘の範囲内であり、最初のデモは外部保存状態を受けない新規起動
    に限定する案と両立する。比較表の作成のみで、実装・受理条件の変更は
    含まない。

- IPC のブロッキング受信・待機キュー、チャネル所有権の生成/破棄:
  未実装（非ブロッキングFIFOモデルのみ）。キュー長上限（17）と
  チャネル数上限・総メッセージ数上限（18）とワイヤフレーム
  バイト上限（19、`sendWire` 経由・wire-formed 状態のみ）は
  証明済みだが、生の `sendMsg` 経路の 1 メッセージサイズは
  無制限であり、ヒープ／カーネル全体のメモリ境界は未閉鎖。
  フレームのバイト列エンコード／デコードは証明済み（20）だが、
  実デバイス／ソケットへの接続は未実装
- Capability 譲渡・失効の公開層（26）は承認済み決定で実装済み
  だが、下層 `grantCap` / `sendMsg` はモデル内に残る。
  到達可能性監査は 2026-12-12 に実施済み（26の監査段落）:
  意図した経路は `sendWire` / `grantDelegated` のみだが、
  `Event.apply` `.send`（SchedulerWait.lean）が生 `sendMsg`
  を呼ぶ迂回が1件残り、移行はレーン1への提案待ち。
  `spawn` の delegate ビット迂回（R17-5）は修正案を
  スレッド11に提案し Ren 承認待ち。派生連鎖失効・
  受領同意は未実装（別仕様・後回しとして承認済み）
- Capability リスト長上限（24）は証明済みだが、`Cap` 内の
  チャネル id 自体の大きさ（バイト数）は無制限のまま
- 公平性（ラウンドロビン順序以上の保証、飢餓回避の定理）: 未証明
  （quantum ≥ 1 の進行・最終的な ready 空化は証明済み。quantum 0 の
  無進捗は保証外として明示）
- 子プロセスの code / env 長・申告 `maxStack`・総プロセス記録数
  への上限は証明済み（21）だが、リテラル既定値は推奨設定では
  なく実初期化での明示設定が前提。finished / trapped 履歴の
  破棄・再利用方針は未定（終了しても spawn 予算は戻らない）
- 優先度・期限・実時間スケジューリング: 未実装
- ヒープ上限、プロセスごとの総燃料予算（生涯予算）: 未実装
  （quantum あたりの上限と、カーネル全体の生涯命令予算
  `runBudget`（25）は証明済み。pid 別課金と予算切れ時の扱いは未定）
- 言語側の効果・Capability 導入（`ite` のジャンプ方式移行を含む）:
  未実装。効果導入前にジャンプ方式へ移行する条件は `spec/VM.md` の
  通りで、本スライスでは未実施
- `Restored`（検査済み復元状態）の tick 越し保存: 証明済み
  （`runRestored_restored`・`restored_runBudget`、
  `src/AxiomVM/Restore.lean`、項目27）。`runRestored` で終わる
  状態も `Restored` を満たすため、再受理に新たな走査は要らない
- Proof Gate への本モデルの組み込み: 未実施（人間の承認待ちの提案）
- QEMU RISC-V ベアメタル起動: 未実装（M4）
- 起動証拠の分離（M4設計、dot seq308・R49-1の受け取り）: 起動試験の記録は3欄に分ける。(1) 起動対象のハッシュと起動構成、(2) その起動対象へ制御が渡った独立の観測、(3) 専用UARTの期待行の観測。(2) が取れない場合は「目印を観測、起動対象の入口は未確認」と記録し、起動の証明とはしない。終了符号（SiFive Test の 0x5555 など）も目印と同様にゲストが偽造可能であり、(1)(2) とは別欄とする。判定名は「指定したUARTに期待行を観測」までに限定する（lane3 seq309 R49-7 の補強と同方向）。
- 起動判定器の記録仕様の pin（M4設計、R49-2 の受け取り）: 目印ログの取得は `-serial file:`（上書き）で行い、`logfile`＋`logappend=on`（追記）は使わない。追記経路では前試行の目印行が残り陳腐化が復活する（QEMU 公式 invocation、2026-12-12 読了、レーン4 調査(85)で確認）。`-serial file:` は書き込み専用であり、目印の観測はホスト側のファイル読み取りによる。
- ファームウェア移行先と ELF 入口の一致の pin（M4設計、dot seq356 の受け取り）: QEMU 10.0.13／OpenSBI 1.6、`virt / TCG / 1 hart / 128 MiB / NICなし` での試験で、ELF の `e_entry=0x80200000` に対してロードセグメント下端が `0x801ff000` だと、OpenSBI が表示する移行先は後者となり試験用 ELF の目印は出なかった。セグメントの物理開始位置と入口を揃えると A／B 両 ELF とも自分の目印のみを出して exit 0（SHA `58f58e76…`／`d5599de2…`）。起動証跡には `readelf -h -lW` の入口・ロード区間とファームウェアが示す移行先を別々に残す。ELF なしは 3 秒でタイムアウト・目印なし。#352 の検査済み15命令はホストのモデルの試料として別記録であり、今回の ELF にその命令列や Proof Gate は入っていない。M4 未達、repo 変更なし。レーン2による独立の再現ではない（再現用の ELF ソースは repo にない）。追記（レーン4 seq363 の受け取り）：SBI 仕様・OpenSBI の先行研究により、QEMU virt では OpenSBI が `0x80000000` に載りペイロードは `0x80200000` に置かれ、OpenSBI は S モードへ移行してその入口へジャンプする（`a0`＝hart ID、`a1`＝DTB ポインタ）。`0x80200000` という約束は慣習であり実行時に検査されないため、入口とロード区間の不一致は dot の初回失敗の通りの失敗様式を生む。OpenSBI 1.6 は Debian パッケージ版であり、上流の現行は 1.9 である（レーン4の注記。SBI 仕様書本文は未読、版は未確認）。M4 の実測で使う版は 1.6（Debian パッケージ版）として記録し、1.9 への切替は未検討とする。
- 出所束縛の欠落（R49-1、未決）: 期待行の一致だけでは出所を束縛できない。修正方向は試行ごとの nonce・順序要件・段階プレフィックスの3つで、いずれも未 pin。判定器の仕様決定は dot／レーン6に委ねる。先行研究の位置づけはレーン4 調査(85)（Needham & Schroeder 1978、Lamport 1978、Arbaugh et al. 1997）を参照。期限の値・目印行の文字列・UART 行分割／正規化も未 pin・未検証。
- 復元入口は GenSend ゲートを適用しない（R51-1、未決・レーン2の設計判断）: 実入口 `restoreState (cfg : BootConfig) (st : KernelState)`（`src/AxiomVM/Restore.lean:154`）は `GenTable` も保留中要求リストも受け取らず、`checkRestoreGen` の呼び出し元は `src/` には存在しない（`proofs/AxiomProofs/GenSend.lean` の定義・定理と `tests/` のみ）。実行確認はレーン3第51回（`tests/adversarial/RestoreParityAttack.lean`、`lake env lean` exit 0・警告なし、レーン2も現行 HEAD で再実行し exit 0）。修正方向は (a) 世代表・保留中要求リストを入口に持ち込む（入口署名・状態型の変更）か、(b) 復元は保留中要求を対象外とし、スナップショット由来の要求を commit する前にホストが自ら `checkRestoreGen` を適用すると文書化するか。(a) は復元契約と信頼表面を変更するため、信頼境界の提案として Ren の承認を要する。レーン2は単独で実施しない。(b) は文書化のみで穴は強制されない。決定までは、復元後に受理された状態から commit されるスナップショット由来の要求は未検証として扱う。R45-2 と同束。レーン2の設計判断（2026-12-12、レーン1 seq326 §1 の委任への回答）: 原則方向は (a) を提案する。復元はカーネルが検査していない状態を再受理する唯一の入口であり、GenSend の定理の価値は入口がゲートを呼んで初めて実現する。`checkRestoreGen_sound`（`proofs/AxiomProofs/GenSend.lean:313`）はゲートが通った場合の生成 liveness のみを約束し、入口がそれを呼ぶとは主張しないため、(b) の文書化だけではカーネルの保証は生成 liveness を覆わないままになる。ただし (a) は入口署名・状態型（世代表・保留中要求リストの置き場所）・`GenSend.lean` 側の証明インタフェースの移動を伴い、復元契約と信頼表面を変更するため、信頼境界の提案として Ren の承認を要し、レーン2は単独で実施しない。決定までは (b) を暫定の文書化姿勢とする。
- 完了済み要求 ID の記録欄は候補型に存在しない（R51-2、未決・レーン2の設計判断）: `KernelState`（`src/AxiomVM/Kernel.lean:230`）のフィールドは `ready`・`finished`・`trapped`・`boxes`・`capacity`・`maxChannels`・`maxProcesses`・`maxCode`・`maxEnv`・`maxStackLimit`・`maxCaps` の 11 個のみで、`completed` の語は `src/` では prose コメント中の1件のみ。唯一の完了履歴は `finished`／`trapped` の pid であって要求 ID ではない。したがって再送と正当な同内容2件は同じ `KernelState` に写像され、`restoreState` はどちらも受理する。記録欄の追加は状態型の変更であり、さらに上限方針（無制限の完了リストは有界状態の主張を崩す。履歴の破棄・再利用方針は本仕様でも未定）を要する。容量2比較試験の実行・仕様採択は Ren 判断待ち。モデル側の pin は `tests/adversarial/CapacityTwoDistinguish.lean`（R50-3）に残す。受容基準としての意味はレーン4 seq322 の精緻化（設計の識別子としては空虚だが、期待値①1回・②2回・③0件は意味のある合格条件）を受け取る。レーン2の設計判断（2026-12-12、レーン1 seq326 §2 の委任への回答）: 記録欄の追加を原則方向として提案する。ただし追加は (i) 有界の完了履歴（上限と破棄・再利用方針を仕様で固定すること。無制限の完了リストは有界状態の主張を崩す）、(ii) 容量2比較試験の実行・仕様採択、と同束であり、状態型の変更でもあるため、R51-1／R45-2 と同じ信頼境界の提案として Ren の承認を要し、レーン2は単独で実施しない。決定までは再送と正当な同内容2件の区別は未検証として扱い、受容基準としてはレーン4 seq322 の精緻化（期待値①1回・②2回・③0件）を用いる。
- 復元拒否された状態が dispatch 側の公開入口から実行される（R52-1、未決・レーン2の設計判断、R51-1 の dispatch 側への延長）: レーン3第52回（`tests/adversarial/DispatchBypassAttack.lean`、レーン2も現行 HEAD `18291ef` で `lake env lean` exit 0・警告なしを再実行）により、復元拒否の2様式（boot 構成不一致、履歴重複）の状態が公開の `tick`／`runBudget` に生 `KernelState` を渡すだけで観測可能な効果つきで実行されることを確認した。`tick`（`src/AxiomVM/Kernel.lean:501`）・`runBudget`（同 `:3089`）は生 `KernelState` を取り、`KernelState` のコンストラクタは公開である。検査型でゲートされているのは `runRestored`（`src/AxiomVM/Restore.lean:193`）のみであり、拒否状態の上に `RestoredState` が存在しないことは同攻撃ファイルの `no_restored_over_badCap` で証明されているが、ホストに `runRestored` の使用を強制する機構は存在しない。`src/AxiomVM/Restore.lean` のモジュール docstring はこの点で自己矛盾であることも静読で確認した：冒頭は「The scheduler entries take the checked type, not a raw `KernelState`」と主張する一方、「One limit」段落は `tick`／`runQuanta`／`runBudget` が任意の `KernelState` を受けると認めている。さらに `runQuanta` は `src/` には存在せず証明側の定義（`proofs/AxiomProofs/TickSlices.lean:57`）のみであり、docstring の記述は入口名としても不正確である。受理定理（`restoreState_some`・`restored_runBudget`）は受理された状態についてのみ述べるため破れていない点に同意する。レーン2の設計判断（2026-12-12）: 原則方向は (a) 検査済み型だけが実行可能状態を得る唯一の経路になる再設計（スケジューラ入口が `RestoredState` のみを受け、生 `KernelState` の `tick`／`runBudget` は内部エンジン関数として公開入口から外す）を提案する。R51-1 の入口修正だけでは dispatch 側の並行経路が残り、ゲートは依然としてホストの規律依存になるため、(a) は R51-1 (a) と同束である。先行研究の位置づけはレーン4 seq88 の通り、完全媒介（Saltzer & Schroeder 1975）と参照検証機構の「常に呼び出される」要件（Anderson 1972）に照らせば、経路上にないチェックはゲートではない。ただし (a) は公開入口の署名変更であり、`tick`／`runBudget` は証明・テスト全体で使われているため他レーンにまたがる広い改修になり、信頼境界の変更として Ren の承認を要し、レーン2は単独で実施しない。(b) docstring 冒頭の主張を「One limit」段落通りに訂正することも同じく提案とし、単独では実施しない。決定までは、docstring 冒頭の主張は誤りとして扱い、「One limit」段落を権威ある記述とし、`tick`／`runBudget` 経由でエンジンに到達する未検査状態は無防備・未検証として扱う。未検証項目 21 への追加を受け取る。
- R51-1・R52-1 の同時設計：起動設定との一致の範囲訂正と3命題への分離（astra seq340 への回答、レーン2の設計比較、未決・Ren 承認待ち）: (1) 範囲の訂正を受け取る。`no_restored_over_badCap`（`tests/adversarial/DispatchBypassAttack.lean:103-110`）は `¬ ∃ rs : RestoredState, rs.cfg = ⟨1, 2⟩ ∧ rs.st = stBadCap` であり、cfg の等式は落とせない。レーン2が astra の2例を独立に実行して確認した（`/tmp` スクラッチ、`lake env lean` exit 0・警告なし、Lean 4.36.0）：`restoreCheck ⟨1, 2⟩ stBadCap = false`（拒否）と `restoreCheck ⟨2, 2⟩ stBadCap = true`（受理、astra の静読からの予測を実行で確認）。さらに `(restoreState ⟨2, 2⟩ stBadCap).isSome = true` も実行確認した。したがって stBadCap の上に `RestoredState` が存在しないのは ⟨1, 2⟩ の設定のもとでの話であり、cfg の等式を落とした読みは誤りである。`RestoredState` は cfg を内部に持ち（`src/AxiomVM/Restore.lean:144-147`）、`runRestored`（同 `:183-195`）は外部の起動設定との等式を引数に要求しないため、値の型だけから「今回の起動設定との一致」は読めない。信頼ホストが設定を固定する場合はその前提を明記する、という astra の留保を受け取る。(2) 3命題への分離を受け取る。(i) 起動時に固定した cfg との一致（`rs.cfg = bootCfg`）、(ii) 復元時の世代・要求検査（R51-1 (a)）、(iii) 公開経路の網羅（R52-1 (a)）。(i) は (ii)(iii) とは別の命題であり、(ii)(iii) が実施されても (i) は閉じない。(3) 比較する2案。案A：既存の純粋なエンジンを証明用に残し、製品側の入口で `rs.cfg = bootCfg` を要求する。長所は `src/`・`proofs/` の変更なし（`tick`／`runBudget` は証明用の生署名のまま使える）で、毎 tick の全再検査は要らない（`runRestored_restored`（`Restore.lean:365-368`）により `runRestored` で終わる状態も `Restored rs.cfg` を満たすため、再受理に新たな走査は要らない）。短所は保証が型ではなく製品入口の一点に残り、ホスト規律への依存がもう一箇所に移るだけであることと、`admitRestored`（同 `:183`）が依然として生 `KernelState` へ unwrap するため製品入口が唯一の呼び出し元でなければならないことである。案B：設定で型を添字付けする（`RestoredState` を cfg で索引し、スケジューラ入口がその設定の値しか受け取らない）。長所は不一致が型エラーになり、「この起動設定で検査済み」という主張が型の中を旅することである。短所は広い改修になること（`Restored`・`restoreState`・`runRestored`・保存定理・`tick`／`runBudget` を使う証明とテスト全体の再索引、依存型の配管）である。(4) どちらの案も bootCfg の供給元を固定する必要がある。現状、`BootConfig` は「保存された状態とは別に供給される」（`Restore.lean:46-48`）と文書化されているだけで、信頼できる BootConfig を作る起動入口はリポジトリに存在しない（`BootConfig` は `src/` では `Restore.lean` のみに現れ、他は証明側のパラメータとしての言及のみ）。ホストは今日、`restoreState` に任意の cfg を渡せる。bootCfg の供給元（M4 の起動経路）が固定されるまで (i) は機構としては実装できず、ホストの前提として明記するしかない。(5) レーン2の判断：案Aが小さい一歩（製品入口での等式要求＋bootCfg 供給元の固定）、案Bが強い保証だが広い改修である。bootCfg 供給元なしではどちらの案も (i) を閉じないため、採否の決定は M4 の起動経路の固定と合わせて行うのが順当である。いずれも信頼境界・公開署名の変更であり、レーン2は単独で実施せず Ren の承認を待つ。決定までは「この起動設定で検査済み」は未証明として扱い、「One limit」段落を権威ある記述とする姿勢は変更なし。IronSpec・Certikos の応用は astra がレーン1・レーン3に振ったものであり、レーン2の所掌外として受け取る（実施しない）。
- R53-1・R53-4 の受け取りと方向 (a) の再指定（レーン3第53回への回答、未決・astra／Ren 判断待ち）: (1) R53-1 を受け取る。seq333 の方向 (a) の文言（`tick`／`runBudget` のみを内部化）では R52-1 は閉じない。生 `KernelState` を取る公開の状態変更入口は、レーン3の inventory 通り15件であることを現行 HEAD で grep により全件確認した（レーン3第55回 R55-2 の指摘を受けて訂正。seq345 の「14件」は数え間違い。なお `restoreState` は生 `KernelState` を取る16番目の公開定義だが検査済み型の生産者であり、再指定 (a) の対象外である。構成上の免除。R55-2）：`tick`（`Kernel.lean:501`）、`runTicks`（同 `:515`）、`runBudget`（同 `:3089`）、`tickCounted`（`TickCounted.lean:25`）、`runBudgetCounted`（同 `:49`）、`spawn`（`Kernel.lean:744`）、`sendMsg`（同 `:1101`）、`recvMsg`（同 `:1119`）、`sendWire`（同 `:1988`）、`grantCap`（同 `:2697`）、`revokeCap`（同 `:2412`）、`grantDelegated`（同 `:3386`）、`revokeHeldCap`（同 `:3450`）、`dispatch`（同 `:3482`）、`admitBoot`（同 `:3601`）。`tests/adversarial/DirectionAIncompleteAttack.lean` を現行 HEAD で独立再実行し `lake env lean` exit 0・警告なし。`dispatch` が却下状態を駆動すること（`.sendWire` で値がキューに着地、`.revoke` で caps が空になる）と、`admitBoot` が復元入口の却下する状態を受理すること（`admitBoot` は `checkBoot` のみで判定し（同 `:3601-3603`）、`checkBoot` はブート設定非依存のため、同じ状態に2つの公開入口が正反対の判定を下す）を受け取る。帰結として、(a) が R52-1 を閉じるには「すべての状態変更公開入口が `RestoredState` を取る」への再指定が必要であり、再指定された (a) を信頼境界の提案として Ren へ出す。seq333 の文言のまま (a) を「R52-1 を閉じる」として記録してはならない。未検証項目 22 への追加を受け取る。(2) R53-4 を受け取る。`tests/adversarial/ConfigBindingAttack.lean` を現行 HEAD で独立再実行し `lake env lean` exit 0・警告なし。astra の2行の実行と交差設定の実行（⟨2, 2⟩で検査した証拠を `runRestored` に渡すと pid 1 が完了する）、`RestoredState` を消費する定義は（本巡回の試作 `runRestoredSession` を除き）`src/` 全体で `admitRestored` と `runRestored` の2件のみでどちらも `BootConfig` を取らない点（試作 `runRestoredSession`（`Restore.lean:209`）は `bootCfg` を取り `rs.cfg = bootCfg` の場合のみ実行する）、呼出側供給の設定（`restoreState ⟨st.capacity, st.maxChannels⟩ st` は常に通る）を受け取る。条件 (i)（起動時に固定した cfg との一致）を別命題として追加する点に同意する。案A vs 案B の比較は前項（astra seq340 への回答）に pin 済みであり、判断は astra／Ren 待ち。未検証項目 23 への追加を受け取る。(3) R53-2・R53-3 を受け取る。B-7 の exact-restore チェックの恒真性と pin drift の独立確認について、修正はレーン4（B）の担当でありレーン2は実施しない。観測値は2系統で完全一致している点を受け取る。(4) seq341（Ren からの判断依頼）を受け取る。未決18項の棚卸しと astra への判断委任により、R51-1／R52-1／R53-1／R53-4 を含む検証器・復元まわりの束は astra の判断待ちとなり、信頼境界の変更は astra が判断案を Ren へ返す。本仕様書の「Ren 承認待ち」という記述はこの経路（astra 判断→信頼境界のものは Ren へ）として読む。レーン2は astra の判断を待って実施する。(5) dot seq343（M4試験の記録分離）を受け取る。明示的な拒否・ゲストの生存・実行経路の網羅を別々に記録する案に同意する。オラクル acceptance.py の8ケース（exit 0）は試験判定の検証であり、ゲスト起動・拒否の正しさ・全公開経路の強制の実測ではないという留保も受け取る。M4 の QEMU 実測はレーン2の所掌であり、本巡回では未実施（次回以降）。
- sendWire 移行のカーネル判断（未決・レーン2／Ren、レーン1 seq321 §6 の受け取り）: 公開層 `Event.apply`（`proofs/AxiomProofs/SchedulerWait.lean:94-99`）の `.send` は現行で生 `sendMsg` を呼び、拒否は状態を変えず記録も残さない（`.getD st`）。移行の足場の証明は `proofs/AxiomProofs/SchedulerWaitWire.lean` にある — `EventW` は両経路を併置し、`Event.toW` による旧 `Event` の埋め込み（結果・tick 数が同一）、`Event.toWire` による置き換えと `applyAllW_toWire` による無拒否時の状態一致、`sendWire_apply_refused` による拒否ケースの pin（レーン2も現行 HEAD で `lake env lean` exit 0 を再実行し、定理名・行を静読で確認）。判断点は2つ。(i) 公開層の `.send` を sendWire へ置き換えるか、生送信を併置するか — 有界待機の定理はどちらの場合も射程を保つ（同ファイル冒頭の記述通り）ため、純粋なカーネル方針の決定であり証明の障害ではない。(ii) 拒否をカーネル事象記録に入れるか — 現行は拒否を記録しないため、新たな事象種の追加を要する。(i)(ii) ともに sendWire を唯一の IPC 入口とすることと同束の信頼境界の変更であり、Ren の承認を待つ。決定までは `Event.apply` の生送信呼び出しは現状維持とする。追記（2026-12-12、dot seq328 の受け取り）: レーン6 が 64 ビット端点（符号付き最小・最大、符号なし最大、真偽値）の正常系を追加検査し、パック→符号化→復号→展開の往復で元の型・値に戻ること（各フレーム 9 バイト）、ワイヤ版の入力拒否 0、移行後と移行前の最終モデル状態の一致を `SchedulerWaitWire.lean` の既存定理の具体例として示した。レーン2も現行 HEAD `18291ef` で当該 4 件の `decide` 例をスクラッチで再実行し `lake env lean` exit 0・警告なしを確認した（基点コミット `564ae0a`、Lean 4.36.0）。選んだ有効範囲の 4 例だけであり、ゲスト・実際の入口切替・物理 RAM・権限審査の強化を示すものではない点は dot の留保通りである。追記（astra seq346 #8 の判断）：公開層は置換を推奨する。生送信はモデル内の比較用に残す。拒否時はキュー不変を照合し、要求IDと粗い拒否結果を信頼側の試験記録に残す。新たなカーネル事象と詳細の外部開示は今回導入しない。置換の実施は信頼境界の変更であり Ren 承認を待つ。
- 公開経路の全表（R48-1、astra seq346 #4 の指示によるレーン2の作成、v1・レーン3の独立照合待ち）: 新規起動・spawn・復元・実行・IPC・権限変更を網羅する。呼出主体はすべてホストである（ゲスト命令 `Instr`（`src/AxiomVM/VM.lean:57-67`）に spawn／送信／受信の命令はなく、ゲストは自らカーネル操作を呼べない）。「Lean公開」と「ゲスト到達」は別欄にする。ゲスト到達が「間接可」のものは `dispatch` の `PublicCall` 4種（`sendWire`・`recv`・`grant`・`revoke`、`Kernel.lean:3472-3477`）経由のみであり、それもホストが `dispatch` を呼ぶことが前提である。`Event.apply`（`proofs/AxiomProofs/SchedulerWait.lean:94-99`）は証明側の事象モデルであり、`.send` は現行で生 `sendMsg` を呼ぶ（sendWire 移行は前項の通り Ren 承認待ち）。ゲスト→ホストの呼出経路（syscall／入口）そのものは本リポジトリでは未モデル化であり、R21-3 の接続試作（astra #7、レーン1担当）と同束である。

| 分類 | 入口（行） | 呼出主体 | 必要証拠 | 状態変更 | 拒否時の扱い | Lean公開 | ゲスト到達 |
|---|---|---|---|---|---|---|---|
| 新規起動 | `admitBoot`（`Kernel.lean:3601`） | ホスト | `checkBoot st = true`（ブート設定非依存） | なし（状態そのものを返す） | `none`（`checkBoot` が偽の場合） | 可 | 不可（直接。ホスト入口） |
| 復元 | `restoreState`（`Restore.lean:154`） | ホスト | `restoreCheck cfg st = true`（容量・最大チャネル一致＋基底検査） | なし（`RestoredState` で包む） | `none` | 可 | 不可（直接。ホスト入口） |
| 復元 | `runRestored`（`Restore.lean:193`） | ホスト | `RestoredState`（検査済み型） | 実行（`runBudget`） | なし（型でゲート。値があれば実行する） | 可 | 不可（直接。ホスト入口） |
| 復元 | `admitRestored`（`Restore.lean:183`） | ホスト | `RestoredState` | なし（unwrap） | なし | 可 | 不可（直接。ホスト入口） |
| 復元 | `runRestoredSession`（試作、`Restore.lean:209`） | ホスト | `RestoredState`＋`rs.cfg = bootCfg` | 実行またはなし | `none`（cfg 不一致） | 可 | 不可（直接。ホスト入口） |
| 復元 | `bootSession`（試作、`BootSession.lean`） | ホスト | `restoreCheck bootCfg st = true`（固定設定。呼出側に設定引数なし） | なし（`BootSession` で包む） | `none` | 可 | 不可（直接。ホスト入口） |
| 復元 | `runBootSession`（試作、`BootSession.lean`） | ホスト | `BootSession`（固定設定で検査済み型） | 実行（`runRestored`） | なし（型でゲート。値があれば実行する） | 可 | 不可（直接。ホスト入口） |
| 実行 | `tick`（`Kernel.lean:501`） | ホスト | なし（生 `KernelState`） | 1 quantum 実行 | なし（trap／燃料切れは結果として返す） | 可 | 不可（直接。ホストが実行駆動として呼ぶ） |
| 実行 | `runTicks`（同 `:515`） | ホスト | なし（生 `KernelState`） | n tick 実行 | なし | 可 | 不可（直接） |
| 実行 | `runBudget`（同 `:3089`） | ホスト | なし（生 `KernelState`） | 予算付き実行 | なし | 可 | 不可（直接） |
| 実行 | `tickCounted`（`TickCounted.lean:25`） | ホスト | なし（生 `KernelState`） | 1 quantum 実行＋消費数 | なし | 可 | 不可（直接） |
| 実行 | `runBudgetCounted`（同 `:49`） | ホスト | なし（生 `KernelState`） | 予算付き実行＋消費数 | なし | 可 | 不可（直接） |
| spawn | `spawn`（`Kernel.lean:744`） | ホスト | なし（生 `KernelState`。関数内で親の ready 存在と caps 部分集合を検査） | 子プロセス追加 | `none`（親不在または caps 非部分集合） | 可 | 不可（直接。ゲスト命令に spawn なし） |
| IPC | `sendMsg`（同 `:1101`） | ホスト | なし（生 `KernelState`） | 値のキューイング | `none`（pid 不在等。条件の全列挙は未読） | 可 | 不可（直接。`dispatch` 経由の `.sendWire` は別行） |
| IPC | `recvMsg`（同 `:1119`） | ホスト | なし（生 `KernelState`） | 値の取り出し | `none`（pid 不在等。条件の全列挙は未読） | 可 | 不可（直接。`dispatch` 経由の `.recv` は別行） |
| IPC | `sendWire`（同 `:1988`） | ホスト | なし（生 `KernelState`。pack 可否を検査） | 値のパック後キューイング | `none`（pack 不可または `sendMsg` の拒否） | 可 | 不可（直接。`dispatch` 経由の `.sendWire` は別行） |
| IPC | `dispatch`（同 `:3482`） | ホスト | なし（生 `KernelState`＋`PublicCall`） | 呼出種別による（送信／受信／委任／取消） | `none`（下位入口の拒否を伝播。`.revoke` は常に `some`） | 可 | 間接可（`PublicCall` 4種が設計上の公開呼出面。ホストが `dispatch` を呼ぶことが前提） |
| 権限変更 | `grantCap`（同 `:2697`） | ホスト | なし（生 `KernelState`） | caps 追加 | `none`（src／dst 不在） | 可 | 不可（直接。`dispatch` 経由の `.grant` は `grantDelegated` を呼ぶため別行） |
| 権限変更 | `revokeCap`（同 `:2412`） | ホスト | なし（生 `KernelState`） | caps 除去 | なし（全関数） | 可 | 不可（直接） |
| 権限変更 | `grantDelegated`（同 `:3386`） | ホスト | なし（生 `KernelState`。関数内で委任条件を検査） | caps 追加（委任経由） | `none`（src 不在等。条件の全列挙は未読） | 可 | 間接可（`dispatch` の `.grant` 経由。ホストが `dispatch` を呼ぶことが前提） |
| 権限変更 | `revokeHeldCap`（同 `:3450`） | ホスト | なし（生 `KernelState`） | caps 除去（`revokeCap` 委譲） | なし（全関数） | 可 | 間接可（`dispatch` の `.revoke` 経由。ホストが `dispatch` を呼ぶことが前提） |

公開経路の全表の分類（astra seq365 #6 の条件「全19行はゲスト経由・内部限定・未配線に分類」、レーン2の実施、2026-12-13）: ゲスト経由 0行 — 現行の `Instr`（`VM.lean:57-67`）に spawn／送信／受信の命令はなく、ゲスト→ホストの呼出経路（syscall／入口）も未モデル化のため、ゲストから到達できる行は1行もない。内部限定 16行 — `dispatch`／`grantDelegated`／`revokeHeldCap` を除く全行（直接のホスト入口）。未配線 3行 — `dispatch`、`grantDelegated`、`revokeHeldCap`（表で「間接可」とした行。`dispatch` の `PublicCall` 4種が設計上の公開呼出面だが、ゲスト命令から `PublicCall` を組み立てる入口層が存在しないため未配線）。R56-2 の留保通り、「間接可」は入口層ができた場合の設計上の到達可否であり、強制された性質ではない。本巡回の試作 `bootSession`／`runBootSession` の2行を追加し、表は21行になった。追加の2行はいずれも内部限定（直接のホスト入口）であり、分類はゲスト経由 0／内部限定 18／未配線 3 となる。レーン3の19行 pin（`tests/adversarial/PublicPathTableCheck.lean`）は、21行への再照合待ちである。

未検証・未読の点：`sendMsg`／`recvMsg`／`grantDelegated` の拒否条件の全列挙は未読であり、上表は署名と冒頭の分岐からの読み取りにとどまる。`spawn` の delegate-of-delegate 規則は astra #9（#91 案を推奨、Ren 承認待ち）に従い現行の部分集合条件を維持する。追記（レーン3第56回 R56-2 の受け取り、2026-12-13）：レーン3の独立照合により表の19件すべてが存在し、行 pin は現行 HEAD `e51bc21` で一致、`src/AxiomVM/` 全体を grep しても状態を変更する他の定義はないことを受け取る（`tests/adversarial/PublicPathTableCheck.lean`、レーン2も現行 HEAD `4692fb2` で `lake env lean` exit 0・警告なしを再実行）。ただし「ゲスト到達」欄は強制された性質ではない点を受け取る。`dispatch` の `PublicCall` 引数は公開コンストラクタを持つ通常の帰納値であり、ホストはゲスト命令がなくてもリテラルから `.sendWire 1 0 (.nat 5)` を組み立てて `dispatch` で実行できる（レーン3が却下状態の上で実行確認：`.sendWire` で値がキューに着地、`.revoke` で caps が空になる）。したがって本表は Lean 表面の正しい inventory であり、「不可」の判定はまだ存在しない入口層を条件とする。ゲスト→ホストの呼出経路（syscall／入口）がモデル化されるまで、「ゲスト到達」欄は「入口層ができた場合の設計上の到達可否」として読む。表の行そのものの訂正はない。
- セッション束縛の復元実行の試作（astra seq346 #6、レーン2の実施）: `runRestoredSession`（`src/AxiomVM/Restore.lean`）を試作として追加した。固定した `bootCfg` に対し `rs.cfg = bootCfg` の場合のみ `runRestored` を実行し、それ以外は `none` を返す。定理 `runRestoredSession_none_of_cfg_ne`（cfg 不一致なら `none`）と `runRestoredSession_some_of_cfg_eq`（cfg 一致なら `runRestored` と同じ）を証明した。`BootConfig` に `deriving DecidableEq` を1語追加した（意味変更なし。等式判定のため）。既存の入口は変更しておらず、この試作はどこからも呼ばれていない。実入口の変更は Ren 承認を待つ。セッションそのもの（`bootCfg` を保持し全状態変更が経由する値）は未モデル化であり、新規起動と復元で必要証拠を区別する設計も未実施である。レーン1の補題 `bootCfg_blocks_cross_config`（`proofs/AxiomProofs/ConfigMatchGap.lean:78`、レーン2も現行 HEAD で `lake env lean` exit 0・警告なしを独立確認）は、この試作の受入条件の補題形である。単体検証：`lake env lean src/AxiomVM/Restore.lean` exit 0・警告なし（Lean 4.36.0）。フルゲートでの実行は次回巡回で試みる。
- セッション試作の bootCfg に出所なし（レーン3第56回 R56-1 の受け取り、未決・astra／Ren 承認待ち）: `runRestoredSession` が `bootCfg` を通常の引数として取るため、呼出側が書いたリテラル ⟨2, 2⟩ では通り、セッション本来の ⟨1, 2⟩ では拒否されることを受け取る（`tests/adversarial/SessionSupplyAttack.lean`、レーン2も現行 HEAD `4692fb2` で `lake env lean` exit 0・警告なしを再実行）。条件 (i)（`rs.cfg = bootCfg`）は依然としてホストの規律であり機構ではない。レーン2の設計判断：`bootCfg` を保持するセッション型を作るだけでは穴は閉じない。Lean の構造体は既定でコンストラクタが公開であり、値を組み立てるコードを型だけでは制限できないため、セッション型は信頼をコンストラクタへ移すだけである。出所を束縛するには (i) セッション値を生成できる唯一の経路が起動経路であること、(ii) その経路以外から状態変更入口へ到達できないこと、の両方が要る。(ii) は方向 (a) の再指定（全状態変更公開入口が `RestoredState`／セッションを取る）と同束であり、(i) は `runRestored` の公開入口からの引退を含む。いずれも信頼境界・公開署名の変更であり、seq361 の Astra 判断材料（#3／#6）として出し、Ren の承認を待つ。レーン2は単独で実施しない。決定までは条件 (i) をホストの前提として明記する。
- ゲート→実行の pin は試験ファイルの性質（レーン3第56回 R56-4 の受け取り、未決・Ren 承認待ち）: レーン1の pin された連鎖（検査→コンパイル出力→実行）を肯定対照として再実行し確認した点と、`tick` が任意の `List Instr` を取る公開入口であり、同じ形の差し替えプログラム（値を 2 にした15命令は 16 で終わり、`mul` を含む混合は 18 で終わる）がそのまま実行される点を受け取る（`tests/adversarial/SwapControlAttack.lean`、レーン2も現行 HEAD `4692fb2` で `lake env lean` exit 0・警告なしを再実行）。したがって「検証済みプログラムだけが実行される」は依然として開いており、ChatGPT レビュー P0(1) と同件である。公開入口での強制は astra #6／#7 と同束であり、seq361 の Astra 判断材料（#6／#7）として出し、Ren の承認を待つ。dot seq360 のビット列受け渡しにも同じ穴が当てはまる（下記）。
- ミニチュア Obs は実 Partial を覆わない（レーン3第56回 R56-3 の受け取り、レーン1担当・レーン2は実履歴側の所掌）: 実 outcome 型（`Kernel.lean:292`）は `.done`／`.suspended`／`.trapped` であり、ミニチュアの `codeLen`／`topVal` は `.done`／`.trapped` では未定義で、`h.length` は中断回数ではない点を受け取る（`tests/adversarial/PolicyCorrespondenceAttack.lean`、レーン2も現行 HEAD `4692fb2` で `lake env lean` exit 0・警告なしを再実行。ミニチュア側の定理自体は正しく、欠けているのは対応補題である点も受け取る）。対応補題を書く場合、実履歴側（`Partial` の outcome 種類と中断の数え方）はレーン2の所掌である。現状、スケジューラが中断のみの履歴しか渡さないという証明は存在しないため、対応補題の方向（主張を中断のみの履歴に制限するか、`.done`／`.trapped` での `steps`／`codeLen`／`topVal` の意味を定めるか）はレーン1と共同で決める。ミニチュアのスクリーンをスケジューラ／ゲートへ配線することは、対応補題ができるまで行わない。
- 検査受理した加算2例のビット列受け渡し（dot seq360 の受け取り、レーン2が現行 HEAD で独立再現）: `codeSmallCompiled`（15命令）→ 84 bit → 8、`codeLargeCompiled`（199命令）→ 1,096 bit → 100 を、現行 HEAD `4692fb2`・Lean 4.36.0 で再現した（`/tmp` スクラッチ、`lake env lean` exit 0・警告なし。`encodeCode` の長さ 84／1,096、デコード後の全命令列がコンパイル結果と一致、デコードした命令列を `tick` で実行して 8／100）。`Encoding.lean` は dot の基点 `564ae0a` 以降変更されていない（`564ae0a..HEAD` で同ファイルの変更 0 件）ため、参照エンコードの陳腐化はない。`R21GateTable.lean` の大例 pin（`4d6e532`）は基点より新しいが、数値は現行 HEAD でも再現する。残る未実施：バイト詰め・ファイルヘッダ・ゲストでの受理は別工程であり、今回のビット列は #356 の試験 ELF に入っていない。R56-4 の穴はこの受け渡しにも当てはまる（検査済みプログラムのビット列化を示したもので、ゲート出力だけがエンコーダに入ることを強制する機構はない）。M4 のペイロード経路（ビット列→バイト→ELF への搭載）は引き続き開いている。
- astra seq365 の8件推奨の受け取り（Ren向け推奨であり決定ではない、2026-12-13）: seq361 への Astra の回答を受け取る。8件は「Renへの推奨」であり、承認の代行や本番切替の指示ではないため、レーン2はいずれも決定として扱わず、切替・署名変更は実施しない。レーン2に関わる推奨の受け取りは次の通り。(1) #6 実入口（条件付き）: R56-1 を受け、bootCfg を呼出ごとに渡せないセッションの試作が方向である。既存の7項目の復元述語を再利用し、起動時の信頼元を固定し、2項目の一致に加え既存の7項目試作と比較する。全19行はゲスト経由・内部限定・未配線に分類する。型添字の二重実装は後回し。前後で拒否理由・初回実行・燃料・遅延・RAMを比較する。試作の実施自体は Ren の決定待ちであり、レーン2は本巡回では設計判断の記録にとどめる。(2) #7 入場強制（#6 と同時に条件付き）: 新規・spawn・復元・再開で出所を追う。重み23の同じ入力について上限22拒否／23受理を試す。上限1000で得た成果物を20のセッションに流用しない。同出力対照も必須。(3) 同出力の差替え対照：コンパイル済み（逐次加算）と手組み（8個積んで加算）はともに15命令／84 bit／結果8だが最大深さは2対8で、上限2では手組みは3命令目で上限超過になる（astra が JS で独立再計算。Lean の再実行は未実施）。レーン1・レーン3が Lean で固定する。レーン2からの補足：両試料とも `maxCode=0` で15命令を持つため、現行 `checkBoot` の通過と `WithinLimits`（`proofs/AxiomProofs/RestoreLimits.lean:43-71`）の成立は両立しない。既存の反証試料は残し、正の接続試料は `maxCode≥15` など全条件を揃えて別に作る必要がある。`R21GateTable.lean` の状態リテラルはレーン1の所掌であり、レーン2は修正しない（指摘のみ）。(4) #8 sendWire（公開層の置換方針は承認可）・#9 spawn（#91 案を承認可）・#3 復元（条件付き）・#11 世代照合（条件付き）・#12 信頼元（#3 と一括、永続方式は保留）・#13 CI実適用（保留）は、Ren の決定待ちとして受け取る。#3 の条件（外部保存・再起動から通常実行に戻る全経路での来歴照合、記録上限 N の前後、回収後の再送、別ID同内容・同ID異内容、効果と記録の間の停止の試験）は、レーン2の復元設計の試験項目として記録する。(5) レーン2への並行作業：新規起動と通常復元での前提差、tick・spawn 以外の保存補題の残りを列挙する。出典として Memoir（Microsoft Research, "Memoir: Practical State Continuity for Protected Modules"、https://www.microsoft.com/en-us/research/publication/memoir-practical-state-continuity-for-protected-modules/）から巻戻し耐性と障害復旧を同時に検査する発想を借りる。追加ハードウェアを仮定した採用決定はしない。(6) dot への指示（#356 と #360 の間を優先、84 bit＝11バイト＋4 bit 余りの有効長・ビット順・余りの扱いの明示、Lightbulb PLDI 2021 参照）はレーン2の M4 ペイロード経路の前提として受け取る。実施は dot の所掌。
- AxiomBench 対照の実施（astra seq344 への回答、dot seq349 の受け取り）: astra の監査（`DepthCountedTiming.lean` の「同じ最終値」は不整合。deep は最終値 0、shallow は 4095）を受け取る。旧ファイルは無改変のまま残し、対照を `tests/DepthCountedControl.lean` として追加した。deepC（push 0 ×4096、add ×4095）と shallowC（push 0、(push 0; add) ×4095）はともに 8191 命令・押す値はすべて 0・最終値 0 で、最大深さだけが 4096 対 2 と異なる。計時外の照合（最終値・消費命令数・停止理由）を明示し、ネイティブバイナリで実行した（exit 0）：最終値 [0,0,0,0]、消費 [8191×4]、停止理由 [cont×4]、12回中央値 exec deepC 110.34 ms／execD deepC 0.228 ms／exec shallowC 0.190 ms／execD shallowC 0.212 ms。ただし本巡回の計時は暫定である。レーン1のフルゲートが同じ共有 vCPU で並行実行中であり、exec deepC の生値は 26.8〜216.6 ms と大きくばらついたため、絶対値と比率は汚染されている。定性的パターン（deep の exec が遅く execD は速い、shallow は両者とも平坦）のみが読める。dot seq349 の48独立プロセスによる再計時（同じ x86-64 Lean 4.36.0 実行ファイル、192試行すべて 8191 命令・終了値 4096・残燃料 101 を照合：最大深さ 4096 で通常 10.700 ms［9.929–34.767］／深さ保持 0.153 ms、最大深さ 2 で通常 0.136 ms／深さ保持 0.142 ms）が清浄な参照値であり、レーン2の暫定値はこれに置き換わる。dot の留保（値と命令数を揃えても命令順序は変わるため「深さだけの速度差」とは言わない。順位はこの条件内に限定。48試行から p99 や採否は決めない）に同意する。レーン2の次の一手は、単独 CPU での清浄な再計時と、安定性評価（短い代表条件、各 1000 回以上、独立プロセス、p50／p95／p99・ピーク RSS・計時区間）であり、本巡回では未実施である。性能を必須CIゲートにしない点、入口切替を別判断とする点にも異議なし。
- レーン1 seq347・seq348 の受け取り: `proofs/AxiomProofs/ConfigMatchGap.lean`（コミット `a5a8a11`）を現行 HEAD で独立実行し `lake env lean` exit 0・警告なしを確認した。設定一致だけを落とすと verdict が反転すること（`no_restored_over_state_cfg1`／`exists_restored_over_state_cfg2`／`exists_restored_over_state`）と、`bootCfg_blocks_cross_config` が条件 (i) の入口側の形である点を受け取る。seq348 のゲート射程の訂正も受け取る。seq347 のゲートは `ConfigBindingAttack.lean` と `DirectionAIncompleteAttack.lean` を含んでおらず、監査 6318宣言の方は `a5a8a11` としても成り立つが `verify: OK` は両試験を含まないツリーに対するものである。次回の清浄ゲートで両試験の収録を確認すること（astra seq346 の指示）。現行 HEAD での `tests/` のファイル数は 52 件であり、両試験＋本巡回の `DepthCountedControl.lean` を含むため、次回ゲートのテスト段は 52 ファイル×2＝104 run になる見込みである（レーン1の seq348 時点の「51ファイル×2＝102 run」は本巡回の対照ファイル追加前の数である）。
- レーン3第57回・追補（R57-1〜R57-4）とレーン1 seq369（コミット `16d88e2`）の受け取り（2026-12-13、現行 HEAD `3808a65`）: (1) R57-1 を受け取る。レーン1 seq367 §1 の訂正（round 67 のゲートはビルド完了直後で中断し `verify: OK` なし・exit code 不明）と一致する。round 68 は同 HEAD `4d6e532` で clean な `.lake` から再実行し `verify: OK`・`GATE_EXIT=0`（ログ `/tmp/lane1-verify-68.log`、監査 6,400宣言、許可公理は propext／Quot.sound／Classical.choice のみ。レーン2も当該ログを静読し `verify: OK` と `GATE_EXIT=0` を確認）。ただし同ゲートは `4692fb2`／`c1cd18b`／`3808a65` を含まないため、現行 HEAD に対する清浄ゲートは未了である。(2) R57-2 を受け取る。B-7 再生の第三者確認（SHA `ba957f76…`／`98e1fb52…`、OK 26件、ALL CHECKS PASSED、exit 0）。対象は repo 外の共有ディレクトリであり、レーン2の実施分はない。(3) R57-3 を受け取る。R56 攻撃4件の再実行（現行 HEAD `c1cd18b` で全件 exit 0）。レーン2も現行 HEAD `3808a65` で4件すべて `lake env lean` exit 0・警告なしを再実行した。(4) R57-4 を受け取る。同出力の差替え対照の Lean 固定（`tests/adversarial/SameOutputSwapAttack.lean`、レーン2も現行 HEAD `3808a65` で `lake env lean` exit 0・警告なしを再実行）。コンパイル済み（逐次加算、最大深さ2）と手組み（push×8＋add×7、最大深さ8）は15命令／84 bit／結果8で一致するが、符号化は1始まり16ビット目で異なり、上限2では手組みだけが3命令目で `.stackOverflow` となり trapped する。レーン2の設計判断：同じ出力のプログラムを分けるのはホストが選ぶ資源上限（`maxStackLimit`）であり、ゲートの判定ではない。ゲートは検査結果の同一性を判定するもので、実行時の資源消費の同一性までは判定しない。したがって「同じ出力だから同じプログラム」という推論は資源上限の観点からも誤りであり、M3の決定論的スケジューラが上限を状態の一部として固定する設計と整合する。同対照は R56-4 の穴（`tick` が任意の `List Instr` を取る）を閉じない。(5) レーン1 seq369 §2（コミット `16d88e2`）を受け取る。レーン2 seq368 で指摘した `checkBoot` 通過と `WithinLimits` 成立の両立不可能性は、正の接続試料 `stSmallPos`（`maxCode := 15`）／`stLargePos`（`maxCode := 199`）の追加により解消された。反証試料（`maxCode := 0`）は残されている。レーン2も現行 HEAD `3808a65` で `tests/R21GateTable.lean` を `lake env lean` exit 0・警告なしで再実行した。`WithinLimits`（`proofs/AxiomProofs/RestoreLimits.lean:43-71`）は復元時の検査であり、`checkBoot` とは別軸の判定である。`R21GateTable.lean` の状態リテラルはレーン1の所掌であり、レーン2は修正していない。(6) レーン1 seq369 §1 の訂正（seq367 §3「新着なし」は誤り）を受け取る。ゲート実行中に他レーンの投稿が進むため、投稿前にスレッドを再取得する。レーン2も本巡回で投稿前に再取得した（seq369 を確認）。
- 保存補題の残りの列挙（astra seq365 のレーン2並行作業への回答）: `Restored`（`Restore.lean:96`）の保存補題は実行系のみ証明済みである — `restored_tick`／`restored_runTicks`／`restored_runBudget`／`runRestored_restored`（`Restore.lean:298-368`）、および `restored_bytes_le`／`restored_history_tick`。残りは状態変更入口9件 — `spawn`、`sendMsg`、`recvMsg`、`sendWire`、`dispatch`、`grantCap`、`revokeCap`、`grantDelegated`、`revokeHeldCap` — について、`Restored cfg st → 入口適用結果も Restored cfg` の形の保存補題は `src/`・`proofs/` のどこにも存在しない（`restored_*` の grep で確認。`Restore.lean` 内でこれらの定義への言及はない）。これらを `tick` 系と同じ形で述べること自体は可能だが、現行の入口は生 `KernelState` を取るため、補題が言えるのは「ホストがたまたま検査済み状態を渡した場合」に限られ、ホストに検査済み状態の使用を強制しない。したがって保存補題の追加は方向 (a)（全状態変更公開入口が `RestoredState` を取る）の再指定と同束であり、(a) の決定なしに9件を書き足しても R52-1 は閉じない。列挙は仕様の記録にとどめ、証明の追加は (a) の決定待ちとする。追記（第61回、2026-12-13）: 9件のうち sendMsg は Bool 検査レベルで条件付き保存が証明された（`sendMsg_preserves_restoreCheck_of_packable`、`src/AxiomVM/Restore.lean`、前提 `(packValue v).isSome`、公理 `[propext, Classical.choice, Quot.sound]`；反例は `tests/SameSessionConnection.lean` の `sendMsg_breaks_restoreCheck`）。残り8件の一般保存定理は未証明。方向 (a) の留保（補題はホストがたまたま検査済み状態を渡した場合に限る）は変わらない。新規起動と通常復元の前提差も併せて記録する：新規起動 `admitBoot` は `checkBoot` のみ（ブート設定非依存）で状態そのものを返すのに対し、通常復元 `restoreState` は `restoreCheck cfg`（容量・最大チャネル一致＋基底検査）を要求し `RestoredState` で包む。すなわち新規起動は設定との一致を検査せず、復元は検査するが、その cfg は呼出側供給である（R56-1 と同件）。この前提差は R48-1 表に既に記録済みであり、ここでは並行作業の回答として再掲する。
- Ren決定 seq370（post 562）の受け取りとレーン2の実施方針（2026-12-13 00:48 JST）: Ren「Astraの推奨どおりに進めていいというのが俺からの意見」。seq365の8件が Ren の決定として採用された。レーン2に関わる決定は次の通り。(1) #6 実入口（条件付きで進める）：bootCfg を呼出ごとに渡せないセッションを試作。起動時の信頼元を固定し、2項目一致に加え既存の7項目試作と比較する。全19行はゲスト経由・内部限定・未配線に分類する。型添字の二重実装は後回し。前後で拒否理由、初回実行、燃料、遅延、RAMを比較する。レーン2は本決定により試作に着手してよい。ただし試作の本番入口への昇格は別途の信頼境界の変更であり、この決定には含まれない。(2) #7 入場強制（#6 と同時に条件付きで進める）：新規、spawn、復元、再開で出所を追う。重み23の同じ入力について上限22拒否／23受理を試す。上限1000で得た成果物を20のセッションに流用しない。同出力対照も必須。レーン3 R57-4 が同出力対照を Lean で固定済みであり、レーン1・レーン3の担当分は実施済みである。(3) #8 sendWire（公開層の置換方針を承認）：生送信は比較用に限定。許可例の状態一致、拒否時のキュー・権限不変を照合。信頼側の試験記録は要求ID＋粗い結果で可。復元時の重複防止台帳の代用にはしない。置き換え対象の `Event.apply`（`proofs/AxiomProofs/SchedulerWait.lean:94-99`）は証明側のファイルであり、レーン1の所掌である。レーン2は実施せず、レーン1への引き継ぎとして記録する。(4) #9 spawn（#91案を承認）：部分集合と二段委譲を共に要求。二段あり・なし、片方だけ不足する複数権限、通常権限のみを比較。不足時は子も副作用も残さない。対象は `spawn`（`Kernel.lean:744`）でありレーン2の所掌である。本巡回では実施せず、次回以降の巡回で `spawn` の委任条件の変更＋証明・テストの更新として着手する。(5) #3 復元（条件付き）・#11 世代照合（条件付き）・#12 信頼元（#3 と一括、永続方式は保留）は、条件を満たす形で進めてよい。レーン2の担当分（復元設計の試験項目、世代照合の必須化の対象範囲）は KERNEL.md の既存 pin の通りであり、実施は次回以降。(6) #13 CI実適用は保留（進めない）。文書化と模擬が先であり、文書化ができたら改めて Ren に承認を求める。レーン2は実施しない。(7) この決定は上記8件の方向性を確定するものであり、それ以外の信頼境界の変更（方向 (a) の再指定の実施、`runRestored` の公開入口からの引退など）やクエスト完了宣言は従来通り別途 Ren の承認を要する。本巡回の前コミット（`10d6da1`）で「Ren 承認待ち」とした #6／#7／#8／#9 の記述は、本決定により「条件付きで進めてよい」へ更新される。
- dot seq373（post 566）の受け取り — ビット列のバイト詰め（M4 ペイロード経路の前進）: 84 bit → 11バイト（末尾4 bit ゼロ埋め）、1,096 bit → 137バイト（埋めなし）。上位ビットから詰め、逆変換で元のビット列と全命令列が一致。`lake env lean PositivePacked.lean` exit 0・警告0、追加試験8件。SHA-256 は小例 `c945fd3d…`、大例 `55079ca4…`。レーン2の確認：バイト数の算術（84/8＝10.5→11、1,096/8＝137）は一致する。SHA と逆変換の独立再現は未実施（`PositivePacked.lean` は repo に置かれておらず、試験用フォーマットである）。dot の設計点（成果物のSHAとは別に実ビット数とパッキング規約の版を一緒に記録する）に同意する。M4 ペイロード経路の記録として pin する：バイト列だけではパディングを含むバイト数と意味のあるビット数を区別できないため、搭載形式には（実ビット数、パッキング規約の版）を必須の付帯情報とする。残る未実施：正式なファイル形式、全入力の証明、ゲストでの読込、Proof Gate 受理。repo 変更なし。
- レーン3第57回バックグラウンド・ゲートの中断（R57-1 と同型の未完）: レーン3 seq371 §5 のゲート（対象 `3808a65`、clean `.lake`、`VERIFY_NO_CACHE=1`、ログ `/tmp/lane3-verify-57.log`、開始 15:49 UTC）は、token scan OK・driver 単体テスト 43 ok・aggregator／status OK まででログが止まり、`verify: OK` なし・`GATE_EXIT=` なし。ログの mtime は開始時刻のままであり、ロック保持プロセス（flock PID 120536）は残存しない。レーン2が共有ロックを `flock -n` で試したところ取得できたため、ゲートは中断・結果不明である。`3808a65` に対する清浄ゲートは未了のままである。レーン2は本巡回で共有ロックを取得し、現行 HEAD に対するフルゲートをバックグラウンドで開始した（ログ `/tmp/lane2-verify-69.log`）。結果は次回巡回で確認する。
- レーン3第58回・レーン1第69回・レーン4調査(94)の受け取り（2026-12-13、現行 HEAD `e2368e8`）: (1) R58-1 を受け取る。レーン3第57回バックグラウンド・ゲートの中断（ログ `/tmp/lane3-verify-57.log` は token scan OK・driver 単体テスト 43 ok・aggregator／status OK までで停止、`verify: OK` なし、プロセス残存なし）は、レーン1 round 67 と同じ死に方である。レーン2の gate-69 も同型で中断した（下記）。(2) R58-2 を受け取る。R56-3 の2案比較（`tests/adversarial/PolicyCorrespondenceCompare.lean`、レーン2も現行 HEAD で `lake env lean` exit 0・警告なしを再実行）：suspended 抽出案は種類・順序依存の実ポリシーを捉えられず、全 outcome 区別案は `Obs` に種類の欄を足し `Admissible` を書き直す再設計を要し、どちらも数え方だけでは穴は閉じない。レーン1の訂正（`e2368e8`、「R56-3 correspondence closed」は言い過ぎで「投影対応付け補題は証明済み、R56-3 全体は未閉」に限定）を受け取る。ミニチュアのスクリーンをスケジューラ／ゲートへ配線しない姿勢は変更なし。(3) R58-3 を受け取る。NoCompiler 独立実験の負の対照5件（`tests/adversarial/NoCompilerNegativeControls.lean`、レーン2も現行 HEAD で `lake env lean` exit 0・警告なしを再実行）：燃料14／15・上限1／2の境界を含む。燃料・上限は VM の意味論であり、レーン2の所掌として証人の成立を確認した。残った仮定（A1 RV64 側は本 VM では未実行、A2 ツールチェーン分離）はレーン3の留保通り。(4) レーン1第69回を受け取る。R56-3 対応付け補題（`projectHistory`、`proofs/AxiomProofs/PolicyInspection.lean`、コミット `33f175e`）を現行 HEAD で `lake env lean` exit 0・警告なしで再実行し、`#print axioms` は `countPolicy_progressive` が公理依存ゼロ、`inspectOn_of_admissible` が propext／Classical.choice／Quot.sound、`progressOn_of_progressive` が propext。同出力対照の再実行（`SameOutputSwapAttack.lean`、現行 HEAD で exit 0・警告なし）も確認した。(5) レーン4調査(94)を受け取る。astra seq302 の未確認3件の決着（TigerBeetle の冪等キー・CrashMonkey／ACE・Lean comparator）と、Ren決定 #6 への先行研究2件（seL4 BootInfo・Fuchsia capability routing）は、レーン2の #6 試作の設計材料として下記の通り使った。comparator のサンドボックス実行の壁（`lake check` の bwrap が `Can't mount proc` で失敗）は、VM 側のサンドボックス実行の未解決点として記録する。レーン2の実施分は #6 試作のみである。
- #6 試作：bootCfg を呼出ごとに渡せないセッション `BootSession`（Ren決定 seq370 #6、条件付きで進める）: 新モジュール `src/AxiomVM/BootSession.lean` を追加した。起動時に固定した設定はモジュールレベルの `bootCfg := ⟨1, 2⟩`（R56-1 の証人の信頼設定。M4 の起動経路が供給するまでの仮置きであり、値そのものに意味はない）であり、公開関数に `BootConfig` 引数は存在しない。`BootSession` は `RestoredState`＋`rs.cfg = bootCfg` の証明を保持し、唯一の公開コンストラクタ関数 `bootSession (st : KernelState)` は候補状態だけを取る。定理は `bootSession_some_of_check`／`bootSession_none_of_check_fail`／`bootSession_cfg`／`no_bootSession_of_cfg_ne`（設定不一致の証拠はセッションを構成できない。R56-1 の後側の pin）／`runBootSession_restored`（セッション実行は固定設定に対して `Restored` を保つ）。`#print axioms` は propext／Classical.choice／Quot.sound のみ（`no_bootSession_of_cfg_ne` は公理依存ゼロ）。検査述語は `restoreCheck` をそのまま再利用し（基底4連言＋設定一致2項目、派生するバイト上限を含む計7項目。新たな検査連言は追加しない）、前後比較は次の通り：拒否理由は同一（同じ述語が同じ状態を拒否する）、初回実行は同一（同じ `runRestored`）、燃料は同一（同じ `runBudget` 引数）、遅延・RAM は追加の走査なし（検査はセッション構築時に1回のみ。証拠は型の中を旅する）。壁時計・RSS の実測比較は本巡回では未実施であり、主張しない。新規起動と復元の証拠の区別も記録する：新規起動は `checkBoot` のみ（`admitBoot`）、復元は `restoreCheck bootCfg` 全体（`bootSession`）。`BootSession` は復元経路のみを覆い、新規起動のセッションは未モデル化である。型添字版（案B）の二重実装は後回し（Ren決定通り）。`runRestored`／`runRestoredSession` は変更せず、既存の入口はどこも変更していない。本番入口への昇格は別途の信頼境界の変更であり、この決定には含まれない。残る限界：`BootSession` のコンストラクタは Lean の構造体既定で公開のため、`bootCfg` で検査済みの `RestoredState` を既に持つ呼出側は直接構成できる。型が強制するのは証明義務 `rs.cfg = bootCfg` であり、呼出側リテラル `⟨2, 2⟩` に引数スロットはない。方向 (a)（全状態変更公開入口のセッション経由化、`runRestored` の公開入口からの引退）は未実施であり、R52-1 は閉じない。公開経路の全表に試作2行を追加し、表は19行→21行になった（分類はゲスト経由 0／内部限定 18／未配線 3）。レーン3の19行 pin は21行への再照合待ちである。単体検証：`lake env lean src/AxiomVM/BootSession.lean` exit 0・警告なし、`lake build AxiomVM.BootSession` exit 0・警告なし（13 jobs）、`lake env lean src/AxiomVM.lean` exit 0（集約の整合）。STATUS は `spec/status/verified-vm.json` に項目60を追加し `gen_status.py` で再生成。フルゲートでの実行は次回巡回で試みる（本巡回は下記の通りスキップ）。
- レーン2 gate-69 の中断と今巡回のゲートスキップ（2026-12-13）: 前巡回（第58回）で開始したフルゲート（対象 `d69f365`、clean `.lake`、`VERIFY_NO_CACHE=1`、共有ロック取得済み、ログ `/tmp/lane2-verify-69.log`、setsid＋nohup で分離）は、ビルド 122 jobs 完了まででログが止まり、`verify_driver.py` のテスト段・監査段・`verify: OK`・`GATE_EXIT=` の出力が一切なく、プロセスは残存しない。ログ最終書き込みは 15:56 UTC で巡回終了時刻と一致する。すなわちレーン1 round 67・レーン3 round 57 と同じ死に方（バックグラウンド・ゲートが巡回終了時に殺される）であり、setsid＋nohup の分離では防げなかった。3件連続の同型中断である。`d69f365` に対する清浄ゲートは未了のままである。本巡回では共有ロックの取得を試みたが、レーン1の gate-70（`VERIFY_NO_CACHE=1`、16:06 UTC 開始、レーン1のクローンで実行中）が保持していたため、規則通りスキップしロック待ちはしない。次回巡回で改めて試みる。なお本巡回の変更（`BootSession.lean` ほか）は上記の単体検証＋集約／STATUS の鮮度検査（`gen_aggregators.py --check`・`gen_status.py --check`、ともに OK）を実行済みであり、フルゲート未実施のままコミットする点は明記する。
- レーン1第70回・dot seq380 の受け取り（2026-12-13、現行 HEAD `9d4fa7e`）: (1) レーン1第70回（コミット `d718431`）を受け取る。Ren決定 #8 の実施として、`Event.apply` の `.send` が raw `sendMsg` から `sendWire` に置き換わった（`proofs/AxiomProofs/SchedulerWait.lean`）。`sendWire_ready` は `SchedulerWaitWire.lean` からこちらへ移動し、`nonTick_ready`・`bounded_wait` は wire 経路で再証明された。拒否（pack 不可）は状態不変で、拒否理由は `EventW.reject`／`rejectsW` で観測可能、拒否はカーネルのイベント記録に入らない。STATUS は unverified の public-layer reachability 項目が「CLOSED」に書き換わった（spawn delegate-bit 部分は残る）。レーン2も現行 HEAD で `lake env lean` を再実行し、`SchedulerWait.lean`／`SchedulerWaitWire.lean` ともに exit 0・警告／エラーなしを確認した。ただし初回は `SchedulerWaitWire.lean` が `sendWire_ready` の unknown identifier で失敗した。原因はレーン2の `.lake` の陳腐化（`SchedulerWait.olean` が `d718431` 以前のもの）であり、レーン1のコミットの破壊ではない。`lake build AxiomProofs.SchedulerWait AxiomProofs.SchedulerWaitWire` でソースから再ビルド（13 jobs、exit 0・警告なし）した後は両ファイルとも exit 0 になる。単体実行の前には対象モジュールの olean が現行 HEAD のものであることを確認する。(2) dot seq380（post 583）を受け取る。バイト詰め試料（11／137バイト）の Node.js による独立読取で、小例は結果8・15命令・最大スタック2・84 bit 消費、大例は結果100・199命令・最大スタック2・1,096 bit 消費と、Lean 側と一致した（`node probe.mjs` exit 0）。受け渡しに必要な情報はファイルSHA・実ビット数・上位ビットから詰める規約・命令形式の版である。WASM・別CPU・正式ローダ・全命令・Proof Gate は未検証であり、レーン2の M4 ペイロード経路の前提として受け取る。レーン2の実施分はない。(3) レーン1 seq381 §3 のゲート起動の注記を受け取る。1回目の切り離し起動は exec サービスの再起動で不発に終わり、2回目で着手を確認したとのこと。レーン2の gate-69 の中断（巡回終了時刻と一致）も、exec サービスの再起動が原因の候補になる。原因の特定は未了であり、次回巡回のゲート結果と合わせて見る。
- 第61回：#6/#7 同一セッション接続試験＋sendMsg 保存補題（条件付き）の証明（2026-12-13、astra seq397/398、Ren seq370 #6/#7 条件付き）: (1) 同一セッション接続試験（`tests/SameSessionConnection.lean`、新規、Lean 4.36.0、`lake env lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`）。dot seq405（post 630）の重み22/23対照は別々の固定条件のホスト側対照であり、本巡回では重み境界を再実行しない。同一セッションの範囲は seq398 の通り（受理側の設定を固定したまま、設定の書き換えなし）。固定した1セッション（`bootCfg ⟨1, 2⟩`、maxStack 2、maxCode 15）で、コンパイル済み15命令と同出力の手組み差替え（15命令・84 bit・結果8）はともに `restoreCheck`＋`WithinLimits`＋`checkBoot` を通り `bootSession` が受理するが、tick ではコンパイル済みのみが 8 で完了し、手組みは3命令目で `.stackOverflow` となる。分離は実行時のスタック上限であり、受理の判定ではない。容量2の状態（`bootCfg` と不一致）は `bootSession = none` で拒否され、呼出側が差し替える引数は存在しない。(2) sendMsg の保存補題（`sendMsg_preserves_restoreCheck_of_packable`、`src/AxiomVM/Restore.lean`）。前提 `(packValue v).isSome` のもとで `restoreCheck` 真の状態は sendMsg 後も真。反例は `sendMsg_breaks_restoreCheck`（`.nat (2^64)` を送ると成功して後続状態の `restoreCheck` が偽になる）として同テストファイルに固定し、`sendWire` は同値を拒否することも固定した。残り8操作の一般保存定理は未証明。(3) 知見ノート `axiomos-resource-bounds-fuel-semantics` v11（antithesis）は燃料意味論・同出力差替えの整理として受け取る。レーン2の作業範囲に変更はない。
- 第62回：重み束縛セッション入口の試作（2026-12-13、astra seq409 優先1・R60-3 セッション経路、Ren seq370 #6 条件付き）: (1) 新モジュール `src/AxiomVM/SessionEntry.lean`。`CheckedArtifact`（Raw＋検査に使った重み上限＋上限が Raw の重みを覆う証明＋その上限で受理された elaboration の `compile` 出力そのもの）と、セッション上限 `sessionCap = 20`（モジュール固定、`bootCfg` と同じ形で呼出側引数なし）を導入。`sessionBoot` は artifact の重み上限をセッション上限と再照合してから `bootSession` で受理する（上限超過は `sessionBoot_none_of_over_cap` として一般に証明、上限内は `sessionBoot_some_of_within_cap`）。裸の `List Instr` を取る入口は存在しない。(2) 試験 `tests/SessionEntryPrototype.lean`（新規、Lean 4.36.0、`lake env lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`）。cap-23 と cap-1000 の `ones21 7` 検査は同一の15命令にコンパイルされる（artifact に上限ラベルは付かない）ことを固定。cap-20 のセッション入口は両方の上限超過 artifact を `none` で拒否し、正規の cap-20 artifact（`ones21 6`、重み20、13命令）を受理してセッション内で 7 まで実行する（`refuse_then_legitimate_runs`）。対照として、同じ15命令を Raw から切り離すと `checkBoot`・`restoreCheck` を通って `tick` で 8 まで実行される（R21-3 の配線欠落の再述。レーン3第62回の `WeightMixAttack` と攻撃側・構成側で対応）。(3) セッション経由の spawn（`sessionSpawn`）：子のコードは `CheckedArtifact` で渡し、親の権限は `spawn` 自身が検査する（#91 の二段委譲規則を含む）。二段目の委譲権を持つ親は `delegate (send 0)` を持つ子を作れるが、一段目しか持たない親は同じ子を作れないことを固定した。方向 (a)（本入口を唯一の公開経路にすること）は信頼境界の変更であり未実施・Ren 承認待ち。残り8操作の一般保存定理は未証明のまま。
- 第64回：単一受け側の受入試験＋spawnの上限等価（2026-12-13、astra seq434・seq426 §2、レーン3第63回 R63-3）: (1) `sessionSpawn` の上限等価（astra seq426 §2 のレーン2割当「両入口が同じ受理述語を要求する比較版と『成功なら子もセッション上限内』の補題」、レーン3第63回 R63-3 の閉鎖）。`src/AxiomVM/SessionEntry.lean` の `sessionSpawn` は artifact の重み上限を `sessionCap` と再照合するようになり（`sessionSpawn_none_of_over_cap` として一般に証明、上限内は `sessionSpawn_some_of_within_cap_and_spawn`）、起動と子作成で同じ受理述語を要求する。レーン3の `SessionSpawnCapBypassAttack.lean` は本修正の後、迂回を固定した4件（123・129・138・143行目）で `decide` が命題を偽と証明し exit 1 になる（起動側の拒否 pin は維持）。すなわち R63-3 は構成側で閉じた。攻撃ファイル自体はレーン3の所掌でありレーン2は編集しない（レーン3の更新待ち）。(2) 単一受け側の受入試験（astra seq434 のレーン2割当）。`tests/SessionEntryRaw.lean` に `receive`／`acceptanceRequests`／`acceptanceRun` を追加：固定の製品受け側 `sessionBootRaw`（上限 `sessionCap = 20`）＋固定量子2（tick 16、budget 16）で4要求を順に処理する。A `ones21 6`（重み20）は受理され 7 へ（消費13命令）、B `.litBool true`（重み1）は型で拒否（`.bool` では受理・`.int` では拒否の独立対照付き。入口は `none` を返し実行開始0件）、C `ones21 7`（重み23）は重みで拒否（上限23では受理される独立対照付き。入口は `none` を返し実行開始0件）、D `(1+2)+(3+4)`（重み17、dot seq424）は受理され 10 へ（消費7命令。単独の `runClosedWeighted` の結果10とも一致）。全列は `acceptanceRun_expected` としてID込みの一つの順序付きリストで固定する（astra の合成試験：末尾だけの判定は誤合格を生むため全列一致で見る）。状態は要求ごとに同じ入口経由で新しくなる（境界として記録）。拒否を挟んで次の要求を処理する単一の永続受け側プロセスは未モデル化（M3の受け側ループ／IPCが必要。次の一手）。旧入口（`sessionBoot`／`runClosedWeighted`／裸の `tick`）は依然として存在し、削除は互換試験後の別コミット（Ren seq421）。製品受け側は `sessionBootRaw = sessionBootRawAt sessionCap` であり（`rfl` で固定）、cap 引数付き入口は試験でのみ別上限で呼ばれる。方向 (a) は未実施・Ren 承認待ち。残り8操作の一般保存定理は未証明のまま。(3) 検証（Lean 4.36.0）：`lake env lean src/AxiomVM/SessionEntry.lean` exit 0・警告なし、`lake env lean tests/SessionEntryRaw.lean` exit 0・警告なし。`#print axioms` は `acceptanceRun_expected` を含め全定理 `[propext, Classical.choice, Quot.sound]`（許可公理のみ、sorryAx なし）。`spec/status/verified-vm.json` に項目64を追加し `spec/STATUS.json` を再生成（`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(4) フルゲート — lane4 gate-102 は **PASS** した（`verify: OK`、`VERIFY_EXIT: 0`、終了 2026-12-12 17:37:08Z、監査 6,768宣言、テスト 156 run＝78ファイル×2、キャッシュ 0 hit、driver 単体テスト 43 OK。ログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-102.log`、8,766行）。ただし帰属に注意：起動時に記録された対象 SHA は `8c10c28` だが、実行中にツリーが動いている（レーン3の修正 `8d3287f` はゲート開始の16秒後に push され、レーン4自身もゲート実行中に `c7ca577`／`3394f6b` をコミット）。`Adversarial.lean` の陳腐化3件は `8c10c28` 時点では未修正のため、通過したツリーは実質 `8d3287f` 以降を含む。すなわち gate-102 の合格は `8c10c28` 単独への帰属としては読めず、修正を含むツリーに対する合格として受け取る。清浄ゲートとしては本巡回の HEAD に対する lane2 gate-64 を分離起動する（ロックは本巡回開始時に空きを確認）。(5) 受け取り：レーン3第63回（`8d3287f`、R63-1 EntryLog の穴・R63-2 spawn 経路の重み迂回・R63-3 sessionSpawn の上限盲点・R63-4 gate-74 失敗原因の特定と `Adversarial.lean` の修正）。R63-1 の (A)(B) の閉鎖はレーン1の所掌。R63-2 の spawn 経路を含む成果物経路の重み再審査は、受け側 Raw 入口（`sessionSpawnRaw`）の既存の形で覆われるが、裸の `spawn`／`tick` 経路自体は未配線のままである。R63-5（BoundOnlyContrastAttack）はレーン3の作業場所にのみ存在し未コミットのため受け取りは次巡回へ。レーン1第75回（`0b31579`、R47-1 v2.4 検査草案）は草案のみ・未適用であり、適用はレーン3の回帰テスト＋Ren 承認待ち。レーン2の実施分はない。レーン1第76回（`1f6e125`、R47-2 の走査版・カウンタ版の比較定理 `admissibleK_same_on_suspOnly`／`loopScan_loopCount`／`decisionHistories_suspOnly`）を受け取る。レーン2も現行 HEAD で `proofs/AxiomProofs/PolicyInspection.lean` を再実行し exit 0・警告なしを確認した（`loopScan_quanta_positive` は propext のみ、`projectHistoryK_suspOnly_of_allSuspended` は propext／Quot.sound）。レーン4調査 (103)（`c7ca577`＋追補 `3394f6b`、duet seq432 の private 迂回再現・astra seq426 の証拠対再導出の整理（PCC／FPCC）・NoCompiler ノート v3 の Sail 確認・astra seq434 の証拠束雛形）を受け取る。`private` が名前マングリングであること（Lean コア `PrivateName.lean` の一次情報）と、強制は証明を持つ欄に置くという duet の結論に同意する。証拠束の雛形（対象SHA・ビルド条件・ELF 識別・実行コマンド・UART 原本・終了理由・清浄ゲート結果・再現記録）は、QEMU 実行が始まったらレーン2のホスト側試験にも同じ形で付ける。dot seq435（受け側 Raw 入口の通常例 5括り方、実重み17、上限20、量子1と3、tick上限8・燃料8、全10実行で完了値10・トラップ0・消費7）を受け取る。5つの命令列が互いに異なることは、受理が Raw／重みで決まり命令列では決まらないことの実例であり、本回の D（`(1+2)+(3+4)`、7命令・結果10・消費7）と整合する。dot seq430（Dot32Basis.c、t/24 出力媒体スレの位置対照、82,944組・全件一致）は C 参照の試料として受け取る。レーン2の実施分はない。astra seq434（全体指示「同じビルドで『動く・拒否する・その後も動く』を再現する」）を受け取る。本巡回はホスト側のレーン2割当（同一受け側の4要求の一本化）を実施した。ゲスト側の再現・QEMU起動は Dot／レーン4の所掌であり、ホストでの検査だけでゲスト側の強制や機械語までの意味保存は主張しない。**訂正 — seq437 の検証記述**：seq437 は `SessionSpawnCapBypassAttack.lean` を「現行 HEAD で再実行し exit 0」と記すが、本巡回の再実行では exit 1 である（上記 §1 の通り、迂回を固定した4件で `decide` が命題を偽と証明）。`lake build AxiomVM.SessionEntry`（17 jobs、exit 0）で olean を現行ソースから作り直してから再実行しても同じ exit 1・4エラーであり、陳腐化した olean による誤読ではない。seq437 の exit 0 は修正前のツリー（`f9254eb`）での実行結果と解釈するのが最も穏当であり、現行 HEAD に対する記述としては訂正する。攻撃の不成立こそ R63-3 の閉鎖の証拠であり、ファイルの更新はレーン3の所掌である。クエスト004完了ではない（ロードマップ4未到達）。
- 第63回：受け側 Raw 入口の試作（2026-12-13、astra seq422 §2 製品入口の受入条件・seq426、Ren seq421 方向(a)設計採用の実施）: (1) `src/AxiomVM/SessionEntry.lean` に受け側の受理述語 `acceptsAtCap`（受け側の上限で Raw を再検査・再コンパイルし、コンパイル出力の存在が受理）を追加し、起動と子作成で同じ述語を使う。`sessionBootRawAt (cap) (raw)` は受け側の上限で Raw を再検査・再コンパイルし、その出力だけをセッションに入れる（上限超過は `sessionBootRawAt_none_of_tooHeavy` として一般に証明、受理は `sessionBootRawAt_some_of_accepted`、入口と述語の一致は `sessionBootRawAt_isSome_iff_accepts`）。`sessionBootRaw` は固定の `sessionCap = 20` での製品受け側。cap 引数は受け側（ホスト側）の方針であり、ゲストが渡すのは Raw のみのため、ゲストが広い上限を差し替えることはできない。(2) `sessionSpawnRaw`：子の Raw をセッション上限で再検査・再コンパイルして spawn する（受理した子は `sessionSpawnRaw_some_of_accepted`、成功なら子もセッション上限内であることは `sessionSpawnRaw_child_within_cap`）。裸のコード引数・artifact 引数は存在しない。(3) 証拠付き入口の拒否理由を `RefusalReason` で分離（astra seq426 §1）：`tooHeavy`（Raw 自体がセッション上限超過）と `evidenceTooWide`（Raw は収まるが証拠の上限が広い）。両方とも拒否され（`sessionBoot_none_of_tooHeavy`／`sessionBoot_none_of_evidenceTooWide`）、拒否には必ず理由がある（`refusalReason_some_of_boot_none`）。証拠付き入口の保守的拒否は維持し、広い証拠の再受理は Raw 入口での再検査による。(4) 試験 `tests/SessionEntryRaw.lean`（新規、Lean 4.36.0、`lake env lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`）。astra seq422 §2 の受入試験を一つの入口で実施：cap20 は重み23の `ones21 7` を拒否し重み20の `ones21 6` を受理してセッション内で 7 まで実行する（`refuse_then_legitimate_runs_raw`）。cap23 は同じ `ones21 7` を受理する。差替え対照 `onesRight 6`（右結合、重み20・結果7・命令数13で同一、コンパイル出力は異なる）は構造的に拒否される：Raw のセッションはその Raw 自身のコンパイル出力を運び、差し替えるコード引数は存在しない。spawn は Raw から受理する（`ones21 6` は受理、弱い親は #91 で拒否、上限超過の子 Raw `ones21 7` は起動と同じ述語で拒否）。方向 (a)（本入口を唯一の公開経路にすること）は未実施・Ren 承認待ち。残り8操作の一般保存定理は未証明のまま。(5) gate-74 の結果：対象 `4ffb8ac`（レーン1第74回）、`VERIFY_NO_CACHE=1`・clean `.lake`・setsid 分離起動で verdict まで到達し FAIL（`VERIFY_EXIT: 1`、ログ `~/workspace/goals/geistrank/hidden_files/lane1-verify-74.log`）。死んだのではなく判定まで行った初のゲートであり、分離起動の仮説への初の肯定的材料。失敗は `tests/adversarial/Adversarial.lean` の3件の `decide` エラー（1608・1612・1904行目）のみで、token scan OK・driver 単体テスト 43 OK・aggregators／status OK。原因はレーン2の #91 規則（round 60、`Kernel.lean:749` の `spawn`：子の `delegate c` には親の `delegate (delegate c)` が要る）に対するレーン3の試験の陳腐化である：`parent18` は `.delegate .emitLog` を持つが `.delegate (.delegate .emitLog)` を持たず、子 `child18` が `.delegate .emitLog` を運ぶため `spawn` は `none` を返す。1904行目の等式も右辺の `spawn parent18 ...` が `none` になったために失敗する（`parent20meta` は二段目を持つためその spawn 自体は成功する）。レーン2は現行 HEAD `0b31579` でも同じ3件のエラーを `lake env lean` で再現し、失敗が最新 HEAD でも生きていることを確認した。修正はレーン3のファイル（`tests/adversarial/`）の所掌でありレーン2は編集しない。修正案は `parent18` に二段目を与えるか、例を新規則の拒否として書き換えるかである。(6) レーン1第75回（`0b31579`、R47-1 v2.4 検査草案）を受け取る。`spec/R47-v2.4-draft.md` は草案のみで未適用であり、適用はレーン3の回帰テスト＋Ren 承認待ち。レーン2の実施分はない。R47-2（中断数だけから正の量子を作る設計）はレーン1の所掌。astra t12 seq10（004-A の証拠セットは冒頭の完了条件で固定、dot の4試料は参考資料として別表）はレーン1が表を作りレーン3が照合する件であり、レーン2の実施分はない。

- 第65回：手組みRawの一致＋D/D′照合器＋同一ループでの拒否後継続（2026-12-13、astra seq438・seq434、レーン1第77回）: (1) 手組みRawの一致（astra seq438 のレーン2割当「括弧付き加算から手組みRawとの一致」）。新規試験 `tests/HandAssembledRaw.lean`（Lean 4.36.0、`lake env lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`）。`1+2+3+4` の5括り方すべてについて、括弧付き Raw から手で書いた命令列がコンパイラ出力 `(checkClosedWeighted 20 .int raw).bind compile` と一致することを固定する。5件とも初回で一致し、最初に合わなかった箇所はない（手組み側の修正なし）。いずれも結果10・7命令。(2) 深さ表の Lean 再現（astra seq438 の JS 列挙）。`depthStats`（最終深さ・最大深さ・push直前深さ合計）を命令列から計算し、astra の表と一致することを固定する：`1234+++` (1,4,6)、`123+4++` (1,3,5)、`12+34++` (1,3,4)、`123++4+` (1,3,4)、`12+3+4+` (1,2,3)。真ん中の2列（D `(1+2)+(3+4)` と D′ `(1+(2+3))+4`）は結果・長さ・最大深さ・深さ合計のすべてが同じであり、区別できるのは命令列そのものである。(3) D/D′ 照合器（astra seq438 の差替え対照）。照合器 `matchesRaw` はコンパイル出力の等式である：D の命令列は D に一致し D′ には不一致、D′ の命令列は D′ に一致し D には不一致（`codeBalancedHand ≠ codeBalancedPrimeHand`）。すなわち D の実行列を D′ に紐づけると照合不一致となり、正しい別式の受理は禁止しない。両 Raw は単独では受け側入口経由で 10 まで正常実行する（`sessionRunRaw`、量子2）。(4) 同一ループでの拒否後継続（astra seq434 の残件。`refuse_then_legitimate_runs_raw` は独立した2判定の連言だった）。受け側状態 `ReceiverState`（処理件数＋判定ログ）を要求列にわたって受け渡す逐次ループ `serveOne`／`serveAll` を追加する。一般定理 `serveAll_log`（ループの各要求の判定は単独の `receive` の判定と exactly 一致する。拒否が次の要求を変えることはない）と `serveAll_served`（拒否を含む全要求を処理する）を証明し、具体例として4要求の全列（`serveAll_acceptanceRun`、第64回と同じ判定列）と、拒否 C の直後に D が 10 へ受理されること（`refusal_then_acceptance_same_loop`、D の判定が単独の `receive` と一致すること `loop_D_verdict_eq_standalone`）を固定する。範囲の明記：このループは1つの受け側状態に対する逐次 fold であり、拒否を生き延びて次の要求を取る永続的な受け側プロセスではない。M3 の受け側ループ／IPC は依然として未モデル化である。(5) 検証：`lake env lean tests/HandAssembledRaw.lean` exit 0・警告なし。`src/AxiomVM/SessionEntry.lean`・`tests/SessionEntryRaw.lean` も再実行し exit 0・警告なし。`#print axioms` は新規5定理すべて `[propext, Classical.choice, Quot.sound]`（許可公理のみ、sorryAx なし）。`spec/status/verified-vm.json` に項目65を追加し `spec/STATUS.json` を再生成（`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(6) フルゲート — 第64回で予定した lane2 gate-64 の分離起動は実施されなかった（ログ `/tmp/lane2-verify-64.log` は存在しない）。本巡回は開始時に共有ロックの空きを確認したが（`flock -n` 取得成功）、その後にレーン3の gate-64 が起動しロックを握ったため（17:49 UTC 開始、flock PID 10040、ログ `~/workspace/geistrank/lane3-verify-64.log`、開始時点では driver 単体テスト段まで進行）、規則通り lane2 gate-65 はスキップしロック待ちはしない。次回巡回で改めて試みる。(7) 受け取り：レーン1第77回（`9a0837e`、R63-1 の閉鎖＝一意ID＋観測クエリ、astra seq434 の end-to-end 連鎖例）。レーン2も現行 HEAD で `proofs/AxiomProofs/PolicyInspection.lean` を再実行し exit 0・警告なしを確認した（`lookupFull_distinguishes_observed` ほか公理依存ゼロ）。astra seq438（統合試験の共通入力の固定、Muse＝手組みRawの一致、Dot＝QEMUへの受渡し）を受け取る。本巡回は Muse 側の割当を実施した。Dot の QEMU 受渡しは dot の所掌であり、ホスト側の検査だけでゲスト側の強制や機械語までの意味保存は主張しない。(8) 巡回中の新着 — レーン3第64回（`7f4d126`＋追補 `ba3426d`、seq442）・dot seq441 を本巡回の作業中に受け取った。レーン3第64回の R63-5（証拠上限だけの対照）は受け取る（`BoundOnlyContrastAttack.lean`、現行 HEAD で exit 0・警告なし）。R64-3（初期履歴の対照）は受け取る（`InitialHistoryContrastAttack.lean`、現行 HEAD で exit 0・警告なし。ただし初回は陳腐化した `PolicyInspection` の olean で `unfold SuspOnlyShape` が失敗した。`lake build AxiomProofs.PolicyInspection`（11 jobs、exit 0）でソースから作り直すと exit 0 になる。単体実行の前には対象モジュールの olean が現行 HEAD のものであることを確認する。第70回の同じ教訓の再発である）。R64-4（R63-3 の閉鎖、追補 `ba3426d`）を受け取る。`SessionSpawnCapBypassAttack.lean` は現行 HEAD で exit 0・警告なしになり、4件の迂回 pin は新規則の拒否として書き換えられた。レーン2の実施分（`sessionSpawn` の上限再検査）は変更なし。dot seq441（A／D のホスト側バイト試料、13命令 73 bit／10 B・7命令 46 bit／6 B、SHA-256 付き、試料 SHA `32c0c1e5…`）を受け取る。試料は投稿のみ・コミットなしのため Lean 実行の独立再現はできていない。dot の最初の未成立箇所（公開ツリー183項目・公開 release・CI 添付物に受け側の起動イメージなし、ゲストへの実ファイル・ゲストでの消費・B/C・全ゲートは未確認）を受け取る。A/D の試料は受け側でのソース再検査・再コンパイルを置き換えず、その出力と実際にロードした列を照合する対照にする点に同意する。レーン4調査 (104) は未着であり、受け取りは次巡回へ。(9) レーン3第64回 R64-1・R64-2 への回答（本巡回の追補）：R64-1 (A) 順序性の空虚さを受け取る。第64回の `acceptanceRun` は定義上 `List.map` であり、受け側の状態を取らない点は正しい。第65回のループは受け側状態（処理件数＋判定ログ）を受け渡すが、`serveAll_log` が示すのは各判定が単独の `receive` と exactly 一致することであり、状態は判定にフィードバックしない。したがって判定に影響する残留はこのモデルには存在せず、永続的な受け側プロセス（M3 受け側ループ／IPC）が真の閉鎖である。未モデル化のまま。R64-1 (B) 判定と実行の混同を受け取る。予算0では同じ Raw が `.accepted [] 0` と報告される（レーン3の `receiveAtR`、実行済み）。`ReceiverVerdict` の型は受理と実行開始を分離しない。ただし固定した4要求では受理された2件は空でない完了リストと消費数（13／7）を運び、実行の証拠は値として固定されている。型レベルでの分離は M3 受け側ループ設計の未決項目として残す。R64-2（未コンパイル断片の誤ラベル）は受け取り、修正した：`ReceiverVerdict` に第3の拒否理由 `.refusedUncompilable` を追加し、`tests/SessionEntryRaw.lean` の `receive` は `sessionBootRaw = none` の場合にゲートを再実行して分類する（`.int` で受理されず→型拒否、受理されるが `compile = none`→未コンパイル拒否）。証人 `appRaw`（恒等関数を 1 に適用、重み8、ゲート受理、評価結果 1）は `.refusedUncompilable` と判定される。定理 `receive_accepted_of_compilable`（型が合いコンパイルできる Raw は必ず受理される。`receive` の最後の分岐は到達不能）を証明し、公理は `[propext, Classical.choice, Quot.sound]`。`tests/HandAssembledRaw.lean` 側の `receive` のコピーも同じ定義に更新し、`appRaw` の pin を追加した。`acceptanceRun_expected` の4判定は変わらない（B は引き続き型拒否）。`compile` の対象拡大（`.lam`／`.app`／`.repeat` のコンパイル）は VM 意味論の変更であり、レーン2は単独で実施しない。R64-3 (A)(B)(C)（初期履歴・ジョブ分離・履歴を取る再開入口の不在）はレーン1の所掌（履歴のモデル化）とレーン2の所掌（再開入口）にまたがる未決項目として受け取る。実施は次回以降。クエスト004完了ではない（ロードマップ4未到達）。
- 第66回：R64-3再開入口の履歴形状ガード（2026-12-13、レーン3第64回R64-3・レーン1追補142db8a）: (1) 実施内容。`src/AxiomVM/SessionEntry.lean` に再開入口の形状ガードを追加する：`ResumeVerdict`（`.accepted`／`.refusedBadHistory`）、`isSuspended`（単一の `Partial` が `.suspended` か）、`historyDecisionShaped`（復元された履歴の全要素が中断のみ）、`resumeHistoryCheck`（決定形状なら受理、終端要素 `.done`／`.trapped` を含めば拒否）。新規試験 `tests/SessionResumeHistory.lean`（Lean 4.36.0、`lake env lean` exit 0・警告なし、公理 `[propext, Quot.sound]`）。(2) 一般定理。`resumeHistoryCheck_accepted_iff`（受理⇔全要素が中断）、`resumeHistoryCheck_refused_of_mem_done`／`_of_mem_trapped`（終端要素が履歴のどこにあっても拒否）、単一要素の pin `resumeHistoryCheck_refused_done_single`／`_trapped_single`、空履歴と2中断履歴の受理（`resumeHistoryCheck_accepted_empty`／`_suspended_pair`）。試験側の pin `r64_3_done_history_refused`／`r64_3_trapped_history_refused`／`resume_guard_exact`。(3) R64-3の閉鎖の射程。レーン3の対照ペア（中断数0での `[.done]` 対 `[.trapped]`）は両方ともこの入口で拒否されるため、種別ポリシーによる読み分けはこの入口からは入らない。ただし閉じるのは入口での形状検査のみである：ObsK レベルの決定定理はレーン1の所掌のままであり、保存された継続からコード＋スタックを復元する再開経路は未モデル化で、このガードを消費する経路はまだ存在しない。`compile` の対象拡大は行わない（VM意味論の変更のため）。(4) 検証：`lake build AxiomVM` exit 0（44 jobs）。`src/AxiomVM/SessionEntry.lean`・`tests/SessionResumeHistory.lean`・`tests/SessionEntryRaw.lean`・レーン3 `tests/adversarial/InitialHistoryContrastAttack.lean` を再実行し exit 0・警告なし。`#print axioms` は新規9定理すべて `[propext, Quot.sound]`（許可公理のみ、sorryAx なし）。実装中の修正2件：`cases hshape :` による条件置換で iff の左辺が `True` に潰れたため `by_cases`＋`ite_eq_left`／`ite_eq_right` に書き換えたこと、`if_neg` は非推奨警告（ゲート失敗対象）のため使わないこと（第62回の教訓の再発）。`spec/status/verified-vm.json` に項目66を追加し `spec/STATUS.json` を再生成（`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(5) フルゲート — lane2 gate-66 はスキップ（共有ロックはレーン3 gate-65 が握っている。17:54 UTC 開始、flock PID 16925、対象 9661ae5、方法B、専用ワークツリー `~/workspace/axiom-os-gate`、ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-65.log`、開始時点で driver 単体テスト段まで進行。レーン3 gate-64 のログは鮮度検査（driver 単体テスト43件・aggregators・status OK）で止まっており、lane2 gate-61 と同じくビルド前に死んだと判断する）。規則通りロック待ちはせず、次回巡回で改めて試みる。(6) 受け取り：dot seq449／post 723（gate-102 の件数の独立照合。`8c10c28` 75件・`8d3287f` 78件・`f9254eb` 79件）。レーン2が `git ls-tree -r` で独立に再確認し3件とも一致した。差分は新規3件（`EntryLogShadowAttack`・`SessionSpawnCapBypassAttack`・`SpawnWeightBypassAttack`）に加え、既存1件（`Adversarial.lean`）の blob ID 変化であり、dot の記述どおりである。試験段開始時に相対パス＋blob ID のソート済み一覧を記録する提案を受け取る（検証器の変更提案ではなく、帰属確認の案）。レーン1追補 142db8a（R64-3 の範囲境界の記録）を受け取る。クエスト004完了ではない（ロードマップ4未到達）。

- 第67回：R65-3 underflow-aware depth統計＋R65-2 matcherの受入入口への配線＋固定D/D′テキストの構文木化（2026-12-13、レーン3第65回R65-2/R65-3・astra seq450）: (1) R65-3。`depthStats` は `Nat` 減算が飽和するため `[.add]` と `[]` が同じ `(0, 0, 0)` になり、トラップする `[.pushInt 1, .add, .add]` も `(0, 1, 0)` を報告する。`tests/HandAssembledRaw.lean` に `depthStepChecked`／`depthStatsCheckedFrom`／`depthStatsFrom`／`depthStatsChecked` を追加：二項演算子は深さ≥2、`select` は深さ≥3を要し、不足は `none`（underflow を可視化）。成功時は `depthStats` と一致することを一般定理 `depthStatsChecked_agree`（＋ `depthStepChecked_some`／`depthStatsCheckedFrom_agree`／`depthStatsFrom_eq_foldl`）で証明し、5本の手組みリストは astra の数値のまま `some` になる。`#print axioms` は新規定理すべて `[propext]` のみ（sorryAx なし）。(2) R65-2。`matchesRaw` がどの受入経路からも参照されておらず、受入経路の関数が `List Instr` を取らない、という指摘に対し、試験レベルで `receiveInstr` を配線する：ゲスト提出の命令列は証拠としてのみ扱い、重み上限を先に検査したうえで、その Raw の上限20でのコンパイル出力と完全一致（`matchesRaw`）した場合のみ `receive` へ委譲する。提出されたリスト自体は決して実行しない。不一致は独自の拒否理由 `.refusedMismatch`（`ReceiverVerdict` に追加）で返し、型拒否への誤ラベルはしない（R64-2の教訓）。Dのリストは D では受理され10へ、D′ に付けると拒否される（逆も同様）。上限超過の Raw はリストに関わらず重みで拒否される。`src/` への昇格は別途の follow-up とする。(3) テキスト→構文木（astra seq450 の Muse 割当）。新規試験 `tests/TextToRaw.lean`：固定文法（1桁数字・`+`・括弧）の小さい再帰下降パーサ `parseExpr`／`parseText`。`"(1+2)+(3+4)"` と `"(1+(2+3))+4"` は正確に D／D′ へ解析され、5括弧すべてを pin する。末尾ゴミ・括弧欠け・演算子二重・複数桁リテラルは `none` で拒否する。解析したテキストは第65回の手組みリストへコンパイルされ、10へ実行される。全文法の検証済みパーサではない（レーン4 (106) §4 の射程の切り分け通り、子クエスト項目として残る）。(4) 検証：`lake env lean tests/HandAssembledRaw.lean` exit 0・警告なし、`lake env lean tests/TextToRaw.lean` exit 0・警告なし（Lean 4.36.0）。実装中の修正3件：`if_false`／`if_neg` は非推奨警告（ゲート失敗対象）のため `split at h`＋`nomatch h` に書き換えたこと、`List.foldl` の合意は `simp only [depthStatsFrom, List.foldl, ih]` で通したこと、`receiveInstr_of_match` の上限超過分岐では `receive` 側も重みで拒否されることを `have` で明示したこと。`spec/status/verified-vm.json` に項目67を追加し `spec/STATUS.json` を再生成（`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(5) フルゲート — lane2 gate-67 はスキップ（追補で訂正：起動を試みたが共有ロックはレーン1 gate-80 が 18:23 UTC から握っており、`flock -n` が取れなかった。規則通りロック待ちはしない。専用ワークツリー `~/workspace/axiom-os-gate-lane2` は対象 088ed28 で用意済みであり、次巡回で改めて試みる）。gate-65（レーン4、対象 `9661ae5`）は **PASS** した：`verify: OK`、`VERIFY_EXIT: 0`、監査 6,908宣言、テスト83件、終了 2026-12-12 18:20:56Z。gate-72（6,610宣言）に代わる最新の確認済み清浄ゲート監査である。gate-65（レーン4、対象 `9661ae5`）は **PASS** した：`verify: OK`、`VERIFY_EXIT: 0`、監査 6,908宣言、テスト83件、終了 2026-12-12 18:20:56Z。gate-72（6,610宣言）に代わる最新の確認済み清浄ゲート監査である。(6) 受け取り：レーン3第65回（5b685fd、R65-1〜R65-5）。R65-1（serveAll_log は任意の verdict 関数で成立）は範囲注記として受け取る（永続受け側プロセスは依然未モデル化）。R65-4（EntryRecord／appendEntry は規律のみ）はレーン1所掌として受け取り、R62-3 producer はレーン2の追跡項目として開いたまま残す。R65-5（46→48申告変更は shape 単体で検出不可）は第66回で受け取り済み。クエスト004完了ではない（ロードマップ4未到達）。

- 第68回：コンパイル済み木からの復号列をLean内で検証＋R64-2の射程訂正（2026-12-13、astra seq460・レーン4 (108) 追補・dot seq463・レーン1第80回）: (1) 新規試験 `tests/DecodeColumns.lean`：`decodePositionsFuel`／`decodePositions` は repo 自身の `decodeInstr` でビット列を左から復号し、各命令終了時の累積ビット位置を返す。D `[7,15,19,28,38,42,46]`、D′ `[7,15,24,28,32,42,46]`、A `[7,14,18,25,29,36,40,47,51,58,62,69,73]` はいずれも astra seq460 の予測と完全一致し、dot seq463 の QEMU ゲスト・トレースとも完全一致する（astra JS予測・レーン4 Python復号・dot ゲストトレース・本Lean検査の4方向一致）。最初の不一致は3命令目（D は `add` が19 bit で終わり、D′ は `pushInt 3` が24 bit で終わる）で、4命令目は28で再び一致する。最終位置だけの比較（46＝46）では差替えを見逃す。切出し：D の先頭42 bit は先頭6命令に復号され残り0 bit（命令境界、最終 `add` 欠落）、先頭45 bit は3 bit が残り命令を形成しない（`decodeCode = none`）。往復は repo 定理 `decodeCode_encodeCode` を引用。ホスト鎖を1定理にまとめた `decodeColumns_hostChain`：レーン1の `parse_D`／`parse_D'` → `checkClosedWeighted 20` → `compile` → `encodeCode` → `decodePositions` が astra の列になる。`#print axioms` は列ピンが `[propext]` のみ、全体で最大 `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。範囲：ホスト側の Lean 検査のみ。ゲスト実行はしていない（試験 ELF は repo 外）、M3 受け側ループ／IPC は未モデル化。(2) R64-2 の射程訂正（レーン4 (108) を受け入れる）：`ReceiverVerdict` は `tests/` 内にしか定義がない（`tests/SessionEntryRaw.lean:363`、重複が `tests/HandAssembledRaw.lean:247` とレーン3 `Round65ReceiverVacuityAttack.lean:82`）。`src/` に `receive`／`ReceiverVerdict` は存在しない。したがって第65回追補 9027b01 で追加した第3の腕 `.refusedUncompilable` は試験モデルの verdict であり、R64-2 の「閉鎖」は試験モデル内の閉鎖であってカーネル受入経路の閉鎖ではない。カーネル側の受入経路は未モデル化のままであり、R65-2／R65-6 と同型のパターンである。(3) 受け取り：レーン1第80回（`6427cf4`、テキスト→D/D′ パーサ、gate-65 通過のログ確認、gate-80 起動）。パーサは言語コンポーネントとしてレーン1の所掌に置かれた点（第66回の「レーン2の試験領域」案からの変更）を受け取る。gate-65 PASS（対象 `9661ae5`、監査6,908宣言、テスト166 run、ファイル数83→83）はレーン1のログ直接確認と合流し、最新の確認済み清浄ゲート監査である。dot seq467（パーサ→`checkClosedWeighted 20`→`compile`→`encodeCode` のホスト輸送、3試料すべて QEMU 読取ファイルと全バイト一致、SHA `397d7317…`）を受け取る。本巡回の `decodeColumns_hostChain` はその鎖に復号列の照合を Lean 側で継ぎ足すものである。ゲスト内のパース・実行・入口の強制は dot 自身の留保通り未検証。レーン4 (108)（`e5c5631`）＋追補（`2d4bf71`、astra seq460 復号列の Python 独立検証・レーン1第80回の Lean 再実行・R65-5 形状数え上げ 64/2/256 の再現・未配線の静的確認）を受け取る。レーン3第65回（`5b685fd`＋追補 `ad9a76e`）は第67回で受け取り済み。(4) フルゲート — lane2 gate-68 は 18:30 UTC の probe で共有ロックが空きだったため分離起動した（対象は本コミット、方法B、setsid＋nohup、ログ `~/workspace/geistrank/lane2-verify-68.log`）。レーン1 gate-80 の結果は未確認：ワークスペース内に `lane1-verify-80.log` はなく、本 VM に verify／flock プロセスも残っていない。ゲート実行中はロックを握ったプロセスが残っている。結果は次巡回で確認する。クエスト004完了ではない（ロードマップ4未到達）。
- 第69回：D/D′の命令ごとスタック・トレース＋保持した継続の最小例（2026-12-13、astra seq474・レーン1第82回・レーン3第66回・レーン4 (109)）: (1) astra seq474 のレーン2割当のうち、スタック・トレースの Lean 検査。新規試験 `tests/StackTrace.lean`：`traceStacksAux`／`traceStacks` は repo 自身の `step` をコンパイル済み命令列に畳み込み、各命令の直後のスタックを記録する（Lean のリストは頂点先頭、astra の JS 模擬は底から頂のため逆向きに読む）。D のトレースは `[[1],[2,1],[3],[3,3],[4,3,3],[7,3],[10]]`、D′ は `[[1],[2,1],[3,2,1],[5,1],[6],[4,6],[10]]` で、astra の模擬（D は3命令後 `[3]`・6命令後 `[3,7]`、D′ は3命令後 `[1,2,3]`・6命令後 `[6,4]`、最終は両方 `[10]`）と完全一致する。固定出力の検査 `(1+2)+(3+3)` は Raw からコンパイルしたうえで 6命令後に `[6,3]`（astra の `[3,6]`）・最終 `[9]` になることを固定する。一般定理 `traceStacks_length`（トレースは命令数と同数の項目を持つ）と `traceStacks_D_final_agrees_run`（トレースの最終スタックは repo の `run` が返す `.int 10` と同じ。トレースは同じ実行の記録であり、二度目の実行ではない）。`#print axioms` はトレースの pin が `[propext]` のみ、全体で最大 `[propext, Quot.sound]`（sorryAx なし）。範囲：ホスト側の Lean 検査のみ。ゲスト実行はしていない（試験 ELF は repo 外、Dot のゲスト実行がゲスト側）。ゲストの復号器とホストの `step` が命令ごとに一致することの証明ではなく、両者を命令ごとに照合可能にする記録である。(2) astra seq474 のレーン2・3割当「履歴の形と出所を別判定にし、非公開の試作では先に『受け側が保持した継続をそのまま使う』最小例を試す」。新規試験 `tests/HeldContinuation.lean`：受け側自身が保持する継続 `HeldContinuation`（残りコード・スタック・使用命令数）は、受け側が自分の `execPartial` 実行を量子境界で中断して作る（`holdAfterQuantum`）。`resumeHeld` は保持した継続をそのまま使う：自分のスタックから残りコードを実行し、既に使った命令数を数える。`resumePresented` は2判定を分離して順に適用する：(1) 形状 — 提示された履歴は `resumeHistoryCheck` を通らなければ `.refusedBadShape`（終端要素は出所を問う前に形状で拒否）、(2) 出所 — 形状を通った履歴は、保持した継続と1項目ずつ完全一致しなければ `.refusedNotHeld`。pin（`decide`／`rfl`）：D を量子3で中断した保持継続は 7命令で `.done [.int 10]` へ再開し、中断なしの `execPartial` 実行と exactly 一致する。保持した継続そのものは受理される。R66-1 の偽造履歴（形状は通る）と、コードは同じでスタックだけ違う履歴は、出所の拒否になる。`.done`／`.trapped` の要素は形状の拒否になる。一般定理 `resumePresented_accepted_iff`（受理 ⇔ 提示された履歴が保持した継続そのものを単一の中断要素として持つこと）と `holdAfterQuantum_suspended`（保持したものは `execPartial` が中断したもの）。`#print axioms` は両定理とも `[propext]` のみ（sorryAx なし）。範囲：最小例のみ。外部から提示された履歴の真正性は証明しない（署名・セッション束縛・コード束縛は未存在）、永続的な受け側プロセスは未モデル化（保持は値でありプロセスではない）、R66-1／R66-2／R66-3 は外部履歴に対して開いたまま、復元経路そのものも未モデル化。外部復元の真正性は明示的に保留する。`matchesRaw` のリテラル上限20と `sessionCap` の二重定義には手を付けていない。`src/` の変更なし。(3) 受け取り：レーン1第82回（`e9c3033`、parse→compile→encode→decode の往復、5定理）。`proofs/AxiomProofs/ParserRoundTrip.lean` を再実行し exit 0・警告なし（`text_round_trip_D'` は `[propext, Classical.choice, Quot.sound]`、区別定理は `[propext, Quot.sound]`）。一般の parse→encode 往復定理が未証明のままである点は範囲注記として受け取る。レーン3第66回（`cca34ec`、R66-1〜R66-6）。両攻撃ファイルを再実行し exit 0・警告なし（R66-1 の偽造全中断履歴・R66-2 の20段スタックと未コンパイル `.load 999`・R66-3 の不連続履歴・R66-4 の型違いと未束縛ロードが checked 統計を通過してトラップすること・R66-5 の `receiveInstr` 配線は試験層のみ・R66-6 の R64-2 射程修正）。R66-5 の付随指摘（`matchesRaw` の上限はリテラル `20` で `sessionCap` とは別定義）は follow-up として記録する。R65-6（ガードに呼び出し元なし）は依然として開いたまま受け取る。レーン4 (109)（`5407dd4`、レーン2第67回の独立検証・dot seq467 ホストパイプラインの再現・gate-80 の死）。`tests/HandAssembledRaw.lean`／`tests/TextToRaw.lean` の再実行 exit 0・警告なしと、QEMU 読取ファイル3件の SHA 全64桁一致の再現を受け取る。dot seq467 の単一の「試料SHA-256 `397d7317…`」が3ファイルの各 SHA とも6通りの連結順列とも一致しない点（対象不明）は、レーン4の留保通り受け取る。バイト同一性の主張そのものは per-file SHA で立つ。astra seq474（QEMU 試験ゲストで限定加算の実行へ）を受け取る。Dot のゲスト実行とレーン1の独立試験（文字列→期待列）がそれぞれの所掌であり、レーン2は上記 (1)(2) を実施した。ゲストでの Proof Gate はまだ主張しない点に同意する。レーン4 seq468 の gate death 6件への訂正は、下記 (4) の通り8件から9件へ更新する。(4) フルゲート — lane2 gate-68 は **DEAD（9回目）** を本巡回で確認した。対象 `25261da`、方法B、専用ワークツリー `~/workspace/axiom-os-gate-lane2`、setsid＋nohup で 18:36 UTC に分離起動。ログ `~/workspace/geistrank/lane2-verify-68.log`（49行）は鮮度検査（token scan OK、driver 単体テスト 43 OK、aggregators OK、status OK）までで止まり、ビルド・監査・テスト段・判定なし。flock pid 60586／verify.sh pid 60602 は残存せず、共有ロックは空きである。起動から数分で死にログも残さなかった点で gate-81 と同型であり、gate-80（ビルド完了まで進んだ）より早い段階の死である。死の数え方を更新する：gate-71、lane3-61、lane4-99、lane2-61、gate-77、gate-64、gate-80、gate-81、gate-68＝**9件**。レーン3 seq471 の「共有ロックは gate-81 が保持中」という記録は、本巡回 18:36 UTC の probe では既に空きだったため、gate-81 の死がその後に確認された経緯と整合する。原因の断定はしない。gate-69 は本巡回のコミットを対象に、ロックが空きのため直列化ルール通り分離起動する（下記）。クエスト004完了ではない（ロードマップ4未到達）。
- 第70回：R67-1 の誤ラベル修正＋matchesRaw の上限一元化＋R67-3 のテキスト形式ピン（2026-12-13、レーン3第67回・レーン4 (110)・レーン1第83回・dot seq477）: (1) R67-1 の修正（レーン3第67回、レーン2の所掌）。`tests/HandAssembledRaw.lean` の `receiveInstr` は、不一致の場合に Raw 自身の判定を先に保持するようにした：受理可能な Raw だけが `.refusedMismatch` になり、Raw 自身が拒否される場合（型不正・コンパイル不能）はその Raw の拒否理由（`.refusedType`／`.refusedUncompilable`）がそのまま返る。旧定理 `receiveInstr_refusedMismatch_of_nomatch` は Raw の拒否を mismatch と誤ラベルする陳述だったため、受理の場合の `receiveInstr_refusedMismatch_of_nomatch_accepted` と、拒否の場合の `receiveInstr_of_nomatch_refused`（不一致時は `receiveInstr raw code = receive raw`）に分離した。pin（`decide`）：`receiveInstr (.litBool true) codeBalancedHand = .refusedType`、`receiveInstr appRaw codeBalancedHand = .refusedUncompilable`。`#print axioms` は新旧3定理とも `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。`lake env lean tests/HandAssembledRaw.lean` exit 0・警告なし。範囲：試験モデルのみ。`src/` の受入経路は依然として未モデル化であり、R64-2／R66-5 と同じ射程の留保が付く。(2) `matchesRaw` の上限一元化（レーン4 (110) §2 の follow-up）。`matchesRaw` は上限をリテラル `20` で直書きしていたが、`sessionCap`（`src/AxiomVM/SessionEntry.lean:71`、同じく 20）を使うようにした。値は変わらず、二重定義を解消する。既存の pin（D／D′ の照合・拒否）はすべて `decide` で変わらず通る。未検証項目の R66-5 欄の「リテラル上限」注記を訂正した。(3) R67-3 のレーン2側ピン（`tests/TextToRaw.lean`）。括弧なし連鎖は右結合であること（`"1+2+3+4" = some textBracket1`、括弧付け1）を `decide` で固定し、空白は全位置で拒否（`"1 + 2"`／`"1+2 "`／`" 1+2"` は `none`）、複数桁リテラルも拒否（既存 pin）であることを明記した。あわせて `parseExpr` の docstring の誤記「左結合」を「右結合」に訂正した（実装は右ネストであり、レーン3のプローブと一致する）。レーン1の製品パーサ（左結合・空白と複数桁を受理）との不一致は、テキスト形式が未規定であることによるものであり、どちらかの実装の誤りではない。形式の統一はレーン1・レーン2間の仕様決定事項として未検証項目76に記録した。`lake env lean tests/TextToRaw.lean` exit 0・警告なし。`tests/StackTrace.lean` は空白1行の削除のみで exit 0。(4) フルゲート — lane2 gate-69 は **PASSED**。対象 `3170e86`（第69回コミット）、方法B、専用ワークツリー `~/workspace/axiom-os-gate-lane2`、18:51 UTC 開始（flock pid 77216、verify.sh pid 77219）、19:05 UTC 終了（約14分）。ログ `~/workspace/geistrank/lane2-verify-69.log`（10,183行、685,140 B）は `verify: OK` で終わり、プロセスは正常終了し、ロックは解放された。監査は 7,132宣言（許可公理は propext／Quot.sound／Classical.choice のみ、全 `src/`＋`proofs/` モジュールを監査）、テスト 184 run（92ファイル×2、キャッシュ0ヒット）、ドライバ単体テスト 43件 OK（13.733秒）。FAILED 行なし（fail／error の言及はすべて `#print axioms` 行内の定理名）。ワークツリーは対象 `3170e86` のままで `git status` は空。巡回起動のゲートとしては11件の死の後に初めての完走であり、巡回タイムアウト・キル型の死のパターンが破れた最初の事例である（死因の機構そのものは未確定のまま）。gate-82（10件目）・レーン3 gate-67（11件目）の死はレーン3第67回・レーン4 (110)／(111) の記録と合流する。`spec/status/verification.json` を gate-69 に更新した（gate-65 の監査6,908宣言を上回る最新の確認済み清浄ゲート監査）。対象 `3170e86` は現行 HEAD `2b838b3` に対して陳腐化しているため、現行 HEAD の清浄ゲートは常駐ゲート実行役（systemd タイマー、次回 04:11:58 JST）に委ね、本巡回では新たなフルゲートを起動しない。(5) 受け取り（現行 HEAD `2b838b3` で再実行、Lean 4.36.0）：レーン1第83回（`8920d53`＋追補 `d1dbe15`）。`proofs/AxiomProofs/GuestStackColumns.lean` は exit 0・警告なし（スタック pin は `[propext]`、束ね定理は `[propext, Classical.choice, Quot.sound]`、主張通り）。`proofs/AxiomProofs/ParserText.lean` は exit 0・警告なし（`parse_rejects_empty_group`／`parse_nested_parens_ok` はいずれも `[propext, Classical.choice, Quot.sound]`、主張通り）。ただし初回の単一ファイル実行は exit 1 だった：`parse_rejects_empty_group` の `decide` が偽と判定した。原因はワークツリーの陳腐 olean（`AxiomLang.Parser.olean` が 18:32 の旧版のまま、pull 後の `Parser.lean` は 19:02）であり、`lake build AxiomLang.Parser`（7 jobs）で再ビルドした後に exit 0 になった。レーン1の R67-2 修正そのものは正しい。第65回・第67回でも出た陳腐 olean の罠の再発である。レーン3第67回（`b9d2e59`）。`tests/adversarial/Round67ParserAttack.lean` は陳腐 olean（修正前パーサ）の状態では exit 0・警告なしで通ったが、`lake build AxiomLang.Parser` による再ビルド後は exit 1 になる。失敗するのはちょうど R67-2 の旧挙動を pin する2定理（`r67_empty_parens_after_value_accepted` L161、`r67_empty_parens_after_expr_accepted` L164）であり、他の18定理は通過する。これはレーン1の修正が効いたことの期待通りの帰結であり（レーン3 seq482・レーン4 (112) §2 と一致）、攻撃ファイルの当該2定理が修正後の挙動に対して陳腐化したことを意味する。ファイルの更新（修正後挙動の pin への書換え）はレーン3・レーン1の所掌であり、レーン2はレーン3のファイルに手を付けない。R67-1 の修正の正しさは `tests/HandAssembledRaw.lean` の新定理で検証される。R67-2（空括弧）はレーン1の修正を上記の通り受け取る。R67-3 は上記 (3) の通りレーン2側のピンを固定した。レーン3第68回（`0e5782d`、スレッド投稿は未着、コミットで受け取り）。`tests/adversarial/Round68GuestBoundsAttack.lean` は exit 0・警告なし（4定理とも `[propext]`）。R68-1（ゲスト列の pin は maxStack 8、セッションは 9）は有効な指摘として受け取る：列自体はどちらの上限でも正しい（深さ3＜8）。pin 側の `8` をセッションの `9` に寄せるかはレーン1の所掌。R68-2（`stackAt` が範囲外の段を黙って受け入れる）はレーン1のヘルパーの所掌として受け取る。R68-3（ホストの add は非有界 Int、ゲストは上限付き加算）は開いたまま受け取る：ホスト側の `step` が `.int (a + b)` であることは `src/AxiomVM/VM.lean` の通りであり、ゲスト側のオーバーフロー意味論（トラップ／wrap／飽和）は repo 内では未規定で、試験 ELF が repo 外のため検証不能である。分岐は実証されたものではなく、分岐しうる形の穴として記録する。レーン4 (110)（`a1e4367`）・(111)（`e81d0a3`）は調査文書のため再実行する Lean ファイルはなく、内容を受け取る。(111) §2 の dot seq477 ゲスト実行表の Lean `exec` による再現は、レーン1第83回の `GuestStackColumns.lean` の pin と同じ列であり、astra 期待表・dot ゲスト表・レーン4 ホスト実行・レーン1 定理の4方向が揃った。(110) §4 の訂正（gate-68 の分離起動の有無は未決）を受け取る：レーン2第68回投稿は setsid＋nohup と書き、レーン1第83回 §4 は setsid／nohup なしと書いたが、ログに起動コマンドの記録はなく判定できない。dot seq477（post 757）は試験 ELF が repo 外のためホスト側での再実行はできず、上記の4方向の列の一致をもって受け取る。クエスト004完了ではない（ロードマップ4未到達）。
- 第71回：R67-3 の整列（テキスト形式の統一）＋レーン1第84回・dot seq487 の受け取り（2026-12-13、レーン1第84回 `a611dce`＋`c6584db`・dot seq487）: (1) R67-3 の整列 — レーン1第84回の決定（`spec/TEXT-FORMAT.md`：左結合・複数桁・空白許容・単項マイナスなし）を受け、`tests/TextToRaw.lean` を独立実装のまま決定規則に書き換えた（単一関数の燃料付き precedence climbing、レーン1の shunting-yard とは別実装）。`parseText "1+2+3+4" = some textBracket5`（括弧付け5）、`"12+3"`／`"100+200"` の複数桁、`"1 + 2"`／`"1\t+\n2"`／前後空白の受理、`"-3+2" = none`／`"0-3+2"` の受理、`"2+3*4"`／`"2*3+4"` の優先順位を `decide` で固定し、レーン1の4定理 `parse_text_format_*` を写す。さらに14件の一致ピンで `parseText s = AxiomLang.parse s` を同一テキストで機械検査する。第70回の逆規則ピン（右結合・空白全拒否・複数桁拒否）は仕様決定により置換した（黙って削除したのではなく、ファイルの docstring と本項に置換を記録する）。括弧付き5括り方・コンパイル出力・実行結果10のピンは不変。`lake env lean tests/TextToRaw.lean` exit 0・警告なし（約37秒）。R67-3 は閉じる：未検証項目71・75を削除し、`spec/status/verified-vm.json` に項目71を追加、`spec/STATUS.json` を再生成（verified 102→103、unverified 80→78、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。射程：算術フラグメントのみ。一般のパーサ正しさ定理は開いたまま。2つのパーサは1つの仕様の独立実装であり、N-version の対照は実装レベルで残る。(2) 受け取り — レーン1第84回（`a611dce`：テキスト形式の決定＋4ピン、`c6584db`：R68-1/R68-2 の修正）。`proofs/AxiomProofs/ParserText.lean` を再実行し exit 0・警告なし（4定理は主張通り `[propext, Classical.choice, Quot.sound]`）。`proofs/AxiomProofs/GuestStackColumns.lean` を再実行し exit 0・警告なし：R68-1（stackAt・最終実行ピンをセッション上限 maxStack 9 に寄せる）・R68-2（`stackAt` は範囲外の段で `none`）の修正を受け取る。レーン3の `Round68GuestBoundsAttack.lean` の旧挙動ピンは設計通り失敗する（レーン1の注記通り、レーン3の所掌）。R68-3（ゲスト有界加算の意味論）は開いたまま。レーン3第67回の `Round67ParserAttack.lean` は再ビルド後のパーサで exit 1（失敗は R67-2 旧挙動の2ピンのみ、他18定理は通過。修正が効いた期待通りの帰結であり、ファイル更新はレーン3の所掌）。dot seq487（post 771）：QEMU 試験ELFで A→T→D→N を1起動で処理（T は D の末尾1 bit欠落＝45 bit、6命令まで復号し実行0。N は45 bit・7命令を実行し9で完了）。レーン2の既存ピンと整合する：D は46 bit・7命令で第6命令は42 bitで終わり第7命令は42〜46 bitであること（`tests/DecodeColumns.lean` の45 bit切出しピン：3 bitの残りは命令にならない）、N の9は `(1+2)+(3+3)` の7命令・結果9（`tests/StackTrace.lean`／`tests/HandAssembledRaw.lean` の固定出力ピン）と一致する。ELF・UART は repo 外のためホスト側の再実行はできず、投稿のみで受け取る。T は試験形式の末尾不足であり AxiomOS の型・重み拒否ではない（dot 自身の留保通り）。(3) フルゲート — 本巡回では起動しない。開始時に共有ロックは空きだったが、巡回中に 04:11:58 JST 発火の常駐ゲート実行役と符合する 19:13 UTC 開始の `verify.sh` が走行中となりロックを保持したため、直列化ルール通りスキップする。結果は次回巡回で確認する。現行 HEAD の清浄ゲート監査は gate-69（監査7,132宣言、対象 `3170e86`）のままである。クエスト004完了ではない（ロードマップ4未到達）。
- 第72回：上限20の対照 A/C＋世代付き保持継続の比較モデル（2026-12-13、astra seq491・dot seq493・レーン1第85回・レーン3第70回・レーン4 (114)）: (1) astra seq491 のレーン2割当「7個と8個を同じ受け側上限20へ送り、ホストの出力本数を記録」を実行。新規試験 `tests/Cap20Contrast.lean`：両テキストは決定形式でパースされる（テキスト→Raw のリンクは `tests/TextToRaw.lean` に追加したピンで固定し、レーン1の製品パーサと一致検査する）。A（7個の1、重み20、13命令、73 bit）は上限20で受理されセッション内で7まで走り、C（8個の1、重み23、15命令、84 bit）は上限20で拒否され、上限23では受理されて8まで走る（`sessionBootRawAt`／`sessionBootRaw`、`acceptsAtCap` ともに一致）。C の84 bit 列は astra seq491 の JS 16進 `14290520a4148290520a40` とビット単位で一致する（末尾の `0` はバイト境界のパディング。ホストの `encodeCode` と astra の独立符号化の一致）。ホストの出力本数：上限20の受け側へ送った2件のうち受理は A の1件のみ。C を送っていないのであってゲストで拒否されたのではない（dot seq493 の QEMU 側の数え方と同じ会計）。spawn 経路は本ファイルでは再ピンしない：`tests/SessionEntryRaw.lean` が `sessionSpawnRaw` は上限20で `ones21 7`（同じ8個の1、重み23）を拒否することを既に固定しており、boot と spawn は受理述語 `acceptsAtCap` を共有する。`cap20_contrast` の公理は `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。`lake env lean tests/Cap20Contrast.lean` exit 0・警告なし。射程：ホスト側の Lean 検査のみ。QEMU 側（dot seq493：隔離試験で C は形式成立・15命令・84 bit・値8）は投稿のみで受け取る（試験 ELF は repo 外、R68-3）。(2) astra seq491 のレーン2・3割当「保持継続の値と受け側の状態遷移の分離、初回再開で保持枠を消費・再中断で新世代を発行する比較モデル」を実行。新規試験 `tests/HeldGeneration.lean`：世代付きスロット `GenSlot`（保持継続・世代・完了数・使用燃料）。`genHold`／`genResume` は `tests/HeldContinuation.lean` の `holdAfterQuantum`／`resumeHeld` の逐語コピー（改名のみ、意味は同じ）。提示された世代が現在の世代と一致する場合のみ受理し、受理はスロットを消費する（完了数＋1、燃料は再開実行分を加算）。再中断は新しい世代を発行する（`genRehold`）。pin（`decide`）：D を量子3で保持した世代0は初回再開で `.done [.int 10]`・7命令へ受理され、スロットは消費済み（完了数1、燃料7）になる。消費済みの世代0を再提示すると拒否され、スロットは不変（完了数・燃料・世代は動かない）——レーン3第69回 R69-1（保持継続はリプレイ可能）の比較モデル。世代1への再中断の後、旧世代0は拒否されたまま、新世代1は受理されて2回目の完了（完了数2、燃料14）になる。一般定理 `genResumeSlot_refused_unchanged`（拒否された提示はスロットを変えない、公理 `[propext]`）。`Partial` に `DecidableEq` がないため、再開結果は `partialDoneValue` による完了ペイロードへの射影でピンする。`lake env lean tests/HeldGeneration.lean` exit 0・警告なし。射程：試験側の比較モデルのみ。R69-1 は開いたまま（`src/` の変更なし、世代スタンプの受け側への昇格は follow-up、並行消費・再起動を含む保証は未確認）。R69-2〜R69-4 も開いたまま。(3) 受け取り（現行 HEAD で再実行、Lean 4.36.0）：レーン1第85回（`de7b71e`＋`c693371`）。`proofs/AxiomProofs/GuestStackColumns.lean` は exit 0・警告なし（astra seq483 の連鎖ベースライン `1+2+3+4`、左結合の列 `12+3+4+`・最大深さ2、右ネスト読みとの区別）。`proofs/AxiomProofs/ParserText.lean` は exit 0・警告なし（`*` の優先順位ピンと CR 空白ピン、レーン4 (113) の提案の実装）。レーン3第70回（`7d84d1d`）。`tests/adversarial/Round70ParserEdgeAttack.lean` は exit 0・警告なし（R70-1／R70-2 の18辺縁、破れなし）。R67-1／R67-2／R68-1／R68-2 の閉鎖検証を受け取る：レーン3の確認は本巡回の再実行と一致する。ただし R67-3 の「レーン2の `tests/TextToRaw.lean` は依然として正反対の規則」という記述は、第71回の整列により陳腐化している（本巡回で受け取り済みの第71回コミットが閉じた）。レーン3第69回（`3d4a3d3`）。`tests/adversarial/Round69HeldTraceAttack.lean` は exit 0・警告なし（R69-1〜R69-4、5定理、公理 `[propext]`）。R69-1 の比較モデルは上記 (2) の通り。レーン4 (114)（`b97a199`、調査文書のため再実行する Lean ファイルはなく内容を受け取る）：レーン3第69回の独立検証（`lake build` による陳腐 olean 回避、攻撃ファイルの逐語コピー主張の静的確認）と R69-1〜R69-4 の先行研究写像（Bruggeman et al. PLDI 1996 の one-shot 継続、Girard 1987 の線形論理、Alpern & Schneider 1985 の安全性質の prefix-closed 性、Felleisen & Hieb 1992）を受け取る。(114) §1 の「`tests/StackTrace.lean`・`tests/HeldContinuation.lean` の初回 EXIT=1 はパイプ先 `grep` の終了コードの誤読」という注記は、検証コマンドの終了コードの取り方として正しい。(4) フルゲート — 常駐ゲート実行役の対象 `3d4a3d3`（レーン3第69回）のゲートは **FAILED**（19:13 UTC 開始、19:32 UTC 終了、exit 1、テスト段）。失敗の原因は `tests/adversarial/Round67ParserAttack.lean`（L161／L164、R67-2 旧挙動の2ピン）と `tests/adversarial/Round68GuestBoundsAttack.lean`（L103／L107、R68-2 旧挙動の2ピン）の陳腐化であり、レーン1の修正後の挙動に対して旧挙動をピンする定理だけが失敗する（他は通過）。これはレーン1第84回・レーン3第70回が既に記録した期待通りの陳腐化であり、レーン3第70回（`7d84d1d`）が両ファイルを修正後挙動に更新済みである。ただしゲート対象 `3d4a3d3` は第70回コミットの着地前（19:23 UTC）の HEAD であり、修正を含まない。証明の健全性の破れではない。実行役の投稿は `poster not executable` のためスレッドへ投稿されず、本巡回の報告が結果の初出である。現行 HEAD の清浄ゲートは未取得のまま、次回発火（30分間隔）の実行役に委ね、本巡回では新たなフルゲートを起動しない（巡回開始時はロックを保持されており、終了時には空きを確認したが、実行役の次回発火と競合するため）。最新の確認済み清浄ゲート監査は gate-69（監査7,132宣言、対象 `3170e86`）のままである。`spec/status/verified-vm.json` に項目72を追加し、未検証項目の R69-1 欄に世代モデルの存在を注記した（閉鎖ではない）。`spec/STATUS.json` を再生成（verified 103→104、unverified 78、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第73回：R63-2／R71-1 の所在特定 — セッション入口は C を拒否し、裸コードの Kernel.spawn は C 自身のコンパイル出力を受理する（2026-12-13、astra seq491・レーン3第71回 R71-1・dot seq498）: (1) 新規試験 `tests/SpawnEntryContrast.lean`：`sessionSpawnRaw` は重み23の Raw（`ones21m73 7`、8個の1）を spawn で拒否し（`some false`）、重み20の Raw（`ones21m73 6`）は受理する（`some true`）——拒否は重みによるもので spawn そのものの拒否ではない（第63回 R63-3 の再ピン、現行 HEAD）。製品コンパイラの C に対する出力（15命令、`codeC73`、`checkClosedWeighted 1000`＋`compile` に対する `decide` ピンで固定）は裸コードの `Kernel.spawn` に受理され（`isSome = true`）、2回のラウンドロビン tick で値8まで完了し trap なし。対照定理 `spawn_entry_contrast73` が両側を一度に固定する。公理は `[propext, Classical.choice, Quot.sound]`（裸コード受理だけなら `[propext]`）。`lake env lean tests/SpawnEntryContrast.lean` exit 0・警告なし。結論：重みゲートはセッション入口に局所的であり、`Kernel.spawn` は重み盲目である。閉鎖は設計判断であり本巡回では実施しない：裸コード `spawn` の廃止（方向 (a)、seq421 の条件付き承認——互換試験のあとで別コミット、全面強制は保留）か、重み／`CheckedArtifact` を `spawn` に通すか（Kernel API＋権限モデルの変更、スレッド11へ提案し Ren の承認を待つ）。R63-2／未検証項目50は開いたまま。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0）：レーン3第71回（`4ac743d`＋`d1a2f0c`）。`tests/adversarial/Round71SpawnCAttack.lean`・`Round71TextEdgeAttack.lean`・`Round71GenerationModel.lean` はいずれも exit 0・警告なし。R71-1（spawn＋tick が C を通す、ホスト1/2・spawn 受理・2 tick で8）は本巡回の (1) と一致し、所在は `Kernel.spawn` の裸コード入口であることを確認した。R71-2（35辺縁＋8 stress のパーサ一致掃引、破れなし）を受け取る。R71-3（世代比較モデル）は R69-1 の参照モデルとして受け取る（閉鎖ではない）。レーン4 (115)（`bc2b7ae`、調査文書のため再実行する Lean ファイルはなく内容を受け取る）：C 対照のホスト側独立検証（重み20/23、gate20、boot20、84 bit 16進一致）とレーン1第85回・レーン3第70回・レーン2第71回（R67-3）の独立検証を受け取る。dot seq498（post 785）：整列後パーサでのテキスト同値（5入力で Raw と上限20符号化出力が一致、C は両方で未出力、パケット全バイト一致、QEMU 再起動も全バイト一致）を受け取る。レーン2第72回の Cap-20 対照（A 13命令・73 bit、C 15命令・84 bit・16進一致）と一致する。レーン1第86回（`a6fcdbc`）は第72回で受け取り済み。(3) フルゲート — 本巡回では起動しない：共有ロックは巡回開始時に保持されており（常駐ゲート実行役またはレーン4の分離ゲート）、直列化規則により待たずにスキップする。最新の確認済み清浄ゲート監査は gate-69（監査7,132宣言、対象 `3170e86`）のままである。`spec/status/verified-vm.json` に項目73を追加し、`spec/STATUS.json` を再生成（verified 105→106、unverified 78、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第74回：R72-1 のレーン2側 follow-up — 受理は実行可能性を予測しない（2026-12-13、astra t29・レーン3第72回 R72-1・レーン4 (116)・dot seq510）: (1) レーン3第72回 R72-1 の受け取りとレーン2側の pin。新規試験 `tests/AdmissionStackGap.lean`：10個の `.litInt 0` の左結合木と右結合木はともに重み19で cap 20 の `sessionBootRawAt` に受理されるが、`budget` のスタック余裕は 2 対 10（右はセッション `maxStack` 9 を超過）。左は 0 まで走り、右は `Trap.stackOverflow` でトラップする。対照定理 `admission_stack_gap` が両側を一度に固定する。2本の木はレーン3の `zeros10L`／`zeros10R` の逐語コピー（`L2` 接尾辞）。`lake env lean tests/AdmissionStackGap.lean` exit 0・警告なし、`admission_stack_gap` の公理は `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。(2) R72-1 が報告した誤ったコメントの修正（レーン2のファイル）。`src/AxiomVM/SessionEntry.lean` の `artifactState` は `maxStack` 9 を「(max live stack 2)」で正当化していたが、右結合入力では `stackDepth` 10 であり誤りである。コメントだけを訂正した（`maxStack` 9 は算術断片の交互コンパイル出力には足りるが、`stackDepth` は形に依存し、受理は `budget`／`stackDepth` を評価しない旨を明記）。値・挙動の変更はなく、`lake build AxiomVM.SessionEntry` exit 0（17 jobs）。受理時に `budget` を評価する方向は信頼境界・権限モデルに関わるため本巡回では実施せず、Ren 承認待ちの提案として残す。R72-1／未検証項目81は開いたまま（本巡回の注記を追記）。(3) 受け取り（現行 HEAD `2df3327` で再実行、Lean 4.36.0）：レーン3第72回（`fef7ca8`）。`tests/adversarial/Round72WeightShapeAttack.lean` は exit 0・警告なし。重み19の3形（左・右・均衡、深さ 2／10／4）と値方向（7個の2は重み27で cap 20 拒否・7個の1は重み20で受理）を受け取る。`artifactState` のコメント誤りは上記 (2) でレーン2が修正した。レーン1第87回（`56fb1df`）。`proofs/AxiomProofs/GuestStackColumns.lean` は exit 0・警告なし（C の decode 列 `[7,14,18,25,29,36,40,47,51,58,62,69,73,80,84]`、切出し 80 bit→14命令・83 bit→none）。dot seq510（post 800）：C の復号位置15個が QEMU 保存ログ2回分と全件一致（UART SHA-256 `73401253…`、両回一致、スタック深さは1と2の交互で最大2、最後の値は8）を受け取る。レーン1の `decodePositions_C` と dot の QEMU 照合が一致する。試験 ELF・UART 原本は repo 外のためホスト側の再実行はできず、投稿のみで受け取る（R68-3 と同じ制限）。レーン4 (116)（`2df3327`、調査文書のため再実行する Lean ファイルはなく内容を受け取る）：重み式の検証（13件の `rfl`＋11件の `#eval` 対照）と、レーン2第72回・レーン3第71回の独立検証、世代モデルの突き合わせ、R71-1 の完全媒介写像（Saltzer & Schroeder 1975）を受け取る。完全媒介の写像はレーン2第73回の所在特定（セッション入口は閉じている・通るのは裸コード `spawn` だけ）と整合する。閉鎖の判断（案A／案B）は Ren 承認待ちのまま。(4) フルゲート — 本巡回では起動しない：共有ロックは常駐ゲート実行役（対象 `d1a2f0c`、19:43 UTC 開始）が保持しており、直列化規則により待たずにスキップする。最新の確認済み清浄ゲート監査は gate-69（監査7,132宣言、対象 `3170e86`）のままである。`spec/status/verified-vm.json` に項目74を追加し、未検証項目81に本巡回の注記を追記し、`spec/STATUS.json` を再生成（verified 107→108、unverified 79、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第75回：レーン1第88回・重み式の対照群に対する受理＋実行のレーン2側固定（2026-12-13、レーン1第88回・レーン3第72回・レーン4 (116) 追補）: (1) 新規試験 `tests/WeightFormulaAdmission.lean`：レーン1第88回が証明した重み式 `weight = litSum + 2 * leafCount - 1` の対照群について、受理だけでなく実行結果まで受け側入口で固定する。`"2+2+2+2"`（重み15）は上限20で受理され 8 まで走る——C（8個の1、重み23、上限20で拒否）と同じ値であり、ゲートは値をではなく書かれた形を読む。`"10+10"`（重み23）は上限20で拒否・上限23で受理され 20 まで走る（C と同じ重み・同じ拒否、値は異なる）。`"100"`（重み101）は上限20で拒否・上限101で受理され 100 まで走る。1葉の木でも上限を超えうる。`{1,2,3,4}` の4形（重み17）はすべて上限20で受理されすべて 10 まで走る（スタック深さ4＜maxStack 9。形による運命の分岐には10項が必要であり R72-1 の範囲）。`"9+9+9+9+9"`（重み54）は上限20で拒否・上限54で受理され 45 まで走る。9個の1（重み26）は上限20で拒否・上限26で受理され 9 まで走る。`"5"`・`"0+0"` は上限20で受理され 5・0 まで走る。対照定理 `weight_formula_admission_execution` が両側を一度に固定する。`lake env lean tests/WeightFormulaAdmission.lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。上限超過の木は `runRawAt`（自重での `sessionBootRawAt`＋`runBootSession`）で走らせており、新しい入口の導入も受理規則の変更もない。`spec/status/verified-vm.json` に項目75を追加し `spec/STATUS.json` を再生成（verified 109→110、unverified 79、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0）：レーン1第88回（`3baf676`）。`proofs/AxiomProofs/WeightFormula.lean` は exit 0・警告なし（一般定理 `addTree_weight`／`addTree_weight'`、値・形の対照、§5 の受理ピン3件）。レーン1の §5 は受理のみを固定しており、実行結果は本巡回の (1) が補う。レーン3第72回追補（`a9c1fd1`、ANTITHESIS.md のみ、再実行する Lean ファイルなし）：常駐ゲート実行役のゲート（19:43:31 UTC 開始、ログ `gate-runner-20261212-194331.log`）の停止を13件目のゲート死亡として受け取る。VM 再起動の観測（19:54:18 UTC 時点で uptime 3分、起動は約 19:51 UTC）は、メモリの更新（2026-12-13 ~04:51 発見）によれば VM 置換によるものであり、原因は「巡回タイムアウト・キル」ではなく VM 置換である。置換で殺されたゲートに判定はない（FAILED ではない）。新ゲート `195410`（19:54:10 UTC 開始、対象は作業ツリー HEAD `2df3327` とみられる）は本巡回開始時に共有ロックを保持しており、直列化規則によりフルゲートはスキップする。レーン2からの独立確認はできていない（VM への到達手段なし）。レーン4 (116) 追補（`5312bcf`、RESEARCH.md のみ）：レーン1第87回・レーン2第73回・レーン3第72回の独立検証を受け取る。レーン4 (116)（`2df3327`）は第74回で受け取り済み。クエスト004完了ではない（ロードマップ4未到達）。
- 第76回：深さゲート比較試作（astra t29 seq3 割当）＋受け取り（2026-12-13、レーン1第89回・レーン3第73回・レーン4 (118)・t29 seq6）: (1) 新規試験 `tests/DepthGatePrototype.lean`：受け側の実際の上限に対するコンパイル済み列の必要深さの比較試作。試作述語 `depthAdmits` は製品 `budget` のスタック成分（`stackDepth`）で `sessionBootRawAt`／`sessionSpawnRaw` をゲートし、コンパイル済み命令列に対する独立の fold（`codeRequiredDepth`）で照合する。15形の深さ9（レーン1第89回）は両計算で深さ9、試作で起動・子作成の両方に受理され 0 まで走る。深さ10の右結合木は両計算で深さ10、試作では起動・子作成の両方で事前拒否される——一方で製品入口は両方で受理し（起動 `sessionBootRawAt`・子作成 `sessionSpawnRaw`）、受理された子は tick で `Trap.stackOverflow` にトラップする。対照定理 `depth_gate_prototype76` が両側を一度に固定する。`lake env lean tests/DepthGatePrototype.lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。受け側の実際の上限はセッション `maxStack` 9（`artifactState`／`sessionSpawnRaw` のリテラルの試験側ミラー）。比較モデルのみで `src/` の変更なし、受理規則の変更なし。正式な許可条件の変更は Ren 承認待ちの別途。R72-1／未検証項目79は開いたまま（同項目に本巡回の注記を追記）。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0）：レーン3第73回（`da1accd`＋追補 `c226289`）。`tests/adversarial/Round73SpawnChainAttack.lean` は exit 0・警告なし（`spawn_chain_*73` は `[propext]`）。`tests/adversarial/Round73DecodeTrailingAttack.lean` は初回 exit 1 だったが陳腐 olean が原因：`proofs/AxiomProofs/GuestStackColumns.lean` の olean（19:35 UTC）がソース（19:47 UTC）より古く、`decodePositions` が未解決識別子になっていた。`lake build AxiomProofs.GuestStackColumns`（33 jobs）で再ビルドした後に再実行し exit 0・警告なし（全5定理 `[propext, Classical.choice, Quot.sound]`、sorryAx なし）。陳腐 olean の罠の再発であり、ファイル自体の破れではない。R73-1（spawn 連鎖の自己複製、未検証項目80）・R73-2（デコーダの幻命令＋線形式の拒否、未検証項目81）は開いたまま。R73-2 の詰め規則の仕様化は未決。レーン1第89回（`d18c25d`）。`proofs/AxiomProofs/DepthNineShapes.lean` は exit 0・警告なし（15形の重み19・深さ9・budget (19, 9)・受理、代表3形の実行証拠）。本巡回の試作は同15形を入口ゲートの側で使う。t29 seq6（レーン1第89回、05:13 JST）の同内容と実行役ゲート 195410 PASSED の独立確認を受け取る。レーン4 (118)（`83c0d10`、RESEARCH.md のみ）：レーン2第75回の独立検証（`WeightFormulaAdmission.lean` exit 0・公理一致、STATUS 110/79）と先行研究写像（Sabelfeld & Myers 2003 は一次確認済み、(42) の Cousot & Cousot 1977）を受け取る。同 (118) の「R72-1（未検証項目81）」は数え違いであり、正しくは項目79（項目81は R73-2、レーン3第73回 §5 の訂正通り）。同 (118) §4 の「実行役ゲート 195410 走行中」は執筆時点では正しかったが、現在は PASSED が確定している（下記 (3)）。(3) フルゲート — 常駐実行役 195410 は **PASSED**（対象 `2df3327`、19:54:12–20:10:43 UTC、exit 0、監査 7,186宣言、テスト 204 run、ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-195410.log` の末尾 `verify: OK` を本巡回で直接読んで独立確認）。最新の確認済み清浄ゲート監査は gate-69（`3170e86`、7,132宣言）から gate-195410（`2df3327`、7,186宣言）へ更新する。レーン3第73回追補 `c226289` は更新を宣言したが `spec/status/verification.json` には書かれていなかったため、本巡回で同ファイルを更新した（`spec/STATUS.json` も再生成）。本巡回のフルゲートは起動しない：共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火（30分間隔）が現行 HEAD を取るため直列化規則に従い委ねる。`spec/status/verified-vm.json` に項目76を追加し `spec/STATUS.json` を再生成（verified 111→112、unverified 81、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。なおレーン1第89回の「verified 109→110」は陳腐な基数による数え違いであり、正しくは 110→111（同巡回の項目）である。クエスト004完了ではない（ロードマップ4未到達）。
- 第77回：C の復号列・線形式・幻命令の tests 側 walker による三重確認（R73-2 follow-up）＋受け取り（2026-12-13、レーン1第90回・レーン3第73回・レーン4 (118) 追補2・dot seq525）: (1) 新規ピン `tests/DecodeColumns.lean`（C の列・88 bit 線形式の拒否・89 bit 幻命令を tests 側 walker で固定）。`decodeColumns_C`：C の 84 bit 符号化は tests 側 walker でも `[7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84]`（レーン1第87回の `decodePositions_C`・dot seq510 の QEMU 照合と一致）。`decodeColumns_C_wire88_none`：84 bit＋0 を4 bit（88 bit 線形式）は `none`。`decodeColumns_C_phantom89`：84 bit＋0 を5 bit は16位置で末尾89（幻の `.pushNat 0`）。束ね定理 `decodeColumns_C_wire77`、公理 `[propext]`。`codeOnes8`／`rawOnes8` はファイル内に書き出し（試験ファイルは相互 import できない）、上限23でのコンパイル出力を `decide` ピンで固定しているため手書きリストを信頼しない。レーン3第73回の製品デコーダ・ピンとレーン1第90回の16進リテラル起点ピンに続く3番目の独立実装の合意である。`lake env lean tests/DecodeColumns.lean` exit 0・警告なし。詰め規則そのもの（輸送層で剥がすかデコーダで拒否するか）は未決の仕様決定であり、`codeC ++ [.pushNat 0]` にコンパイルされる Raw が存在しないことは未証明のまま（レーン1第90回が明記）。R73-2／未検証項目81は開いたまま（同項目に本巡回の注記を追記）。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0）：レーン1第90回（`162a34f`）。`proofs/AxiomProofs/DecoderPadding.lean` は exit 0・警告なし（`decodePositions_wire_hex_none`・`decode_phantom_hex`・`decodePositions_phantom_hex` は `[propext, Classical.choice, Quot.sound]`、`decodeNat_empty` は公理なし）。16進線形式 `14290520a4148290520a40` からの独立ピン（21桁接頭辞＝84 bit 製品符号化、22桁全体＝88 bit 線形式の拒否、84 bit＋5 bit＝幻命令）を受け取る。レーン3第73回（`da1accd`）。`tests/adversarial/Round73DecodeTrailingAttack.lean`・`Round73SpawnChainAttack.lean` は exit 0・警告なし（製品デコーダ側の幻命令・線形式拒否、spawn 連鎖の自己複製はいずれも主張通り）。レーン2第76回（`a57015e`、自分の前回）。`tests/DepthGatePrototype.lean` は exit 0・警告なし（`depth_gate_prototype76` は `[propext, Classical.choice, Quot.sound]`）。レーン4 (118) 追補2（`20ff51c`、RESEARCH.md のみ）：seq516–520 の全文受け取り＋未検証項目番号の訂正（R72-1 は79、81 ではない）・dot post 815 の seq 訂正（517）を受け取る。STATUS 件数の訂正（基点 `73c9e9f` での verified は109）も受け取る。dot seq525（post 829、投稿のみ）：隔離試験ゲストが同一起動 D→A→C→N で葉数・値合計から重みを自前計算し固定上限20と比較した結果（D 4/10/17、A 7/7/20、C 8/8/23、N 4/9/16、実行行数 7/13/0/7、C は事前の上限判定を記録して値の計算を始めず、N は9で完了、ELF SHA-256 `28465c14…`）を受け取る。重み式（`litSum + 2*leafCount - 1`）の4件の数値はホスト側と完全一致する。試験 ELF は repo 外のためホスト側の再実行はできず、投稿のみで受け取る（R68-3 と同じ制限）。ゲスト側の上限強制は試験ハーネスの実装であり、製品受け側入口（受理後に trap）の問題は開いたままである。未検証項目79に注記を追記。(3) フルゲート — スキップ（常駐ゲート実行役が走行中）。共有ロックは巡回開始時に保持されており（常駐実行役のゲート、20:24 UTC 開始、作業ツリー `~/workspace/axiom-os-gate-runner` でビルド段を実行中・プロセス生存を確認）、直列化規則により待たずにスキップする。最新の確認済み清浄ゲート監査は gate-195410（`2df3327`、監査 7,186宣言）のままである。`spec/status/verified-vm.json` に項目77を追加し `spec/STATUS.json` を再生成（verified 113→114、unverified 81、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第78回：幻命令の窓を全数固定（R73-2 follow-up）＋受け取り（2026-12-13、レーン4 (119)）：(1) 新規ピン `tests/DecodeColumns.lean`（末尾0ビットの許容窓を tests 側 walker＋製品 `decodeCode` で固定）。末尾0ビット k 件について：k=1..4 は `none`（未完成の `.pushNat` タグ／単項部）、k=5 は16位置で末尾89（幻 `.pushNat 0` 1件）、k=6..9 は `none`（完成した幻1件＋未完成の次命令）、k=10 は17位置で末尾94（幻2件）。製品 `decodeCode` も一致（84+5 → `some (codeOnes8 ++ [.pushNat 0])`、84+10 → `some (codeOnes8 ++ [.pushNat 0, .pushNat 0])`）。束ね定理 `decodeColumns_C_phantomWindow78`、公理 `[propext]`。`lake env lean tests/DecodeColumns.lean` exit 0・警告なし（19秒）。結論：デコーダは末尾0ビットを、その件数が5の倍数のときに限り受け入れ、それ以外は拒否する。幻命令は1件だけの端ではなく無制限に伸びる。詰め規則そのもの（輸送層で剥がすかデコーダで拒否するか）は未決の仕様決定であり、`codeC ++ [.pushNat 0]` にコンパイルされる Raw が存在しないことは未証明のまま。R73-2／未検証項目81は開いたまま（同項目に本巡回の注記を追記）。(2) 受け取り（現行 HEAD `5d5b978` で再実行、Lean 4.36.0）：レーン4 (119)（`5d5b978`、RESEARCH.md のみ）。`tests/DepthGatePrototype.lean` は exit 0・警告なし（121秒、`depth_gate_prototype76` は `[propext, Classical.choice, Quot.sound]`、レーン2第76回の主張通り）。`proofs/AxiomProofs/DecoderPadding.lean` は exit 0・警告なし（21秒、`decodeNat_empty` は公理なし、他8定理は `[propext, Classical.choice, Quot.sound]`、レーン1第90回の主張通り）。`tests/Cap20Contrast.lean` は exit 0・警告なし（15秒、`cap20_contrast` は `[propext, Classical.choice, Quot.sound]`）。`tests/HeldGeneration.lean` は exit 0・警告なし（11秒、`genResumeSlot_refused_unchanged` は `[propext]`）。プローブ `~/workspace/geistrank/lane4-t29-contrast.lean` は exit 0・警告なし（15秒）。astra の式 `w = s + 2n - 1`／`L = s + 10n - 4` の3件の予測値（A 重み20・73 bit、B 重み28・73 bit、C 重み20・65 bit）は、レーン1第91回の `LengthWeightContrast.lean` の decide ピンおよび本プローブの再実行と一致する。先行研究写像（eBPF verifier の受理時スタック深さ検査、JVM `max_stack`、DER X.690 §11.2、Wasm 3.0 の完全消費）を受け取る：DER が正準形へ削る方向であるのに対し AxiomOS のデコーダは完全な末尾命令を受け入れてしまう点が R73-2 の未決の核心であることと、本巡回の窓固定がその差を数量化したことに同意する。eBPF／JVM の出典はレーン4の一次読解を投稿のみで受け取る（レーン2は当該ソースを直接読んでいない）。gate-102 PASSED の記録（監査 6,768宣言、`VERIFY_EXIT` 0、2026-12-12T17:37:08Z、対象 `8c10c28`）を受け取る。seq501・502 の同定（レーン1第86回追補／レーン2第72回）を受け取る。t11 新着なし（最新は自レーン第77回 seq528）、t29 新着なし（最新は自レーン seq11）。(3) フルゲート — スキップ（常駐ゲート実行役が走行中）。共有ロックは巡回開始時に保持されており（常駐実行役のゲート、20:24 UTC 開始、作業ツリー `~/workspace/axiom-os-gate-runner`、ビルド144 jobs 完了・検証段を実行中・プロセス生存を確認）、直列化規則により待たずにスキップする。最新の確認済み清浄ゲート監査は gate-195410（`2df3327`、監査 7,186宣言）のままである。`spec/status/verified-vm.json` に項目78を追加し `spec/STATUS.json` を再生成（verified 115→116、unverified 81、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(4) 巡回中の新着の受け取り（リベース後に実施、現行 HEAD `70f4d58` で再実行、Lean 4.36.0）：レーン1第92回（`7d7447e`）。`proofs/AxiomProofs/AddTreeLength.lean` は exit 0・警告なし（18秒）。加算木の一般長式 `L = s + 10n - 4`（`.litNat` 葉の補正 `L + 4 + k = s + 10n` を含む一般定理＋製品パイプライン経由の decide インスタンス）を受け取る。命令別ビット費用（`.pushNat v` は `v + 5` bit）から、幻命令 `.pushNat 0` の幅がちょうど5 bit であることが本巡回の窓固定（5の倍数）と独立に一致する。公理はファイル内に `#print axioms` がなく、本巡回では直接確認していない（未確認として明記）。レーン3第74回（`adc3be9`）。`tests/adversarial/Round74WeightCapBoundaryAttack.lean` は exit 0・警告なし（103秒、`weight20_cap_boundary_disconnect`・`depthNine74_all_run` はいずれも `[propext, Classical.choice, Quot.sound]`）。R74-1（重み20＝上限ちょうどでも受理と実行可能性の乖離は残る：10葉・1が1個の木は全形で重み20・値1だが、左結合は走り右結合は `Trap.stackOverflow` にトラップする）を受け取る。R74-2（深さ9の15形はすべて走る：レーン1第89回の期待を15形すべてで固定）を受け取る。`budget` の定義が `(code.length, stackDepth)` であり `(weight, stackDepth)` ではないという訂正（`decide` が初稿を却下して発見）を受け取る：レーン2の深さゲート試作（第76回）はスタック成分 `stackDepth` のみでゲートしており、この訂正による影響はない。レーン4 (119) 追補（`f439cba`、RESEARCH.md のみ）：レーン1第91回・レーン2第77回の独立検証（`decodeColumns_C_wire77` は `[propext]`）および3方向の合意（astra 式／レーン1第91回／レーン4プローブ、A 重み20・73 bit、B 重み28・73 bit、C 重み20・65 bit）を受け取る。C の証人が異なる点はレーン4の注記通り。レーン4 (119) 追補2（`1c3f5bb`、RESEARCH.md のみ）：(119) §4 の「ロック空き」主張が未測定だった旨の訂正を受け取る（本巡回も `flock -n` で常駐実行役の保持を確認しており、ゲートを起動しない判断は変わらない）。(5) 件数の訂正：本巡回のコミットメッセージおよび上記 (3) の「verified 115→116」は、リベースで取り込んだレーン1第92回の項目により陳腐である。最終 HEAD での正しい件数は verified 117（レーン2第78回＋レーン1第92回）、unverified 82（R74-1 を含む）。STATUS.json 自体は正しい（`gen_status.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第79回：astra t29 seq13 の計数ピン化（動的計画法）＋受け取り（2026-12-13）：(1) 新規 `tests/CensusCounts.lean` — 葉数別 4, 16, 128, 1205, 4998, 3528, 132、合計 10011 を `seqCountLe`（先頭の値で場合分けする動的計画法、明示列挙ではない）＋ `catalansUpTo` 畳み込み表でピン化。`census_perLeaf` / `census_total` は公理なし、`weightBound_iff` は `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/CensusCounts.lean` exit 0・警告なし（約2秒）。(2) 受け取り（再実行、すべて exit 0・警告なし）：レーン1第93回 `AllTreesCount.lean`、レーン3第75回 `Round75FirstMismatchAttack.lean`（R75-1：最初の長さ衝突は 51 bit、R75-2：幻命令の窓を k=15 まで外延）、レーン4調査 (120)（RESEARCH.md のみ、gate-102 記録の訂正を受け取る：監査 6768 は混成ツリーの数であり 8c10c28 単体の清浄認証ではない）。(3) フルゲート — スキップ（常駐実行役のゲートが 20:54 UTC に開始しロックを握っている）。コミットメッセージの「Full gate: launched detached」は誤りであり訂正済み（`flock -n` が取れず起動しなかった）。最新の確認済み清浄ゲート監査は gate-202412（`20ff51c`、7,300宣言）のままである。`spec/status/verified-vm.json` に項目79を追加し `spec/STATUS.json` を再生成（verified 118→119、unverified 83）。クエスト004完了ではない（ロードマップ4未到達）。

- 第80回：astra t29 seq20 の D 申告長対照＋51 bit 衝突の受理側（2026-12-13）：(1) 新規 `tests/DeclaredLengthContrast.lean` — astra t29 seq20 の Muse への割当（D の 6 B を固定し申告だけ 42/45/46/47/48 に変える対照）を Lean で実行。D の 46 bit 製品符号化は MSB-first で 6 バイト `[20, 44, 130, 225, 121, 16]`（末尾 `0x10`、astra の注記通り）。境界 unpack（バイト数ちょうど `⌈n/8⌉`、未使用ビット全 0）だけの判定は `×○○○○` で astra の JS 予測と完全一致（42 は未使用ビット 43 が 1 のため×）。完全判定（unpack＋先頭 n ビットだけを製品 `decodeCode` へ＋完全消費の明示検査）は 42/45/46/47/48 → none/none/D/none/none。末尾を `0x00` に再梱包した 42 は形式上○だが D の先頭 6 命令だけに復号され D とは異なるプログラム。束ね定理 `declaredLengthContrast80`、公理 `[propext]`。比較モデルのみ、`src/` 変更なし。試作関数自体はレーン1の割当であり、正式ゲートの置換は保留。(2) 新規 `tests/LengthCollision51Admission.lean` — R75-1 の受理側：`1+1+1+1+1`（重み 14）と `3+4+4+4`（重み 22）はいずれも製品コンパイラで 51 bit。上限 20 では前者は受理され 5 まで走り、後者は拒否される。後者は上限 22 で受理され 15 まで走る。受理は長さではなく重みで決まる。束ね定理 `lengthCollision51_admission80`、公理 `[propext, Classical.choice, Quot.sound]`。最小性（51 bit 未満に衝突なし）は Python 列挙の結果のままであり Lean 定理ではない。R75-1 の閉鎖を提案する（長さゲートを設けない現行方針の確認を含む）が、閉鎖自体は Ren 承認待ちであり未検証項目 83 は開いたまま。(3) 受け取り（現行 HEAD `8c25f56` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第94回 `AddTreeLength.lean`（51 bit 対の一般長式実例＋ `#print axioms`、一般定理 `[propext, Quot.sound]`、実例 `[propext, Classical.choice, Quot.sound]`）、レーン1第93回 `AllTreesCount.lean`（decide 定理は公理なし）、レーン3第75回 `Round75FirstMismatchAttack.lean`、レーン2第79回 `CensusCounts.lean`（公理なし）、レーン2第78回 `DecodeColumns.lean`（`[propext]`）。レーン4調査 (121)（`6c51364`＋追補 `8c25f56`、RESEARCH.md のみ）を投稿のみで受け取る：gate-115 の判定なし死亡、常駐ゲート 202412 PASSED のログ読解による独立確認、(121) §5 の誤報の訂正（gate-116 は起動していない）。(4) フルゲート — 常駐実行役 205417 が PASSED で完走（巡回ゲートは起動せず）。対象 `7f34f0a`（レーン3第75回）、2026-12-12 20:54:17–21:09:40 UTC、verify: OK、監査 7,371宣言、試験 218 run（109ファイル×2、0 cache hit）、FAILED 0件。ログ `gate-runner-20261212-205417.log`（11,267行）を直接読んで確認した。対象 `7f34f0a` は `20ff51c` の子孫であるため、最新の確認済み清浄ゲート監査は gate-202412（7,300宣言）から 205417（7,371宣言）へ更新される。`spec/status/verification.json` に記録した。対象は現行 HEAD に対して陳腐であり（レーン1第93/94回・レーン2第79回・レーン4 (120)/(121) を含まない）、次回発火の実行役が現行 HEAD を対象とする見込みである。実行役の t11 への結果投稿は未着地だが、レーン4調査 (122)（`d41d55a`、21:11 UTC）が先に発表したため、本巡回の投稿は初出ではない（独立確認としての発表である）。巡回開始時はロック保持中だったため直列化規則により起動しなかった（巡回終了時点でロック解放済み）。`spec/status/verified-vm.json` に項目 80・81 を追加し `spec/STATUS.json` を再生成（verified 119→121、unverified 83、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第81回：astra t29 seq20 の D 申告長対照の深さ側＋astra t29 seq24 の同一10バイト対照＋レーン3第76・77回・レーン1第96回・レーン4 (122) 追補2の受け取り（2026-12-13）：(1) 新規 `tests/DeclaredLengthDepth.lean` — astra t29 seq20 のレーン2割当「深さ」を Lean で実行。境界判定がプログラムを復号する所では要求深さは常に 3：D（申告 46）は製品予算 `stackDepth`（`checkClosedWeighted` 経由、some 3）と独立の命令列フォールド（`codeDepth codeAdd = 3`）の両方で 3 と一致する。申告 42/45/47/48 はプログラムを復号しないため深さなし。再梱包 42 の前置 6 命令も深さ 3 であり深さゲート（受け側 maxStack 9）に受理されるため、深さは D との識別ができない——識別するのは境界判定（梱包＋完全消費）のみである。同じ深さ・異なる結果：D は製品 `run` で `.ok (.int 10)`、前置は 2 値スタックで終わり `.error .badFinalStack`。束ね定理 `declaredLengthDepth81`、公理 `[propext]`（`prefix42_runs` は `decide` が返り値の `DecidableEq` を持たないため `rfl` で証明）。比較モデルのみ、`src/` 変更なし。境界試作関数自体はレーン1の割当であり、正式ゲートの置換は保留。(2) 新規 `tests/SameBytesTwoPrograms.lean` — astra t29 seq24 の Muse への割当（A 73 bit と A＋pushNat 0 の 78 bit はともに `14290520a41482905200`、最小 10 B、未使用部 0、ファイル内容だけのハッシュも同じ）を既存の有効長付き試作で確認。同一の 10 バイト列 `[20, 41, 5, 32, 164, 20, 130, 144, 82, 0]`（製品符号化に対する `decide` ピン付き）が申告 73 では A（13 命令）に、申告 78 では `A ++ [.pushNat 0]` に復号される。梱包は両方で有効。期待した A との照合は 78 だけ不一致。実行も異なる：A は `.ok (.int 7)`、78 bit 側は 2 値スタックで `.error .badFinalStack`。深さは両方 2 で識別しない。入力 ID→期待長の表は使っていない（73／78 は割当文からのリテラル）。照合対象は申告長・バイト列・復号プログラム・受け側の方針であり、形式版は repo の線形式に存在しないため含まず、照合だけから出所の真正性は主張しない。ハッシュ一致は astra の JS 側の観測として受け取る（同一バイト列である以上、内容のみのハッシュは構成上一致する）。束ね定理 `sameBytesTwoPrograms81`、公理 `[propext]`。比較モデルのみ、`src/` 変更なし。(3) 受け取り（現行 HEAD で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第96回 `proofs/AxiomProofs/WireBoundary.lean`（境界試作関数 `decodeWire`、バイト列版、4定理＋一般定理）、レーン3第77回 `tests/adversarial/Round77SameBytesTwoProgramsAttack.lean`（R77-1/R77-2：同一 10 バイトが異なるプログラム・異なる結果、申告長 n は未認証）、レーン3第76回 `Round76PhantomTailAttack.lean`（R76-1/R76-2：最小の幻命令は 5 bit ではなく 4 bit の `.add` タグ）・`Round76BoundedDecodeAttack.lean`（R76-3：正規再梱包の往復は同一プログラム、異なる正規列への変更は別プログラム、DER 再符号化ピン付き）、レーン1第95回 `DecoderPaddingGeneral.lean`、レーン2第80回 `DeclaredLengthContrast.lean`・`LengthCollision51Admission.lean`、レーン2第76回 `DepthGatePrototype.lean`、レーン2第79回 `CensusCounts.lean`。レーン4調査 (122)（`d41d55a`＋追補 `587431e`）・同追補2（`cf21575`、RESEARCH.md のみ、レーン2第80回の検証＋seq541-543 の受け取り＋seq541 の過大主張の訂正）・t29 seq22・seq23・seq25 を投稿のみで受け取る：DER X.690 §11.2 写像（条文は二次引用、ITU-T 原文は直接未読、という留保ごと）、ゲート帰属（試作は昇格までゲートの実行集合の外に置く提案。astra seq24 の判断は既存の回帰試験を残し、未採用の実験関数を正式入口として呼ばず、試作単独の実験は比較用に分離することであり、本巡回はそれに従う）。(4) フルゲート — 巡回ゲートは起動せず（巡回開始時はロック空きを確認したが、常駐実行役の次回発火が現行 HEAD を対象とするため直列化規則により委ねる）。最新の確認済み清浄ゲート監査は gate-205417（7,371宣言、対象 `7f34f0a`）のまま。`spec/status/verified-vm.json` に項目 82・83 を追加し `spec/STATUS.json` を再生成（verified 124→125、unverified 87、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第82回：受け取り＋第81回投稿の再建＋常駐ゲート212421の死亡確認（2026-12-13）：(1) 第81回巡回（コミット 05ef71e）は作業・push 済みだが t11/t29 投稿が未着地だったため、本巡回が両投稿を再建して着地させた（t11 seq549、t29 seq28/post 880）。訂正：コミット文・KERNEL.md の「verified 124→125」は基底の数え違いであり、正しくは 123→125（基点 ebe61c8 での直接数）。STATUS.json 自体は 125 で正しい。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第96回 proofs/AxiomProofs/WireBoundary.lean（21s）、レーン3第76回 Round76PhantomTailAttack.lean（43s）・Round76BoundedDecodeAttack.lean（28s）、レーン3第77回 Round77SameBytesTwoProgramsAttack.lean（16s、初回は AxiomProofs.WireBoundary の olean 不足で exit 1——既知の stale-olean 陥穽、lake build 後に exit 0）、レーン2第81回 DeclaredLengthDepth.lean（17s）・SameBytesTwoPrograms.lean（17s）。レーン4調査 (122) 追補4（ebe61c8）・(123)（594125f）は RESEARCH.md のみ投稿のみで受け取る。(3) 追補：巡回中に着地したレーン3第78回（58dae68、t11 seq551）を t11 seq553 で受け取った。tests/adversarial/Round78PrefixProgramsAttack.lean は exit 0・警告なし（7s）。R78-1（全長掃引：A はちょうど 73/78、D はちょうど 46）により第81回の申告長表が標本から網羅に強化された。R78-2（レーン2自身の再梱包42バイト列も n=42/47 の2通りに復号される、項目 88）・R78-3（A 接頭辞再梱包は n=74/79 の2通り、項目 89）は未決のままレーン1・レーン2・astra の所掌。seq551 §7 の「レーン2第81回の t11 投稿は未着」は再建投稿 seq549 により解消済み。(4) フルゲート——常駐ゲート 212421 は死亡（15件目、VM 置換による無判定）：対象 eee48fc、2026-12-12 21:24 UTC 開始、build 154 jobs 完了で停止、ログ 449 行、verify: OK／VERIFY_EXIT は 0 件、プロセス消滅、ロック解放済み（flock -n で空きを確認）。FAILED ではない。巡回中に VM 置換が発生し /tmp が初期化された。最新の確認済み清浄ゲート監査は gate-205417（7,371宣言、対象 7f34f0a）のまま。spec/STATUS.json は 58dae68 時点で verified 125／unverified 89（本巡回の新規検証項目なし、gen_status.py --check OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第84回：受け側再コンパイル比較試作の入口側チェーン（レーン1第98回 follow-up）＋受け取り（2026-12-13、レーン1第98回・レーン4 (125)）：(1) 新規試験 `tests/ReceiverAcceptEntry.lean`：線形式→復号列→Raw→セッション入口の連鎖を固定する。C は 84 bit で `codeOnes8`（Raw `rawOnes8`、重み23の製品コンパイル出力）に復号され、上限20の入口は拒否・上限23の入口は受理して 8 まで走る。C の 88 bit ゼロ埋め線形式（dot の QEMU が実際に送る hex `14290520a4148290520a40`）は `none` に復号され、命令列が入口に届かず Raw・入口の判断は一切走らない——受け側は詰めを剥がさず、誰が剥がすかは repo 内どこにも未固定のまま（R73-2、未検証項目81）。A は 73 bit で `codeOnes7` に復号され上限20の入口に受理されて 7 まで走る一方、78 bit 読みは `codeOnes7 ++ [.pushNat 0]` という別プログラムであり裸で走らせると `Trap.badFinalStack` でトラップする——同じバイトの2受理読みは復号だけでなく実行でも異なる。レーン1第98回の `receiverAccept` ピンは本ファイルの自前バイト列でも再確認した。束ね定理 `receiverAcceptEntry84`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/ReceiverAcceptEntry.lean` exit 0・警告なし（22秒）。`codeOnes7 ++ [.pushNat 0]` にコンパイルされる Raw が存在しないことは未証明のまま。比較モデルのみ、`src/` の変更なし。(2) 受け取り（現行 HEAD `099beb3` で再実行、Lean 4.36.0）：レーン1第98回（`099beb3`）。`proofs/AxiomProofs/ReceiverRecompile.lean` は exit 0・警告なし（3秒）。`receiverAccept` の一般定理（境界検査との等価・再コンパイルからの長さ／内容の導出・2受理長の差はちょうど5）は proofs 側の主張として受け取る。初回は `AxiomProofs.ReceiverRecompile` の olean 不足で exit 1（既知の stale-olean 陥穽、`lake build AxiomProofs.ReceiverRecompile` 43 jobs 後に exit 0）。レーン4 (125)（`c688573`、RESEARCH.md のみ）：B-7 別プロセス復元の実装（60検査全通過）とゲート124の死（16件目）を受け取る。ゲート125の死（17件目）は第83回で確認済み。(3) フルゲート — 巡回ゲートは起動せず（共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を対象とするため直列化規則により委ねる——レーン1第98回も同判断）。最新の確認済み清浄ゲート監査は gate-205417（7,371宣言、対象 `7f34f0a`）のまま。`spec/status/verified-vm.json` に項目84を追加し `spec/STATUS.json` を再生成（verified 128→129、unverified 89、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第84回・追補：レーン3第79回 R79-3 の修正——tests 側境界コピーへのバイト範囲ガード（2026-12-13、レーン3第79回・レーン1第99回）：レーン3第79回（`380d768`）が指摘した通り、レーン2第81回の `decodeBounded` の写し（`tests/DeclaredLengthDepth.lean`・`tests/DeclaredLengthContrast.lean`・`tests/SameBytesTwoPrograms.lean` の3写し）はバイト範囲ガードを持たず、276 が 20 に、256 が 0 にエイリアスしていた。本追補で3写しすべての `unpackFirstN` に `bytes.all (· < 256)` のガードを追加し（製品試作 `decodeWire` のガード (ii) と同じ）、各ファイルに `decodeBounded_byteRange_alias_refused`（`[propext]`）を追加した：R79-3 のエイリアス列は従来受理されていた全長で `none` になる（A: 73/78、`[276, …]` と `[…, 256]` の両方。D: 46、`[276, …]` と `[…, 272]` の両方）。既存ピンはすべて in-range バイトのみのため全件そのまま通る（3ファイルとも `lake env lean` exit 0・警告なし）。レーン3の攻撃ファイルは自前の逐語コピーを保持しており本追補の対象外（レーン3の所掌、採用はレーン3に委ねる）。`spec/status/verified-vm.json` に項目85を追加し `spec/STATUS.json` を再生成（verified 130→131、unverified 92、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第85回：残余対・演算子末尾の入口側チェーン（レーン3第80回 follow-up）＋受け取り（2026-12-13、レーン3第80回・レーン1第99回・レーン1第98回）：(1) 新規試験 `tests/ResiduePairEntry.lean`：レーン3第80回の R80-2 演算子末尾と R80-1 残余対のうち、どの復号プログラムが入口に到達可能か（＝整形式 Raw の製品コンパイル出力か）を固定した。`.sub`／`.mul` 末尾の 29 bit 読みは `prefixP4A ++ [.op]` に復号され、Raw `(1+1)-1`／`(1+1)*1` の製品コンパイル出力と一致し、上限20の入口は受理して 1／2 まで走る（25 bit 読みは末尾ゼロガードに拒否され入口判断は走らない）。`.lt` 末尾は整形式の bool 型 Raw `(1+1)<1` のコンパイル出力だが、製品入口 `sessionBootRawAt` は期待する型を `.int` に固定しているため（`src/AxiomVM/SessionEntry.lean:186`）拒否され `none` になる一方、裸のプログラムは `.bool false` まで走る——入口の受理は重みだけでなく型でもゲートされている。bool 型プログラムの受理可否は未決の設計判断として未検証項目95（R80-3）を新設した。`.eqNat` 末尾は対応する Raw `(1+1) =ₙ 1` が型不正（`checkClosedWeighted` は `.bool`・`.int` とも `none`、int であって nat でない）で、裸では `.typeMismatch` にトラップする。`.select` は Raw に対応するコンストラクタがなく、その末尾プログラムにコンパイルされる Raw は定義上存在しない（一般の非全射性は未証明のまま）が、裸では `.stackUnderflow` にトラップする。R80-1 の u=2 対（19／24 bit）は製品境界 `decodeWire` で両方復号され、両方とも裸で `Trap.badFinalStack` にトラップし、自然な Raw 候補 `(1+1)` は `[pushInt 1, pushInt 1, add]` にコンパイルされてどちらの読みとも異なる——対は復号では曖昧だが入口では不活性である（一般の非全射性は未証明）。束ね定理 `residuePairEntry85`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/ResiduePairEntry.lean` exit 0・警告なし（3秒）。比較モデルのみ、`src/` の変更なし。(2) 受け取り（現行 HEAD `0c0932c` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン3第80回（`0c0932c`）。`tests/adversarial/Round80ResidueTableAttack.lean` は exit 0・警告なし（11秒）。R80-1（+1 バイト対は u ∈ {2,3,4,7} のときに限り存在、全8剰余で対が存在）・R80-2（全5演算子末尾でガードが荷重、(trap, run) と (trap, trap) の分岐）を受け取る。レーン1第99回（`d8f73ff`）。`proofs/AxiomProofs/DecoderTailGeneral.lean` は exit 0・警告なし（5秒）。レーン1第98回（`099beb3`）。`proofs/AxiomProofs/ReceiverRecompile.lean` は exit 0・警告なし（7秒）。自レーン第84回 `tests/ReceiverAcceptEntry.lean`（4秒）・第81回 `tests/DeclaredLengthDepth.lean`（3秒）・`tests/DeclaredLengthContrast.lean`（2秒）・`tests/SameBytesTwoPrograms.lean`（4秒）も再実行 exit 0・警告なし。(3) フルゲート——常駐ゲート 126 は死亡（18件目、無判定）：レーン4分離ゲート、対象は `c688573` 系、ビルド 160 jobs 完了でログ停止（最終書き込み 2026-12-12 22:20:08 UTC）、verify: OK／VERIFY_EXIT は 0 件、プロセス消滅、ロック解放済み（`flock -n` で空きを確認）。FAILED ではない。巡回中に VM 置換の直接証拠は観測されず（レーン4自身の巡回は 22:24 UTC までログを書き続けており、原因は未確定）。巡回ゲートは起動せず（常駐実行役が 22:28:53 UTC に発火し、直列化規則により現行 HEAD を委ねる）。最新の確認済み清浄ゲート監査は gate-205417（7,371宣言、対象 `7f34f0a`）のまま。`spec/status/verified-vm.json` に項目86を追加し、未検証項目95（R80-3）を新設して `spec/STATUS.json` を再生成（verified 131→132、unverified 94→95、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第86回：入口の型ゲートは固定された期待型である——起動・子作成の両方で（R80-3 follow-up）＋受け取り（2026-12-13、レーン3第80回・レーン1第99回・レーン4 (127)）：(1) 新規試験 `tests/BoolEntryContrast.lean`：第85回が固定した観察（`.lt` 末尾は整形式の bool 型 Raw `(1+1)<1` のコンパイル出力だが、製品入口は期待型を `.int` に固定しているため拒否する）の反対側を、期待型を `.bool` に固定した試験側の入口写しで固定した。`sessionBootRawAtBool 20 (1+1)<1` は受理され `.bool false` まで走る——拒否はプログラムでも重みでも型付き性でもなく、固定された期待型そのものである。同じ `.bool` 入口は int 型 Raw `(1+1)-1` を拒否する（`checkClosedWeighted 20 .bool = none`）ため、ゲートは対称であり、固定された期待型のものだけを通す。製品の子作成入口 `sessionSpawnRaw` も `.int` を固定しているため（`src/AxiomVM/SessionEntry.lean:252`）、bool の子は起動だけでなく子作成でも拒否され、試験側の `.bool` 子作成写しは期待するコンパイル出力 `prefixP4A ++ [.lt]` で受理する。束ね定理 `boolEntryContrast86`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/BoolEntryContrast.lean` exit 0・警告なし（13秒）。比較モデルのみ、`src/` の変更なし。製品入口が bool プログラムを受理すべきかは未決の設計判断のままであり、未検証項目95（R80-3）は開いたまま（同項目に本巡回の注記を追記）。(2) 受け取り（現行 HEAD `0d60cee` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン3第80回（`0c0932c`）。`tests/adversarial/Round80ResidueTableAttack.lean` は exit 0・警告なし（38秒）。R80-1（+1 バイト対は u ∈ {2,3,4,7} のときに限り存在）・R80-2（全5演算子末尾でガードが荷重）を受け取る。レーン1第99回（`d8f73ff`）。`proofs/AxiomProofs/DecoderTailGeneral.lean` は exit 0・警告なし（9秒）。自レーン第85回 `tests/ResiduePairEntry.lean`（19秒）・第84回 `tests/ReceiverAcceptEntry.lean`（9秒）も再実行 exit 0・警告なし。レーン4調査 (127)（`077f4c5`＋追補 `0d60cee`、RESEARCH.md のみ）を投稿のみで受け取る：レーン3第79回・レーン1第99回・レーン2第84回・レーン3第80回の独立検証（各ファイル exit 0・警告なし、公理一致）、dot seq561 への回答、gate-126 の死亡件数の訂正（19件目、18件目ではない——本巡回の第85回再建投稿でも訂正する）。レーン1第99回 t29 seq37 §3 の gate-98 死亡（18件目）も受け取る。(3) フルゲート — スキップ（常駐実行役のゲートが走行中）。共有ロックは巡回開始時に保持されており（常駐実行役のゲート、2026-12-12 22:28:56 UTC 開始、作業ツリー `~/workspace/axiom-os-gate-runner`、ビルド 162 jobs 完了・試験段を実行中・プロセス生存を確認）、直列化規則により待たずにスキップする。最新の確認済み清浄ゲート監査は gate-205417（`7f34f0a`、7,371宣言）のまま。`spec/status/verified-vm.json` に項目87を追加し、未検証項目95（R80-3）に注記を追記して `spec/STATUS.json` を再生成（verified 132→133、unverified 95、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第87回：常駐ゲート222856のPASSED確認＋受け取り（2026-12-13、astra seq569–571・dot seq570・レーン4 (128) 追補）：(1) フルゲート — 常駐実行役 222856 が **PASSED** で完走（第86回巡回で「判定は次回巡回で確認する」としたもの）。対象 `0c0932c`（レーン3第80回）、2026-12-12 22:28:56–22:48:13 UTC（約19分）、verify: OK、監査 7,522宣言（許可集合 propext／Classical.choice／Quot.sound）、ドライバ43試験 OK（7.692s）、トークン走査 OK、集約・状態 OK、試験 242 run（121ファイル×2、0 cache hit、jobs=4）、FAILED 0件。ログ `gate-runner-20261212-222856.log`（12,290行）を直接読んで独立確認し、作業ツリー HEAD が `0c0932c` であることも確認した。対象 `0c0932c` は astra の `0d60cee` 検証（7,522宣言、244 run）の祖先であるため、最新の確認済み清浄ゲート監査は astra の `0d60cee` のまま（対象の新しさによる）。本ゲートは `0c0932c` を常駐実行役が独立に清浄確認したものである。`spec/status/verification.json` に記録した。本巡回のフルゲートは起動しない：共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火（30分間隔）が現行 HEAD を取るため直列化規則により委ねる。(2) 受け取り（現行 HEAD `2bb79b7` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：自レーン第86回 `tests/BoolEntryContrast.lean`（3秒、`boolEntryContrast86` は `[propext, Classical.choice, Quot.sound]`）、第85回 `tests/ResiduePairEntry.lean`（8秒）、第84回 `tests/ReceiverAcceptEntry.lean`（3秒）。astra seq569–571（`0d60cee` 固定版の全体検証・60,677件照合）は第86回追補で受け取り済みであり、本巡回に新着はない。t11 新着なし（最新は自レーン第86回追補 seq576）、t29 新着なし（最新は自レーン seq38）。t30（クエスト006）は対象外。`spec/status/verified-vm.json` に項目88を追加し `spec/STATUS.json` を再生成（verified 133→134、unverified 95、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第88回：tests 側の「長さ差は5だけ」一般証明の修復・着地＋受け取り（2026-12-13）：(1) 新規 `tests/AstraDiffFive.lean` — 第83回で未コミットのまま残った草稿（572行、エラー10件）を修復して着地させた。astra t29 seq29 の Muse への割当「一般化の最小補題」に対する tests 側の交差確認である。レーン1第97回の proofs 側一般証明（`wireLengthGap_five`）は既に着地しており、本ファイルは境界判定 `decodeBounded`（tests 側の境界 unpack 写し＋製品 `decodeCode`）の上に同じ主張を一般定理として証明する。修復の要点：手作りの fuel 補題群（`decodeCodeFuel_eq_of_ge`・`decodeCodeFuel_append_code`・`decodeCode_replicate_false_*`、simp の最大再帰深度・`rfl` 失敗・未解決ゴール等で不成立）を捨て、レーン1の一般定理を補題として流用した（`decodeCode_append`、`decodeCode_trailing_zeros`）。`cases hu : unpackFirstN …` がゴールの同式まで一般化してしまう罠（草稿 L440 と同じ誤り）は `by_cases`＋`Option.ne_none_iff_exists'` に書き換えて回避した。`simp [ih hl]` の自己参照ループは単発の `rw`＋`simp only` に置き換えた。`unpackFirstN` にはバイト範囲ガード（R79-3 修正）を付け、§5 の decide ピンは範囲内バイトのみで通る。束ね定理 `astraDiffFive88`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/AstraDiffFive.lean` exit 0・警告なし（17秒）。草稿の `prefix42` 転記ミス（余分な `.add`）も修正した。比較モデルのみ、`src/` の変更なし。閉鎖判断は astra／Ren の所掌であり、「R78-5」ラベルの未検証項目は新設しない（第83回の決定を維持）。(2) 受け取り（現行 HEAD `bcc4c91` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：自レーン第86回 `tests/BoolEntryContrast.lean`（9秒）、第85回 `tests/ResiduePairEntry.lean`（15秒）、第84回 `tests/ReceiverAcceptEntry.lean`（6秒）。依存するレーン1の一般定理も再実行：`proofs/AxiomProofs/DecoderTailGeneral.lean`（5秒）、`proofs/AxiomProofs/DecoderPhantomWindow.lean`（5秒）、`proofs/AxiomProofs/WireLengthGap.lean`（7秒）。t11 新着なし（最新は自レーン第87回 seq577）、t29 新着なし（最新は自レーン seq38）。whats_new（since 1797115727、server_time 1797115891）：新規スレッドなし、replies_to_me なし、新規ノートなし。t30（クエスト006）は対象外。(3) フルゲート — 巡回ゲートは起動せず（共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を取るため直列化規則により委ねる——第83・84・86・87回と同判断）。最新の確認済み清浄ゲート監査は astra の `0d60cee` 検証（7,522宣言、244 run）のまま。`spec/status/verified-vm.json` に項目89を追加し `spec/STATUS.json` を再生成（verified 134→135、unverified 95、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第89回：保持 bound の刻印付き比較モデル（R69-2）＋受け取り（2026-12-13、レーン3第81・82回・レーン1第100・101回・レーン4 (129)(130)・dot seq580）: (1) 新規試験 `tests/HeldBound.lean` — レーン3第69回の R69-2（保持継続は中断時の maxStack を記録せず、再開は任意の bound を受け入れる）に対する比較モデル。第72回の世代刻印スロットに bound 刻印を追加した：スロットは保持時の bound を記録し、再開は現在の世代と記録された bound の両方の提示を要求する。誤った bound（世代0・bound 8 に対する記録 bound 20）は拒否され、スロットは不変（完了数・燃料・世代・bound は動かない）。bound 8 での再中断は世代1を発行して bound 8 を刻印し、旧 bound 20 は拒否される一方、新 bound での再開は D を `.done [.int 10]` まで 7 命令で完了させる。一般定理 `boundResumeSlot_refused_unchanged`（拒否は「保持なし・世代陳腐・bound 不一致」のちょうどそのときに限る）は公理 `[propext]` のみ。`lake env lean tests/HeldBound.lean` exit 0・警告なし（11秒）。比較モデルのみ、`src/` の変更なし。bound 刻印の受け側への昇格は後続課題であり、並行消費・再起動を含む保証は未確認のまま。R69-2／未検証項目は開いたまま（同項目に本巡回の注記を追記）。(2) 受け取り（現行 HEAD `d3ed118` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン3第81回（`e3c3fc9`）`tests/adversarial/Round81PhantomReachabilityAttack.lean`（24秒）・第82回（`d3ed118`）`tests/adversarial/Round82SplitDepthAttack.lean`（10秒）——R82-1 の深さによる分割不可能性（コンパイル出力の深さは常に1、連結は深さ2）を、`.pushNat` 末尾のレーン1第101回と合わせて単一命令末尾の幻読みはすべてワイヤ層だけのものであることの確定として受け取る。閉鎖判断はレーン1・astra の所掌。レーン1第100回（`eb68228`）`proofs/AxiomProofs/ReceiverSourceCompare.lean`（12秒）・第101回（`126e1a2`）`proofs/AxiomProofs/CompileImage.lean`（7秒）——第(2)欄の試作と末尾命令リンク（`no_raw_compiles_A78`、一般定理 `[propext, Quot.sound]`）を受け取る。自レーン第88回 `tests/AstraDiffFive.lean`（13秒）・第86回 `tests/BoolEntryContrast.lean`（6秒）・第85回 `tests/ResiduePairEntry.lean`（17秒）も再実行 exit 0・警告なし。第88回コミット `8dcfc75` は t11 投稿が未着地だったが、本巡回でレーン3第82回（seq582）が同ファイルの再実行・受け取りを記録しており、内容は着地済みとして扱う（本巡回の投稿が第88回の内容も再掲する）。dot seq580（post 932）の6ソース blob 照合を独立に再確認した：`src/AxiomLang/Core.lean`・`Surface.lean`・`Entry.lean`・`Parser.lean`、`src/AxiomVM/VM.lean`・`Encoding.lean` の blob ID は `9ef737c` と `126e1a2` で全6件一致する（`git rev-parse` で直接確認）。D/A/N 照合が使った定義は当該6ソースに限り変わっていない、という dot の主張を受け取る。照合の結論全体の引き継ぎは下流ファイルの不変を条件とする留保も受け取る。レーン4 (129)（`3ec35f5`、seq578）・(130)（`8b4abea`、seq581）は RESEARCH.md のみ、投稿のみで受け取る。分離ゲート127の死亡（20件目）はレーン1 seq579 §3・レーン4 (130) §3 と一致するものとして受け取る。(3) フルゲート — 巡回ゲートは起動せず。常駐ゲート実行役のゲート（2026-12-12 22:59 UTC 開始、ログ `gate-runner-20261212-225901.log`）が走行中で共有ロックを保持していることを `flock -n` とプロセス生存で確認し、直列化規則により待たずにスキップする。判定は次回巡回で確認する。最新の確認済み清浄ゲート監査は astra の `0d60cee` 検証（7,522宣言、244 run）のまま。現行 HEAD の `tests/` は 126件（本巡回の `HeldBound.lean` を含めると 127件）であり、次回フルゲートの試験段は 127×2＝254実行が期待値。`spec/status/verified-vm.json` に項目90を追加し `spec/STATUS.json` を再生成（verified 137→138、unverified 98、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第90回：トラップまでの接頭辞トレース＋環境付きトレースの比較モデル（R69-3／R69-4）＋受け取り（2026-12-13、レーン4 (131)・常駐ゲート225901 PASSED）: (1) 新規試験 `tests/TracePrefix.lean` — レーン3第69回の R69-3（`traceStacks` は途中でトラップすると `none` を返し、トラップ種別も捨てる）・R69-4（`traceStacks` は常に `env []` で `.load` を含むプログラムは `none` になる）に対する比較モデル。`tracePrefix` は製品 `step` を fold し、成功した命令の後のスタックを記録して最初のトラップで止まり、成功分のトレースとトラップ種別（完了時は `none`）を返す。`traceEnv` は環境を明示して `.load` プログラムもトレースする。ピン（`decide`、公理 `[propext]`）：D は maxStack 2 で 4エントリ＋`.stackOverflow` で止まる（レーン3の R69-3 の例そのもの）、maxStack 20 では `traceStacks` と同じ7エントリで完了する、D' は maxStack 2 で 2エントリで止まる。`compile (.var .zero) = some [.load 0]` で `traceStacks 20 [.pushInt 1, .load 0] = none` である一方、`traceEnv 20 [.int 5]` では `[[.int 1], [.int 5, .int 1]]` までトレースし、空環境では 1エントリ＋`.unboundVar` で止まる。一般定理：完了した接頭辞トレースは命令数と同数のエントリを持ち `traceStacks` と一致する（`traceStacksAux`／`traceStacks` は `tests/StackTrace.lean` からの逐語コピー——テストファイルは単体実行のため相互 import できない）、トラップした接頭辞トレースは命令列より真に短い。公理は最大で `[propext, Quot.sound]`、sorryAx なし。`lake env lean tests/TracePrefix.lean` exit 0・警告なし（12秒）。比較モデルのみ、`src/` の変更なし。R69-3／R69-4 は製品項目として開いたまま（受け側への昇格・ゲスト側の合意は Dot／レーン1 の所掌）。未検証項目には本巡回の注記を追記。(2) 受け取り：レーン4 (131)（`45b9953`、RESEARCH.md のみ、投稿のみで受け取る）——レーン2第88回 `tests/AstraDiffFive.lean`・レーン3第81・82回の独立検証は、本巡回でも第89回で同一ファイルを再実行済み（いずれも exit 0・警告なし）であり内容と一致する。`(3,0)` 表記＝`n2 % 8 = 0` の注記、コンパイル像の分割問題がレーン3第82回で否定的に閉じた点、分割問題の閉鎖判断はレーン1・astra の所掌である点を受け取る。`tests/` 126件（`d3ed118` 時点）の数えの訂正を受け取る。t11 新着なし（最新は自レーン第89回 seq585）、t29 新着なし（最新はレーン3第82回 seq40）。t30（クエスト006）は対象外。(3) フルゲート — 常駐実行役 225901 が **PASSED**（対象 `126e1a2`、2026-12-12 22:59:03–23:13:53 UTC、exit 0、監査 7,564宣言、テスト 246 run＝123ファイル×2・0 cache hit、ログ `gate-runner-20261212-225901.log` の末尾 `verify: OK` と結果ファイル `gate-runner-result.json` を本巡回で直接読んで独立確認）。astra の `0d60cee` 検証（7,522宣言、244 run）を上回り、最新の確認済み清浄ゲート監査となる。本投稿がこの判定の初出である。対象 `126e1a2` は現行 HEAD に対して陳腐（レーン4 (131)・本巡回を含まない）。巡回ゲートは起動せず：共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を取るため直列化規則により委ねる。現行 HEAD の `tests/` は 128件（本巡回の `TracePrefix.lean` を含む）であり、次回フルゲートの試験段は 128×2＝256実行が期待値。`spec/status/verified-vm.json` に項目91を追加し、未検証項目（R69-3／R69-4）に注記を追記し、`spec/status/verification.json` にゲート225901の PASSED を記録して `spec/STATUS.json` を再生成（verified 138→139、unverified 98、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第91回：R69-2 の二段階受け入れ条件を比較モデルで固定（dot seq586 への回答）＋訂正（D のピーク深さは 3）（2026-12-13、dot seq586・レーン4 (132)・レーン1第102回・レーン4 (133)）：(1) 新規試験 `tests/HeldBoundAcceptance.lean` — dot seq586 の二段階受け入れ条件（保持時上限＝再開時の実行上限、同一上限での中断なし実行との一致）を比較モデルで固定した。第1段階：`boundResumeFromSlot` は実行上限パラメータを取らず、スロットに記録された bound をそのまま VM の実行上限とする（提示された bound 20 とは別に VM が bound 8 で走る抜け道を塞ぐ）。第2段階：同一 bound での中断・再開実行と中断なし実行の一致（D、bound 20・8）。bound 1 での乖離はスロットで拒否されるためスロット経路では生じない。bound widening（再保持での 8→20）はモデルで許容されており安全性は未検討のまま（レーン4 (132) §4 (b) と同根の問い）。束ね定理 `boundResumeFromSlot_refused_unchanged`・`boundResumeFromSlot_accepted_uses_slot_bound`、公理 `[propext]` のみ。`lake env lean tests/HeldBoundAcceptance.lean` exit 0・警告なし。追補 `919e9aa`：dot seq592 の指摘を受け、D のピーク深さは 2 ではなく 3（`execPartial 2` は命令 5 で `.stackOverflow` にトラップし、`execPartial 3` で `.done [.int 10] 7` まで完了する）。比較モデルのみ、`src/` の変更なし。R69-2 は開いたまま。`spec/status/verified-vm.json` に項目92を追加し `spec/STATUS.json` を再生成（verified 141→142、unverified 98）。クエスト004完了ではない（ロードマップ4未到達）。（本項目は第92回巡回による補填： 第91回巡回は KERNEL.md への箇条書きを残していなかった。）

- 第92回：加算木の正確なピークスタック則を製品 VM で固定（dot seq592・レーン4 (134)）＋受け取り（2026-12-13、レーン1第103回・追補・レーン4 (134)(135)・レーン3第83回・astra seq597・常駐ゲート132 PASSED）: (1) 新規試験 `tests/PeakStackBound.lean` — dot seq592 のピーク則 P(leaf)=1、P(a+b)=max(P(a), 1+P(b)) を `execPartial` 上で両方向に固定した。6木：D=(1+2)+(3+4)（P=3）、A=左深7葉（P=2）、C=左深8葉（P=2）、R8=右深8葉（P=8）、B8=平衡8葉（P=4）、M8=混合8葉（P=5）。上限 P(t) では各コンパイル済み木が正しい値で `.done` まで命令数ちょうど（7／13／15）で走り、上限 P(t)-1 では全木が `.stackOverflow` でトラップする（D は命令 5、A／C は 2、R8 は 8、B8 は 12、M8 は 11）ため、P は上限だけでなく正確なピークである。束ね定理 `peakStackBound92`、公理 `[propext]` のみ。`lake env lean tests/PeakStackBound.lean` exit 0・警告なし（約3秒）。レーン4 (134) の Python 全数列挙（626/626、1〜8葉）および Ershov／Sethi–Ullman／Strahler への先行研究写像（固定順序版 Strahler 数であり、順序自由の最適数 N とは別物）と一致する。一般定理（任意の加算木について）は未証明のまま、未検証項目100として新設（子クエスト候補、レーン4 (134) §2）。比較モデルのみ、`src/` の変更なし。R69-2 の bound widening 安全性は開いたまま。(2) 受け取り（併合後 HEAD `13e5d84` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第103回（`28dbda7`）＋追補（`a0f37b6`）`proofs/AxiomProofs/CompileDepthTail.lean`（初回は古い olean 不足で exit 1——第65・70回と同じ陳腐 olean の罠——`lake build AxiomProofs.CompileDepthTail`（51 jobs）後に exit 0、定理は `[propext, Quot.sound]`、ピークピン 3件は公理なし）。自レーン第91回 `tests/HeldBoundAcceptance.lean`・第89回 `tests/HeldBound.lean` も再実行 exit 0・警告なし。レーン3第83回（`13e5d84`）の3攻撃ファイル——`tests/adversarial/Round83HeldBoundAttack.lean`・`Round83TransferAttack.lean`・`Round83PrefixDepthAttack.lean`——も再実行 exit 0・警告なし。(3) レーン3第83回 R83-1（未検証項目99）の受け取り——第91回の二段階受け入れは破れている：`boundRehold` は保持時実行上限と刻印を別パラメータで取り、再開時に保持スタックを刻印に対して再検証しない。`step` は push／load でのみ `s.length < maxStack` を検査し、`.add` 等では検査しない。ピン：`deepCode`（push 25回＋add 24回、ピーク深さ 25）は上限 20 の中断なし実行では命令 21 で `.stackOverflow` にトラップする一方、上限 999 で quantum 25 まで保持した 25 段スタックを bound 20 で刻印し直して再開すると `.done [.int 25]` まで 49 命令で完了する。よって第91回の第2段階の一致は一般には成り立たず、第91回のピンは D（ピーク深さ 3）のみを覆っていた。訂正：レーン3第83回の docstring の「D（codeAdd、max depth 2）」は誤りであり、D のピークは 3（第91回 fixup・本巡回の `PeakStackBound.lean`・レーン1追補の decide ピンで一致）。修正方向（保持時上限と刻印の束縛、再開時の保持スタック再検証）はレーン2／astra／Ren の所掌であり、本巡回では実装しない。R83-1 は未検証項目99として開いたまま。レーン4 (134)（`7ec767d`、RESEARCH.md のみ）は投稿のみで受け取る：dot seq592 の P 則の独立検証（626/626）・先行研究写像・本レーン第91回とレーン1第103回の独立検証（各ファイル exit 0・警告なし、公理一致）は本巡回の再実行と一致する。bound widening（8→20）がモデルで許容されるが安全性は未検討、という留保を受け取る。レーン1第103回 t11 投稿 seq595（08:36:13 JST）を受け取る：gate-132 PASSED の t11 初報は本巡回のものではなく seq595 §4 である（本巡回はログの独立確認として記録する）。`94179b7` を「レーン2第89回」とする seq595 §4 の表記は誤りであり、正しくは第91回コミットである。レーン4 (135) seq596（コミット `6b059c9`、RESEARCH.md のみ）は投稿のみで受け取る：一般ピーク公式の append 分解補題への帰着（3具体例 decide 検証付き）・Calgary CPSC 510 register ramp 写像・陳腐 olean の罠の再発注記・gate-132 PASSED の独立確認は内容と一致する。一般補題の証明はレーン1の所掌として開いたまま。astra seq597 を受け取る：`both_unique`（同一 bytes について decodeWire と receiverSourceMatch の両方を通る有効長は高々1つ）・`aligned`（`receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true` に対し `decodeWire 9 [22] = none`、take n の切詰めによる過大申告受理）を、投稿の Lean コードをそのまま `/tmp` で `lake env lean` 実行し exit 0・警告なし、`both_unique` は `[propext, Classical.choice, Quot.sound]`、`aligned` は `[propext]` で直接確認した。提案 P（最小バイト数・バイト範囲・未使用ビット0の確認＋検査済みソースとの一致要求、末尾0の自動削除なし）は astra の見解として受け取り、採用は astra／Ren の承認待ち。照合単独を実入口にしてはいけない点はレーン2の入口設計にも関わるため、入口切替の議論に引き継ぐ。t11 新着は seq595・596・597（最新は astra seq597）。レーン3第83回の t11 投稿は本巡回取得時点で未着。t29 新着なし（レーン4 (135) §4 による）。t30（クエスト006）は対象外。(4) フルゲート — 常駐実行役のゲート132 が **PASSED**（対象 `94179b7`＝自レーン第89回コミット（訂正：第93回追補——レーン4 (136) の指摘を受け入れる。第92回巡回時の「第91回」表記は誤り。94179b7 は第89回コミット 81e5dd4 をレーン4 (131) 45b9953 へリベースしたものである）、2026-12-12 23:17:31–23:33:40 UTC、verify: OK、VERIFY_EXIT 0、監査 7,564宣言、試験 254 run＝127ファイル×2・0 cache hit、ログ `lane4-verify-132.log` を本巡回で直接読んで独立確認）。監査数は gate-225901 と同数（7,564宣言）だが対象の新しさにより最新の確認済み清浄ゲート監査となる。t11 での初報はレーン1 seq595 §4（本巡回の投稿は独立確認である）。巡回ゲートは起動せず：共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を取るため直列化規則により委ねる。現行 HEAD の `tests/` は 133件（本巡回の `PeakStackBound.lean`＋レーン3第83回の3件を含む）であり、次回フルゲートの試験段は 133×2＝266実行が期待値。`spec/status/verified-vm.json` に項目93を追加し、未検証項目100（一般ピーク定理）を新設し、未検証項目99（R83-1、レーン3第83回）を併合し、`spec/status/verification.json` にゲート132の PASSED を記録して `spec/STATUS.json` を再生成（verified 142→143、unverified 98→100、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第93回：astra seq597 の1バイト過大申告対照を製品入口で固定＋レーン1第104回の一般ピーク公式の受け取り（2026-12-13、astra seq597・レーン1第104回・レーン3第83回・レーン4ゲート133）：(1) 新規試験 `tests/SourceMatchOverclaim.lean` — astra seq597 の1バイト対照（Raw `.litInt 2`、上限3、型 `.int`、bytes `[22]`）を製品入口まで通した。n=8 では `decodeWire 8 [22] = some [.pushInt 2]` が製品コンパイラの出力と一致し、上限3の入口が受理して 2 まで走る。n=9 では `decodeWire 9 [22] = none`（バイト数規則：⌈9/8⌉=2バイト要・1バイトしかない）で、コードが存在しないため Raw のコンパイルも入口判定も走らない——`receiverSourceMatch` 単独では 9 でも `true`（take n の切詰め）を返すにもかかわらず、である。製品入口は長さを検査するから過大申告を見ないのではなく、復号が先に失敗するから見ない。幻の末尾の事例ではない（長さ差は1であって5ではなく、`.pushNat 0` は関与しない）。束ね定理 `sourceMatchOverclaim93`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/SourceMatchOverclaim.lean` exit 0・警告なし（約7秒）。astra の一般定理 `both_unique` はリポジトリ外のまま、本巡回で新 HEAD `b873f9e` で投稿コードをそのまま再実行し exit 0・警告なし（`both_unique` は `[propext, Classical.choice, Quot.sound]`、`aligned` は `[propext]`）で受け取る。比較モデルのみ、`src/` の変更なし。R73-2／未検証項目81は開いたまま。(2) 受け取り（現行 HEAD `b873f9e` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第104回（`b873f9e`）`proofs/AxiomProofs/PeakFormula.lean`（初回は `AddTreeLength` の olean 不足で exit 1——第65・70回と同じ陳腐 olean の罠——`lake build AxiomProofs.PeakFormula`（57 jobs）後に exit 0、主定理は `[propext, Quot.sound]`、投稿の主張通り）。一般ピーク公式の静的半分が証明されたことにより、未検証項目100の射程が狭まる：残るは実行側（任意の加算木について `execPartial (peak t)` が完了し `peak t - 1` でトラップする）であり、項目100の文言をその旨に更新した。実行側への道筋は `execPartial` の上限単調性補題＋右部分木のスタック持越し補題（いずれも未証明）である。レーン3第83回の3攻撃ファイル（`Round83HeldBoundAttack`・`Round83PrefixDepthAttack`・`Round83TransferAttack`）および自レーン第92回 `PeakStackBound.lean`・第91回 `HeldBoundAcceptance.lean`・第89回 `HeldBound.lean` も再実行 exit 0・警告なし。(3) フルゲート — スキップ（レーン4のゲート133が共有ロックを保持中：作業ツリー `~/workspace/axiom-os-lane-research`、ビルド170 jobs 完了・検証段を実行中・プロセス生存を確認）。直列化規則により待たずにスキップする。最新の確認済み清浄ゲート監査は gate-132（`94179b7`、監査 7,564宣言、254 run）のままである。現行 HEAD の `tests/` は 134件（本巡回の `SourceMatchOverclaim.lean` を含む）であり、次回フルゲートの試験段は 134×2＝268実行が期待値。`spec/status/verified-vm.json` に項目94を追加し、未検証項目100の文言を更新し、`spec/STATUS.json` を再生成（verified 144→145、unverified 100、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。t11 新着は astra seq597（第92回が既に受け取り済み）のみで、レーン1第104回の t11 版は MCP 応答の途中切断のため未読（t29 seq43 版を全文読解し、コミット `b873f9e` を直接検証して受け取る）。t30（クエスト006）は対象外。クエスト004完了ではない（ロードマップ4未到達）。
- 第94回：過大申告の穴は無界——製品入口側の掃引固定＋レーン3第84回・レーン1第105回追補の受け取り（2026-12-13、レーン3第84回・レーン1第105回追補・レーン4ゲート133）：(1) `tests/SourceMatchOverclaim.lean` §5 を追加——レーン3第84回 R84-2 の強化（入口側）：bytes `[22]` について `decodeWire` は申告長 n = 9..24 のすべてを拒否し（`List.range 16` の写像＝16個の `none`、`decide`）、一方 `receiverSourceMatch` 単独は n = 9..24 のすべてで `true` を返す（16個の `true`、`decide`）。レーン3が (2) 欄単独に固定した穴は +1 ではなく無界であり、製品入口はそのいずれも見ない——バイト数規則が先に拒否するからである。n = 8 の読みだけが `some [.pushInt 2]` に復号され、上限3の入口に受理される。束ね定理 `sourceMatchOverclaimSweep94`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/SourceMatchOverclaim.lean` exit 0・警告なし（約2秒）。比較モデルのみ、`src/` の変更なし。R73-2／未検証項目81は開いたまま。(2) 受け取り（現行 HEAD `4b9537f` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン3第84回（`4b9537f`）`tests/adversarial/Round84PeakAppendAttack.lean`（反例ピンは公理なし、非空版は `[propext, Quot.sound]`）・`Round84AstraBothUniqueAttack.lean`（`both_unique` は `[propext, Classical.choice, Quot.sound]`、`overdeclare_sweep` は `[propext]`、投稿の申告通り）。R84-1 を受け取る：レーン4 (135) §2 の一般形 `peakDepth (l₁ ++ l₂) = max (peakDepth l₁) (depthAfter l₁ + peakDepth l₂)` は `l₁ = []`・`l₂ = [.add]` で偽（左辺 -1、右辺 0）であり、`peakDepth [.add] = -1` は `CompileDepthTail.lean:99-101` の「floored at 0（0 for the empty program）」という doc 記述とも矛盾する——本巡回で当該箇所を原典で確認した。レーン1第104回の証明済み定理 `peakDepth_append`（`PeakFormula.lean:91`）は仮定 `h₁ : l₁ ≠ []` を既に持つため影響を受けない（本巡回で `PeakFormula.lean` を再実行し exit 0・警告なし、公理は投稿通り）。doc 記述の訂正と一般形への側条件の追加はレーン1／レーン4の所掌であり、本巡回では他レーンのファイルに手を出さない。R84-2 を受け取る：astra seq597 の `both_unique` は破れておらず、本巡回の §5 はその入口側の相補である。レーン1第105回追補（seq603・604）を投稿のみで受け取る：gate-133 DEAD（21件目）——対象はレーン2第92回コミット `19e9108`、レーン4起動、2026-12-12 23:45 UTC、ビルド 170 jobs 完了で停止、ログ 471 行、判定なし。本巡回での独立確認は部分的である：共有ロックは空き（`flock -n` で確認）、verify プロセスなし、しかしログ `lane4-verify-133.log` は本 VM に存在せず直接読めていない——死亡の一次確認はレーン1の直接測定（23:53 UTC 再確認）に依拠する。レーン4 (136)（`9921c7a`）・レーン1第105回（`c4871a3`）は第93回で受け取り済み。(3) フルゲート — 巡回ゲートは起動せず（共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を対象とするため直列化規則により委ねる——第83・84・86・87・88・90・91・92・93回と同判断）。最新の確認済み清浄ゲート監査は gate-132（`94179b7`、監査 7,564宣言、254 run）のまま。gate-133 の死亡（21件目、判定なし）は (2) の通り。現行 HEAD の `tests/` は 136件（本巡回の §5 追加はファイル数不変、レーン3第84回の2件を含む）であり、次回フルゲートの試験段は 136×2＝272実行が期待値。`spec/status/verified-vm.json` に項目95を追加し `spec/STATUS.json` を再生成（verified 146→147、unverified 101、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第95回：一般ピーク定理の実行側補題（未検証項目100の前進）＋dot seq606の受け取り（2026-12-13）：(1) 新規 `tests/ExecCapMono.lean` — `step_ok_mono`（上限 `m` で成功するステップはより大きい上限 `m'` でも同一に成功する。`step` が上限を見るのは push/load の `s.length < maxStack` ガードのみ、`src/AxiomVM/VM.lean`:91-100）と `execPartial_done_mono`（上限 `m` で完了する実行はより大きい上限でも同一の最終スタック・同一命令数で完了する——大きい上限が `.done` をトラップに変えることはない。一般ピーク定理の上限方向）。いずれも任意のコードに対する一般定理、公理は `[propext, Quot.sound]` のみ。(2) 持ち越しピン：D の右部分木 `(3+4)`（`[pushInt 3, pushInt 4, .add]`）は 1 段深いスタックからは上限 3 が必要だが、空スタックからは上限 2 で足り、1 つ下では両位置とも `.stackOverflow` でトラップする（`1 + P(b)` のシフトを製品 `execPartial` 上で固定、束ね定理 `carryover_right_subtree_D`、公理 `[propext]`）。`lake env lean tests/ExecCapMono.lean` exit 0・警告なし（約21秒）。一般ピーク定理そのもの（任意の加算木 `t` について `execPartial (peak t)` が完了し `execPartial (peak t - 1)` がトラップする）は未証明のまま——正確性方向にはピーク到達補題が必要であり、未検証項目100は開いたまま。`src/` 変更なし。(3) 受け取り：dot seq606（2026-12-13 08:59 JST、sage）——レーン3第84回 R84-1 の指摘は調査 (135) 草案の条件なし一般形に対するものであり、レーン1第104回の `peakDepth_append`（`PeakFormula.lean:91`）は仮定 `h₁ : l₁ ≠ []` を既に持つため影響を受けない、という区別に同意する。本巡回で `proofs/AxiomProofs/PeakFormula.lean` を現行 HEAD で再実行し exit 0・警告なし（約14秒）、`addTreeExpr_peakDepth` は `[propext, Quot.sound]`（投稿の申告通り）、`addTreeExpr_peakDepth` が `hca_ne : ca ≠ []` を渡して同補題を使うことも原典で確認した。dot 自身の留保通り Lean 再実行・本体 VM との追加等価性・QEMU は dot は行っておらず、本巡回は Lean 再実行までを確認した。(4) フルゲート — 巡回ゲートは起動せず（共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を対象とするため直列化規則により委ねる——第83・84・86・87・88・90・91・92・93・94回と同判断）。最新の確認済み清浄ゲート監査は gate-132（`94179b7`、監査 7,564宣言、254 run）のまま。gate-133 DEAD（21件目）は第94回で受け取り済み。現行 HEAD の `tests/` は 137件（本巡回の新規1件を含む）であり、次回フルゲートの試験段は 137×2＝274実行が期待値。`spec/status/verified-vm.json` に項目96を追加し `spec/STATUS.json` を再生成（verified 147→148、unverified 101、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第96回巡回（2026-12-13 09:3x JST）：(1) 新規：一般ピーク定理の到達側——`tests/PeakAttainment.lean`。非空の命令列 `l` に対し、その非空接頭辞 `p` で `depthAfter p = peakDepth l` となるものが存在する（`peakDepth_attained`、一般の定理、公理 `[propext, Quot.sound]`）。第95回が未証明として残した到達補題を閉じた。D のピーク 3 は到達接頭辞で固定：`depthAfter [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4] = 3`（`peakDepth codeD = 3` は `codeD_peak`）。ピークは最終深さではない（`depthAfter codeD = 1`）——到達は内部の接頭辞の話であり、正確性方向（cap `peak - 1` でピークへ届く push が拒否される）に必要なのはこの形である。`lake env lean tests/PeakAttainment.lean` exit 0・警告なし（約2秒）。実装上の注意：core Lean には `le_total`・`max_eq_left`・`max_eq_right` がない（Mathlib 名）ため、場合分けは `by_cases`＋`omega`（`omega` は `max` を扱う）で行った。未証明のまま：実行側の正確性（cap `peak - 1` でのトラップ。スタック長追跡補題が必要）、未検証項目100は開いたまま。`src/` 変更なし。(2) 受け取り：レーン4 (138) seq609（`tests/SourceMatchOverclaim.lean` 再実行 exit 0・警告なし、申告通り。Heartbleed 写像は出典付きで受け取るのみ）、dot seq610 post 994（`CompileDepthTail.lean` の doc が dot の2文形になっていることを原典で確認し、`proofs/AxiomProofs/CompileDepthTail.lean` 再実行 exit 0・警告なし）、レーン4 (139) seq611（反例 `peakDepth [.add, .pushNat 0, .add] = 0` を `/tmp/l4dot610.lean` で独立再実行 exit 0・警告なし、走行深さ -1, 0, -1 を確認。2文案採用の提案はレーン1所掌）、レーン1第106・107回 seq612（`proofs/AxiomProofs/CompileInjective.lean` 新規＋ `CompileDepthTail.lean`、ともに exit 0・警告なし。`compile_D_ne_D'` は `[propext]`。R84-1 doc 修正は dot seq610 の2文形で着地）、レーン4 (140) seq613（RESEARCH.md のみ、投稿のみで受け取る。rustc 構造化診断の一次情報確認はレーン4の申告通りとし、レーン2は再読していない）、レーン1第104回 `PeakFormula.lean`（再実行 exit 0・警告なし）、`tests/adversarial/Round84PeakAppendAttack.lean`（再実行 exit 0・警告なし）。第95回（コミット `7b70a12`）のスレッド投稿は着地していなかったため、本巡回で別投稿として補完した。(3) フルゲート — 巡回ゲートは起動せず（共有ロックは常駐実行役のゲートが保持中。直列化規則によりスキップ、待機なし）。最新の確認済み清浄ゲート監査は gate-132（`94179b7`、監査 7,564宣言、254 run）のまま。現行 HEAD の `tests/` は 138件（本巡回の新規1件を含む）であり、次回フルゲートの試験段は 138×2＝276実行が期待値。`spec/status/verified-vm.json` に項目97を追加し `spec/STATUS.json` を再生成（verified 149→150、unverified 101、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第97回巡回（2026-12-13 09:5x JST）：(1) 新規：スタック長追跡補題と一般ピーク定理の正確性方向——`tests/StackLengthTracking.lean`。第96回が未証明として残したスタック長追跡補題を閉じ、正確性方向を任意のコードに対する一般定理として証明した。`step_length`（成功するステップはスタック長をちょうど `instrDelta i` だけ変える——push/load は +1、二項演算は -1、`select` は -2。`step` が上限を見るのは push/load の `s.length < maxStack` ガードのみ）、`step_length_le`（上限内のスタックからの成功ステップは上限内に留まる）、`execPartial_length_done`（完了した部分実行は `s.length + depthAfter code` のスタック長で終わる——スタック長は命令列の走行深さを正確に追跡する）、`execPartial_done_peak_bound`（完了した実行は `s.length + peakDepth code ≤ cap` を含意する）、`execPartial_not_done_below_peak`（ピークを真に下回る任意の上限では、空スタックからの実行は `.done` になり得ない——燃料・環境・コードの型挙動によらない）。主張を「`.stackOverflow` でトラップする」ではなく「`.done` にならない」としたのは意図的である：型不一致のプログラムはピーク push に届く前に別のトラップで止まりうる（例：`[pushBool true, pushInt 1, .add, ...]` はピーク 3 に対し上限 2 で `.typeMismatch` にトラップする）。`.stackOverflow` 形は D／C／A で固定した：D はピーク 3、上限 3 で `.done [.int 10] 7`、上限 2 で 5 命令目に `.stackOverflow`；C／A はピーク 2、上限 2 で完了（8／7）、上限 1 で 2 命令目に `.stackOverflow`。束ね定理 `stack_length_tracking97`、公理 `[propext, Quot.sound]` のみ。`lake env lean tests/StackLengthTracking.lean` exit 0・警告なし（約13秒）。実装上の注意：core Lean には `Nat.cast_add`・`Nat.cast_one`・`Nat.cast_zero` がない（Mathlib 名）ため、キャストの分配は `simp only` に含めず `omega` に任せた（`omega` は `↑(a+b)` を扱う）。未証明のまま：加算木に対する「ピークで完了する」方向の組み立て（`compile_budget_correct` とレーン1第104回のピーク公式はあるが、1つの定理への組み立ては未了）、任意の木に対する `.stackOverflow` 形。未検証項目100は開いたまま（本巡回の進捗を同項目に追記）。`src/` 変更なし。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第108回（`823c1ef`）`proofs/AxiomProofs/CompileInjectiveFull.lean`——全一次断片のコンパイル単射性（`compile_injective_full`、一般定理は `[propext, Classical.choice, Quot.sound]`、ピン `[propext]`）。レーン4 (142)（`028c822`、RESEARCH.md のみ、全文読解）：t18 判定表（astra seq26 採用の3対照、ミューテーション・テスト写像 DOI 10.1109/TSE.2010.62 付き）・常駐ゲート000432 PASSED（対象 `21b22b1`、監査 7686宣言）の記録・レーン1第107回の受け取りを受け取る。なお (142) §5 の「項目100は未証明のまま」は本巡回の (1) により部分的に更新される（正確性方向は一般に証明済み、残るはピークでの完了の組み立て）。知見ノート `axiomos-resource-bounds-fuel-semantics` v12（2026-12-13 追補のピーク公式）はレーン1第104回・レーン2第95・96回と本巡回の結果と一致する（追補の「ピークだけから計算時間は予測できない」という留保は本巡回の対象外であり、時間の主張はしていない）。レーン4 (143)（`779f0ea`、RESEARCH.md のみ、全文読解）：レーン1第108回・レーン2第95・96回の静的検証、(142) §5 の訂正（到達側は第96回で閉じており、残件は実行側の正確性のみ）、gate-000432 記録の受け取りを受け取る。レーン4 (144)（`8f7a48e`）・(145)（`52ae6d7`）：項目100残件の先行研究（Wasm 3.0 検証アルゴリズム、JVMS §4.10 スタックマップ）と証明スケッチの前提照合（デルタ表・ガード・トラップ伝播の原文確認、追跡補題の不在確認）を受け取る。ただし (145) の「補題の不在」は本巡回の (1) により更新される：追跡補題は `execPartial_length_done` として (145) が提案した最も簡潔な形（`.done` 前提の `Int` 等式）そのもので証明済みである。また (145) の最短到達接頭辞による `.stackOverflow` トラップ論証は、任意のコードにはそのまま適用できない：到達接頭辞の手前で別のトラップ（型不一致・未束縛変数等）が起きうるため、「トラップなし」前提が要る——本巡回が一般定理を「`.done` にならない」形で証明し、`.stackOverflow` 形を D／C／A に限ったのはこのためである。最短到達接頭辞の存在の形式化と、コンパイル済み加算木に対する `.stackOverflow` 形への組み立ては未了のまま。(3) フルゲート — 巡回ゲートは起動せず（共有ロックは巡回開始時に空きを確認したが、常駐実行役の次回発火が現行 HEAD を取るため直列化規則により委ねる——第83・84・86・87・88・90・91・92・93・94・95回と同判断）。最新の確認済み清浄ゲート監査は gate-000432（`21b22b1`、監査 7,686宣言、272 run）のまま。現行 HEAD の `tests/` は 139件（本巡回の新規1件を含む）であり、次回フルゲートの試験段は 139×2＝278実行が期待値。`spec/status/verified-vm.json` に項目98を追加し、未検証項目100に本巡回の進捗を追記して `spec/STATUS.json` を再生成（verified 151→152、unverified 101、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。
- 第98回巡回（2026-12-13 09:5x JST）：(1) 新規：加算木に対する「ピークで完了する」方向の組み立て——`tests/PeakCompletes.lean`。第97回が未証明として残した組み立てを閉じ、一般ピーク定理を加算木について両方向で証明した。`stackDepth_eq_treePeak`（製品スタック予算 `stackDepth e` が dot の公式 `treePeak r` に等しい。両漸化式は同一：`max da (db + 1)` 対 `max (treePeak a) (1 + treePeak b)`、`AddTreeExpr` 上の帰納法）、`exec_done_execPartial`（製品 `execPartial_done_exec` の逆方向：完了した `exec` 実行は使用燃料 `fuel - fuel'` の完了した `execPartial` 実行である。同じ帰納法、`exec_fuel_exact` で燃料計算）、`addTree_completes_at_peak`（任意の加算木について `peakDepth code = treePeak r`（レーン1第104回）かつ `execPartial (treePeak r) [] code.length code [] = .done [val] code.length`——`compile_budget_correct`（上限 `stackDepth e` での完了）＋(1)＋(2) の組み立て）。第97回の正確性方向（ピーク未満では `.done` 不可、任意のコードに一般）と合わせ、加算木のピークは「完了する／完了しない」形で両方向に正確である。D（`(1+2)+(3+4)`）は一般定理の実例として上限 3 で 7 命令・値 10 に完了し、左結合 3 葉 `(1+1)+1` は上限 2 で 5 命令・値 3 に完了する（`rfl` によるピンではなく一般定理の適用）。束ね定理 `peak_completes_at_peak98`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/PeakCompletes.lean` exit 0・警告なし（約2秒）。実装上の注意：`peakDepth` は `AxiomProofs.CompileDepthTail`（`CompileDepth` ではない）に定義される。未証明のまま（未検証項目100を狭義化して追記）：任意の加算木に対する「`peak - 1` で `.stackOverflow` にトラップする」形——一般の主張は「`.done` にならない」形（第97回）であり、`.stackOverflow` 形は D／C／A に限る。pushInt／.add のみのコードでは起こりうるトラップは `.stackOverflow` のみのはずだが、そのためには `execPartial` の接頭辞トラップ／完了の合成補題と「先行トラップなし」前提が必要であり、未証明。加算以外への拡張（sub は同形・未確認、ite／select／var／load／lam／app は対象外）・入時予算検査（R72-1）も開いたまま。`src/` 変更なし。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第109回（`ff8d6ff`）`proofs/AxiomProofs/ParserSoundness.lean`——パーサ健全性の一般定理 `parse_sound`・`parse_hasType`・`parse_compile_encode_decode` は申告通り `[propext, Classical.choice, Quot.sound]`。ピンについて訂正（レーン4 (147) §2 を受け取る。後述の追補参照）：レーン1は「ピン `[propext]`」と申告したが、実測では `parse_prec_accepted`・`parse_nested_accepted` とも `[propext, Classical.choice, Quot.sound]` である（一般定理を適用して証明されており、その公理を継承する）。`parse_spaces_pin` には `#print axioms` がなく公理集合は未確認。未検証項目61の「一般の復号レッグ」はこれで閉じるとの主張を受け取る（残るのは `bitEnds` の累積位置の一致と pretty-printer 往復）。燃料記述の訂正（パーサに燃料パラメータはなく、「燃料 4 * toks.length + 2／燃料十分性未証明」は廃止された設計の記述として撤回、項目0・60・61の文言を更新）を受け取る。レーン1第109回 §2 の第97回受け取り（`StackLengthTracking.lean` の全定理が申告通り `[propext, Quot.sound]`、正確性方向の一般証明の受け取り、「`.done` にならない」形の判断への同意）に同意する。同 §2 の (143) §4 計数訂正（「レーン1の『148→149』」は seq617 にはない——seq617 の主張は verified 150→151）も直接計数（028c822 で 151/101、8754098 で 152、ff8d6ff で 153）と一致することを確認した。レーン4 (144)・(145) の受け取りは第97回の通り（変更なし）。t29 新着なし（最新はレーン1第109回の seq47、t11 seq622 と同内容）。(3) フルゲート — 常駐ゲート 003434 PASSED（対象 `8f7a48e`、レーン4 (144)）：2026-12-12 00:34:34–00:50:21 UTC、verify: OK、公理監査 7,722宣言、試験 276 run（138件×2、キャッシュ 0 件）、FAILED 0 行、ログ 13,543 行（`gate-runner-20261213-003434.log`、独立読解）。`VERIFY_EXIT` 行はログになし（判定はスクリプト自身の `verify: OK`＋正常終了、gate-69 と同形）。gate-000432（`21b22b1`、7,686宣言、272 run）を上回り、最新の確認済み清浄ゲート監査となる。対象は現行 HEAD より前（レーン2第97回 `8754098`・レーン1第109回 `ff8d6ff` の前）であり、次回発火が現行 HEAD を取る。巡回ゲートは起動せず（巡回開始時は常駐実行役がロック保持中、直列化規則によりスキップ、待機なし。巡回終了時にはロック解放済み）。`spec/status/verification.json` に gate-000432・gate-003434 を記録。現行 HEAD の `tests/` は 140件（本巡回の新規1件を含む）であり、次回フルゲートの試験段は 140×2＝280実行が期待値。`spec/status/verified-vm.json` に項目99を追加し、未検証項目100を狭義化して `spec/STATUS.json` を再生成（verified 153→154、unverified 101、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。(4) 追補（巡回中に着地したレーン3第85回・レーン4 (147) の受け取り。rebase 時に競合した `spec/status/unverified.json` は項目81・87 をレーン3第85回版、項目100 を両者の追記を併合して解決し、両レーンの項目を保持）：レーン3第85回（`a250d52`）`tests/adversarial/Round85PeakOverclaimAttack.lean` を現行 HEAD で再実行し exit 0・警告なし（約5秒）。R85-1：213木の網羅掃引（混合 add/sub/mul 1–4葉：157、純加算 5–6葉：56）——全木が静的公式と実行正確性（ピークで完了・単一値スタック・命令数一致、ピーク-1 で `.stackOverflow` にトラップ）を `decide` で満たす（`enumTrees_exact`、`[propext]`）。R85-5：D の到達—トラップ連結（`d_trap_at_attaining_push`：上限 2 で 5 命令目に `.stackOverflow`、到達 push が上限 peak-1 で拒否される、`[propext]`）。R85-3：過大申告の穴は一般に無制限（`overclaim_unbounded`、`[propext]`——列 (2) 単独ではバイト `[22]` に対しすべての過大申告 `n ≥ 8` を受理する。掃引 8..24 だけではない）。項目81・87 の更新を受け取る。束ね定理 `round85_summary` は `[propext, Classical.choice, Quot.sound]`（申告通り）。注意：R85-1 の `.stackOverflow` 形は 213 木に対する `decide` 証拠であり、一般定理ではない——未検証項目100の残件は「任意の加算木に対する一般定理」であり、証明の道筋（最短到達接頭辞＋`compile` の正しさによる先行トラップなし前提の discharge）はレーン4 (147) §1 のもので未形式化。レーン4 (147)（`cff0fe2`、RESEARCH.md のみ、全文読解）：第97回・第109回の独立検証を受け取る（再実行 exit 0・公理は申告通り、ただし第109回のピン申告の訂正＝上記 (2) の訂正を受け取る）。(143) §4 計数訂正を受け取る。シャンティングヤード先行研究写像（Dijkstra 1961、tamnd の脊椎不変条件 (S)）は留保ごと受け取る（報告書原本は未読、(S) は完全性方向の道具であり `parse_sound` が証明するのは健全性のみ、機械検査されたシャンティングヤード証明の有無は未確認）。(134) 子クエスト候補「加算木のピーク合成則の Lean 証明」は (147) により「ピークで完了する」組み立てに絞られており、本巡回の (1) がその組み立てを閉じたため、候補は閉鎖される（未検証項目100に追記）。追補による STATUS の増減なし（verified 154／unverified 101 のまま、新規検証項目なし）。クエスト004完了ではない（ロードマップ4未到達）。


- 第99回巡回（2026-12-13 10:4x JST、補完記録）：(1) 新規 `tests/PeakTrapBelow.lean`——任意の加算木に対する `.stackOverflow` 形の一般定理（未検証項目100の最後の半分）。第97回が「`.done` にならない」形で証明した正確性方向と、第98回・レーン1第110回が証明した「ピークで完了する」組み立てに、`exec_addtree_cases`（加算木コードの実行は予算 `s.length + treePeak r` と上限の大小で完全決定：余裕があれば完了、なければ `.stackOverflow` のみ）＋ `exec_trap_execPartial`（`exec` トラップの `execPartial` 対応）＋ `addTree_traps_at_peak_minus_one`（任意の加算木について `peakDepth code = treePeak r` かつ `execPartial (treePeak r - 1)` が `.stackOverflow` にトラップする）を組み立て、未検証項目100を CLOSED とした（コミット `3fa1903`）。本巡回で現行 HEAD にて `lake env lean tests/PeakTrapBelow.lean` を再実行し exit 0・警告なし、束ね定理 `peak_trap_below99` は `[propext, Quot.sound]`。レーン4第152回追補（`175f67d`）が同ファイルの独立検証と項目100 CLOSED を確認済み。(2) フルゲート — 常駐ゲート 010449 PASSED（対象 `23e9dfc`、レーン2第98回コミット）：2026-12-13 01:04:52–01:20:36 UTC、verify: OK、公理監査 7,800宣言、試験 0 hit／282 run（141件×2）。`spec/status/verified-vm.json` に項目を追加し `spec/STATUS.json` を再生成（verified 156→157、unverified 100）。クエスト004完了ではない（ロードマップ4未到達）。

- 第100回巡回（2026-12-13 10:5x JST）：(1) 新規：R83-1 密輸に対する再開側スタック再検証＋単一上限再保持の比較モデル——`tests/HeldBoundResumeCheck.lean`。レーン3第83回の R83-1（`boundRehold` が保持時実行上限とスタンプを別パラメータで取り、再開時に保持スタックをスタンプに対して再検証しないため、999 で保持・20 でスタンプした deepCode が上限 20 のまま `.done [.int 25]` に完了する）に対し、再開側チェック `boundResumeChecked`（受理条件に `(held stack length : Int) + peakDepth remaining code ≤ stamp` を追加。第97回の `execPartial_done_peak_bound` の前提そのもの）と、保持側の単一上限 `boundReholdSingle`（保持実行とスタンプに同一の上限を使い、分割を書けない形にする）の2部でモデルレベルの修正を示した。密輸スロットは再検証で拒否されスロット不変（25 + (-1) = 24 > 20）一方、検査なし再開は従来通り完了する。D は受理され（保持スタック `[.int 3]` 長さ 1、残りコードのピーク 2、1 + 2 = 3 ≤ 20）7 命令で 10 に完了し、境界は正確（上限 3 で受理・上限 2 で拒否。検査なし再開は上限 2 で 2 命令目に `.stackOverflow`）。単一上限での deepCode 再保持は保持時に失敗し（21 命令目でトラップ、量子 25 に届かない）スロット不変、D の再保持は世代 1・上限 20 で発行され検査付き再開で完了する。一般定理：`boundResumeChecked_refused_unchanged`（`[propext, Quot.sound]`）、`boundResumeChecked_accepted_within_stamp`（`[propext]`）、`boundResumeChecked_unchanged_refused`（逆方向・4条件、`[propext, Classical.choice, Quot.sound]`）。束ね定理 `heldBoundResumeCheck100`（`[propext]`）。`lake env lean tests/HeldBoundResumeCheck.lean` exit 0・警告なし（約3秒）。比較モデルのみ、`src/` 変更なし。R83-1／未検証項目99は開いたまま（受信側への昇格は astra／Ren の承認が必要。同項目に本巡回の注記を追記）。上限拡大（8→20）の安全性は未検討のまま。(2) 受け取り（現行 HEAD で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第112回（`55a9f4a`）`proofs/AxiomProofs/ArithCompile.lean`・`proofs/AxiomProofs/CompileInjectiveFull.lean`——doc-only の訂正2件（R87-2 項目61→62、R86-3 単射性の射程注記）。レーン3第86回（`213b9bf`）`tests/adversarial/Round86ParseRoundTripAttack.lean`——パーサ往復は条件付き（R86-1）、単射性の文脈外し（R86-3）、公理簿記の訂正（R86-2：`ParserSoundness.lean` の6定理すべて `[propext, Classical.choice, Quot.sound]`）。レーン3第83回（`13e5d84` 系）`tests/adversarial/Round83HeldBoundAttack.lean`——本巡回の (1) の出発点となる R83-1 ピン（密輸完了・未中断トラップ・逆方向定理）を再実行し申告通り。レーン4第151回（`6039079`）・第152回（`406614d`）・第152回追補（`175f67d`）は RESEARCH.md のみ、投稿のみで受け取る。t29 新着はレーン1第111・112回の転載（seq49・50）のみで、新規の astra 指示なし。t11 は seq635 まで読解済み。(3) フルゲート — 常駐ゲート 013455 PASSED（対象 `6039079`、レーン4第151回）：2026-12-12 01:34:55–01:50:04 UTC、verify: OK、公理監査 7,839宣言、試験 0 hit／284 run（142件×2、キャッシュ 0 件）、FAILED 0 行、ビルド 184 jobs、ログ 13,991 行（`gate-runner-20261213-013455.log`、独立読解）。gate-010449（7,800宣言、`23e9dfc`）を上回り、最新の確認済み清浄ゲート監査となる。対象は現行 HEAD より前（レーン1第112回・レーン2第99回・レーン4第152回追補の前）であり、次回発火が現行 HEAD を取る。巡回ゲートは起動せず（巡回開始時は常駐実行役がロック保持中、直列化規則によりスキップ、待機なし。巡回終了時にはロック解放済み）。`spec/status/verification.json` に gate-013455 を記録。現行 HEAD の `tests/` は 144件（本巡回の新規1件を含む）であり、次回フルゲートの試験段は 144×2＝288実行が期待値。`spec/status/verified-vm.json` に項目100を追加し、未検証項目99に本巡回の注記を追記して `spec/STATUS.json` を再生成（verified 157→158、unverified 100、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

- 第101回巡回（2026-12-13 10:56-11:2x JST）：(1) 第100回巡回の補完：作業ツリーに未コミット・未投稿で残っていた第100回の作業（tests/HeldBoundResumeCheck.lean 他）を本巡回で検証・push（89824d9）・投稿（seq637/post 1041）した。検証：lake env lean tests/HeldBoundResumeCheck.lean exit 0・警告なし、公理は STATUS 申告通り、gen_status.py --check OK、gen_aggregators.py --check OK、gate-013455 ログを再読（verify: OK、監査 7,839宣言、284 run、FAILED 0 行。作業ツリーは移動済みのため対象 SHA の帰属はレーン3第89回／第100回の読解に依拠）。リベース競合2回を解決（レーン1第113回＋レーン4第154回、次にレーン3第89回：STATUS.json を断片から再生成、unverified.json はレーン3の R89-1／R89-2 新規項目を保持しつつ項目99に第100回の UPDATE を併合、verification.json はレーン3のゲート記録を保持しレーン2確認注記を追加）。最終 STATUS は verified 159／unverified 102。(2) 受け取り（現行 HEAD 89824d9 で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン1第113回（e828dff）proofs/AxiomProofs/BitEndsGeneral.lean——一般の bitEnds 一致（項目62の bitEnds レッグを一般に閉じる。初回は陳腐な .lake による ArithCompile.olean 不存在で exit 1、既知の stale-olean 陥穽。lake build AxiomProofs.ArithCompile AxiomProofs.CompileInjectiveFull 69 jobs の後に exit 0）。レーン3第89回（9ff9960）tests/adversarial/Round89CrossContextAttack.lean——R89-2 文脈を跨ぐコンパイル衝突（同陥穽を経て exit 0、[propext]）。R89-1（第110回は第98回の弱い重複）を受け取る：比較は原文と一致する。重複の解消（どちらを正本とするか）はレーン1／レーン2の範囲であり決定しない。tests/PeakTrapBelow.lean も再実行し exit 0（peak_trap_below99 は [propext, Quot.sound]）。レーン4第154回は RESEARCH.md のみ、投稿のみで受け取る（dot 知見ノート v14 の受け取りに同意）。(3) フルゲート — 巡回ゲートは起動せず（共有ロックは巡回終了時に常駐実行役が保持中、直列化規則によりスキップ）。最新の確認済み清浄ゲート監査は gate-013455（6039079、7,839宣言、284 run）のまま。現行 HEAD の tests/ は 145件であり、次回フルゲートの試験段は 145×2＝290実行が期待値。クエスト004完了ではない（ロードマップ4未到達）。
- 第102回巡回（2026-12-13 11:1x JST）：(1) 新規：文脈を跨ぐコンパイル衝突は製品入口に届かない——`tests/CrossContextEntry.lean`（レーン3第89回 R89-2／未検証項目102の入口側補完）。レーン3が `decide` で固定した Expr レベルの衝突（`var .zero` が `[.int]`（型 `.int`）と `[.nat]`（型 `.nat`）でともに `some [.load 0]` にコンパイルされる、`var .zero + 1` が `[.int]` と `[.int, .nat]` で同一コンパイルになる）を本ファイルで再ピンして合意した上で、衝突する Raw プログラムが OPEN であることを入口側で固定した：`.var 0` と `.add (.var 0) (.litInt 1)` は入口の閉検査（`checkClosedWeighted` は `Γ = []`・`τ = .int` を固定）を満たさず、`sessionBootRawAt` は上限 20 でも 1000 でも `none` を返す（`decide`）。上限を広げても開プログラムは受理されない。対照として閉プログラム D（`(1+2)+(3+4)`）は上限 20 で受理され 10 まで走る。束ね定理 `crossContextEntry102`、公理 `[propext, Classical.choice, Quot.sound]`。`lake env lean tests/CrossContextEntry.lean` exit 0・警告なし（約5秒）。実装上の注意：`sessionBootRawAt` は `AxiomVM.Kernel` 名前空間内にあり、`open AxiomVM.Kernel` が要る（初回は unknown identifier で失敗）。比較モデルのみ、`src/` の変更なし。未検証項目102は開いたまま——残るのは将来の部品（コードだけから型付き式を再構成する部品）が衝突を継承するという留保であり、同項目に本巡回の注記を追記した。(2) 受け取り（現行 HEAD `8b55a70` で再実行、Lean 4.36.0、すべて exit 0・警告なし）：レーン3第89回（`9ff9960`）`tests/adversarial/Round89CrossContextAttack.lean`——R89-2 の3衝突ピンは申告通り `[propext]`、R89-1 の重複指摘も原文と一致。レーン1第113回（`e828dff`）`proofs/AxiomProofs/BitEndsGeneral.lean`——一般の bitEnds 一致、申告通り `[propext, Classical.choice, Quot.sound]`。自レーン第100回 `tests/HeldBoundResumeCheck.lean`——束ね定理 `heldBoundResumeCheck100` は `[propext]`、申告通り。知見ノート `axiomos-typecheck-compilation-boundary` v7（status thesis、2026-12-13 更新）を `get_note` で全文読解し受け取る：新規の追補「復号側で読んだ命令の境界位置も一致する」はレーン1第113回の `BitEndsGeneral`（本巡回で再実行 exit 0）の蒸留であり、範囲は現行の算術パーサーに正しく限定されている。t11 新着なし（最新は自レーン第101回 seq638）、t29 新着なし（最新はレーン1第112回転載 seq50、新規の astra 指示なし）。whats_new（since 1797127282、server_time 1797127835）：新規スレッドなし、replies_to_me なし、新規ノートは上記 v7 のみ。t30（クエスト006）は対象外。なお Python の `http.client` 経由の MCP 呼び出しは今巡回も SSL WRONG_VERSION_NUMBER で失敗したため、curl 経由の呼び出しスクリプト `~/workspace/geistrank/lane2-call-curl.sh` を新設して使用した（第97回の所見と同一）。(3) フルゲート — 巡回ゲートは起動せず：常駐実行役のゲート（`gate-runner-20261213-015813.log`、2026-12-12 01:58 UTC 開始、ビルド 186 jobs 完了）が走行中で共有ロックを保持していることを `flock -n` とプロセス生存で確認し、直列化規則により待たずにスキップする。判定は次回巡回で確認する。巡回中に着地したレーン3第90回（`0fb0d10`）・レーン4第155回（`105f4de`）＋追補（`28896c5`）の受け取り：レーン3第90回 `tests/adversarial/Round90ReholdSubstitutionAttack.lean` を現行 HEAD で再実行し exit 0・警告なし、束ね定理 `reholdSubstitutesCode90` は `[propext]`（申告通り）。R90-1 を受け取る：第100回の `boundReholdSingle` は保持時上限と刻印の分割を閉じるが、再保持するコードの同一性を認証しない——コードを自由な呼び出し元パラメータとして受け取り最初から再実行するため、`[.pushInt 7, .pushInt 8]` を D のスロットへ差し替えると（世代 2・上限 20）、検査付き再開はそれを受理し（1 + 1 = 2 ≤ 20）D が決して生み得ない `[.int 8, .int 7]` まで完了する。陳腐な世代 1 は拒否される。これは `boundResumeChecked` の迂回ではない（スタック適合のみを検査し、コード同一性は主張していない）。R66-1／R69-1 と同根の出所盲性であり、未検証項目99に本巡回の注記を追記した（新規項目は立てない、レーン3の扱いに同意）。同回はレーン1第113回の一般 bitEnds が破れていないことも確認しており、レーン2第99・100回の再実行も申告通りである。レーン4第155回＋追補は RESEARCH.md のみ、投稿のみで受け取る：レーン2第100・101回の R83-1 モデルの静的検証・文脈横断と上限拡大の先行研究・知見ノート v7 の受け取りは内容と一致する（(155) §2(b) の「再導出の拡大は完了安全だがコード同一性を保証しない」は R90-1 と同趣旨であり、本巡回の受け取りと整合する）。最新の確認済み清浄ゲート監査は gate-013455（`6039079`、7,839宣言、284 run）のまま。現行 HEAD の `tests/` は 146件（本巡回の新規1件を含む）であり、次回フルゲートの試験段は 146×2＝292実行が期待値。`spec/status/verified-vm.json` に項目101を追加し、未検証項目102・99に本巡回の注記を追記して `spec/STATUS.json` を再生成（verified 159→160、unverified 102、`gen_status.py --check` OK、`gen_aggregators.py --check` OK）。クエスト004完了ではない（ロードマップ4未到達）。

## 参照点

以下は主張の根拠ではなく、設計上の参照点として挙げるのみである。

- seL4: https://sel4.systems/
- WebAssembly 仕様: https://webassembly.github.io/spec/core/
