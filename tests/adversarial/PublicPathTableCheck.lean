import AxiomVM.Kernel
import AxiomVM.Restore
import AxiomVM.TickCounted
import AxiomVM.BootSession

/-! Lane 3 round 56 adversarial: independent verification of the
    R48-1 public-path table (executed with Lean 4.36.0; base
    commit e51bc21).

    R56-2 (NEW, executed, verification + specification gap): lane 2's
    R48-1 table (commit f6f71bd, astra seq346 #4, `spec/KERNEL.md`)
    lists 19 public paths. Lane 3 independently verifies it
    (astra #4: "3は #342 の一覧から独立照合"):

    VERIFIED -- the inventory is complete and the pins match at
    HEAD e51bc21. All 19 names below compile (`#check` pins
    existence; the line numbers in the comments were checked by
    `grep` against the current tree and match the table):
    `admitBoot` Kernel.lean:3601, `restoreState` Restore.lean:154,
    `runRestored` Restore.lean:193, `admitRestored`
    Restore.lean:183, `runRestoredSession` Restore.lean:209,
    `tick` :501, `runTicks` :515, `runBudget` :3089,
    `tickCounted` TickCounted.lean:25, `runBudgetCounted`
    TickCounted.lean:49, `spawn` :744, `sendMsg` :1101,
    `recvMsg` :1119, `sendWire` :1988, `dispatch` :3482,
    `grantCap` :2697, `revokeCap` :2412, `grantDelegated` :3386,
    `revokeHeldCap` :3450. A `grep` for `def ... KernelState`
    over all of `src/AxiomVM/` finds no other state-changing
    definition: the remaining matches are read-only
    (`totalProcesses`, `measure`, `tickUsed`) or predicates
    (`WellFormed`, `WireFormed`, `CapsBounded`, `PidDisjoint`,
    `BootWellFormed`, `holdsEffect`) or pure checks
    (`checkBoot`, `restoreCheck`, `restoreCheckBase`). The
    `PublicCall` surface is exactly the 4 constructors below,
    and `Instr` (VM.lean:57-67) has no spawn / send / recv
    instruction, so the table's "guest cannot directly call
    kernel ops" holds inside the Lean model.

    RE-VERIFIED at 21 rows (lane 3 round 60, HEAD 62f192f):
    lane 2 round 59 (9d4fa7e) extended the table to 21 rows with
    `bootSession` (BootSession.lean:95, wraps without executing)
    and `runBootSession` (BootSession.lean:132, executes via
    `runRestored`, gated by the `BootSession` type). Both pins
    below compile, and the re-run `grep` over `src/AxiomVM/`
    finds no other new state-changing definition: the only new
    entries are the two above plus the value `bootCfg`
    (BootSession.lean:81, no state change). The 19 old pins
    still compile unchanged. Classification (lane 2's, accepted
    as inventory): guest-routed 0 / internal-only 18 / unwired
    3; the two new rows are internal-only.

    GAP (NEW, executed) -- the "ゲスト到達" column is an
    assertion about intended host behaviour, not an enforced
    property. The `PublicCall` argument of `dispatch` is an
    ordinary inductive value with public constructors: any host
    code can fabricate `.sendWire 1 0 (.nat 5)` from literals
    without any guest instruction existing, and `dispatch`
    executes it -- the witness below re-runs the R53-1 pattern
    on the copied refused state. The table itself concedes the
    decisive point: the guest→host call path (syscall / entry)
    "そのものは本リポジトリでは未モデル化". Until that path is
    modelled (R21-3 connection prototype, astra #7), the column's
    "不可" verdicts are conditional on an entry layer that does
    not exist yet, and a future entry layer that builds
    `PublicCall` values from guest bytes would make every
    "間接可" row directly guest-reachable. The table is a correct
    inventory of the Lean surface; it is not a proof of the
    guest-reachability column.

    The refused state below is copied from
    `tests/adversarial/DispatchBypassAttack.lean` (`stBadCap`).
    No `src/` / `proofs/` / `spec/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel

-- Existence pins: all 21 table entries (compilation fails if a
-- name is renamed or removed). Line numbers verified by grep at
-- HEAD e51bc21; see the header.
#check @admitBoot
#check @restoreState
#check @runRestored
#check @admitRestored
#check @runRestoredSession
#check @tick
#check @runTicks
#check @runBudget
#check @tickCounted
#check @runBudgetCounted
#check @spawn
#check @sendMsg
#check @recvMsg
#check @sendWire
#check @dispatch
#check @grantCap
#check @revokeCap
#check @grantDelegated
#check @revokeHeldCap
-- Round 60: the two rows lane 2 added in 9d4fa7e (21-row table).
#check @bootSession
#check @runBootSession

/-- The `PublicCall` surface is exactly 4 constructors
    (`Kernel.lean:3472-3477`): sendWire / recv / grant / revoke. -/
example (c : PublicCall) :
    (∃ pid chan v, c = .sendWire pid chan v) ∨
    (∃ pid chan, c = .recv pid chan) ∨
    (∃ src dst cap, c = .grant src dst cap) ∨
    (∃ pid cap, c = .revoke pid cap) := by
  cases c with
  | sendWire pid chan v => exact Or.inl ⟨pid, chan, v, rfl⟩
  | recv pid chan => exact Or.inr (Or.inl ⟨pid, chan, rfl⟩)
  | grant src dst cap => exact Or.inr (Or.inr (Or.inl ⟨src, dst, cap, rfl⟩))
  | revoke pid cap => exact Or.inr (Or.inr (Or.inr ⟨pid, cap, rfl⟩))

/-- Refused state, copied from `DispatchBypassAttack.lean`
    (`stBadCap`): capacity 2 against trusted boot `⟨1, 2⟩`. -/
def stBadCap56b : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

/-- GAP: a `PublicCall` fabricated from literals -- no guest
    instruction, no guest input anywhere -- drives `dispatch`
    on the refused state: the wire send lands in the mailbox. -/
example : (dispatch stBadCap56b (.sendWire 1 0 (.nat 5))).map
    (fun st' => queueOf st'.boxes 0) = some [.nat 5] := by decide

/-- Same fabrication, different call: revoke strips the cap. -/
example : (dispatch stBadCap56b (.revoke 1 (.send 0))).map
    (fun st' => st'.ready.map fun p => (p.pid, p.caps))
    = some [(1, []), (2, [.send 1])] := by decide
