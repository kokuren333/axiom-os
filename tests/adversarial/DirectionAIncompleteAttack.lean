import AxiomVM.Restore

/-! Lane 3 round 53 adversarial: direction (a) as specified does not
    close R52-1 (executed with Lean 4.36.0; base commit 701cb5f).

    R53-1 (NEW, executed, design gap, no theorem broken): lane 2
    seq333 proposes direction (a) for R52-1 -- the scheduler entries
    take only `RestoredState`, and `tick` / `runBudget` become
    internal engine functions removed from the public entry. As
    specified, (a) names only `tick` / `runBudget` and therefore
    does NOT close the bypass demonstrated in R52-1. The bypass is
    not specific to those two functions: the raw-`KernelState`
    entry surface is much wider, and it includes the public-call
    entry itself.

    Inventory (all public, all taking a raw `KernelState`,
    `src/AxiomVM/Kernel.lean` unless noted; constructor of
    `KernelState` is public, `Kernel.lean:230`):
    `tick` :501, `runTicks` :515, `runBudget` :3089,
    `tickCounted` (`TickCounted.lean:25`),
    `runBudgetCounted` (`TickCounted.lean:49`),
    `spawn` :744, `sendMsg` :1101, `recvMsg` :1119,
    `sendWire` :1988, `grantCap` :2697, `revokeCap` :2412,
    `grantDelegated` :3386, `revokeHeldCap` :3450,
    `dispatch` :3482, `admitBoot` :3601, plus the gated
    `restoreCheck` / `restoreState` (`Restore.lean:71` / `:153`).

    Executable witnesses below, on the same refused states as
    R52-1 (`stBadCap53`: capacity 2 against trusted boot config
    `⟨1, 2⟩`; `stDupHist53`: duplicate pid in finished history;
    both refused by `restoreState`):

    (1) `dispatch` -- itself a scheduler entry taking a raw
    `KernelState` -- drives the refused state: a public wire send
    queues a value in the refused state's mailbox, and a public
    revoke strips a capability from the refused state's process.
    `dispatch` routes to `sendWire` / `recvMsg` /
    `grantDelegated` / `revokeHeldCap`, so internalising only
    `tick` / `runBudget` leaves the whole public-call layer open.
    (2) `admitBoot` -- a second, independent admission entry --
    ADMITS the very state the restore entry refuses, because
    `checkBoot` is boot-config-independent (R52-1 already proved
    `checkBoot stBadCap = true`). So even "admission" is not
    unique to the restore entry: two public entries disagree
    about the same state, and the permissive one is reachable
    with no checked type at all.

    Consequence for the design judgment: for (a) to close R52-1
    it must be re-specified as "every state-mutating public entry
    takes `RestoredState` (or an equivalent checked token)", with
    the full inventory above as its scope -- `dispatch`,
    `spawn`, `sendMsg`, `recvMsg`, `sendWire`, `grantCap`,
    `revokeCap`, `grantDelegated`, `revokeHeldCap`, `admitBoot`,
    `tickCounted`, `runBudgetCounted`, `runTicks` included -- not
    just `tick` / `runBudget`. That is a strictly larger redesign
    than seq333's wording (every proof and test that drives a
    raw `KernelState` through those entries must change), and it
    is a trust-boundary change requiring Ren's approval; lane 3
    does not implement it. Until such a re-specification is
    approved, R52-1 stays open and direction (a) as written must
    not be recorded as closing it. The admission theorems
    (`restoreState_some`, `restored_runBudget`,
    `dispatch_wireFormed`, `admitBoot_some`) are unaffected: they
    speak about admitted / wire-formed states only.
    -/

open AxiomVM AxiomVM.Kernel

/-- Refused state, mode 1: capacity 2 against trusted boot config
    `⟨1, 2⟩` (same shape as `stBadCap` in `DispatchBypassAttack.lean`). -/
def stBadCap53 : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

/-- Refused state, mode 2: duplicate pid in the finished history. -/
def stDupHist53 : KernelState :=
  { ready := [{ pid := 3, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 }],
    finished := [(1, [.nat 0]), (1, [.nat 0])], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- The restore entry refuses both states (same as R52-1).
example : restoreCheck ⟨1, 2⟩ stBadCap53 = false := by decide
example : (restoreState ⟨1, 2⟩ stBadCap53).isNone = true := by decide
example : restoreCheck ⟨1, 2⟩ stDupHist53 = false := by decide
example : (restoreState ⟨1, 2⟩ stDupHist53).isNone = true := by decide

-- Witness 1a: `dispatch` (public entry, raw `KernelState`) drives
-- the refused state -- a wire send queues a value in its mailbox.
example : (dispatch stBadCap53 (.sendWire 1 0 (.nat 5))).map
    (fun st' => queueOf st'.boxes 0) = some [.nat 5] := by decide

-- Witness 1b: `dispatch` revoke strips a capability from the
-- refused state's process.
example : (dispatch stBadCap53 (.revoke 1 (.send 0))).map
    (fun st' => st'.ready.map fun p => (p.pid, p.caps))
    = some [(1, []), (2, [.send 1])] := by decide

-- Witness 1c: the duplicate-history state also dispatches.
example : (dispatch stDupHist53 (.sendWire 3 0 (.nat 9))).map
    (fun st' => queueOf st'.boxes 0) = some [.nat 9] := by decide

-- Witness 2: `admitBoot` admits the very state the restore entry
-- refuses -- two public entries disagree about the same state.
-- (`decide` cannot be used here: equality on `KernelState` is not
-- `Decidable`; the admission is discharged through `checkBoot`.)
example : admitBoot stBadCap53 = some stBadCap53 := by
  have h : checkBoot stBadCap53 = true := by decide
  simp [admitBoot, h]
example : admitBoot stDupHist53 = some stDupHist53 := by
  have h : checkBoot stDupHist53 = true := by decide
  simp [admitBoot, h]
