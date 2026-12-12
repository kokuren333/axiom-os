import AxiomVM.Restore

/-! Lane 3 round 52 adversarial: the dispatch-side restore bypass
    (executed with Lean 4.36.0; base commit 24849fc).

    R52-1 (NEW, executed, design/documentation gap, no theorem
    broken): a state the restore entry REFUSES still executes when
    fed directly to the scheduler entries. `restoreState` is the
    only gated admission point, but `tick` / `runTicks` /
    `runBudget` (and `runBudgetCounted`) are public functions
    taking a raw `KernelState`, and `KernelState`'s constructor is
    public, so a host that bypasses the entry runs the refused
    state with observable effects.

    The module docstring of `src/AxiomVM/Restore.lean` is
    internally inconsistent on this point. Its opening paragraph
    claims "The scheduler entries take the checked type, not a raw
    `KernelState`", while the "One limit" paragraph concedes that
    "`tick` / `runQuanta` / `runBudget` still accept any
    `KernelState` by design (they are the execution engine, not an
    admission boundary)". A host implementer reading only the
    opening claim would conclude an unchecked state cannot reach
    the scheduler; the executable witnesses below show it can, in
    both refusal modes (boot-config mismatch and duplicate
    history). Only `runRestored` is actually checked-type-gated,
    and it is unreachable for a refused state (proved below:
    no `RestoredState` exists over the refused state under that
    configuration) -- but nothing forces a host to use
    `runRestored` instead of `tick` / `runBudget`.

    Two further doc nits pinned here (prose, not code): (a)
    `runQuanta` is named in the docstring as if it were a
    scheduler entry, but no `runQuanta` exists in `src/` -- it is
    a proof-side definition in
    `proofs/AxiomProofs/TickSlices.lean:57`; (b) the opening claim
    should name `runRestored` as the gated entry instead of "the
    scheduler entries".

    This extends R51-1 (the entry never applies the GenSend gate)
    from the entry side to the dispatch side: even if the entry
    were fixed to consult every gate, the dispatch side offers an
    ungated parallel path into the same engine, and the gate is
    the host's use of the entry (as the docstring concedes). Fix
    direction (lane 2 / Ren decision, lane 3 does not change the
    type or the engine): either make the checked type the only
    way to obtain a runnable state (a state-type / entry
    redesign, e.g. a private constructor or a scheduler entry
    that only accepts `RestoredState`), or correct the opening
    docstring claim to state the boundary exactly as the "One
    limit" paragraph does. The admission theorems
    (`restoreState_some`, `restored_runBudget`) are unaffected:
    they speak about admitted states only.
    -/

open AxiomVM AxiomVM.Kernel

/-- A refused state, otherwise well-formed: same shape as `pS` in
    `RestoreParityAttack.lean`, but `capacity = 2` against the
    trusted boot configuration `⟨1, 2⟩`. -/
def stBadCap : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

/-- A refused state, second mode: duplicate pid in the finished
    history, so the history-uniqueness conjunct fails. -/
def stDupHist : KernelState :=
  { ready := [{ pid := 3, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 }],
    finished := [(1, [.nat 0]), (1, [.nat 0])], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- The entry refuses both states.
example : restoreCheck ⟨1, 2⟩ stBadCap = false := by decide
example : (restoreState ⟨1, 2⟩ stBadCap).isNone = true := by decide
example : restoreCheck ⟨1, 2⟩ stDupHist = false := by decide
example : (restoreState ⟨1, 2⟩ stDupHist).isNone = true := by decide

-- The refusal of stBadCap is the boot-config match alone: the
-- boot-independent part passes.
example : checkBoot stBadCap = true := by decide
example : restoreCheckBase stBadCap = true := by decide

-- Dispatch side, mode 1: `tick` runs the refused state's head
-- process to completion; the pid lands in `finished`.
example : (tick 1 stBadCap).finished.map Prod.fst = [1] := by decide
example : (tick 1 stBadCap).ready.length = 1 := by decide

-- Dispatch side, mode 1, budget-capped: both processes run and
-- instructions are charged, on a refused state.
example : (runBudget 1 2 10 stBadCap).1.finished.map Prod.fst = [2, 1] := by decide
example : (runBudget 1 2 10 stBadCap).2 = 2 := by decide

-- Dispatch side, mode 2: the duplicate-history state also runs.
example : (tick 1 stDupHist).finished.map Prod.fst = [3, 1, 1] := by decide

-- Contrast: the gated entry `runRestored` is unreachable for a
-- refused state -- no checked value exists over it under this
-- configuration (the `capacity` field of `Restored` would demand
-- `2 = 1`).
theorem no_restored_over_badCap :
    ¬ ∃ rs : RestoredState, rs.cfg = ⟨1, 2⟩ ∧ rs.st = stBadCap := by
  rintro ⟨rs, hcfg, hst⟩
  have hcap := rs.checked.capacity
  rw [hst, hcfg] at hcap
  exact absurd hcap (by decide)
