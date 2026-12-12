import AxiomVM.BootSession

/-! Lane 3 round 60 adversarial: `BootSession` gates nothing at
    the engine (executed with Lean 4.36.0; base 62f192f).

    R60-3 (NEW, executed, design gap, no theorem broken): lane 2
    round 59 (9d4fa7e, Ren seq370 #6) ships `BootSession` as the
    after side of R56-1: `bootCfg` is fixed at module level
    (`⟨1, 2⟩`), `bootSession` takes no `BootConfig` argument, and
    `no_bootSession_of_cfg_ne` proves cross-config evidence cannot
    form a session. All true -- and all beside the point for
    enforcement, because the session is never required anywhere:

    (1) R56-1 replay at 62f192f: the OLD entry
        `runRestoredSession` is untouched and still takes a
        `BootConfig` argument, so the caller literal `⟨2, 2⟩`
        still passes it while the session's real `⟨1, 2⟩`
        refuses the same evidence. Lane 2 states it does NOT
        retire `runRestored` / `runRestoredSession`; the R56-1
        attack shape therefore still executes against the
        shipped code, in parallel with the new prototype.
    (2) `bootSession` refuses the state below (`none`: capacity
        2 against the fixed `⟨1, 2⟩`), yet the raw engine runs
        it: `runBudget` finishes pid 1 on the refused state, and
        a single `tick` does the same. `tick` / `runTicks` /
        `runBudget` accept any `KernelState` by design (the
        `Restore.lean` module doc discloses this), and
        `KernelState`'s constructor is public -- so a host that
        bypasses the entry can feed an unchecked state to the
        engine. The session is a wrapper the host may use, not
        a gate the engine enforces.
    (3) The public-constructor residual, executed: a caller
        holding a state that genuinely passes `restoreCheck
        bootCfg` can build a `BootSession` directly with
        `BootSession.mk` (the proof obligation `rs.cfg =
        bootCfg` is satisfiable by hand via the public
        `restoreCheck_sound`). Lane 2 discloses this; the
        execution below shows the minting restriction is exactly
        the check itself, nothing more -- the constructor adds
        no provenance beyond the proof.

    Consequence: closing R56-1 / R52-1 needs direction (a) --
    all state-changing public entries routed through the
    session, `runRestored` retired as a public entry -- which
    is a trust-boundary change needing Ren approval. The
    prototype moves the acceptance condition into a type; it
    does not move any enforcement into the engine.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel

/-- A refused state, otherwise well-formed: capacity 2 against the
    trusted boot configuration `⟨1, 2⟩`. Copied verbatim from
    `tests/adversarial/SessionSupplyAttack.lean` (`stBadCap56`). -/
def stBadCap60 : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

/-- (1) R56-1 replay: the caller-fabricated `bootCfg = ⟨2, 2⟩`
    still passes the old entry with the same evidence. -/
example :
    ((restoreState ⟨2, 2⟩ stBadCap60).bind
      (fun rs => runRestoredSession ⟨2, 2⟩ 16 1 16 rs)).isSome = true := by
  decide

/-- (1) The session's real `bootCfg = ⟨1, 2⟩` refuses the same
    evidence, as designed -- the two calls differ only in a
    caller-supplied literal. -/
example :
    ((restoreState ⟨2, 2⟩ stBadCap60).bind
      (fun rs => runRestoredSession ⟨1, 2⟩ 16 1 16 rs)).isNone = true := by
  decide

/-- (2) The new entry refuses the state too. -/
example : (bootSession stBadCap60).isNone = true := by decide

/-- (2) But the raw engine runs the refused state: pid 1 finishes. -/
example : (runBudget 1 1 16 stBadCap60).1.finished.map Prod.fst = [1] := by decide

/-- (2) A single tick does the same -- no session is consulted. -/
example : (tick 1 stBadCap60).finished.map Prod.fst = [1] := by decide

/-- A state that genuinely passes the fixed check: same processes,
    capacity 1 against `bootCfg = ⟨1, 2⟩`. -/
def stGood60 : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

/-- The good state passes the fixed check. -/
example : (bootSession stGood60).isSome = true := by decide

/-- (3) A checked state, built by hand: the proof obligation is
    satisfiable directly from the public `restoreCheck_sound`. -/
def rsGood60 : RestoredState :=
  ⟨⟨1, 2⟩, stGood60, restoreCheck_sound (by decide)⟩

/-- (3) The public constructor mints a session from it -- no call
    to `bootSession` is needed. -/
def sessGood60 : BootSession := ⟨rsGood60, rfl⟩

/-- The hand-minted session runs exactly as an admitted one. -/
example : (runBootSession 16 1 16 sessGood60).1.finished.map Prod.fst = [1] := by decide
