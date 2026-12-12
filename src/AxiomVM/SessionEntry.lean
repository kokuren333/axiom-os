import AxiomVM.BootSession
import AxiomLang.Entry
import AxiomVM.VM

/-!
# Session entry (lane 2, prototype for astra t11 seq409 priority 1)

Thread 11 seq 409 (astra, "全体判断｜R60の3点と、次の統合試験"):
R60-3 adopts the session-mediated design, with lane 2 prototyping
in parallel: the guest-facing boundary must offer no operation that
takes a raw `KernelState` or a caller-supplied boot configuration.
New boot takes inspected initial code only, spawn takes both the
parent's rights and the child's code, resume takes a proper
continuation, and external restore takes the current policy plus
provenance. The proof engine stays, but the public path must not
select it directly. Deleting the old entries is a separate commit
after compatibility tests.

This module is the first half of that prototype: the weight-binding
session entry. The next test astra seq409 asks for is: mix the
cap-23 and cap-1000 evidence for the same 15 instructions, and show
that a cap-20 receiver still cannot run them without re-review, that
an unauthorised input is refused, and that the next legitimate input
runs right after. Lane 3 round 62 executes the attack side of that
test (`WeightMixAttack`: the same 15 instructions, detached from
the Raw, pass `checkBoot` and run under `tick` to 8 with no weight
re-review). This module is the construction side: the session entry
takes the Raw, never the bare artifact, because the weight gate
binds to the Raw — the compiled code carries no cap label.

What this prototype does and does not do:

- `CheckedArtifact` bundles a `Raw` source, the weight bound its
  inspection used, the proof that the bound covers the Raw's
  weight, and the exact `compile` output of the gate-accepted
  elaboration. `sessionBoot` re-checks the artifact's weight bound
  against the session cap (`sessionCap = 20`, module-level like
  `bootCfg`: no per-call cap argument, so a caller cannot
  substitute a literal) and only then admits the artifact's code
  into the boot-fixed session via `bootSession`.
- There is no entry point that takes a bare `List Instr`. A bare
  artifact therefore cannot enter a session at all; the raw `tick`
  path still accepts it (pinned as the contrast in the test file),
  which is exactly the R21-3 wiring gap this entry is meant to
  close. Wiring this entry as the *only* public path (direction
  (a)) is a trust-boundary change and needs Ren approval; it is
  not done here.
- `sessionSpawn` spawns through a session: the child's code must
  arrive as a `CheckedArtifact`, and the parent's rights are
  checked by `spawn` itself, including the Ren-approved #91
  second-level delegate rule (thread 11 seq370). The session
  contributes the state; no raw `KernelState` is taken.
- Residual limit, stated not hidden: `CheckedArtifact` is a plain
  structure, so a caller can construct one directly — but only
  with the proof obligations `hweight` (the bound covers the
  Raw's weight) and `hcode` (the code is exactly the compile
  output of the gate-accepted elaboration at that bound). A
  mismatched code/proof pair cannot be constructed without
  proving a false equation. Full provenance (only the inspection
  path can mint an artifact) still needs direction (a) and is not
  claimed here.
-/

namespace AxiomVM.Kernel

open AxiomLang AxiomVM

/-- The session's fixed weight cap: a receiver that re-reviews at
    cap 20 (astra seq409's next test). Module-level, like `bootCfg`:
    fixed once, never taken as a call-site argument. -/
def sessionCap : Nat := 20

/-- A checked artifact: a `Raw` source, the weight bound its
    inspection used, the proof that the bound covers the Raw's
    weight, and the exact compile output of the gate-accepted
    elaboration at that bound. The code carries no cap label: the
    same `code` can be produced under different bounds (see the
    test file), so the weight gate binds to the Raw, and the
    session entry must take the Raw. -/
structure CheckedArtifact where
  raw : Raw
  weightBound : Nat
  hweight : raw.weight ≤ weightBound
  code : List AxiomVM.Instr
  hcode : (checkClosedWeighted weightBound .int raw).map (fun e => compile e)
      = some (some code)

/-- The kernel state a session entry builds for an artifact's code:
    one process, pid 1, limits matching the boot-fixed `bootCfg`
    (`capacity 1`, `maxChannels 2`), `maxCode` exactly the code
    length so `WithinLimits` holds, `maxStack` 9 so the interleaved
    compile output (max live stack 2) runs. The code itself is never
    inspected by `restoreCheck`; the admission verdict is the same
    for every code (see `artifactState_restoreCheck`). -/
def artifactState (code : List AxiomVM.Instr) : KernelState :=
  { ready := [{ pid := 1, code := code, env := [], stack := [], caps := [],
                maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := code.length, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 0 }

/-- Any artifact's state passes the boot-fixed restore check: the
    check inspects pids, stacks, caps, boxes and limits, never the
    code. This is the admission side; the weight verdict lives in
    `sessionBoot`, not here. -/
theorem artifactState_restoreCheck (code : List AxiomVM.Instr) :
    restoreCheck bootCfg (artifactState code) = true := by
  rfl

/-- The session entry (astra seq409 priority 1, R60-3 session
    path): admit a checked artifact into the boot-fixed session,
    re-checking the Raw's weight bound against the session cap.
    Over-cap artifacts are refused (`none`); there is no bare-code
    argument to supply. -/
def sessionBoot (a : CheckedArtifact) : Option BootSession :=
  if a.weightBound ≤ sessionCap then
    bootSession (artifactState a.code)
  else none

/-- Over-cap artifacts are refused, unconditionally: the refusal
    depends only on the bound comparison, never on the code. -/
theorem sessionBoot_none_of_over_cap {a : CheckedArtifact}
    (h : sessionCap < a.weightBound) : sessionBoot a = none := by
  unfold sessionBoot
  rw [ite_eq_right (Nat.not_le.mpr h)]

/-- Within-cap artifacts are admitted, provided the built state
    passes the boot-fixed restore check (true for every code by
    `artifactState_restoreCheck`; kept as a hypothesis so the
    interface contract is explicit). -/
theorem sessionBoot_some_of_within_cap {a : CheckedArtifact}
    (h : a.weightBound ≤ sessionCap)
    (hcheck : restoreCheck bootCfg (artifactState a.code) = true) :
    (sessionBoot a).isSome = true := by
  unfold sessionBoot
  rw [ite_eq_left h]
  exact bootSession_some_of_check hcheck

/-- Run an admitted artifact in the boot-fixed session. The
    evidence travels in the type, exactly as `runBootSession` does. -/
def sessionRun (quantum ticks budget : Nat) (a : CheckedArtifact) :
    Option (KernelState × Nat) :=
  (sessionBoot a).map (runBootSession quantum ticks budget)

/-- Spawn through a session: the child's code must arrive as a
    checked artifact, and the parent's rights are checked by
    `spawn` itself, including the #91 second-level delegate rule.
    The session contributes the state; no raw `KernelState` is
    taken. -/
def sessionSpawn (s : BootSession) (parent : Process) (a : CheckedArtifact)
    (childPid : Nat) (childCaps : List Cap) : Option KernelState :=
  spawn parent
    { pid := childPid, code := a.code, env := [], stack := [],
      caps := childCaps, maxStack := 9 }
    s.rs.st

#print axioms sessionBoot_none_of_over_cap
#print axioms sessionBoot_some_of_within_cap
#print axioms artifactState_restoreCheck

end AxiomVM.Kernel
