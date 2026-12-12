import AxiomVM.Kernel
import AxiomVM.BootSession
import AxiomVM.Restore
import AxiomVM.Encoding
import AxiomProofs.RestoreLimits

/-! Lane 2 round 61: the same-session connection test for #6/#7
    (astra t11 seq397/398; Ren seq370 #6/#7 conditionally adopted;
    thread 11 seq 405 dot post 630).

    Scope, fixed in this file (seq398 "same session"):
    * weight limits 22/23 are separate fixed conditions — dot seq405
      already pinned that host-side control (`PositiveWeightPivot`),
      so this file does NOT re-run the weight boundary;
    * one session means: the accepted-side configuration is fixed
      once (`bootCfg = ⟨1, 2⟩`, `BootSession.lean`) and is never
      rewritten mid-session; a state checked under another config
      cannot form a session (`bootSession = none`, concrete instance
      of `no_bootSession_of_cfg_ne`);
    * inside that one fixed session, the correct (compiled) code and
      the same-output hand-built swap are compared: both are
      admitted (`restoreCheck` + `WithinLimits` hold for both), yet
      only the compiled code finishes — the hand-built code traps
      with `.stackOverflow` at the 3rd instruction under maxStack 2.
      The separation is a runtime stack bound, not an admission
      verdict.

    Second part: the `sendMsg` counterexample, pinned in Lean
    (round 60 classification, astra seq397 §2). `sendMsg` does not
    check packability, so from a `restoreCheck`-true state it can
    enqueue `.nat (2 ^ 64)` and break `restoreCheck` of the
    successor. `sendWire` refuses the same value. The positive side
    is proved in general this round:
    `sendMsg_preserves_restoreCheck_of_packable`
    (`src/AxiomVM/Restore.lean`, premise `(packValue v).isSome`),
    and applied to the concrete base state below. The remaining
    unproved save-lemmas are the other 8 operations' general
    preservation theorems (classification only, round 60).

    All pins are `decide` over concrete states (Lean 4.36.0).
    No verifier or trust-boundary change. No new axiom:
    `#print axioms` for the theorem below is `[propext,
    Classical.choice, Quot.sound]` (checked in this round; all
    three are in the gate allowlist).
    -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.RestoreLimits

/-- Exact compile output of the gate-1000 inspection of `ones21 7`
    (copied from `tests/R21GateTable.lean` via
    `tests/adversarial/SameOutputSwapAttack.lean`; lane 1 owns the
    original, lane 3 owns the copy — this file copies, never edits). -/
def codeCompiled61 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- Hand-built code: 8 pushes, then 7 adds. -/
def codeHand61 : List AxiomVM.Instr :=
  List.replicate 8 (AxiomVM.Instr.pushInt 1) ++ List.replicate 7 AxiomVM.Instr.add

/-- The one fixed session state: compiled code, `maxStack := 2`,
    `maxCode := 15`, limits matching the boot-fixed `bootCfg`
    (`capacity 1`, `maxChannels 2`). -/
def stSessionCompiled : KernelState :=
  { ready := [{ pid := 1, code := codeCompiled61, env := [], stack := [], caps := [],
                maxStack := 2 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := 15, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- The same session, same config, hand-built swap code. -/
def stSessionHand : KernelState :=
  { ready := [{ pid := 1, code := codeHand61, env := [], stack := [], caps := [],
                maxStack := 2 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := 15, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- Same instruction count (15) and same bit length (84 bit). -/
example : codeCompiled61.length = codeHand61.length := rfl
example : (encodeCode codeCompiled61).length = 84 := by decide
example : (encodeCode codeHand61).length = 84 := by decide
example : encodeCode codeCompiled61 ≠ encodeCode codeHand61 := by decide

/-- Admission, fixed session: both code shapes pass every
    admission condition at once. -/
example : checkBoot stSessionCompiled = true := by decide
example : checkBoot stSessionHand = true := by decide
example : WithinLimits stSessionCompiled := by decide
example : WithinLimits stSessionHand := by decide
example : restoreCheck bootCfg stSessionCompiled = true := by decide
example : restoreCheck bootCfg stSessionHand = true := by decide

/-- The boot-fixed session constructor admits the compiled state:
    no per-call `BootConfig` argument is supplied anywhere. -/
example : (bootSession stSessionCompiled).isSome = true := by decide
example : (bootSession stSessionHand).isSome = true := by decide

/-- Inside the one fixed session, the compiled code finishes at 8
    while the same-output swap traps: the bound that separates
    them is the runtime stack bound, and it is the same bound for
    both. -/
example : (tick 16 stSessionCompiled).finished = [(1, [.int 8])] := by decide
example : (tick 16 stSessionCompiled).trapped = [] := by decide
example : (tick 16 stSessionHand).finished = [] := by decide
example : (tick 16 stSessionHand).trapped = [(1, .stackOverflow)] := by decide

/-- Cross-config evidence cannot form a session: the same process
    state with `capacity := 2` (≠ bootCfg's 1) is refused, with no
    per-call argument to substitute. -/
def stSessionWrongCfg : KernelState :=
  { stSessionCompiled with capacity := 2 }

example : restoreCheck bootCfg stSessionWrongCfg = false := by decide
example : bootSession stSessionWrongCfg = none := by decide

/-! ## The `sendMsg` counterexample (round 60 classification, Lean pin)

    A minimal `restoreCheck`-true state: one process holding
    `Cap.send 0`, empty boxes, limits matching `bootCfg`. -/

/-- Base state for the `sendMsg` pins. -/
def stSendBase : KernelState :=
  { ready := [{ pid := 1, code := [], env := [], stack := [], caps := [Cap.send 0],
                maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 1 }

example : checkBoot stSendBase = true := by decide
example : restoreCheck bootCfg stSendBase = true := by decide

/-- `.nat (2 ^ 64)` does not pack: it is outside the 64-bit range. -/
example : (packValue (.nat (2 ^ 64))).isSome = false := by decide
example : packValue (.nat (2 ^ 64)) = none := by decide

/-- Yet `sendMsg` accepts it: send right and queue room exist, and
    packability is not among `sendMsg`'s guards. -/
example : (sendMsg stSendBase 1 0 (.nat (2 ^ 64))).isSome = true := by decide

/-- The counterexample, as a theorem: from a `restoreCheck`-true
    state, `sendMsg` of an unpackable value succeeds, and the
    successor state fails `restoreCheck` (the queue now holds an
    unpackable value). Unconditional preservation of `restoreCheck`
    by `sendMsg` therefore fails. Stated with `isSome` / `map` so
    that no `DecidableEq KernelState` is needed. -/
theorem sendMsg_breaks_restoreCheck :
    restoreCheck bootCfg stSendBase = true ∧
    (sendMsg stSendBase 1 0 (.nat (2 ^ 64))).isSome = true ∧
    (sendMsg stSendBase 1 0 (.nat (2 ^ 64))).map (restoreCheck bootCfg)
      = some false := by
  refine ⟨by decide, by decide, by decide⟩

/-- Contrast, same value through the wire gate: `sendWire` refuses
    outright, so no successor state exists to break the check. -/
example : sendWire stSendBase 1 0 (.nat (2 ^ 64)) = none := by decide

/-- Positive side, concrete instance: a packable value keeps
    `restoreCheck` true after `sendMsg`. The dividing premise is
    exactly `(packValue v).isSome`. -/
example : (sendMsg stSendBase 1 0 (.nat 7)).map (restoreCheck bootCfg)
    = some true := by decide

/-- The same positive side, through the general theorem proved
    this round in `src/AxiomVM/Restore.lean`. -/
example : ∀ st', sendMsg stSendBase 1 0 (.nat 7) = some st' →
    restoreCheck bootCfg st' = true :=
  fun _ h => sendMsg_preserves_restoreCheck_of_packable (by decide) (by decide) h

#print axioms sendMsg_breaks_restoreCheck
