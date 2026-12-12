import AxiomLang.Entry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Turn

/-! Lane 3 round 63 adversarial: spawn-path weight bypass, a new
    entry point for the R62-2 bypass (executed with Lean 4.36.0;
    base 041aa6a).

    R62-2 showed the artifact path bypass: the 15 instructions
    compiled from `ones21m 7` (weight 23) pass `checkBoot` and
    run under `tick` to 8, while `runClosedWeighted 20` refuses
    the `Raw`. This file shows the SAME weight-23 program
    entering through a second, distinct kernel entry point:
    `spawn`.

    `spawn` (Kernel.lean:749) checks code length against the
    kernel-fixed `maxCode`, capability subset, a fresh pid, and
    the #91 delegate rule -- but nothing about weight. The
    weight gate lives only in `runClosedWeighted` / the
    `Raw`-level entry, and `spawn` never calls it. A parent
    holding `.spawn` can therefore spawn the refused program
    as a child process and the scheduler runs it to completion:

    (A) The cap-20 receiver refuses the `Raw` (restated from
        R62-2, §0).
    (B) `spawn` admits the child carrying the same 15
        instructions (code length 15 ≤ maxCode 65536).
    (C) Two round-robin ticks run the child to completion:
        `finished = [(1, [.int 8]), (0, [])]` (the parent's
        empty code also completes, `(0, [])`) -- the weight-23
        program executes under a cap-20 policy with no weight
        check on this path either.

    This is the R21-3 wiring gap in its third form: `checkBoot`+
    `tick` (R62-2), and now `spawn`+`tick`. Any entry point that
    accepts a `Process` (or bare code) without re-checking the
    `Raw` is a weight-bypass entry. Fixing `checkBoot` alone
    would leave this one open; the weight check has to bind to
    the artifact / the `Process`, or every such entry has to be
    enumerated -- that enumeration is lane 2's to do, not lane
    3's to fix.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

/-- The R21-3 term (as in WeightMixAttack.lean, re-stated so this
    file stands alone): a sum of `n + 1` ones. -/
def ones21m63 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21m63 n) (.litInt 1)

theorem weight_ones21m63 : ∀ n, Raw.weight (ones21m63 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21m63, Raw.weight, ih]; omega

/-- Exact compile output of `ones21m63 7`: the same 15
    instructions as R62-2's `codeSmallCompiled62`. -/
def codeSmallCompiled63 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- §0. (A) The cap-20 receiver refuses the `Raw`: weight 23 > 20.
    The checked path still refuses; the bypass below does not go
    through it. -/
example : checkClosedWeighted 20 .int (ones21m63 7) = none := by
  simp [checkClosedWeighted, weight_ones21m63]
example : runClosedWeighted 20 .int (ones21m63 7) = none := by
  simp [runClosedWeighted, checkClosedWeighted, weight_ones21m63]

/-- The parent: empty code (finishes immediately), holds `.spawn`. -/
def parent63 : Process :=
  { pid := 0, code := [], env := [], stack := [], caps := [.spawn], maxStack := 9 }

/-- The child: the refused weight-23 program as bare code, no caps. -/
def child63 : Process :=
  { pid := 1, code := codeSmallCompiled63, env := [], stack := [], caps := [], maxStack := 9 }

/-- Kernel state with the parent ready; kernel-fixed `maxCode`
    65536 admits the 15-instruction child by length. -/
def stSpawn63 : KernelState :=
  { ready := [parent63], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 2, maxCode := 65536, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- (B) `spawn` admits the child: every `spawn` condition holds
    (parent ready, caps subset, `.spawn` held, fresh pid, stack
    bound, process count, code/env/caps lengths, no delegate). -/
example : (spawn parent63 child63 stSpawn63).isSome = true := by decide

/-- The spawned state has both processes ready, parent first. -/
example : (spawn parent63 child63 stSpawn63).map (fun st => st.ready) =
    some [parent63, child63] := by decide

/-- (C) Two round-robin ticks: the parent finishes at once
    (empty code, `finished` entry `(0, [])`), then the child runs
    its 15 instructions to completion with value 8. No weight
    check fires anywhere on this path. -/
example : (spawn parent63 child63 stSpawn63).map
    (fun st => (runTicks 16 2 st).finished) =
    some [(1, [.int 8]), (0, [])] := by decide

example : (spawn parent63 child63 stSpawn63).map
    (fun st => (runTicks 16 2 st).trapped) = some [] := by decide
