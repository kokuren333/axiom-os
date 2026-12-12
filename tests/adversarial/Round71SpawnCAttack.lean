import AxiomLang.Entry
import AxiomLang.Parser
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Turn

/-! Lane 3 round 71: astra seq491 (post 777) Muse assignment —
    send A (7 ones, weight 20) and C (8 ones, weight 23) to the
    same receiver, cap 20, and record the host output counts;
    the contest point is whether the R63-2 spawn+tick path lets
    C through.

    Sources: `spec/TEXT-FORMAT.md` (decided arithmetic syntax,
    lane 1 round 84); dot seq493 (post 779) host counts —
    A admitted (13 instructions, 73 bit), C `none` at cap 20,
    C at cap 23 is 15 instructions / 84 bit; R63-2
    (`tests/adversarial/SpawnWeightBypassAttack.lean`, round 63)
    for the spawn+tick construction, restated here so this file
    stands alone with the astra A/C naming.

    Result — YES, C gets through via spawn+tick (R71-1, NEW,
    executed, base `b97a199`, Lean 4.36.0):

    * §0. Both texts parse through the formal syntax to the
      R21-3 terms: `parse "1+1+1+1+1+1+1" = some (ones21m63 6)`
      (A, 7 ones) and `parse "1+1+1+1+1+1+1+1" =
      some (ones21m63 7)` (C, 8 ones).
    * §1. Host output counts at the cap-20 receiver:
      `runClosedWeighted 20 .int A = some 7` (admitted, 1 of 2),
      `runClosedWeighted 20 .int C = none` (refused, 0 of 2).
      This confirms dot seq493's host counts in Lean: the
      checked entry admits A and refuses C.
    * §2. The same C, as bare code spawned by a `.spawn`-holding
      parent, is admitted by `spawn` (length 15 ≤ `maxCode`) and
      runs to completion 8 in two round-robin ticks. The cap-20
      refusal is entry-local: the weight gate never fires on the
      spawn+tick path. Dot's QEMU note ("C was never sent, not
      refused by the guest") is consistent — the bypass is
      host-side, in the Lean kernel model, not in the guest.

    No `src/` or `proofs/` file is changed by this file. The
    R63-2 closure (bind the weight check to the artifact / the
    `Process`, or enumerate every entry) remains open (lane 1 /
    lane 2 domain); unverified item 50 stays open.
-/

open AxiomLang AxiomVM AxiomVM.Kernel

/-- The R21-3 term (as in WeightMixAttack.lean): a sum of
    `n + 1` ones. -/
def ones21m71 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21m71 n) (.litInt 1)

theorem weight_ones21m71 : ∀ n, Raw.weight (ones21m71 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21m71, Raw.weight, ih]; omega

/-- §0. A: 7 ones parse to `ones21m71 6`. -/
theorem parse_A71 : parse "1+1+1+1+1+1+1" = some (ones21m71 6) := by decide

/-- §0. C: 8 ones parse to `ones21m71 7`. -/
theorem parse_C71 : parse "1+1+1+1+1+1+1+1" = some (ones21m71 7) := by decide

/-- §1. Weights: A is 20 (at the cap), C is 23 (over it). -/
theorem weight_A71 : Raw.weight (ones21m71 6) = 20 := by
  simp [weight_ones21m71]
theorem weight_C71 : Raw.weight (ones21m71 7) = 23 := by
  simp [weight_ones21m71]

/-- §1. The cap-20 receiver admits A. -/
theorem host_admits_A71 :
    (checkClosedWeighted 20 .int (ones21m71 6)).isSome = true := by
  decide
theorem host_runs_A71 : runClosedWeighted 20 .int (ones21m71 6) = some 7 := by
  decide

/-- §1. The cap-20 receiver refuses C (dot seq493's host count,
    reproduced in Lean). -/
theorem host_refuses_C71 :
    checkClosedWeighted 20 .int (ones21m71 7) = none := by
  simp [checkClosedWeighted, weight_ones21m71]
theorem host_runs_C71 : runClosedWeighted 20 .int (ones21m71 7) = none := by
  simp [runClosedWeighted, checkClosedWeighted, weight_ones21m71]

/-- §1. Host output counts, one line: of the two inputs A/C,
    exactly one is admitted and executed. -/
theorem host_counts71 :
    ((checkClosedWeighted 20 .int (ones21m71 6)).isSome,
     (checkClosedWeighted 20 .int (ones21m71 7)).isSome) = (true, false) := by
  decide

/-- §2. C's compiled code: 15 instructions, 84 bit per dot
    seq493 (8 pushes + 7 adds). Checked at cap 1000, where the
    weight gate passes, so the text → Raw → compile chain is
    pinned end to end. -/
def codeC71 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

theorem compile_C71 :
    (checkClosedWeighted 1000 .int (ones21m71 7)).bind compile = some codeC71 := by
  decide

/-- The parent: empty code (finishes immediately), holds `.spawn`. -/
def parent71 : Process :=
  { pid := 0, code := [], env := [], stack := [], caps := [.spawn], maxStack := 9 }

/-- The child: refused C as bare code, no caps. -/
def child71 : Process :=
  { pid := 1, code := codeC71, env := [], stack := [], caps := [], maxStack := 9 }

/-- Kernel state with the parent ready; kernel-fixed `maxCode`
    65536 admits the 15-instruction child by length. -/
def stSpawn71 : KernelState :=
  { ready := [parent71], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 2, maxCode := 65536, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- §2. `spawn` admits the refused C: every `spawn` condition
    holds (parent ready, caps subset, `.spawn` held, fresh pid,
    stack bound, process count, code/env/caps lengths, no
    delegate) — and none of them is the weight. -/
theorem spawn_admits_C71 : (spawn parent71 child71 stSpawn71).isSome = true := by
  decide

/-- The spawned state has both processes ready, parent first. -/
theorem spawn_state71 : (spawn parent71 child71 stSpawn71).map (fun st => st.ready) =
    some [parent71, child71] := by decide

/-- §2. Two round-robin ticks: the parent finishes at once
    (empty code, `finished` entry `(0, [])`), then the child
    runs its 15 instructions to completion with value 8. C got
    through the spawn+tick path under the cap-20 policy. -/
theorem spawn_tick_C_completes71 : (spawn parent71 child71 stSpawn71).map
    (fun st => (runTicks 16 2 st).finished) =
    some [(1, [.int 8]), (0, [])] := by decide

theorem spawn_tick_C_no_trap71 : (spawn parent71 child71 stSpawn71).map
    (fun st => (runTicks 16 2 st).trapped) = some [] := by decide
