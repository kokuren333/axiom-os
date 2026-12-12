import AxiomLang.Entry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Turn

open AxiomLang AxiomVM AxiomVM.Kernel

/-! # R21-3 gate table (lane 1, astra seq 124 最優先1)

One table for the inspection result / generated code / VM budget
correspondence of R21-3 (spec/ANTITHESIS.md): a computation the
weighted gate refuses is admitted by `checkBoot` and runs to
completion under `tick`, because no Kernel definition references
`checkClosedWeighted` or `compile`.  The large example is the
R21-3 example from `tests/adversarial/Adversarial.lean` (re-stated
here so this file stands alone); the small example is the same
shape at a size that fits on one line.

| example | `Raw.weight` | gate `checkClosedWeighted 20 .int` | generated code (`compile`, gate 1000) | hand-built code | `checkBoot` | VM budget (`tick` fuel, `maxStack`) | run result |
|---|---|---|---|---|---|---|---|
| `ones21 99` (100 ones) | 299 | `none` (refused) | 199 instrs (push/add interleaved) | `code21`: 199 instrs (100 pushes, then 99 adds) | `true` | fuel 200, `maxStack` 200 | `finished = [(1, [.int 100])]` |
| `ones21 7` (8 ones) | 23 | `none` (refused) | 15 instrs | `codeSmall`: 15 instrs (8 pushes, then 7 adds) | `true` | fuel 16, `maxStack` 9 | `finished = [(1, [.int 8])]` |

Small example, pinned end to end (astra seq346 #7 — inspection result
and compile output together, in one machine-checked equation): the
gate-1000 inspection of `ones21 7` produces a typed expression whose
`compile` output is exactly the 15-instruction interleaved list
`codeSmallCompiled` below, and `tick` running that compiled code
itself (not only the hand-built reordering) finishes at 8.  The large
example keeps length-only pinning (the 199-instruction list is not
written out); the small example carries the exact list.

Notes, all machine-checked below except where stated:

- The compiled code and the hand-built code differ in instruction
  order (interleaved push/add vs all pushes then all adds) but agree
  in length and in result.  The table's "generated code" column is
  the `compile` output of the gate-accepted elaboration (gate 1000);
  the "hand-built code" column is what `tick` actually runs.
- `maxCode` is 0 in both states: `checkBoot` does not bound code
  length (it bounds stack length, queue length, pid/cap disjointness
  and caps count).  The VM budget actually consumed is the `tick`
  fuel and `maxStack` shown.
- This table does NOT close R21-3: it pins the wiring gap by number.
  The gate still has no caller on the Kernel path
  (`runClosedWeighted` exists in `AxiomLang/Entry.lean` but no
  Kernel definition calls it).  Whether to wire the gate into the
  entry or to record host discipline as the premise is a lane 1 /
  lane 2 / Ren decision, not taken here.
-/

/-- The R21-3 term: a sum of `n + 1` ones.  Mirrors the definition
    in `tests/adversarial/Adversarial.lean` (same name, same shape). -/
def ones21 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21 n) (.litInt 1)

theorem weight_ones21 : ∀ n, Raw.weight (ones21 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21, Raw.weight, ih]; omega

-- Large example (R21-3): weight 299, gate at 20 refuses.
example : Raw.weight (ones21 99) = 299 := by rw [weight_ones21]
example : checkClosedWeighted 20 .int (ones21 99) = none := by
  simp [checkClosedWeighted, weight_ones21]

-- Small example, same shape: weight 23, gate at 20 refuses.
example : Raw.weight (ones21 7) = 23 := by rw [weight_ones21]
example : checkClosedWeighted 20 .int (ones21 7) = none := by
  simp [checkClosedWeighted, weight_ones21]

-- Generated code lengths (gate 1000, so the gate accepts).
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 1000 .int (ones21 99)).map
    (fun e => (compile e).map List.length) = some (some 199) := by decide
example : (checkClosedWeighted 1000 .int (ones21 7)).map
    (fun e => (compile e).map List.length) = some (some 15) := by decide

/-- Exact compile output of the gate-1000 inspection of `ones21 7`:
    interleaved push/add (the `#eval` output of the probe, pinned here).
    Same length and same result as the hand-built `codeSmall` below,
    different instruction order. -/
def codeSmallCompiled : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

-- Inspection result + compile output together (astra seq346 #7): one
-- equation from the gate-1000 inspection to the exact instruction list.
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 1000 .int (ones21 7)).map
    (fun e => compile e) = some (some codeSmallCompiled) := by decide

-- The compiled code itself runs to 8 under `tick` (same budget as the
-- hand-built code: fuel 16, `maxStack` 9).
def pSmallCompiled : Process :=
  { pid := 1, code := codeSmallCompiled, env := [], stack := [], caps := [], maxStack := 9 }

def stSmallCompiled : KernelState :=
  { ready := [pSmallCompiled], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

example : checkBoot stSmallCompiled = true := by decide
example : (tick 16 stSmallCompiled).finished = [(1, [.int 8])] := by decide

-- Small hand-built code: 8 pushes, then 7 adds; runs to 8.
def codeSmall : List AxiomVM.Instr :=
  List.replicate 8 (AxiomVM.Instr.pushInt 1) ++ List.replicate 7 AxiomVM.Instr.add

def pSmall : Process :=
  { pid := 1, code := codeSmall, env := [], stack := [], caps := [], maxStack := 9 }

def stSmall : KernelState :=
  { ready := [pSmall], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

example : checkBoot stSmall = true := by decide
example : (tick 16 stSmall).finished = [(1, [.int 8])] := by decide

-- Large hand-built code: 100 pushes, then 99 adds; runs to 100.
def code21 : List AxiomVM.Instr :=
  List.replicate 100 (AxiomVM.Instr.pushInt 1) ++ List.replicate 99 AxiomVM.Instr.add

def p21 : Process :=
  { pid := 1, code := code21, env := [], stack := [], caps := [], maxStack := 200 }

def st21 : KernelState :=
  { ready := [p21], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 200, maxCaps := 0 }

example : checkBoot st21 = true := by decide
set_option maxRecDepth 10000 in
example : (tick 200 st21).finished = [(1, [.int 100])] := by decide
