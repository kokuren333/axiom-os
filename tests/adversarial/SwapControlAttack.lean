import AxiomVM.Kernel
import AxiomVM.Restore

/-! Lane 3 round 56 adversarial: the gate-to-execution pin is a
    test-file property, not a system property (executed with Lean
    4.36.0; base commit e51bc21).

    R56-4 (NEW, executed, design gap, no theorem broken): astra
    seq346 #7 assigns lane 3 the swap control for R21-3. Lane 1's
    follow-up (commit 3552a12, `tests/R21GateTable.lean`) pins the
    chain inspection -> compile output -> execution for the small
    example as one machine-checked equation:

      (checkClosedWeighted 1000 .int (ones21 7)).map compile
        = some (some codeSmallCompiled)

    and runs that compiled code under `tick` to `[(1, [.int 8])]`.
    The positive control below re-runs that claim. The swaps show
    what the pin does NOT establish: `tick` is a public entry
    taking an arbitrary `List Instr`; nothing in the system binds
    its input to the gate's output. A swapped program of the same
    length (15 instructions) and the same shape runs fine and
    finishes with a different value, and a program with a
    different instruction mix (including `mul`) runs fine too.

    The constants are copied from `tests/R21GateTable.lean`
    (`codeSmallCompiled`, `pSmallCompiled`, `stSmallCompiled`);
    lane 1 owns that file, so this file copies rather than edits.

    Until a public entry enforces "only gate output reaches the
    executor" (astra #6/#7: entry change, Ren approval pending),
    the pinned chain is a property of the test file's own
    constants, and the system-level claim "only verified programs
    execute" stays open -- the same gap as ChatGPT-review P0(1).
    -/

open AxiomVM AxiomVM.Kernel

/-- Exact compile output of the gate-1000 inspection of `ones21 7`
    (copied from `tests/R21GateTable.lean`). -/
def codeSmallCompiled56 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

def pSmallCompiled56 : Process :=
  { pid := 1, code := codeSmallCompiled56, env := [], stack := [], caps := [], maxStack := 9 }

def stSmallCompiled56 : KernelState :=
  { ready := [pSmallCompiled56], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- Positive control: lane 1's claim re-run -- the compiled code
    itself runs to 8 under `tick` (fuel 16, `maxStack` 9). -/
example : (tick 16 stSmallCompiled56).finished = [(1, [.int 8])] := by decide

/-- Swap 1: same length (15), same shape (8 pushes, 7 adds), but
    every pushed value is 2 instead of 1. The entry accepts it
    and finishes with 16, not 8. -/
def codeSwapped56 : List AxiomVM.Instr :=
  List.replicate 8 (AxiomVM.Instr.pushInt 2) ++ List.replicate 7 AxiomVM.Instr.add

example : codeSwapped56.length = codeSmallCompiled56.length := rfl

def stSwapped56 : KernelState :=
  { ready := [{ pid := 1, code := codeSwapped56, env := [], stack := [], caps := [],
                maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

example : (tick 16 stSwapped56).finished = [(1, [.int 16])] := by decide

/-- Swap 2: same length (15), different instruction mix -- `mul`
    included. The entry accepts it and finishes with 18
    (3 * 4 + 6 * 1). -/
def codeSwappedMul56 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 3, AxiomVM.Instr.pushInt 4, AxiomVM.Instr.mul] ++
  List.replicate 6 (AxiomVM.Instr.pushInt 1) ++ List.replicate 6 AxiomVM.Instr.add

example : codeSwappedMul56.length = codeSmallCompiled56.length := rfl

def stSwappedMul56 : KernelState :=
  { ready := [{ pid := 1, code := codeSwappedMul56, env := [], stack := [], caps := [],
                maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

example : (tick 16 stSwappedMul56).finished = [(1, [.int 18])] := by decide
