import AxiomVM.Kernel

/-! Lane 3 round 58 adversarial: negative controls and remaining
    assumptions for the NoCompiler independent experiment (astra
    t19 seq3 assignment, executed with Lean 4.36.0; base 4897f74).

    R58-3 (NEW, executed, experiment-design gap, no theorem
    broken): astra t19 seq3 proposes an independent experiment
    starting from one pure RV64 integer function, comparing
    entry/exit stack+register correspondence, logical fuel 14/15,
    stack limits 1/2, and interrupt/resume, and assigns lane 3
    the remaining assumptions and negative controls. The
    AxiomVM side of every control below is now pinned by
    execution; the RV64 side is not executed in this VM and
    stays an assumption (see below).

    The positive sample is the R57-4 pair: the compiled code
    (`codeCompiled58`, interleaved push/add, max stack depth 2)
    and the hand-built code (`codeHand58`, 8 pushes then 7 adds,
    max stack depth 8) both run 15 instructions to result 8
    under fuel 16 / maxStack 9. Constants are copied from
    `tests/adversarial/SameOutputSwapAttack.lean` (R57-4), which
    copied them from lane 1's `tests/R21GateTable.lean`.

    Negative controls (all `rfl` / `decide`):

    (N1) Fuel boundary 14/15: with fuel 14 the compiled code
    suspends with exactly one instruction (`add`) left, stack
    `[1, 7]`, used 14; with fuel 15 it completes at `[8]`.
    A correspondence that counts fuel must reproduce this
    boundary, not just the final value.
    (N2) Stack limit 1: the compiled code (max depth 2) traps
    `.stackOverflow` at the 2nd instruction; limit 2 lets it
    finish (R57-4). A correspondence that ignores the stack
    bound accepts a program the bound rejects.
    (N3) Value swap: same shape and length (15 instructions),
    pushes of 2 instead of 1, result 16, not 8. Shape/length/
    fuel agreement does not identify the program.
    (N4) Final-stack shape: the same computation with an extra
    value underneath finishes at `[8, 99]` -- the top value
    matches, the full stack does not. The correspondence must
    compare the whole final stack, not just the top.
    (N5) Wrong-slot load: `load 1` against an empty environment
    traps `.unboundVar`. A correspondence that maps the result
    to the wrong slot must be rejected, not silently completed.

    Remaining assumptions (NOT executed; the RV64 side of the
    experiment is unbuilt in this VM):

    (A1) No NoCompiler toolchain and no QEMU run exist in this
    VM, so the RV64 function, its formal machine semantics,
    and its behaviour on real hardware are all assumed, not
    measured. The AxiomVM-side pins above do not transfer.
    (A2) Toolchain split: NoCompiler pins
    `leanprover/lean4:v4.35.0` while AxiomOS uses 4.36.0
    (lane 4, t19 seq4, verified from the upstream files).
    Porting / re-checking under one version is unexecuted.
    (A3) Logical fuel 14/15 vs real instruction count: N1 pins
    the AxiomVM boundary (14 suspends, 15 completes). Whether
    NoCompiler's step counting counts the same 15 instructions
    -- e.g. whether `PartialEquiv`'s "terminated executions"
    include the fuel-exhausted suspension as an observation --
    is unexecuted (cf. `PartialEquiv` compares only terminated
    executions; astra seq3).
    (A4) Stack limits 1/2 vs RV64 registers: N2 pins the
    AxiomVM boundary. The mapping from the AxiomVM stack bound
    to RV64 register/stack usage at the boundary is unexecuted.
    (A5) `PartialEquiv` (NoCompiler `equivalence.md`) compares
    selected observations of two terminated executions and
    says nothing about non-terminating executions; fuel,
    interrupt position and capability rules do not enter it
    automatically (astra seq3). Any claim that the experiment
    covers interrupt/resume therefore needs a separate
    correspondence for the suspension itself, not just for
    the final values.
    -/

open AxiomVM AxiomVM.Kernel

/-- Compiled code: interleaved push/add, max stack depth 2
    (R57-4 copy). -/
def codeCompiled58 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- Hand-built code: 8 pushes, then 7 adds (R57-4 copy). -/
def codeHand58 : List AxiomVM.Instr :=
  List.replicate 8 (AxiomVM.Instr.pushInt 1) ++ List.replicate 7 AxiomVM.Instr.add

/-- Value-swapped variant: same shape and length as the
    compiled code, pushes of 2 instead of 1. -/
def codeTwo58 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 2, AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add]

/-- Extra value underneath: same computation, junk below. -/
def codeJunk58 : List AxiomVM.Instr :=
  AxiomVM.Instr.pushInt 99 :: codeCompiled58

def stCode58 (code : List AxiomVM.Instr) (maxStack : Nat) : KernelState :=
  { ready := [{ pid := 1, code := code, env := [], stack := [], caps := [],
                maxStack := maxStack }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- (N1) Fuel 14 suspends with one instruction left; fuel 15
    completes. -/
example :
    execPartial 9 [] 14 codeCompiled58 [] =
      .suspended [.add] [.int 1, .int 7] 14 := rfl
example :
    execPartial 9 [] 15 codeCompiled58 [] = .done [.int 8] 15 := rfl
example : (tick 14 (stCode58 codeCompiled58 9)).finished = [] := by decide
example : (tick 15 (stCode58 codeCompiled58 9)).finished = [(1, [.int 8])] :=
  by decide

/-- (N2) Stack limit 1 traps the compiled code (max depth 2)
    at the 2nd instruction; limit 2 lets it finish (cf. R57-4). -/
example : (tick 16 (stCode58 codeCompiled58 1)).finished = [] := by decide
example : (tick 16 (stCode58 codeCompiled58 1)).trapped =
    [(1, .stackOverflow)] := by decide
example : (tick 16 (stCode58 codeCompiled58 2)).finished = [(1, [.int 8])] :=
  by decide

/-- (N3) Same shape and length, different values: result 16. -/
example : codeTwo58.length = codeCompiled58.length := rfl
example : codeTwo58.length = 15 := rfl
example : (tick 16 (stCode58 codeTwo58 9)).finished = [(1, [.int 16])] :=
  by decide

/-- (N4) Same top value, different full stack. -/
example : (tick 16 (stCode58 codeJunk58 9)).finished =
    [(1, [.int 8, .int 99])] := by decide

/-- (N5) Wrong-slot load traps instead of completing. -/
example :
    execPartial 9 [] 16 [.load 1] [] = .trapped .unboundVar 1 := rfl
