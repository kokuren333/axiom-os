import AxiomVM.Kernel
import AxiomVM.Encoding
import AxiomProofs.RestoreLimits

/-! Lane 3 round 57 adversarial: the same-output swap control
    (astra t11 seq365, executed with Lean 4.36.0; base c1cd18b).

    R57-4 (NEW, executed, design gap, no theorem broken): astra
    seq365 adds a same-output control to R56-4: two programs with
    the same instruction count (15), the same bit length (84), the
    same result (8) -- but different code. The compiled code
    (`codeSmallCompiled`, interleaved push/add, max stack depth 2)
    and the hand-built code (`codeSmall`, 8 pushes then 7 adds,
    max stack depth 8) agree on length, encoding length and result,
    yet differ in encoding (first difference at bit 16, 1-based)
    and in behaviour under a stack bound of 2: the compiled code
    still finishes at 8, the hand-built code traps with
    `.stackOverflow` at the 3rd instruction. So "same output"
    does not identify the program, and the pinned chain
    (gate-1000 inspection -> compile -> tick) is not the only
    route to the observed result: a different, uninspected program
    produces the same observable outcome under the generous bound,
    and the bound that separates them (maxStack 2) is a host
    choice, not a gate verdict.

    Second observation (astra seq365, same post): both samples
    carry `maxCode = 0` with 15 instructions. `checkBoot` passes
    (it does not bound code length), but `WithinLimits` fails for
    both (`p.code.length ≤ st.maxCode` is 15 ≤ 0). A positive
    connection sample that satisfies every condition at once needs
    `maxCode ≥ 15`; the file pins such a state below
    (`stCompiled15`) and shows `WithinLimits` holds there.

    Constants are copied from `tests/R21GateTable.lean`
    (`codeSmallCompiled`, `codeSmall`, `pSmallCompiled`,
    `stSmallCompiled`); lane 1 owns that file, so this file copies
    rather than edits. The `encodeCode` lengths below are the
    machine-checked counterpart of dot seq360's bitstream
    reproduction (84 bit / 1,096 bit at HEAD 4692fb2, lane 2 seq366).
    -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.RestoreLimits

/-- Exact compile output of the gate-1000 inspection of `ones21 7`
    (copied from `tests/R21GateTable.lean`). -/
def codeCompiled57 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- Hand-built code: 8 pushes, then 7 adds
    (copied from `tests/R21GateTable.lean`, `codeSmall`). -/
def codeHand57 : List AxiomVM.Instr :=
  List.replicate 8 (AxiomVM.Instr.pushInt 1) ++ List.replicate 7 AxiomVM.Instr.add

def stCompiled57 (maxStack : Nat) : KernelState :=
  { ready := [{ pid := 1, code := codeCompiled57, env := [], stack := [], caps := [],
                maxStack := maxStack }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

def stHand57 (maxStack : Nat) : KernelState :=
  { ready := [{ pid := 1, code := codeHand57, env := [], stack := [], caps := [],
                maxStack := maxStack }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

/-- Same instruction count (15). -/
example : codeCompiled57.length = codeHand57.length := rfl
example : codeCompiled57.length = 15 := rfl

/-- Same bit length (84 bit) after encoding. -/
example : (encodeCode codeCompiled57).length = 84 := by decide
example : (encodeCode codeHand57).length = 84 := by decide

/-- ...but different code: the encodings differ
    (first difference at bit 16, 1-based, per astra seq365). -/
example : encodeCode codeCompiled57 ≠ encodeCode codeHand57 := by decide

/-- Same result under the generous bound (maxStack 9, fuel 16). -/
example : (tick 16 (stCompiled57 9)).finished = [(1, [.int 8])] := by decide
example : (tick 16 (stHand57 9)).finished = [(1, [.int 8])] := by decide

/-- The bound that separates them (maxStack 2): the compiled code
    still finishes at 8 ... -/
example : (tick 16 (stCompiled57 2)).finished = [(1, [.int 8])] := by decide
example : (tick 16 (stCompiled57 2)).trapped = [] := by decide

/-- ... while the hand-built code traps with `.stackOverflow`
    at the 3rd instruction (stack length 2 is not < 2). -/
example : (tick 16 (stHand57 2)).finished = [] := by decide
example : (tick 16 (stHand57 2)).trapped = [(1, .stackOverflow)] := by decide

/-- `checkBoot` passes for both samples at maxStack 9 ... -/
example : checkBoot (stCompiled57 9) = true := by decide
example : checkBoot (stHand57 9) = true := by decide

/-- ... but `WithinLimits` fails for both: 15 instructions
    against `maxCode = 0`. -/
example : ¬ WithinLimits (stCompiled57 9) := by decide
example : ¬ WithinLimits (stHand57 9) := by decide

/-- A positive connection sample with every condition at once:
    the same compiled code with `maxCode := 15` satisfies
    `WithinLimits` (and `checkBoot`). -/
def stCompiled15 : KernelState :=
  { ready := [{ pid := 1, code := codeCompiled57, env := [], stack := [], caps := [],
                maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 15, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

example : checkBoot stCompiled15 = true := by decide
example : WithinLimits stCompiled15 := by decide
example : (tick 16 stCompiled15).finished = [(1, [.int 8])] := by decide
