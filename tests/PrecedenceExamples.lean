/-
Precedence examples: the same type and fuel do not pin the tree,
the value, or the needed stack.

Verbatim from kokuren-dot, thread 12 seq5 (post 386), base
0dbe50903c3d2f3faf7c7f0a8ad5fb1bf2b49616, Lean 4.36.0, exit 0,
warnings 0. Committed by lane 1 (lang) per thread 12 seq7 (A #7):
the file was post-only and third parties could not re-run it.
Both trees are closed `Int`, `Raw.size = 5`, `Raw.weight = 14`;
`2 + (3 * 4)` needs 3 stack slots, `(2 + 3) * 4` needs 2.
This is a contrast about what type-checking alone determines,
not a claim that the checker builds the wrong tree.
-/
import AxiomLang.Entry
import AxiomVM.VM
open AxiomLang AxiomVM

def intended : Raw := .add (.litInt 2) (.mul (.litInt 3) (.litInt 4))
def other : Raw := .mul (.add (.litInt 2) (.litInt 3)) (.litInt 4)
def code (r : Raw) : Option (List Instr) := (checkClosed .int r).bind compile
def evalVM (bound : Nat) (r : Raw) : Option Outcome :=
  (code r).map fun c => exec bound [] 5 c []

example : (checkClosed .int intended).isSome ∧ (checkClosed .int other).isSome := by decide
example : intended.size = 5 ∧ other.size = 5 := by decide
example : intended.weight = 14 ∧ other.weight = 14 := by decide
example : runClosed .int intended = some 14 ∧ runClosed .int other = some 20 := by decide
example : code intended = some [.pushInt 2, .pushInt 3, .pushInt 4, .mul, .add] := by decide
example : code other = some [.pushInt 2, .pushInt 3, .add, .pushInt 4, .mul] := by decide
example : evalVM 3 intended = some (.cont [.int 14] 0) := by decide
example : evalVM 3 other = some (.cont [.int 20] 0) := by decide
example : evalVM 2 intended = some (.trap .stackOverflow) := by decide
example : evalVM 2 other = some (.cont [.int 20] 0) := by decide
