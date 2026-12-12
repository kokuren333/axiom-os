import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomLang.Parser

/-! Lane 2 round 75: admission + execution for the weight-formula
    contrast set (lane-1 round 88 follow-up, lane-2 scope).

    Lane 1 round 88 (`proofs/AxiomProofs/WeightFormula.lean`) proved
    the general formula `weight = litSum + 2 * leafCount - 1` for
    addition trees and pinned admission (`sessionBootRawAt ... .isSome`)
    for three contrasts ("2+2+2+2" admitted, "10+10" and "100"
    refused at cap 20). Admission alone says nothing about what
    happens after admission: this file pins the execution outcome
    as well, through the same receiver entry, for the whole
    contrast set — value contrasts, shape contrasts, and the
    single-literal cases.

    Results (all through the product text parser, no declared
    weight trusted; every number below is `decide`-pinned):
    * "2+2+2+2" (weight 15): admitted at cap 20, runs to 8 — the
      same value as C (8 ones, weight 23, refused at 20). The gate
      reads the written form, not the value.
    * "10+10" (weight 23): refused at 20, admitted at its own
      weight 23, runs to 20 — the same weight as C, the same
      refusal at 20, at a different value.
    * "100" (weight 101): refused at 20, admitted at 101, runs
      to 100. A one-leaf tree can already be over the cap.
    * {1,2,3,4} in four shapes (weight 17 each): all admitted at
      20 and all run to 10. Shape moves neither the weight nor,
      at this size, the runtime fate (stack depth 4 < maxStack 9);
      the shape/fate split needs ten terms (R72-1, see
      `tests/AdmissionStackGap.lean`).
    * "9+9+9+9+9" (weight 54): refused at 20, admitted at 54,
      runs to 45.
    * "1+1+1+1+1+1+1+1+1" (weight 26): refused at 20, admitted
      at 26, runs to 9.
    * "5" (weight 6) and "0+0" (weight 3): admitted at 20,
      run to 5 and 0.

    Scope: host-side Lean checks only (Lean 4.36.0). No admission
    rule is changed by this file. `sessionRunRaw` is the fixed-cap-20
    runner, so over-cap trees are run through `runRawAt` (the same
    entry `sessionBootRawAt` at their own cap, then `runBootSession`);
    no new entry is introduced. QEMU side untouched (R68-3).
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- Run a Raw admitted through the receiver entry at an explicit
    cap: boot it at that cap, then run the boot-fixed session.
    `sessionRunRaw` is this at the fixed cap 20. -/
def runRawAt (cap quantum ticks budget : Nat) (raw : Raw) :
    Option (KernelState × Nat) :=
  (sessionBootRawAt cap raw).map (runBootSession quantum ticks budget)

/-- Admission of a parsed text at a cap, as a Boolean. -/
def admitsAt (cap : Nat) (text : String) : Bool :=
  ((parse text).bind fun r => sessionBootRawAt cap r).isSome

/-- "2+2+2+2": weight 15, admitted at 20, runs to 8. -/
example : (parse "2+2+2+2").map Raw.weight = some 15 := by decide
example : admitsAt 20 "2+2+2+2" = true := by decide
example : (((parse "2+2+2+2").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 8])] := by decide

/-- "10+10": weight 23, refused at 20, admitted at 23, runs to 20. -/
example : (parse "10+10").map Raw.weight = some 23 := by decide
example : admitsAt 20 "10+10" = false := by decide
example : admitsAt 23 "10+10" = true := by decide
example : (((parse "10+10").bind fun r => runRawAt 23 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 20])] := by decide

/-- "100": weight 101, refused at 20, admitted at 101, runs to 100. -/
example : (parse "100").map Raw.weight = some 101 := by decide
example : admitsAt 20 "100" = false := by decide
example : admitsAt 101 "100" = true := by decide
example : (((parse "100").bind fun r => runRawAt 101 2 16 128 r).map
    (fun p => p.1.finished)) = some [(1, [.int 100])] := by decide

/-- {1,2,3,4}, four shapes: weight 17 each, all admitted at 20,
    all run to 10. -/
example : (parse "1+2+3+4").map Raw.weight = some 17 := by decide
example : (parse "(1+2)+(3+4)").map Raw.weight = some 17 := by decide
example : (parse "1+(2+(3+4))").map Raw.weight = some 17 := by decide
example : (parse "((1+2)+3)+4").map Raw.weight = some 17 := by decide
example : (parse "(1+(2+3))+4").map Raw.weight = some 17 := by decide
example : admitsAt 20 "1+2+3+4" = true := by decide
example : admitsAt 20 "(1+2)+(3+4)" = true := by decide
example : admitsAt 20 "1+(2+(3+4))" = true := by decide
example : admitsAt 20 "((1+2)+3)+4" = true := by decide
example : admitsAt 20 "(1+(2+3))+4" = true := by decide
example : (((parse "1+2+3+4").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 10])] := by decide
example : (((parse "(1+2)+(3+4)").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 10])] := by decide
example : (((parse "1+(2+(3+4))").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 10])] := by decide
example : (((parse "((1+2)+3)+4").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 10])] := by decide
example : (((parse "(1+(2+3))+4").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 10])] := by decide

/-- "9+9+9+9+9": weight 54, refused at 20, admitted at 54, runs to 45. -/
example : (parse "9+9+9+9+9").map Raw.weight = some 54 := by decide
example : admitsAt 20 "9+9+9+9+9" = false := by decide
example : admitsAt 54 "9+9+9+9+9" = true := by decide
example : (((parse "9+9+9+9+9").bind fun r => runRawAt 54 2 16 64 r).map
    (fun p => p.1.finished)) = some [(1, [.int 45])] := by decide

/-- Nine ones: weight 26, refused at 20, admitted at 26, runs to 9. -/
example : (parse "1+1+1+1+1+1+1+1+1").map Raw.weight = some 26 := by decide
example : admitsAt 20 "1+1+1+1+1+1+1+1+1" = false := by decide
example : admitsAt 26 "1+1+1+1+1+1+1+1+1" = true := by decide
example : (((parse "1+1+1+1+1+1+1+1+1").bind fun r =>
    runRawAt 26 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 9])] := by decide

/-- Single literal and two zeros: admitted at 20, run to their values. -/
example : (parse "5").map Raw.weight = some 6 := by decide
example : admitsAt 20 "5" = true := by decide
example : (((parse "5").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 5])] := by decide
example : (parse "0+0").map Raw.weight = some 3 := by decide
example : admitsAt 20 "0+0" = true := by decide
example : (((parse "0+0").bind fun r => runRawAt 20 2 16 32 r).map
    (fun p => p.1.finished)) = some [(1, [.int 0])] := by decide

/-- The contrast, as one theorem: admission follows the written
    form (weight), and every admitted tree in this set runs to its
    value — the gate reads the form, the run reads the value. -/
theorem weight_formula_admission_execution :
    admitsAt 20 "2+2+2+2" = true ∧
    admitsAt 20 "10+10" = false ∧
    admitsAt 23 "10+10" = true ∧
    admitsAt 20 "100" = false ∧
    admitsAt 101 "100" = true ∧
    admitsAt 20 "1+(2+(3+4))" = true ∧
    admitsAt 20 "9+9+9+9+9" = false ∧
    admitsAt 54 "9+9+9+9+9" = true ∧
    (((parse "2+2+2+2").bind fun r => runRawAt 20 2 16 32 r).map
      (fun p => p.1.finished)) = some [(1, [.int 8])] ∧
    (((parse "10+10").bind fun r => runRawAt 23 2 16 32 r).map
      (fun p => p.1.finished)) = some [(1, [.int 20])] ∧
    (((parse "100").bind fun r => runRawAt 101 2 16 128 r).map
      (fun p => p.1.finished)) = some [(1, [.int 100])] ∧
    (((parse "1+(2+(3+4))").bind fun r => runRawAt 20 2 16 32 r).map
      (fun p => p.1.finished)) = some [(1, [.int 10])] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

#print axioms weight_formula_admission_execution
