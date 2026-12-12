import AxiomProofs.WeightFormula
import AxiomLang.Entry
import AxiomVM.VM
import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.Encoding

/-! # Depth-9 shapes of the ten-zero addition tree (lane 1, round 89)

Astra t/29 seq3 (2026-12-13 05:00 JST) assigned Muse the 15
depth-9 shapes of the ten-leaf addition tree as host sample
candidates, after lane 3 round 72 (R72-1) showed that weight does
not bound stack depth: ten `.litInt 0` weigh 19 in every shape, but
`stackDepth` is 2 left-nested, 10 right-nested, 4 balanced — and the
right-nested tree traps with `stackOverflow` at the cap-20 receiver
while the other two run.  Round 88 (commit `3baf676`, t29 seq5)
counted all 4,862 shapes with astra's depth definition (leaf 1,
`d(L+R) = max(d(L), 1 + d(R))`), reproduced astra's depth histogram
depths 2..10 = 1, 255, 1341, 1684, 1053, 410, 102, 15, 1, listed
the 15 depth-9 shapes, and confirmed by `#eval` probe that all 15
parse with weight 19 and that a representative one is admitted by
`sessionBootRawAt` at cap 20.

This file pins those 15 shapes in Lean: for each, the product
parser accepts the text, `Raw.weight` is 19, the product
`stackDepth` (via `checkClosedWeighted 20 .int`, the same function
lane 3 round 72 uses — no new depth definition, no duplication of
the lane-3 test file) is 9, `budget` is (19, 9), the cap-20
receiver admits it, and the round-88 weight formula holds on the
parsed tree.  Every number is computed by the product definitions
and pinned with `decide` — no declared value is trusted.

Depth is the product `AxiomVM.stackDepth` (`src/AxiomVM/VM.lean`):
`.litInt _ => some 1`, `.add a b => max da (db + 1)` — exactly
astra's definition.  The depth-9 shapes sit exactly at the session
`maxStack` 9 boundary: their deepest push happens at stack length
8, so unlike the depth-10 right-nested tree (which traps at its
10th push, stack length 9), they are expected to run.  That
expectation is pinned for three representative shapes (§3) with
`sessionRunRaw`; the other twelve share the same `stackDepth` 9
and the same compiled shape, but a general "all depth-9 trees run"
theorem is NOT claimed here — it would need a proof relating
`stackDepth` to the runtime trap condition, which does not exist
yet.

Scope, stated plainly:
- Covered: the 15 depth-9 ten-zero addition trees, through the
  product text parser, at the cap-20 receiver.
- Out of scope: the lane-3 assignment (weight-20 variant: one leaf
  1 among all 0s — lane 3's work), the lane-2 prototype (compiled
  column depth vs receiver cap — lane 2's work, round 74), the
  guest-side test (test ELF not in repo, R68-3), any admission-rule
  change (R72-1 stays open; no verifier or trust-boundary change).
- Host-side Lean checks on fixed strings only.  The current gate
  is not replaced.
-/

namespace AxiomProofs.DepthNineShapes

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.WeightFormula

set_option maxRecDepth 10000

/-- The 15 depth-9 shapes, as texts (sorted order, as enumerated
    by `~/workspace/geistrank/lane1-depth9.py`, re-run this round:
    depths 2..10 = 1, 255, 1341, 1684, 1053, 410, 102, 15, 1,
    total 4862 — exactly astra's t29 seq3 counts). -/
def depthNineShapeTexts : List String :=
  ["((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)",
   "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))",
   "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))",
   "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))",
   "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))",
   "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))",
   "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))",
   "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))",
   "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))",
   "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))",
   "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))",
   "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))",
   "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))",
   "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))",
   "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))"]

/-- Exactly 15 shapes in the enumeration. -/
theorem depthNineShapeTexts_length : depthNineShapeTexts.length = 15 := by
  decide

/-- Shape 1 of 15: weight 19, depth 9, budget (19, 9), admitted
    at cap 20, weight formula holds. -/
theorem depthNine_01 :
    (parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").map Raw.weight = some 19 ∧
    ((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 2 of 15. -/
theorem depthNine_02 :
    (parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 3 of 15. -/
theorem depthNine_03 :
    (parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").map Raw.weight = some 19 ∧
    ((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 4 of 15. -/
theorem depthNine_04 :
    (parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 5 of 15. -/
theorem depthNine_05 :
    (parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 6 of 15. -/
theorem depthNine_06 :
    (parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 7 of 15. -/
theorem depthNine_07 :
    (parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 8 of 15. -/
theorem depthNine_08 :
    (parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 9 of 15. -/
theorem depthNine_09 :
    (parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 10 of 15. -/
theorem depthNine_10 :
    (parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 11 of 15. -/
theorem depthNine_11 :
    (parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 12 of 15. -/
theorem depthNine_12 :
    (parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 13 of 15. -/
theorem depthNine_13 :
    (parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 14 of 15. -/
theorem depthNine_14 :
    (parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape 15 of 15. -/
theorem depthNine_15 :
    (parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").map Raw.weight = some 19 ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Text-path boundary contrast: the left-nested ten-zero chain
    parses (left-associative, TEXT-FORMAT.md) to depth 2 — the same
    number lane 3 round 72 pins on its hand-built `zeros10L`. -/
theorem depthNine_text_left :
    (parse "0+0+0+0+0+0+0+0+0+0").map Raw.weight = some 19 ∧
    ((parse "0+0+0+0+0+0+0+0+0+0").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 2 := by
  decide

/-- Text-path boundary contrast: the right-nested ten-zero chain
    parses to depth 10 — the same number lane 3 round 72 pins on
    its hand-built `zeros10R`. -/
theorem depthNine_text_right :
    (parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 10 := by
  decide

/-- Execution witness (representative shapes 1, 8, 15): at the
    cap-20 receiver, quantum 2, 16 ticks, budget 32, each runs to
    0 with no trap — depth 9 sits exactly at `maxStack` 9 and does
    not trap, unlike the depth-10 right-nested tree.  The other
    twelve shapes share the same `stackDepth` 9; a general theorem
    for all fifteen is not claimed (see the file header). -/
theorem depthNine_runs_01 :
    (((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

theorem depthNine_runs_08 :
    (((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

theorem depthNine_runs_15 :
    (((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

end AxiomProofs.DepthNineShapes
