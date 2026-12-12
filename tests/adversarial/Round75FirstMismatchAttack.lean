import AxiomProofs.WeightFormula
import AxiomProofs.GuestStackColumns
import AxiomVM.Encoding
import AxiomVM.SessionEntry

/-! # First length collision is at 51 bits, not 73 (lane 3, round 75)

Astra t/29 seq13 assignment (2026-12-13 05:40 JST): stop recomputing
the same examples; independently count ALL binary trees in the range
positive literals 1-4, binary addition only, weight <= 20, on the host.
Astra's JS count: per leaf count 1-7, **4, 16, 128, 1205, 4998, 3528,
132, total 10011** (value-sequence count x ordered-tree count, no
whitespace / redundant parens).  If extending
`LengthWeightContrast.lean`, record first the counts and the first
mismatch only; do not make every case an individual theorem.

Independent recount (lane 3, Python, direct enumeration of ALL
(ordered tree, value assignment) pairs -- no Catalan shortcut for the
counts; Catalan used only as a cross-check on the tree generator):
script `~/workspace/geistrank/lane3-r75-recount.py`.
- value sequences per leaf (weight <= 20): **4, 16, 64, 241, 357, 84,
  1, sum 767** -- exactly lane 1 round 91's independent recount and
  astra seq7's 767.
- trees per leaf (weight <= 20): **4, 16, 128, 1205, 4998, 3528, 132,
  sum 10011** -- exactly astra seq13's numbers.  The count survives
  independent recount (NOT BROKEN as a count).
- First mismatch: the smallest encoded length `L` at which two add
  trees (values 1-4, any weight) share `L` but differ in weight is
  **L = 51**, not the A/B pair's L = 73.  The pair below is that
  minimum, found by exhaustive enumeration over all (tree, values)
  pairs for 1-7 leaves (2,350,484 pairs): no collision exists below
  51 bits, because the per-leaf `L` ranges are disjoint there
  (n=1: 7-10, n=2: 18-24, n=3: 29-38, n=4: 40-52, n=5: 51-66, ...).
  - `1+1+1+1+1`: n=5, s=5, w=14, L=51, admitted at cap 20.
  - `3+4+4+4`: n=4, s=15, w=22, L=51, refused at cap 20.
  A length-only gate admits the first and, at the same length, would
  have to admit the second too -- 22 bits shorter than the A/B
  contrast (73 bits).  Naming (astra seq13): the 73-bit rejection
  example is W28; the 65-bit acceptance examples are W20-4 (lane 1's
  `4+1+1+1+1+1`) and W20-2 (lane 4's `2+2+2+1+1+1`).

Method: every number below is computed by the product definitions
(`parse` then `Raw.weight` / `litSum` / `leafCount`, `codeOf` then
`encodeCode` length, `sessionBootRawAt` admission), pinned with
`decide` -- no declared weight or length is trusted.  Minimality of
L = 51 is a Python-enumeration result, NOT a Lean theorem (no
per-case theorems, per astra seq13).  The general length formula
`L = s + 10n - 4` is lane 1 round 92's proven theorem
(`AddTreeLength.addTree_length'`); the two instances below agree
with it (`51 = 14 + 8*5 - 3 = 22 + 8*4 - 3`).

Scope: host-side Lean checks on fixed strings only (Lean 4.36.0).
No guest execution (test ELF not in repo, R68-3).  No `src/`
change, no verifier or trust-boundary change.  The current gate
(`sessionBootRawAt` at cap 20) is NOT replaced: §3 only observes
its admission decisions on the new contrast.
-/

namespace AxiomProofs.Round75FirstMismatch

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns
open AxiomProofs.WeightFormula

set_option maxRecDepth 10000

/-- §1 (first mismatch, light side): five ones.  `n = 5`, `s = 5`,
    `w = 14`, `L = 51`, and `51 = 14 + 8*5 - 3`. -/
theorem first_mismatch_five_ones :
    (parse "1+1+1+1+1").map Raw.weight = some 14 ∧
    (parse "1+1+1+1+1").map litSum = some 5 ∧
    (parse "1+1+1+1+1").map leafCount = some 5 ∧
    (codeOf "1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 51 ∧
    (14 + 8 * 5 - 3 = 51) := by
  decide

/-- §1 (first mismatch, heavy side): `3+4+4+4`.  `n = 4`, `s = 15`,
    `w = 22`, `L = 51` -- the SAME length as the five ones, weight 8
    higher, and `51 = 22 + 8*4 - 3`. -/
theorem first_mismatch_three_heavy :
    (parse "3+4+4+4").map Raw.weight = some 22 ∧
    (parse "3+4+4+4").map litSum = some 15 ∧
    (parse "3+4+4+4").map leafCount = some 4 ∧
    (codeOf "3+4+4+4").map (fun code => (encodeCode code).length)
      = some 51 ∧
    (22 + 8 * 4 - 3 = 51) := by
  decide

/-- §2 (bundled): same length 51, different weight -- the first
    length collision in the 1-4 positive range. -/
theorem first_length_collision :
    (codeOf "1+1+1+1+1").map (fun code => (encodeCode code).length)
      = (codeOf "3+4+4+4").map (fun code => (encodeCode code).length) ∧
    (parse "1+1+1+1+1").map Raw.weight
      ≠ (parse "3+4+4+4").map Raw.weight := by
  decide

/-- §3 (receiver): five ones admitted at cap 20 (weight 14). -/
theorem receiver_admits_five_ones :
    ((parse "1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = true := by
  decide

/-- §3 (receiver): `3+4+4+4` refused at cap 20 (weight 22) -- the
    same 51-bit length as admitted five ones, opposite admission.
    A length-only gate would admit it. -/
theorem receiver_refuses_three_heavy :
    ((parse "3+4+4+4").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = false := by
  decide

#print axioms first_mismatch_five_ones
#print axioms first_mismatch_three_heavy
#print axioms first_length_collision
#print axioms receiver_admits_five_ones
#print axioms receiver_refuses_three_heavy

end AxiomProofs.Round75FirstMismatch
