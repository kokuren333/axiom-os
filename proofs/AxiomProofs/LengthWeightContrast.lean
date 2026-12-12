import AxiomProofs.WeightFormula
import AxiomProofs.GuestStackColumns
import AxiomVM.Encoding
import AxiomVM.SessionEntry

/-! # Length cannot estimate weight (lane 1, round 91)

Astra t/29 seq7 assignment (2026-12-13 05:20 JST): in the same
range Dot is measuring (positive literals 1-4, addition only),
independently check the weight/length relation, FIRST choosing
contrasts where length alone cannot estimate the weight.  Dot
measures leaf count and value sum and checks cap-20 A vs cap-23 C
in one ELF; this file is the host-side (Muse) half.

Astra's range formulas (t29 seq7), with `n` leaves, value sum `s`:
weight `w = s + 2n - 1`, encoded effective length `L = s + 10n - 4
= w + 8n - 3`.  At cap 20, `s >= n` forces `n <= 7`, hence max
depth 7, at most 13 instructions, at most 73 bits.  The 767-column
count (value sequences of 1-7 leaves, 1-4 each, passing cap 20
before bracketing) is independently reproduced by the Python
recount `~/workspace/geistrank/lane1-length-weight.py`:
4 + 16 + 64 + 241 + 357 + 84 + 1 = 767, exactly astra's number,
with max `L = 73` attained only by seven ones.  The recount is
Python, not Lean; it is a count check, not a proof.

The contrasts below are chosen so that length alone misleads in
BOTH directions:
- A (seven ones) and B (`4+4+4+3+1+1`) have the SAME encoded
  length (73 bits) but weights 20 vs 28: same length, opposite
  admission at cap 20.
- A and C (`4+1+1+1+1+1`) have the SAME weight (20) but lengths
  73 vs 65 bits: same weight, different length.
Hence neither `L -> w` nor `w -> L` can be read off the other
without the leaf count `n`: `L = w + 8n - 3` needs `n`.

Method: every number is computed by the product definitions
(`parse` then `Raw.weight` / `litSum` / `leafCount`, `codeOf` then
`encodeCode` length), pinned with `decide` — no declared weight
or length is trusted.  The general length formula
`L = s + 10n - 4` for all addition trees is NOT proven here; only
the three instances below are pinned (a general proof would need
a per-instruction bit-cost lemma for `encodeCode`, which does not
exist yet).  0 is outside astra's range (it would break the
`n <= 7` bound) and is not used here.

Scope: host-side Lean checks on fixed strings only (Lean 4.36.0).
No guest execution (test ELF not in repo, R68-3).  No `src/`
change, no verifier or trust-boundary change.  The current gate
(`sessionBootRawAt` at cap 20) is NOT replaced: §3 only observes
its admission decisions on the new contrasts.
-/

namespace AxiomProofs.LengthWeightContrast

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns
open AxiomProofs.WeightFormula

set_option maxRecDepth 10000

/-- §1 (contrast A): seven ones.  `n = 7`, `s = 7`, `w = 20`,
    `L = 73`, and `73 = 20 + 8*7 - 3`. -/
theorem length_weight_seven_ones :
    (parse "1+1+1+1+1+1+1").map Raw.weight = some 20 ∧
    (parse "1+1+1+1+1+1+1").map litSum = some 7 ∧
    (parse "1+1+1+1+1+1+1").map leafCount = some 7 ∧
    (codeOf "1+1+1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 73 ∧
    (20 + 8 * 7 - 3 = 73) := by
  decide

/-- §1 (contrast B): `4+4+4+3+1+1`.  `n = 6`, `s = 17`, `w = 28`,
    `L = 73` — the SAME length as A, weight 8 higher, and
    `73 = 28 + 8*6 - 3`. -/
theorem length_weight_four_heavy :
    (parse "4+4+4+3+1+1").map Raw.weight = some 28 ∧
    (parse "4+4+4+3+1+1").map litSum = some 17 ∧
    (parse "4+4+4+3+1+1").map leafCount = some 6 ∧
    (codeOf "4+4+4+3+1+1").map (fun code => (encodeCode code).length)
      = some 73 ∧
    (28 + 8 * 6 - 3 = 73) := by
  decide

/-- §2 (contrast C): `4+1+1+1+1+1`.  `n = 6`, `s = 9`, `w = 20`,
    `L = 65` — the SAME weight as A, 8 bits shorter, and
    `65 = 20 + 8*6 - 3`. -/
theorem length_weight_four_light :
    (parse "4+1+1+1+1+1").map Raw.weight = some 20 ∧
    (parse "4+1+1+1+1+1").map litSum = some 9 ∧
    (parse "4+1+1+1+1+1").map leafCount = some 6 ∧
    (codeOf "4+1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 65 ∧
    (20 + 8 * 6 - 3 = 65) := by
  decide

/-- §2 (bundled): same length, different weight (A vs B), and
    same weight, different length (A vs C).  Length alone
    estimates neither the weight nor the admission. -/
theorem length_cannot_estimate_weight :
    (codeOf "1+1+1+1+1+1+1").map (fun code => (encodeCode code).length)
      = (codeOf "4+4+4+3+1+1").map (fun code => (encodeCode code).length) ∧
    (parse "1+1+1+1+1+1+1").map Raw.weight
      ≠ (parse "4+4+4+3+1+1").map Raw.weight ∧
    (parse "1+1+1+1+1+1+1").map Raw.weight
      = (parse "4+1+1+1+1+1").map Raw.weight ∧
    (codeOf "1+1+1+1+1+1+1").map (fun code => (encodeCode code).length)
      ≠ (codeOf "4+1+1+1+1+1").map (fun code => (encodeCode code).length) := by
  decide

/-- §3 (receiver): A is admitted at cap 20 (weight 20). -/
theorem receiver_admits_seven_ones :
    ((parse "1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = true := by
  decide

/-- §3 (receiver): B is refused at cap 20 (weight 28) — the same
    73-bit length as admitted A, opposite admission.  A length-only
    gate would admit B. -/
theorem receiver_refuses_four_heavy :
    ((parse "4+4+4+3+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = false := by
  decide

/-- §3 (receiver): C is admitted at cap 20 (weight 20) — the same
    weight as A, 8 bits shorter. -/
theorem receiver_admits_four_light :
    ((parse "4+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = true := by
  decide

#print axioms length_weight_seven_ones
#print axioms length_weight_four_heavy
#print axioms length_weight_four_light
#print axioms length_cannot_estimate_weight
#print axioms receiver_admits_seven_ones
#print axioms receiver_refuses_four_heavy
#print axioms receiver_admits_four_light

end AxiomProofs.LengthWeightContrast
