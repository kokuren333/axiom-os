import AxiomProofs.CompileDepthTail

/-! # Round 84: lane 4 (135) §2's `peakDepth_append` is FALSE as stated (R84-1)

Lane 4 research (135) §2 reduces the general peak formula
`P(a+b) = max (P(a), 1 + P(b))` to one append-decomposition lemma,
stated (general form, unproved) as

  `peakDepth (l₁ ++ l₂) = max (peakDepth l₁) (depthAfter l₁ + peakDepth l₂)`

and decide-checked on 3 instances (all with non-empty `l₁` of
`depthAfter` 1). The general form is FALSE. The failure is exactly
the empty-`l₁` corner, and it comes from `peakDepth` NOT being
floored at 0 for non-empty lists, contrary to the doc comment in
`CompileDepthTail.lean` ("floored at 0 (0 for the empty program)"):

- `peakDepth [.add] = -1` (executed, `decide` below): the recursion
  `peakDepth (i :: is) = max (instrDelta i) (instrDelta i + peakDepth is)`
  returns the instruction's own delta when the rest is empty, so a
  leading negative-delta instruction gives a negative peak.
- Hence with `l₁ = []`, `l₂ = [.add]`: LHS `peakDepth [.add] = -1`
  but RHS `max (peakDepth []) (depthAfter [] + peakDepth [.add])
  = max 0 (-1) = 0`.

A Python sweep over the same definitions (all 1,600 pairs of
instruction lists of length ≤ 3 over {push, add, select};
script `~/workspace/geistrank/lane3-r84-peak-sweep.py`) finds
exactly 21 failures, ALL of the shape `l₁ = []` with
`peakDepth l₂ < 0` — no failure with non-empty `l₁` in that range.
So the lemma is true with a non-empty-`l₁` side condition
(proved here as `peakDepth_append_nonempty`) and false without it.

Scope: the intended application is UNAFFECTED — lane 4's
derivation applies the lemma to compile outputs, which are
non-empty with `depthAfter` 1 and peak ≥ 1. What breaks is the
lemma as stated and the "floored at 0" doc claim. The fix
direction (for lane 1 / lane 4, not applied here — lane 3 does
not edit other lanes' files) is to add the `l₁ ≠ []` hypothesis
to the lemma and to correct the doc comment to say the floor
applies only to `[]` (equivalently: `peakDepth l` is the max over
NON-EMPTY prefixes of `depthAfter`, and `0` only for `[]`).

No `sorry` / `admit`. All theorems below are `decide` pins or a
short induction; no `src/` change, no verifier or trust-boundary
change.
-/

namespace AxiomProofs.Round84PeakAppendAttack

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail

/-- `peakDepth` is NOT floored at 0: a leading `.add` gives -1. -/
theorem peakDepth_add_neg : peakDepth [.add] = -1 := by decide

/-- Same for `.select` (-2). -/
theorem peakDepth_select_neg : peakDepth [.select] = -2 := by decide

/-- The counterexample, as an inequality of the two sides. -/
theorem peakDepth_append_counterexample :
    peakDepth ([] ++ [.add]) ≠
      max (peakDepth []) (depthAfter [] + peakDepth [.add]) := by
  decide

/-- The general form of lane 4 (135) §2's append lemma is false. -/
theorem peakDepth_append_false :
    ¬ ∀ l₁ l₂ : List Instr,
      peakDepth (l₁ ++ l₂) =
        max (peakDepth l₁) (depthAfter l₁ + peakDepth l₂) := by
  intro h
  have hc := h [] [.add]
  revert hc
  decide

/-- The corrected form: with `l₁` non-empty the decomposition holds.
    Proof by induction on `l₁`, splitting the one-element case
    (direct computation) from the longer case (induction
    hypothesis + `omega` for the `max` arithmetic). -/
theorem peakDepth_append_nonempty {l₁ l₂ : List Instr} (hne : l₁ ≠ []) :
    peakDepth (l₁ ++ l₂) =
      max (peakDepth l₁) (depthAfter l₁ + peakDepth l₂) := by
  induction l₁ with
  | nil => exact absurd rfl hne
  | cons i is ih =>
    cases is with
    | nil => simp [peakDepth, depthAfter]
    | cons j is' =>
      have hih := ih (by simp)
      show max (instrDelta i) (instrDelta i + peakDepth ((j :: is') ++ l₂)) =
        max (max (instrDelta i) (instrDelta i + peakDepth (j :: is')))
          (instrDelta i + depthAfter (j :: is') + peakDepth l₂)
      rw [hih]
      omega

#print axioms peakDepth_add_neg
#print axioms peakDepth_select_neg
#print axioms peakDepth_append_counterexample
#print axioms peakDepth_append_false
#print axioms peakDepth_append_nonempty

end AxiomProofs.Round84PeakAppendAttack
