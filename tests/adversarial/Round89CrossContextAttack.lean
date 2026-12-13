import AxiomProofs.CompileInjectiveFull

/-! Lane 3 round 89: cross-context compile collisions (R86-3,
    concretised) + lane 1 round 110 duplication check (R89-1).

    R89-2 (NEW — scope limitation, machine-checked pins):
    `compile_injective_full` (`CompileInjectiveFull.lean:229-233`)
    is injective only inside one fixed context and type: it quantifies
    `e₁ e₂ : Expr Γ τ` for the SAME `Γ` and `τ`. Across contexts the
    compiler collides: a de Bruijn index is just a number, so the same
    `.load i` is produced by different variables in different contexts,
    and whole programs collide with it. The pins below prove three such
    collisions by `decide`:
    * `cross_type_load_zero`: `var .zero` in `[.int]` (type `.int`)
      and `var .zero` in `[.nat]` (type `.nat`) both compile to
      `some [.load 0]`;
    * `cross_context_load_zero`: same type `.int`, contexts `[.int]`
      vs `[.int, .nat]`, both `some [.load 0]`;
    * `cross_context_program`: the whole program
      `var .zero + 1` in `[.int]` vs `[.int, .nat]` compiles
      identically.
    The Raw corollary `compile_injective_full_raw` does not cover any
    of these either: it fixes `Γ = []` and one `τ`. No in-repo consumer
    is shown to confuse contexts — the product only checks closed
    programs (`infer [] r`) and the wire format carries code, not a
    context — so this is a scope limitation of the injectivity claim,
    not a live break. Any future component that reconstructs a typed
    expression from code alone (a decoder-side re-inference, a
    cross-context cache keyed by code) would inherit the collision.
    The collision is the same mechanism as R86-3; R86-3 was a prose
    note, these pins make it machine-checked.

    R89-1 (NEW — duplication / novelty, no soundness break):
    lane 1 round 110 (`proofs/AxiomProofs/CompletesAtPeak.lean`)
    re-proves what lane 2 round 98 (`tests/PeakCompletes.lean`)
    already proved, with a strictly weaker statement. Both files prove
    the same three lemmas (`stackDepth_eq_treePeak`,
    the exec/execPartial converse, `addTree_completes_at_peak`) with
    the same D/C/A pins; r98's `addTree_completes_at_peak`
    (`PeakCompletes.lean:116-131`) is general over `τ` AND proves
    `peakDepth code = treePeak r`, while r110's
    (`CompletesAtPeak.lean:96-116`) is `.int`-only and omits the
    peakDepth equality. Both files were re-run this patrol
    (`lake env lean`, exit 0, axioms `[propext, Classical.choice,
    Quot.sound]`). The verified-lang fragment for r110
    (`spec/status/verified-lang.json`, "assembles the last open
    assembly gap of unverified item 100's execution half") is therefore
    inaccurate as a novelty claim: that half was already closed by r98
    (verified-vm fragment: "closes the 'completes at the peak' half of
    unverified item 100"). Two copies of the same assembly can drift;
    one of them should be deleted or marked as the canonical copy
    (lane 1 / lane 2 scope — lane 3 reports only).

    NOT BROKEN this round: lane 1 r110 `CompletesAtPeak.lean`
    (re-run exit 0, axioms as claimed, no sorryAx), lane 1 r109
    `ParserSoundness.lean` (re-run exit 0; all six theorems
    `[propext, Classical.choice, Quot.sound]`, confirming R86-2),
    lane 1 r108 `CompileInjectiveFull.lean` (re-run exit 0, axioms as
    claimed), lane 2 r98 `tests/PeakCompletes.lean` (re-run exit 0,
    axioms as claimed). STATUS direct count at `213b9bf`: verified 156
    (65 lang + 91 vm) / unverified 101, unchanged from round 88.

    No `src/` change, no verifier or trust-boundary change. All
    theorems below are `decide` pins on concrete terms; no `sorry` /
    `admit`.
-/

namespace AxiomProofs.Round89CrossContext

open AxiomLang AxiomVM

/-- `var .zero` in `[.int]` (type `.int`) and in `[.nat]` (type
    `.nat`) compile to the same single instruction. -/
theorem cross_type_load_zero :
    compile ((.var .zero : Expr [.int] .int)) =
      compile ((.var .zero : Expr [.nat] .nat)) := by decide

/-- Same type `.int`, different contexts `[.int]` vs `[.int, .nat]`:
    the same `.load 0`. -/
theorem cross_context_load_zero :
    compile ((.var .zero : Expr [.int] .int)) =
      compile ((.var .zero : Expr [.int, .nat] .int)) := by decide

/-- Whole-program collision across contexts: `var .zero + 1` in
    `[.int]` vs `[.int, .nat]` compiles identically. -/
theorem cross_context_program :
    compile ((.add (.var .zero) (.litInt 1) : Expr [.int] .int)) =
      compile ((.add (.var .zero) (.litInt 1) :
        Expr [.int, .nat] .int)) := by decide

/-- The colliding code, pinned explicitly: both sides are
    `some [.load 0]`. -/
theorem cross_context_load_zero_code :
    compile ((.var .zero : Expr [.int] .int)) = some [.load 0] ∧
    compile ((.var .zero : Expr [.nat] .nat)) = some [.load 0] := by
  decide

/-- Summary: the three collisions. -/
theorem cross_context_collisions89 :
    compile ((.var .zero : Expr [.int] .int)) =
        compile ((.var .zero : Expr [.nat] .nat)) ∧
    compile ((.var .zero : Expr [.int] .int)) =
        compile ((.var .zero : Expr [.int, .nat] .int)) ∧
    compile ((.add (.var .zero) (.litInt 1) : Expr [.int] .int)) =
        compile ((.add (.var .zero) (.litInt 1) :
          Expr [.int, .nat] .int)) :=
  ⟨cross_type_load_zero, cross_context_load_zero, cross_context_program⟩

#print axioms cross_type_load_zero
#print axioms cross_context_load_zero
#print axioms cross_context_program
#print axioms cross_context_load_zero_code
#print axioms cross_context_collisions89

end AxiomProofs.Round89CrossContext
