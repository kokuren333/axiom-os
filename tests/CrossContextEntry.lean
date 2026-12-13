import AxiomVM.SessionEntry
import AxiomLang.Entry
import AxiomProofs.CompileInjectiveFull

/-! Lane 2 round 102: the cross-context compile collisions of lane 3
    round 89 (R89-2, unverified item 102) cannot reach the product
    entry.

    Lane 3 (`tests/adversarial/Round89CrossContextAttack.lean`) proved
    by `decide` that `compile_injective_full` is injective only
    inside one fixed context and type: `var .zero` in `[.int]`
    (type `.int`) and in `[.nat]` (type `.nat`) both compile to
    `some [.load 0]`, and the whole program `var .zero + 1` collides
    across `[.int]` vs `[.int, .nat]`. Lane 3 noted that no in-repo
    consumer is shown to confuse contexts -- the product only checks
    closed programs (`infer [] r`) and the wire format carries code,
    not a context -- so R89-2 is a scope limitation, not a live
    break. This file machine-checks that "no in-repo consumer" claim
    at the one consumer that matters, the receiver-side Raw entry
    (`sessionBootRawAt`, `src/AxiomVM/SessionEntry.lean:185`):

    * the colliding Raw programs are OPEN: `.var 0` and
      `.add (.var 0) (.litInt 1)` fail the entry's closed check
      (`checkClosedWeighted` fixes `Γ = []`, `τ = .int`), so the
      entry refuses them (`none`) at cap 20 AND at cap 1000 --
      no cap, however wide, admits an open program;
    * the Expr-level collision itself is re-pinned here (agreement
      with lane 3 round 89) so the two sides sit in one file;
    * the closed control D is still admitted at cap 20 and runs to
      10, so the refusal is the openness, not a blanket rejection.

    What this does NOT close: a FUTURE component that reconstructs
    a typed expression from code alone (a decoder-side re-inference,
    a cross-context cache keyed by code) would still inherit the
    collision -- that caveat stays open, and unverified item 102
    stays OPEN with its text narrowed to it. No `src/` change, no
    verifier or trust-boundary change. No new axiom: the pins are
    `decide` / `rfl`, the summary theorem at most
    `[propext, Classical.choice, Quot.sound]`.
-/

namespace AxiomVM.CrossContextEntry

open AxiomLang AxiomVM AxiomVM.Kernel

/-- The colliding open program, as a Raw: `var 0 + 1`. -/
def rawVarAddOne : Raw := .add (.var 0) (.litInt 1)

/-- The closed control D: `(1+2)+(3+4)`. -/
def rawD : Raw := .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- Agreement with lane 3 round 89: the Expr-level collision itself.
    `var .zero` in `[.int]` (type `.int`) and in `[.nat]` (type
    `.nat`) compile to the same single instruction. -/
theorem cross_type_load_zero_agrees :
    compile ((.var .zero : Expr [.int] .int)) =
      compile ((.var .zero : Expr [.nat] .nat)) := by decide

/-- Agreement with lane 3 round 89: the whole colliding program
    `var .zero + 1` in `[.int]` vs `[.int, .nat]`. -/
theorem cross_context_program_agrees :
    compile ((.add (.var .zero) (.litInt 1) : Expr [.int] .int)) =
      compile ((.add (.var .zero) (.litInt 1) : Expr [.int, .nat] .int)) := by
  decide

/-- The open variable fails the entry's closed check at cap 20. -/
example : checkClosedWeighted 20 .int (.var 0) = none := by decide

/-- The open variable fails the closed check at any cap (1000). -/
example : checkClosedWeighted 1000 .int (.var 0) = none := by decide

/-- The entry refuses the bare open variable at cap 20. -/
example : sessionBootRawAt 20 (.var 0) = none := by decide

/-- The entry refuses the bare open variable even at cap 1000:
    no widening of the cap admits an open program. -/
example : sessionBootRawAt 1000 (.var 0) = none := by decide

/-- The entry refuses the colliding open program at cap 20. -/
example : sessionBootRawAt 20 rawVarAddOne = none := by decide

/-- The entry refuses the colliding open program even at cap 1000. -/
example : sessionBootRawAt 1000 rawVarAddOne = none := by decide

/-- Control: the closed program D is admitted at cap 20. -/
example : (sessionBootRawAt 20 rawD).isSome = true := by decide

/-- Control: D admitted at cap 20 runs to 10. -/
example : ((sessionBootRawAt 20 rawD).map (runBootSession 2 16 16)).map
    (fun p => p.1.finished) = some [(1, [.int 10])] := by decide

/-- Summary: the R89-2 collisions exist at Expr level (both sides
    re-pinned above) but neither colliding Raw reaches the product
    entry at any cap, while the closed control is admitted and runs. -/
theorem crossContextEntry102 :
    compile ((.var .zero : Expr [.int] .int)) =
        compile ((.var .zero : Expr [.nat] .nat)) ∧
      compile ((.add (.var .zero) (.litInt 1) : Expr [.int] .int)) =
        compile ((.add (.var .zero) (.litInt 1) : Expr [.int, .nat] .int)) ∧
      sessionBootRawAt 20 (.var 0) = none ∧
      sessionBootRawAt 1000 (.var 0) = none ∧
      sessionBootRawAt 20 rawVarAddOne = none ∧
      sessionBootRawAt 1000 rawVarAddOne = none ∧
      (sessionBootRawAt 20 rawD).isSome = true ∧
      ((sessionBootRawAt 20 rawD).map (runBootSession 2 16 16)).map
        (fun p => p.1.finished) = some [(1, [.int 10])] :=
  ⟨cross_type_load_zero_agrees, cross_context_program_agrees,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms crossContextEntry102

end AxiomVM.CrossContextEntry
