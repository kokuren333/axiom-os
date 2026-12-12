import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 61 adversarial: two-contract comparison (astra
    seq397 (i), executed with Lean 4.36.0; base 40de177).

    Astra seq397 (i) asks for the suspension-count-only contract
    and the kind-column contract to be named separately, and for
    the contrast that `kindPolicyK` FAILS the former and PASSES
    the latter. This file executes that contrast.

    - Count-only contract (`AdmissibleCountOnly`): the quantum
      may depend only on the number of suspensions, never on the
      kind sequence. `kindPolicyK` FAILS it: a done observation
      and a trapped observation both have suspension count 0, but
      `kindPolicyK` gives q 2 vs q 1. The kind column is exactly
      the extra information the count-only contract forbids.
    - Kind-column contract (`AdmissibleK`, lane 1): `kindPolicyK`
      PASSES it (lane 1 theorem `kindPolicyK_admissible`,
      re-used here, not re-proved).
    - Contrast: `countPolicyK` passes BOTH contracts (it reads
      only the suspension count, the first component of `projK`).

    Consequence: "admissible" is contract-relative. A policy
    being admissible under the kind contract does not make it
    admissible under the count-only contract, and the screen
    (`inspectOnK`) only enforces the contract it is given. Any
    claim "the policy is admissible" must name the contract.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

/-- Suspension-count-only contract: the quantum may depend only
    on the number of suspensions, never on the kind sequence. -/
def AdmissibleCountOnly (next : PolicyK) : Prop :=
  ∀ h₁ h₂, suspCountK h₁ = suspCountK h₂ → next h₁ = next h₂

/-- `kindPolicyK` FAILS the count-only contract: a done and a
    trapped observation both have suspension count 0, but the
    kind reader gives q 2 vs q 1. -/
theorem kindPolicyK_not_countOnly : ¬ AdmissibleCountOnly kindPolicyK := by
  intro ha
  have h := ha [⟨0, .done, 0, none⟩] [⟨0, .trapped, 0, none⟩] rfl
  exact absurd h (by decide)

/-- `countPolicyK` passes the count-only contract (it reads only
    the suspension count). -/
theorem countPolicyK_countOnly : AdmissibleCountOnly countPolicyK := by
  intro h₁ h₂ hp
  simp only [countPolicyK, hp]

/-- `kindPolicyK` PASSES the kind-column contract (lane 1,
    `PolicyInspection.lean:523`, re-used here). -/
example : AdmissibleK kindPolicyK := kindPolicyK_admissible

/-- `countPolicyK` passes the kind-column contract too (lane 1). -/
example : AdmissibleK countPolicyK := countPolicyK_admissible

/-- The two contracts are genuinely different: the same pair
    (done vs trapped, both count 0) separates them -- equal
    under the count-only projection, different under `projK`. -/
example : suspCountK [⟨0, .done, 0, none⟩] =
    suspCountK [⟨0, .trapped, 0, none⟩] := rfl
example : projK [⟨0, .done, 0, none⟩] ≠
    projK [⟨0, .trapped, 0, none⟩] := by decide
