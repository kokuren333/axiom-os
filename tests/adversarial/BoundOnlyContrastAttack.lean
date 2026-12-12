import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry

/-! Lane 3 round 64 adversarial (drafted in round 63, executed here):
    the bound-only contrast --
    the session refuses a within-weight program because its
    evidence bound is wide (executed with Lean 4.36.0; base
    40816dc).

    Astra seq426 point 1, assigned to lane 3 ("証拠の上限だけ
    を変えた対照はレーン3"): `sessionBoot` compares
    `a.weightBound ≤ sessionCap`, not the Raw's actual weight.
    `hweight` makes the comparison sound (an accepted artifact
    really has weight ≤ cap), but the acceptance set differs
    from a raw-weight comparison: the same Raw, with the same
    compiled code, is accepted or refused depending only on
    the declared bound.

    The contrast, executed here -- `ones21 6`, real weight 20,
    cap 20, identical 13-instruction compile output under
    every bound:

    (A) Bound 20: `sessionBoot` admits (the legitimate artifact).
    (B) Bound 23: `sessionBoot` refuses -- although the Raw's
        weight is 20, within cap. The refusal reason is "the
        evidence bound is wide", not "the program is too
        heavy". (Astra's distinction, seq426.)
    (C) Bound 1000: refused for the same reason.
    (D) The three artifacts share the same `raw` and the same
        `code`; only `weightBound` differs. The verdict is a
        function of the declared bound alone.

    This is NOT a soundness break: refusing a within-weight
    program is conservative, and astra seq426 already directs
    that the existing-evidence path keep the conservative
    refusal while re-acceptance goes through a fresh inspection
    at the receiver's bound. What is pinned here is the exact
    acceptance-set difference, so the two refusal reasons
    ("wide bound" vs "too heavy") are not conflated in later
    claims about what the session refuses -- and so a future
    claim that "sessionBoot refuses exactly the overweight
    programs" can be checked against this file and found
    false.

    `ones21` / `weight_ones21` / `codeOnes6Compiled` are copied
    from lane 2's `tests/SessionEntryPrototype.lean` (never
    edited there); this file copies, never edits. No `src/` or
    `proofs/` file is changed by this file.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

/-- The R21-3 term (copied from lane 2's test file). -/
def ones21y : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21y n) (.litInt 1)

theorem weight_ones21y : ∀ n, Raw.weight (ones21y n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21y, Raw.weight, ih]; omega

/-- Exact compile output of `ones21y 6` (copied): the same
    13-instruction list under every bound below. -/
def codeOnes6Compiled63y : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

set_option maxRecDepth 10000 in
/-- The same Raw and the same code under every bound: the
    compile output does not depend on the inspection bound. -/
example : (checkClosedWeighted 20 .int (ones21y 6)).map (fun e => compile e)
    = some (some codeOnes6Compiled63y) := by decide
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 23 .int (ones21y 6)).map (fun e => compile e)
    = some (some codeOnes6Compiled63y) := by decide
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 1000 .int (ones21y 6)).map (fun e => compile e)
    = some (some codeOnes6Compiled63y) := by decide

set_option maxRecDepth 10000 in
/-- The bound-20 artifact for `ones21y 6` (weight 20). -/
def artB20 : CheckedArtifact where
  raw := ones21y 6
  weightBound := 20
  hweight := by decide
  code := codeOnes6Compiled63y
  hcode := by decide

set_option maxRecDepth 10000 in
/-- The bound-23 artifact: same Raw, same code, wider bound. -/
def artB23 : CheckedArtifact where
  raw := ones21y 6
  weightBound := 23
  hweight := by decide
  code := codeOnes6Compiled63y
  hcode := by decide

set_option maxRecDepth 10000 in
/-- The bound-1000 artifact: same Raw, same code, widest bound. -/
def artB1000 : CheckedArtifact where
  raw := ones21y 6
  weightBound := 1000
  hweight := by decide
  code := codeOnes6Compiled63y
  hcode := by decide

/-- (D) Only the declared bound differs; Raw and code are
    identical across the three artifacts. -/
example : artB20.raw = artB23.raw ∧ artB20.raw = artB1000.raw := by
  decide
example : artB20.code = artB23.code ∧ artB20.code = artB1000.code := by
  decide

/-- (A) Bound 20: admitted. -/
example : (sessionBoot artB20).isSome = true := by decide

/-- (B) Bound 23: refused, although the Raw's weight (20) is
    within the session cap (20). The refusal is about the
    evidence bound, not the program. -/
example : sessionBoot artB23 = none := by decide

/-- (C) Bound 1000: refused for the same reason. -/
example : sessionBoot artB1000 = none := by decide

/-- The admitted artifact runs to 7 in the session, so the
    bound-20/bound-23 split is a live acceptance difference,
    not a dead-letter distinction. -/
example : ((sessionRun 2 16 16 artB20).map (fun p => p.1.finished))
    = some [(1, [.int 7])] := by decide
