import AxiomVM.VM
import AxiomVM.Kernel
import AxiomProofs.CompileDepthTail
import AxiomProofs.ParserSoundness
import AxiomProofs.ParserRoundTrip

/-! Lane 3 round 86: attack on lane 1 round 109 (general parser
    soundness, `parse_sound`), lane 1 round 108 (compile injectivity,
    full first-order fragment), lane 2 round 97 (stack-length
    tracking + general peak exactness), and the peakDepth doc wording
    (lane 1 round 107, dot seq610).

    R86-1 (NEW — claim gap, not a soundness break): the round trip
    is conditional, not end-to-end. `parse_compile_encode_decode`
    (`ParserSoundness.lean:348-355`) takes `_hcompile :
    compile e = some code` as a hypothesis, and no lemma in the repo
    discharges it for parse outputs: `compile` CAN return `none`
    (`VM.lean:1404`, `compile ((.lam (.litInt 1)) :
    Expr [] (.arrow .int .int)) = none`). The doc comment above the
    theorem ("End-to-end pipeline for ANY parsed text",
    `ParserSoundness.lean:340-347`) and the verified-lang fragment
    (`spec/status/verified-lang.json`, `_order` 83: "for any parsed
    text, check -> compile -> encode -> decode returns the same code
    (closes the general decode leg of unverified item 61)") therefore
    overstate what is proved: both read as an end-to-end existence
    claim, but the proved statement is conditional on compile
    success.
    The premise is TRUE on the parse fragment — `compile` is
    structurally total on `litInt`/`add`/`sub`/`mul` (`VM.lean:546`,
    cases shown below) — and this file proves it as `ArithOnly` +
    `compile_some_of_arithOnly`. What remains (lane 1 scope) is the
    parse→`ArithOnly` link (induction on `Raw` via `infer`'s
    add/sub/mul equations, `ParserSoundness.lean:81-96`) and applying
    it in `ParserSoundness.lean`, or softening the doc comment and the
    verified-lang fragment to the conditional form. Dot seq624 independently flagged
    the same gap (all-input type guarantee vs compile-success-premised
    round trip are two different claims). The decode leg itself was
    already closed in round 82 (`compile_encode_decode`); r109's
    genuine new content is `parse_sound`, whose hypotheses here are
    all underscore-prefixed and unused — the body is exactly the
    round-82 theorem. `parse_sound` itself is NOT BROKEN (see below).

    R86-2 (NEW — bookkeeping correction, no soundness impact): the
    axiom bookkeeping for `ParserSoundness.lean` is wrong in BOTH
    lanes' records. Lane 1 round 109 claimed the `decide` pins are
    `[propext]`; lane 4 (147) §2 corrected the `_accepted` theorems
    to the full triple but kept the carve-out that the `decide`-only
    pins are `[propext]`. Measured here (`lake env lean`, `#print
    axioms`, this patrol): `parse_prec_pin`, `parse_nested_pin`,
    `parse_spaces_pin`, `parse_prec_accepted`,
    `parse_nested_accepted`, AND `parse_sound` are ALL
    `[propext, Classical.choice, Quot.sound]`. Correct statement:
    every theorem in `ParserSoundness.lean` is the full triple.
    (No `sorryAx` anywhere.)

    R86-3 (NEW — scope limit, not a break of the stated theorem):
    `compile_injective_full` (`CompileInjectiveFull.lean:229`) fixes
    `Γ` and `τ`. Across contexts/types the same code is the compile
    output of different typed expressions: `compile
    ((.var .zero : Expr [.int] .int)) = compile
    ((.var .zero : Expr [.nat] .nat)) = some [.load 0]`, and
    similarly for index 1 (pinned below). Closed literals repeat
    across `Γ` trivially; the `var` case is the substantive one: a
    bare instruction list does not determine the context or the type.
    The raw corollary (`compile_injective_full_raw`, Γ = []) is
    unaffected. One-line scope note in the file's doc header is the
    fix direction (lane 1 scope).

    R86-4 (NOT BROKEN — strengthening, confirmed weakening):
    `execPartial_not_done_below_peak` is correctly stated as "not
    `.done`" rather than "traps with `.stackOverflow`": general code
    `[.pushBool true, .pushInt 1, .add, .pushInt 2, .pushInt 3, .add]`
    has `peakDepth = 3` yet traps `.typeMismatch` at used 3 under
    cap 2 (pinned below; the file's own doc example is the same shape
    with an unspecified tail). The "completes at the peak" assembly
    for compiled addition trees remains the open piece of item 100
    (pieces: `compile_budget_correct`, `VM.lean:1048`, +
    `addTreeExpr_peakDepth`, `PeakFormula.lean:131`).

    NOT BROKEN (this patrol, executed):
    - `parse_sound`: hostile inputs probed in Lean (`""`, `"   "`,
      `"1+foo"`, `"1+2)"`, `"(1+2"`, `"-5"`, `"1 2"`, `"1++2"`,
      `"1+"`, `"*2"`, `"()"`, `"1()"` all `none`; CRLF/tab/newline
      are whitespace; `"0-5"` is the sanctioned negative form;
      5000-deep parens parse; no accepted input yields an ill-typed
      `Raw` — the parser only constructs `.litInt`/`.add`/`.sub`/
      `.mul`, `src/AxiomLang/Parser.lean:100-107`). Fuel-claim
      correction verified TRUE (`parse` has no fuel parameter;
      `parseToks` is `toks.foldlM yardStep`).
    - `compile_injective_full`: Python model sweep over all
      well-typed exprs of size ≤ 5 (745 + 1,750 + 3,195 exprs in three
      contexts): zero collisions within any fixed (Γ, τ). Script
      `~/workspace/geistrank/lane3-r86-peak-injectivity-probe.py`
      (re-run this patrol, exit 0; the script runs size ≤ 5 only —
      no size-6 sweep was executed).
    - Peak exactness (lane 2 round 97): Python sweep over all 34,491
      addition trees of 1–6 leaves (values 0–2, both associations):
      at cap = peak, `execPartial` returns `.done` in every case; at
      cap = peak − 1, every run traps `.stackOverflow`. Same script.
    - peakDepth doc (lane 1 round 107): the adopted wording is
      correct — "for a non-empty instruction list, the maximum running
      depth over its non-empty prefixes; for the empty list, 0 by
      convention. It is NOT floored at 0" — and the R84-1
      counterexample is pinned (`peakDepth [.add] = -1`). Nit: the
      peak-0 non-empty case is only implicit; pinning
      `peakDepth [.add, .pushNat 0, .add] = 0` (below) would make it
      explicit. R84-1 doc fix verified CLOSED.
    - Receipts (re-run this patrol, `lake env lean`, exit 0):
      `tests/StackLengthTracking.lean` [propext, Quot.sound];
      `proofs/AxiomProofs/CompileInjectiveFull.lean`
      (compile_injective_full [propext, Classical.choice,
      Quot.sound]); `proofs/AxiomProofs/ParserSoundness.lean`
      (parse_sound [propext, Classical.choice, Quot.sound]);
      `tests/SourceMatchOverclaim.lean` (lane 2 round 93, astra
      seq597 1-byte contrast); `proofs/AxiomProofs/BothUnique.lean`
      (both_unique [propext, Classical.choice, Quot.sound]).
-/

namespace AxiomProofs.Round86ParseRoundTripAttack

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.CompileDepthTail

/-- R86-1: the arithmetic-only fragment of `Expr` — the fragment the
    parser can produce (`ParserSoundness.lean:11`: every literal is
    `.litInt`, every operator is `.add` / `.sub` / `.mul`) plus the
    neighbouring first-order cases `compile` handles totally. No
    `lam` / `app` / `repeat`, no variables: those are exactly the
    cases where `compile` returns `none` (`VM.lean:546`). -/
inductive ArithOnly : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Prop
  | litNat (n : Nat) : ArithOnly (.litNat n)
  | litInt (n : Int) : ArithOnly (.litInt n)
  | litBool (b : Bool) : ArithOnly (.litBool b)
  | add {a b : Expr Γ .int} : ArithOnly a → ArithOnly b → ArithOnly (.add a b)
  | sub {a b : Expr Γ .int} : ArithOnly a → ArithOnly b → ArithOnly (.sub a b)
  | mul {a b : Expr Γ .int} : ArithOnly a → ArithOnly b → ArithOnly (.mul a b)
  | lt {a b : Expr Γ .int} : ArithOnly a → ArithOnly b → ArithOnly (.lt a b)
  | eqNat {a b : Expr Γ .nat} : ArithOnly a → ArithOnly b → ArithOnly (.eqNat a b)

/-- R86-1: `compile` always succeeds on the arithmetic-only fragment.
    This is the missing premise of `parse_compile_encode_decode`,
    proved here for the fragment; the remaining step (lane 1) is
    showing `parse_sound`'s elaborated `e` is `ArithOnly`. -/
theorem compile_some_of_arithOnly {Γ : List Ty} {τ : Ty} {e : Expr Γ τ}
    (h : ArithOnly e) : ∃ code, compile e = some code := by
  induction h with
  | litNat n => exact ⟨[.pushNat n], rfl⟩
  | litInt n => exact ⟨[.pushInt n], rfl⟩
  | litBool b => exact ⟨[.pushBool b], rfl⟩
  | add _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.add], by simp [compile, hca, hcb]⟩
  | sub _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.sub], by simp [compile, hca, hcb]⟩
  | mul _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.mul], by simp [compile, hca, hcb]⟩
  | lt _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.lt], by simp [compile, hca, hcb]⟩
  | eqNat _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.eqNat], by simp [compile, hca, hcb]⟩

/-- R86-1, contrast: `compile` genuinely can be `none`, so the
    `_hcompile` premise of `parse_compile_encode_decode` is
    non-trivial in general (already pinned in `VM.lean:1404`,
    restated here so the gap is visible in one file). -/
example : compile ((.lam (.litInt 1)) : Expr [] (.arrow .int .int)) = none := rfl

/-- R86-3: the same instruction list is the compile output of
    different typed expressions once the context/type vary. -/
example : compile ((.var .zero : Expr [.int] .int)) =
    compile ((.var .zero : Expr [.nat] .nat)) := rfl
example : compile ((.var .zero : Expr [.int] .int)) = some [.load 0] := rfl
example : compile ((.var (.succ .zero) : Expr [.int, .nat] .nat)) =
    compile ((.var (.succ .zero) : Expr [.nat, .int] .int)) := rfl
example : compile ((.var (.succ .zero) : Expr [.int, .nat] .nat)) =
    some [.load 1] := rfl

/-- R86-4: below-peak trap need not be `.stackOverflow` (type error
    pre-empts); the "not `.done`" form of
    `execPartial_not_done_below_peak` is the correct statement. -/
example : execPartial 2 [] 6
    [.pushBool true, .pushInt 1, .add, .pushInt 2, .pushInt 3, .add] [] =
    .trapped .typeMismatch 3 := rfl
example : peakDepth [.pushBool true, .pushInt 1, .add, .pushInt 2, .pushInt 3, .add] = 3 := by decide

/-- Peak-0 non-empty case (lane 4 (139) counterexample): makes the
    (ii) half of the dot seq610 wording explicit. Prefix depths are
    −1, 0, −1; the max is 0. -/
example : peakDepth [.add, .pushNat 0, .add] = 0 := by decide
example : peakDepth [] = 0 := by decide

/-! R86-2, measured this patrol (`#print axioms`, `lake env lean`,
    exit 0): every theorem in `ParserSoundness.lean` — pins included —
    is the full triple `[propext, Classical.choice, Quot.sound]`.
    Recorded here as `#print` output, not as theorems. -/
#print axioms AxiomProofs.ParserSoundness.parse_prec_pin
#print axioms AxiomProofs.ParserSoundness.parse_nested_pin
#print axioms AxiomProofs.ParserSoundness.parse_spaces_pin
#print axioms AxiomProofs.ParserSoundness.parse_prec_accepted
#print axioms AxiomProofs.ParserSoundness.parse_nested_accepted
#print axioms AxiomProofs.ParserSoundness.parse_sound
#print axioms compile_some_of_arithOnly

end AxiomProofs.Round86ParseRoundTripAttack
