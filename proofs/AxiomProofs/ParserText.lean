import AxiomProofs.EndToEnd
import AxiomLang.Parser

/-! # D / D' syntax trees from text (lane 1, round 80; astra seq450)

Astra seq450 (thread 11) assigns lane 1: produce the D / D'
syntax trees FROM TEXT — do not re-create the five hand-assembled
bracketings of `tests/HandAssembledRaw.lean`.

`AxiomLang.parse` (src/AxiomLang/Parser.lean) is the arithmetic-
fragment text parser.  The pins below check, by `decide`, that
parsing the two parenthesised strings yields EXACTLY the
hand-assembled `Raw` terms of `AxiomProofs.EndToEnd` (round 77/78),
so the text-to-`Raw` step is now covered for D and D', and the
parsed text feeds the existing end-to-end chain: the checker
accepts the parsed D at `.int` (`parse_D_accepted`), hence it
evaluates to 10, compiles to 7 instructions, and runs to `.int 10`
by the round-77/78 theorems on `rawAdd` / `exprAdd` / `codeAdd`.

Scope, stated plainly:
- Only the arithmetic fragment is parsed (`+ - *`, parens, int
  literals). `lam` / `app` / `ite` / `repeat` / variables are not
  parsed yet.
- The pins are instance checks (`decide` on the two strings), not
  a general parser-correctness theorem (e.g. `parse` never failing
  on tokenisable input, or a pretty-printer round trip). Those are
  open; see `spec/status/unverified.json`.
- No sorryAx: the pins below depend only on the permitted axioms
  [propext, Classical.choice, Quot.sound]. Checked with
  `#print axioms` (see the round-80 post).

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.ParserText

open AxiomLang AxiomVM

/-- Parsing `"(1+2)+(3+4)"` yields exactly the hand-assembled D. -/
theorem parse_D : parse "(1+2)+(3+4)" = some EndToEnd.rawAdd := by decide

/-- Parsing `"(1+(2+3))+4"` yields exactly the hand-assembled D'. -/
theorem parse_D' : parse "(1+(2+3))+4" = some EndToEnd.rawAdd' := by decide

/-- The two texts parse to different trees: parenthesization is
    visible at the text level, not only in the hand-assembled terms. -/
theorem parse_distinguishes_assoc :
    parse "(1+2)+(3+4)" ≠ parse "(1+(2+3))+4" := by decide

/-- The parsed D is accepted by the checker at `.int` — the text
    now feeds the round-77 end-to-end chain. -/
theorem parse_D_accepted :
    (parse "(1+2)+(3+4)").bind (infer []) = some ⟨.int, EndToEnd.exprAdd⟩ := by
  rw [parse_D]; rfl

/-- The parsed D' is accepted by the checker at `.int`. -/
theorem parse_D'_accepted :
    (parse "(1+(2+3))+4").bind (infer []) = some ⟨.int, EndToEnd.exprAdd'⟩ := by
  rw [parse_D']; rfl

/-- Empty groups are rejected (lane 3 R67-2): the shunting-yard
    used to drop a bare `()` silently (`popUntilLParen` succeeds
    vacuously), so `parse "1()"` returned `some (litInt 1)`.
    `hasEmptyGroup` in `AxiomLang.Parser` rejects any `(` directly
    followed by `)`. -/
theorem parse_rejects_empty_group :
    parse "1()" = none ∧
    parse "(1+2)()" = none ∧
    parse "()" = none ∧
    parse "1+()" = none ∧
    parse "(1+())" = none := by
  decide

/-- Non-empty nested parens still parse (regression guard for the
    empty-group fix: the fix must not reject real grouping). -/
theorem parse_nested_parens_ok :
    parse "((1+2)+(3+4))" = some EndToEnd.rawAdd ∧
    parse "((1))" = some (.litInt 1) := by
  decide

/-- The parser rejects trailing tokens instead of silently
    truncating the input. -/
theorem parse_rejects_trailing :
    parse "(1+2) 3" = none := by decide

/-- The parser rejects an unsupported character instead of
    silently skipping it. -/
theorem parse_rejects_unknown_char :
    parse "1 $ 2" = none := by decide

/-- Precedence pin: `*` binds tighter than `+`. -/
theorem parse_precedence :
    parse "1+2*3" = some (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) := by
  decide

/-- Left-association pin: `1-2-3` is `(1-2)-3`. -/
theorem parse_left_assoc :
    parse "1-2-3" = some (.sub (.sub (.litInt 1) (.litInt 2)) (.litInt 3)) := by
  decide

end AxiomProofs.ParserText
