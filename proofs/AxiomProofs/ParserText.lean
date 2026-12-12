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
- Text-format spec (round 84, R67-3): `spec/TEXT-FORMAT.md` fixes
  left-associativity, multi-digit literals, and `Char.isWhitespace`-
  tolerant whitespace; the `parse_text_format_*` theorems below are
  the executable form of that spec. Lane 2's `tests/TextToRaw.lean`
  still implements the opposite rules — known deviation, alignment
  is lane 2's work.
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

/-- Text-format spec, decided by lane 1 in round 84 (R67-3,
    `spec/TEXT-FORMAT.md`): unparenthesised chains associate to the
    LEFT. `1+2+3+4` is `((1+2)+3)+4` (bracketing 5), not
    `1+(2+(3+4))`. Left association is the universal convention
    for `+`/`-`/`*` and is what the product parser documents in
    `Parser.lean`. -/
theorem parse_text_format_left_assoc :
    parse "1+2+3+4" =
      some (.add (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) (.litInt 4)) := by
  decide

/-- Text-format spec, decided by lane 1 in round 84 (R67-3):
    multi-digit decimal literals are accepted. Single-digit-only
    literals could not express any literal above 9, so the text
    format would be unusable for real programs. -/
theorem parse_text_format_multi_digit :
    parse "12+3" = some (.add (.litInt 12) (.litInt 3)) ∧
    parse "100+200" = some (.add (.litInt 100) (.litInt 200)) := by
  decide

/-- Text-format spec, decided by lane 1 in round 84 (R67-3):
    whitespace (`Char.isWhitespace` — space, tab, newline, CR)
    between tokens is ignored, including leading and trailing
    whitespace. -/
theorem parse_text_format_whitespace :
    parse "1 + 2" = some (.add (.litInt 1) (.litInt 2)) ∧
    parse "(1+2)+(3+4) " = some EndToEnd.rawAdd ∧
    parse "  (1+2)+(3+4)" = some EndToEnd.rawAdd ∧
    parse "1\t+\n2" = some (.add (.litInt 1) (.litInt 2)) := by
  decide

/-- Text-format spec, decided by lane 1 in round 84 (R67-3; also
    corrects the round-80 post wording "単項マイナス付き"): there
    is NO unary minus in the fragment — `parse "-3+2" = none`,
    per the `Parser.lean` docstring (a negative literal is written
    `0 - n`). -/
theorem parse_text_format_no_unary_minus :
    parse "-3+2" = none ∧
    parse "0-3+2" = some (.add (.sub (.litInt 0) (.litInt 3)) (.litInt 2)) := by
  decide

/-- Text-format spec, lane 1 round 85 addendum (lane 4 (113)
    proposal): the `*`-precedence half of spec rule 1, which the
    four round-84 pins did not cover -- `*` binds tighter than
    `+`/`-`, and `*` chains associate to the left like the others. -/
theorem parse_text_format_precedence :
    parse "2*3+4" = some (.add (.mul (.litInt 2) (.litInt 3)) (.litInt 4)) ∧
    parse "2+3*4" = some (.add (.litInt 2) (.mul (.litInt 3) (.litInt 4))) ∧
    parse "1+2*3+4" =
      some (.add (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) (.litInt 4)) ∧
    parse "2*3*4" = some (.mul (.mul (.litInt 2) (.litInt 3)) (.litInt 4)) ∧
    parse "10-2-3" = some (.sub (.sub (.litInt 10) (.litInt 2)) (.litInt 3)) := by
  decide

/-- Text-format spec, lane 1 round 85 addendum (lane 4 (113)
    proposal): CR is whitespace too -- the round-84 whitespace pin
    covered space / tab / newline but not CR (`Char.isWhitespace`
    includes CR, and the implementation accepts it, as lane 4
    probed: `parse "1\r+\r2" = some (.add 1 2)`). -/
theorem parse_text_format_cr_whitespace :
    parse "1\r+\r2" = some (.add (.litInt 1) (.litInt 2)) ∧
    parse "1\r\n+2" = some (.add (.litInt 1) (.litInt 2)) := by
  decide

end AxiomProofs.ParserText
