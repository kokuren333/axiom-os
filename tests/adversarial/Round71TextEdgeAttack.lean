import AxiomLang.Parser

open AxiomLang

/-! Lane 3 round 71: adversarial edge sweep of the two parsers
    after lane 2 round 71 (`9ef737c`) aligned `tests/TextToRaw.lean`
    to the decided text format (`spec/TEXT-FORMAT.md`).

    * R71-2 (NEW, executed; NOT BROKEN): no parser disagreement
      on the 35-edge + 8-stress sweep. Every edge below was
      checked both ways — `parseText s = parse s` — with the
      scratch probe (verbatim copy of `tests/TextToRaw.lean` plus
      `#eval` comparison, `lake env lean` exit 0, saved at
      `~/workspace/geistrank/lane3-r71-text-probe2.lean` and
      `lane3-r71-text-probe3.lean`). The sweep covers trailing /
      doubled / leading operators, two values with no operator,
      unmatched parens, juxtaposition, CR whitespace, leading
      zeros, precedence and left-associativity mixes, and
      whitespace-only input. The stress cases (200-deep nesting,
      500-term chains) agree too — `parseText`'s fuel
      (`5 * toks.length + 5`) does not cut off any well-formed
      input at those sizes, and lane 1's parser agrees.
    * The committed pins below are the same edges stated for
      lane 1's product parser (`parse`), so the sweep stays
      re-runnable without importing the lane-2 test file (test
      files are not modules). The `parseText` side of each edge
      is covered by the probe run cited above plus lane 2's own
      14 agreement pins in `tests/TextToRaw.lean`.
    * Scope: arithmetic fragment only (`+ - *`, parens,
      non-negative integer literals), as in `spec/TEXT-FORMAT.md`.
-/

namespace AxiomProofs.Round71TextEdge

/-- Trailing close paren is rejected. -/
theorem r71_trailing_rparen : parse "1+2)" = none := by decide

/-- Unclosed open paren is rejected. -/
theorem r71_unclosed_lparen : parse "((1" = none := by decide

/-- Two values with no operator are rejected. -/
theorem r71_two_values : parse "1 2" = none := by decide

/-- Doubled operator with whitespace is rejected. -/
theorem r71_doubled_operator_ws : parse "1 + + 2" = none := by decide

/-- Leading operator is rejected. -/
theorem r71_leading_operator : parse "+1" = none := by decide

/-- Trailing operator is rejected. -/
theorem r71_trailing_minus : parse "1-" = none := by decide

/-- Trailing star is rejected. -/
theorem r71_trailing_star : parse "1*" = none := by decide

/-- Doubled star is rejected. -/
theorem r71_doubled_star : parse "1**2" = none := by decide

/-- Trailing star after an operator chain is rejected. -/
theorem r71_trailing_star_chain : parse "1+2*" = none := by decide

/-- Unary minus after a binary operator is rejected. -/
theorem r71_plus_minus : parse "1+-2" = none := by decide

/-- Unary plus after a binary operator is rejected. -/
theorem r71_minus_plus : parse "1-+2" = none := by decide

/-- Doubled close paren is rejected. -/
theorem r71_double_rparen : parse "(1+2))" = none := by decide

/-- Unclosed double open is rejected. -/
theorem r71_double_lparen_unclosed : parse "((1+2)" = none := by decide

/-- CR is whitespace between tokens. -/
theorem r71_cr_whitespace : parse "1\r+2" = some (.add (.litInt 1) (.litInt 2)) := by decide

/-- Zero literal parses. -/
theorem r71_zero : parse "0" = some (.litInt 0) := by decide

/-- Leading zeros collapse to the value. -/
theorem r71_leading_zeros : parse "007" = some (.litInt 7) := by decide

/-- Precedence mix: `*` binds tighter, chain is left-assoc. -/
theorem r71_precedence_mix : parse "1+2*3*4+5" =
    some (.add (.add (.litInt 1) (.mul (.mul (.litInt 2) (.litInt 3)) (.litInt 4))) (.litInt 5)) := by decide

/-- Subtraction chain is left-assoc. -/
theorem r71_sub_chain : parse "10-3-2" =
    some (.sub (.sub (.litInt 10) (.litInt 3)) (.litInt 2)) := by decide

/-- Multiplication chain is left-assoc. -/
theorem r71_mul_chain : parse "2*3*4" =
    some (.mul (.mul (.litInt 2) (.litInt 3)) (.litInt 4)) := by decide

/-- Parenthesised product inside a sum. -/
theorem r71_paren_product : parse "1+(2*3)+4" =
    some (.add (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) (.litInt 4)) := by decide

/-- Whitespace before an operator is ignored. -/
theorem r71_space_before_op : parse "1 +2" = some (.add (.litInt 1) (.litInt 2)) := by decide

/-- Whitespace after an operator is ignored. -/
theorem r71_space_after_op : parse "2 + 1" = some (.add (.litInt 2) (.litInt 1)) := by decide

/-- Whitespace-only input is rejected. -/
theorem r71_whitespace_only : parse "  " = none := by decide

/-- Trailing whitespace after a complete expression is accepted. -/
theorem r71_trailing_ws : parse "1 + 2 " = some (.add (.litInt 1) (.litInt 2)) := by decide

/-- A single parenthesised literal parses. -/
theorem r71_single_paren : parse "(1)" = some (.litInt 1) := by decide

/-- Doubly parenthesised sum parses. -/
theorem r71_double_paren_sum : parse "((1+2))" =
    some (.add (.litInt 1) (.litInt 2)) := by decide

/-- Ten-term chain, left-assoc. -/
theorem r71_chain_ten : parse "1+2+3+4+5+6+7+8+9+10" =
    some (.add (.add (.add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) (.litInt 4)) (.litInt 5)) (.litInt 6)) (.litInt 7)) (.litInt 8)) (.litInt 9)) (.litInt 10)) := by decide

/-- Product of a parenthesised sum. -/
theorem r71_product_of_sum : parse "1*(2+3)" =
    some (.mul (.litInt 1) (.add (.litInt 2) (.litInt 3))) := by decide

/-- Product of two parenthesised sums. -/
theorem r71_product_of_sums : parse "((1+2)*(3+4))" =
    some (.mul (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))) := by decide

/-- Large multi-digit literals. -/
theorem r71_large_literals : parse "1000000+2000000" =
    some (.add (.litInt 1000000) (.litInt 2000000)) := by decide

/-- Mixed `+`/`-` chain, left-assoc. -/
theorem r71_mixed_add_sub : parse "1-2+3" =
    some (.add (.sub (.litInt 1) (.litInt 2)) (.litInt 3)) := by decide

/-- Subtraction chain, left-assoc. -/
theorem r71_sub_chain_3 : parse "3-2-1" =
    some (.sub (.sub (.litInt 3) (.litInt 2)) (.litInt 1)) := by decide

/-- Product then subtraction. -/
theorem r71_mul_then_sub : parse "2*3-4" =
    some (.sub (.mul (.litInt 2) (.litInt 3)) (.litInt 4)) := by decide

/-- Sum then product-subtraction. -/
theorem r71_add_mul_sub : parse "1+2-3*4" =
    some (.sub (.add (.litInt 1) (.litInt 2)) (.mul (.litInt 3) (.litInt 4))) := by decide

end AxiomProofs.Round71TextEdge
