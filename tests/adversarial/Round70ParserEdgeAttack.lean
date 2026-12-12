import AxiomLang.Parser

open AxiomLang

/-! Lane 3 round 70: adversarial edge sweep of the product parser
    after lane 1 round 83's `hasEmptyGroup` fix (d1dbe15, R67-2).

    * R70-1 (NEW, executed; NOT BROKEN): the `hasEmptyGroup`
      pre-check is complete on every edge probed. It rejects any
      `(` directly followed by `)` in the token list, and the
      tokenizer drops whitespace before that check, so spaced
      empty groups (`"1( )"`, `"1+( )"`, `"( )"`, `"(( ))"`) are
      caught as well. Real grouping still parses (`"((1))"`,
      `"(1)+(2)"`). The check is token-adjacency, so there is no
      way to spell an empty group that the pre-check misses --
      unless the tokenizer itself failed to emit the tokens, which
      no probe here shows.
    * R70-2 (NEW, executed; NOT BROKEN): no other silent-acceptance
      hole in the malformed-input sweep. Doubled / leading /
      trailing operators (`"1++2"`, `"+1"`, `"1+"`, `"2*"`),
      two values with no operator (`"1 2"`), unmatched parens
      (`"1+2)"`, `"((1+2)"`, `"1+2))"`), and value-adjacent
      non-empty groups (`"1(2)"`, `"1(2+3)"` -- juxtaposition is
      rejected, not silently multiplied) are all `none`. The
      yard's drain step (exactly one value, no operator left)
      does the rejecting; the pre-check only had to close the
      one vacuous-`popUntilLParen` hole, and it did.
    * Scope: arithmetic fragment only (`+ - *`, parens, non-negative
      integer literals). `lam` / `app` / `ite` / `repeat` / variables
      are unparsed, as in spec/TEXT-FORMAT.md. All theorems below
      are `by decide` over the product parser.
-/

namespace AxiomProofs.Round70ParserEdge

/-- Spaced empty group after a value is rejected. -/
theorem r70_spaced_empty_group_after_value :
    parse "1( )" = none := by decide

/-- Two empty groups are rejected. -/
theorem r70_two_empty_groups :
    parse "1()()" = none := by decide

/-- Spaced empty group in operator position is rejected. -/
theorem r70_spaced_empty_group_operator_position :
    parse "1+( )" = none := by decide

/-- Nested real grouping still parses. -/
theorem r70_nested_grouping_ok :
    parse "((1))" = some (.litInt 1) := by decide

/-- Adjacent non-empty groups still parse. -/
theorem r70_adjacent_groups_ok :
    parse "(1)+(2)" = some (.add (.litInt 1) (.litInt 2)) := by decide

/-- Doubled operator is rejected. -/
theorem r70_doubled_operator :
    parse "1++2" = none := by decide

/-- Leading operator is rejected. -/
theorem r70_leading_operator :
    parse "+1" = none := by decide

/-- Trailing operator is rejected. -/
theorem r70_trailing_operator :
    parse "1+" = none := by decide

/-- Two values with no operator are rejected. -/
theorem r70_two_values_no_operator :
    parse "1 2" = none := by decide

/-- Unmatched close paren is rejected. -/
theorem r70_unmatched_close_paren :
    parse "1+2)" = none := by decide

/-- Unmatched open paren is rejected. -/
theorem r70_unmatched_open_paren :
    parse "((1+2)" = none := by decide

/-- Extra close paren is rejected. -/
theorem r70_extra_close_paren :
    parse "1+2))" = none := by decide

/-- Trailing operator (other op) is rejected. -/
theorem r70_trailing_star :
    parse "2*" = none := by decide

/-- Value-adjacent non-empty group is rejected (no silent juxtaposition). -/
theorem r70_value_adjacent_group :
    parse "1(2)" = none := by decide

/-- Value-adjacent group with an operator inside is rejected. -/
theorem r70_value_adjacent_group_expr :
    parse "1(2+3)" = none := by decide

/-- Bare empty group is rejected. -/
theorem r70_bare_empty_group :
    parse "()" = none := by decide

/-- Bare spaced empty group is rejected. -/
theorem r70_bare_spaced_empty_group :
    parse "( )" = none := by decide

/-- Nested spaced empty group is rejected. -/
theorem r70_nested_spaced_empty_group :
    parse "(( ))" = none := by decide

#print axioms r70_spaced_empty_group_after_value
#print axioms r70_doubled_operator
#print axioms r70_value_adjacent_group
#print axioms r70_nested_spaced_empty_group

end AxiomProofs.Round70ParserEdge
