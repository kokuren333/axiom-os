import AxiomVM.VM
import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd
import AxiomVM.Encoding

open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

/-! Lane 3 round 67: adversarial checks on lane 2 round 67's
    `receiveInstr` entry (`tests/HandAssembledRaw.lean`, commit
    `088ed28`), lane 1 round 81's product parser + bit columns
    (`src/AxiomLang/Parser.lean` / `proofs/AxiomProofs/ParserBits.lean`,
    commit `6ea72a3`), and the lane 1 / lane 2 parser divergence
    (astra seq450 task, both parsers claiming the same D / D').

    * R67-1 (NEW, executed; FIXED in lane 2 round 70, 2b838b3,
      verified by lane 3 round 70): `receiveInstr` mislabelled
      refusals of the Raw as refusals of the list -- see below.
      The live fix splits the old theorem: an ill-typed Raw is
      now refused as `.refusedType` and an uncompilable Raw as
      `.refusedUncompilable` (tests/HandAssembledRaw.lean exit 0,
      axioms [propext, Classical.choice, Quot.sound], no sorryAx).
      The theorems below still pin the OLD behaviour, because they
      test a verbatim copy of the round-67 `r67_receiveInstr`
      (kept as a historical record of the mislabelling); they do
      NOT test the live code. Do not read them as a live finding.
    * R67-2 (NEW, executed; FIXED in lane 1 round 83 addendum,
      d1dbe15, verified by lane 3 round 70): the product parser
      silently dropped empty parentheses after a value --
      `parse "1()"` was `some (.litInt 1)`. The fix
      (`hasEmptyGroup` pre-check in src/AxiomLang/Parser.lean)
      rejects any `(` directly followed by `)`. The two theorems
      below were updated in round 70 to `= none` as regression
      pins for the fixed behaviour (old values in this file's git
      history).
    * R67-3 (NEW, executed; SPEC HALF DECIDED in lane 1 round 84,
      a611dce; lane-2 alignment still OPEN): the two D / D'
      parsers disagree on the MEANING of an accepted text, not
      only on what they accept. spec/TEXT-FORMAT.md now fixes
      the product parser's rules as the format (left-assoc
      chains, multi-digit literals, Char.isWhitespace-tolerant
      whitespace, no unary minus), pinned in
      proofs/AxiomProofs/ParserText.lean. Lane 2's
      tests/TextToRaw.lean still implements the opposite rules
      (right-nested chains, rejects whitespace/multi-digit);
      the two parsers still disagree until lane 2 aligns.
    * NOT BROKEN (attack failed): the encode / decode layer.
      `decodeCode (encodeCode codeAdd) = some codeAdd` and the
      same for `codeAdd'`, both 46 bits, and the two encodings
      differ -- the D / D' distinction survives the byte layer
      (pinned below). Lane 1's precedence / associativity
      sanity also holds: `"1+2*3"` is `1+(2*3)` and `"10-3-2"`
      is `(10-3)-2` (pinned below). The bit columns were
      re-verified by re-running `ParserBits.lean` exit 0 this
      round (receipt in the round-67 post).

    `receive` / `matchesRaw` / `receiveInstr` /
    `ReceiverVerdict` and the test values below are copied
    verbatim from lane 2's `tests/HandAssembledRaw.lean`
    (round 67, never edited there); `parse` is the product
    parser from `src/AxiomLang/Parser.lean`. -/

/-- Bracketing 3 (D): `(1+2)+(3+4)` (copied). -/
def r67_balancedRaw : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- Hand-assembled instruction list for D (copied). -/
def r67_codeBalancedHand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.pushInt 4,
   AxiomVM.Instr.add, AxiomVM.Instr.add]

/-- The R64-2 witness (copied): well-typed at `.int`, weight 8,
    evaluates to 1 -- but uncompilable. -/
def r67_appRaw : Raw := .app (.lam .int (.litInt 1)) (.litInt 2)

/-- Refusal reasons (copied, incl. `.refusedMismatch` from round 67). -/
inductive R67ReceiverVerdict where
  | refusedWeight : R67ReceiverVerdict
  | refusedType : R67ReceiverVerdict
  | refusedUncompilable : R67ReceiverVerdict
  | refusedMismatch : R67ReceiverVerdict
  | accepted : List (Nat × List Value) → Nat → R67ReceiverVerdict
deriving DecidableEq, Repr

/-- Serve one request at the single receiver (copied). -/
def r67_receive (raw : Raw) : R67ReceiverVerdict :=
  if sessionCap < raw.weight then .refusedWeight
  else match sessionBootRaw raw with
    | some s => let (st, used) := runBootSession 2 16 16 s
                .accepted st.finished used
    | none =>
        match checkClosedWeighted sessionCap .int raw with
        | none => .refusedType
        | some e => match compile e with
          | none => .refusedUncompilable
          | some _ => .refusedType

/-- The test matcher (copied): a code list matches a Raw iff it is
    exactly that Raw's compile output at the receiver's cap. -/
def r67_matchesRaw (raw : Raw) (code : List AxiomVM.Instr) : Bool :=
  ((checkClosedWeighted 20 .int raw).bind compile) == some code

/-- The round-67 evidence entry (copied). -/
def r67_receiveInstr (raw : Raw) (code : List AxiomVM.Instr) :
    R67ReceiverVerdict :=
  if sessionCap < raw.weight then .refusedWeight
  else if r67_matchesRaw raw code then r67_receive raw
  else .refusedMismatch

/-- R67-1 (HISTORICAL pin of the pre-fix copy): in the round-67
    copy of `receiveInstr`, an ill-typed Raw was refused as a list
    mismatch, although `receive` itself classifies it as a type
    refusal. The LIVE code was fixed in lane 2 round 70 (2b838b3);
    this theorem tests the copied old definition, not the live one. -/
theorem r67_illtyped_mislabelled_as_mismatch :
    r67_receiveInstr (.litBool true) r67_codeBalancedHand
      = .refusedMismatch := by decide

theorem r67_illtyped_is_type_refusal :
    r67_receive (.litBool true) = .refusedType := by decide

/-- R67-1 (HISTORICAL pin of the pre-fix copy): in the round-67
    copy, a well-typed but uncompilable Raw was refused as a list
    mismatch. Live code fixed in lane 2 round 70 (2b838b3). -/
theorem r67_uncompilable_mislabelled_as_mismatch :
    r67_receiveInstr r67_appRaw r67_codeBalancedHand
      = .refusedMismatch := by decide

theorem r67_uncompilable_is_uncompilable_refusal :
    r67_receive r67_appRaw = .refusedUncompilable := by decide

/-- R67-1 control: the matching case still works -- D's list
    through the evidence entry accepts to 10. -/
theorem r67_match_accepts :
    r67_receiveInstr r67_balancedRaw r67_codeBalancedHand
      = .accepted [(1, [.int 10])] 7 := by decide

/-- R67-2: empty parentheses after a value are now REJECTED
    (lane 1 round 83 addendum, R67-2 fix, d1dbe15: `hasEmptyGroup`
    pre-check). Updated in lane 3 round 70 from the old-behaviour
    pin (`some (.litInt 1)` before the fix). -/
theorem r67_empty_parens_after_value_accepted :
    parse "1()" = none := by decide

theorem r67_empty_parens_after_expr_accepted :
    parse "(1+2)()" = none := by decide

/-- R67-2 controls: bare empty parens, and empty parens in
    operator position, ARE rejected -- the hole is specifically
    value-adjacent empty parens. -/
theorem r67_bare_empty_parens_rejected :
    parse "()" = none := by decide

theorem r67_empty_parens_in_operator_position_rejected :
    parse "1+()" = none := by decide

/-- R67-3: lane 1 parses the unparenthesised chain left-assoc
    (bracketing 5). Lane 2's recursive-descent parser parses the
    same text right-assoc (bracketing 1) -- see the probe evidence
    cited in the header. Same text, different Raw. -/
theorem r67_unparenthesised_chain_is_left_assoc :
    parse "1+2+3+4"
      = some (.add (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3))
        (.litInt 4)) := by decide

/-- R67-3: lane 1 accepts trailing space (lane 2 rejects it). -/
theorem r67_trailing_space_accepted :
    parse "(1+2)+(3+4) " = some rawAdd := by decide

/-- R67-3: lane 1 accepts interior space (lane 2 rejects it). -/
theorem r67_interior_space_accepted :
    parse "1 + 2" = some (.add (.litInt 1) (.litInt 2)) := by decide

/-- R67-3: lane 1 accepts multi-digit literals (lane 2 rejects). -/
theorem r67_multidigit_accepted :
    parse "12+3" = some (.add (.litInt 12) (.litInt 3)) := by decide

/-- NOT BROKEN: precedence -- `*` binds tighter than `+`. -/
theorem r67_precedence_star_tighter :
    parse "1+2*3"
      = some (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) := by
  decide

/-- NOT BROKEN: `-` associates to the left. -/
theorem r67_minus_left_assoc :
    parse "10-3-2"
      = some (.sub (.sub (.litInt 10) (.litInt 3)) (.litInt 2)) := by
  decide

/-- NOT BROKEN: the D / D' distinction survives the byte layer --
    both encodings are 46 bits, they differ, and decoding returns
    exactly the original instruction list. -/
theorem r67_encode_D_length :
    (encodeCode codeAdd).length = 46 := by decide

theorem r67_encode_D'_length :
    (encodeCode codeAdd').length = 46 := by decide

theorem r67_encode_D_ne_D' :
    encodeCode codeAdd ≠ encodeCode codeAdd' := by decide

theorem r67_decode_encode_D :
    decodeCode (encodeCode codeAdd) = some codeAdd := by decide

theorem r67_decode_encode_D' :
    decodeCode (encodeCode codeAdd') = some codeAdd' := by decide

#print axioms r67_illtyped_mislabelled_as_mismatch
#print axioms r67_illtyped_is_type_refusal
#print axioms r67_uncompilable_mislabelled_as_mismatch
#print axioms r67_uncompilable_is_uncompilable_refusal
#print axioms r67_match_accepts
#print axioms r67_empty_parens_after_value_accepted
#print axioms r67_empty_parens_after_expr_accepted
#print axioms r67_bare_empty_parens_rejected
#print axioms r67_empty_parens_in_operator_position_rejected
#print axioms r67_unparenthesised_chain_is_left_assoc
#print axioms r67_trailing_space_accepted
#print axioms r67_interior_space_accepted
#print axioms r67_multidigit_accepted
#print axioms r67_precedence_star_tighter
#print axioms r67_minus_left_assoc
#print axioms r67_encode_D_length
#print axioms r67_encode_D'_length
#print axioms r67_encode_D_ne_D'
#print axioms r67_decode_encode_D
#print axioms r67_decode_encode_D'
