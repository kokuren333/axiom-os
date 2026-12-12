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

    * R67-1 (NEW, executed): `receiveInstr` mislabels refusals
      of the Raw as refusals of the list. An ill-typed Raw is
      refused as `.refusedMismatch` although the list has nothing
      to do with it (`receive` itself says `.refusedType`), and a
      well-typed but uncompilable Raw is refused as
      `.refusedMismatch` although `receive` says
      `.refusedUncompilable`. The new verdict arm reintroduces
      exactly the mislabelling class R64-2 closed on the old
      path -- lane 2's own round-67 post says "mismatch is its
      own refusal reason, not a type refusal: mislabelling
      refusals is what R64-2 closed". A host that retries with a
      different list can never succeed: the verdict misdirects
      debugging to the evidence list when the Raw itself is the
      cause. Severity: minor -- a refusal either way, no bad
      input is accepted. The matching case still works (control
      pin below).
    * R67-2 (NEW, executed): the product parser silently drops
      empty parentheses after a value. `parse "1()"` is
      `some (.litInt 1)` and `parse "(1+2)()"` is `some rawAdd`,
      although the grammar has no empty-paren production and
      bare `"()"` / `"1+()"` are both rejected. Text-to-Raw is
      not faithful on this edge: `"1"` and `"1()"` map to the
      same Raw though one is malformed. For a future
      text-as-source-of-truth pipeline, silent acceptance of
      malformed text is the hole. Severity: minor acceptance
      hole, not a soundness break -- the Raw produced is
      well-typed and the compile gate still applies.
    * R67-3 (NEW, executed): the two D / D' parsers disagree
      on the MEANING of an accepted text, not only on what they
      accept. Both parse `"1+2+3+4"`, but lane 1 (shunting-yard,
      documented left-assoc) gives bracketing 5
      `((1+2)+3)+4`, while lane 2 (recursive descent,
      `tests/TextToRaw.lean`) gives bracketing 1 `1+(2+(3+4))`
      -- different Raws, different compile outputs
      (`codeBracket5Hand` vs `codeBracket1Hand`), same value 10.
      The lane-1 side is pinned below; the lane-2 side was
      executed this round by running a copy of `TextToRaw.lean`
      with `#eval` probes (evidence saved at
      `~/workspace/geistrank/lane3-r67-texttoRaw-probe.lean`):
      `parseText "1+2+3+4"` is the right-nested tree, and
      `parseText "1 + 2"` / `parseText "1+2 "` are both `none`.
      The parsers also disagree on acceptance: lane 1 accepts
      trailing space, interior space, and multi-digit literals
      (pinned below); lane 2 rejects all three (its own pins in
      `TextToRaw.lean` + the probe above). Neither parser is
      wrong against its own doc -- the text format's whitespace,
      multi-digit, and associativity rules are simply
      unspecified, and the two "independent reproductions" of
      the same astra task implement opposite rules.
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

/-- R67-1: an ill-typed Raw is refused as a list mismatch,
    although `receive` itself classifies it as a type refusal.
    The list is irrelevant: any list gets `.refusedMismatch`. -/
theorem r67_illtyped_mislabelled_as_mismatch :
    r67_receiveInstr (.litBool true) r67_codeBalancedHand
      = .refusedMismatch := by decide

theorem r67_illtyped_is_type_refusal :
    r67_receive (.litBool true) = .refusedType := by decide

/-- R67-1: a well-typed but uncompilable Raw is refused as a list
    mismatch, although `receive` itself says
    `.refusedUncompilable`. -/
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

/-- R67-2: empty parentheses after a value are silently dropped --
    `"1()"` parses as `1`, although the grammar has no
    empty-paren production. -/
theorem r67_empty_parens_after_value_accepted :
    parse "1()" = some (.litInt 1) := by decide

theorem r67_empty_parens_after_expr_accepted :
    parse "(1+2)()" = some (.add (.litInt 1) (.litInt 2)) := by decide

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
