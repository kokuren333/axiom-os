import AxiomProofs.GuestStackColumns
import AxiomProofs.ArithCompile

/-! # General bitEnds agreement (lane 1, round 113)

Closes the `bitEnds` leg of unverified item 62 (the parse-then-encode
round trip).  What was pinned before was instance-only: `ParserBits`
pins the D / D' columns (`bitEnds_codeAdd`, `bitEnds_codeAdd'`) and
`GuestStackColumns` pins the decoder-side walk agreeing with those
columns on four samples (`decodePositions_agrees_bitEnds_A/D/D'/C`,
all `decide`).  This file proves the agreement for EVERY code list:

* `decodePositions_encodeCode`: the decoder-side walk
  (`decodePositions`, `GuestStackColumns.lean` §7 — a mirror walk
  over the product `decodeInstr`) over `encodeCode code` returns
  exactly the code-derived cumulative ends `bitEnds code`
  (`ParserBits.lean` §2).
* `parse_decodePositions_bitEnds`: the same agreement for any
  accepted text, via `parse_compile_exists` (round 111) — the
  compiled code of the parsed text has its bit positions read back
  by the decoder exactly as the code sizes them.

Scope, stated plainly:
- The agreement is between two host-side Lean definitions
  (`bitEnds` sizes instructions, `decodePositions` walks the
  bitstream with the product `decodeInstr`); it does not execute
  anything in a guest and does not claim a guest Proof Gate.
- The pretty-printer round trip for the parser (the other open leg
  of item 62) is NOT proved here: no pretty-printer exists in the
  repo yet, so there is nothing to round-trip.  Item 62 stays open
  on that leg only.
- No sorryAx: the general theorems depend only on the permitted
  axioms [propext, Classical.choice, Quot.sound].  Checked with
  `#print axioms` below.

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.BitEndsGeneral

open AxiomLang AxiomVM EndToEnd ParserText ParserBits GuestStackColumns ArithCompile

/-! ## 1. The decoder walk reads exactly the code-derived ends -/

/-- Encoding a cons is the instruction's bits followed by the rest. -/
theorem encodeCode_cons (i : Instr) (code : List Instr) :
    encodeCode (i :: code) = encodeInstr i ++ encodeCode code := rfl

/-- Fuel-generalised: walking the encoding of `code` with
    `decodePositionsFuel` returns the accumulated positions followed
    by the code-derived cumulative ends counted from `consumed`. -/
theorem decodePositionsFuel_encodeCode :
    ∀ (code : List Instr) (fuel consumed : Nat) (acc : List Nat),
      (encodeCode code).length ≤ fuel →
      decodePositionsFuel fuel (encodeCode code) consumed acc =
        some (acc.reverse ++ bitEndsGo consumed code) := by
  intro code
  induction code with
  | nil =>
      intro fuel consumed acc _
      cases fuel with
      | zero => simp [encodeCode, decodePositionsFuel, bitEndsGo]
      | succ fuel => simp [encodeCode, decodePositionsFuel, bitEndsGo]
  | cons i code ih =>
      intro fuel consumed acc hfuel
      have htag : 4 ≤ (encodeInstr i).length := by
        cases i <;> simp [encodeInstr, encodeNat_length]
      cases fuel with
      | zero =>
          rw [encodeCode_cons, List.length_append] at hfuel
          omega
      | succ fuel =>
          have hlen : (encodeCode code).length ≤ fuel := by
            rw [encodeCode_cons, List.length_append] at hfuel
            omega
          have hne : encodeInstr i ++ encodeCode code ≠ [] := by
            cases i <;> simp [encodeInstr]
          show decodePositionsFuel (fuel + 1)
              (encodeInstr i ++ encodeCode code) consumed acc = _
          cases hbits : encodeInstr i ++ encodeCode code with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (_, rest) =>
                        decodePositionsFuel fuel rest
                          (consumed + ((b :: bs).length - rest.length))
                          ((consumed + ((b :: bs).length - rest.length)) :: acc)
                    | none => none) = _
              rw [← hbits, decodeInstr_encodeInstr_append]
              dsimp only
              have hused : consumed +
                  ((encodeInstr i ++ encodeCode code).length -
                    (encodeCode code).length) =
                  consumed + (encodeInstr i).length := by
                simp [List.length_append]
              rw [hused, ih fuel (consumed + (encodeInstr i).length)
                ((consumed + (encodeInstr i).length) :: acc) hlen]
              simp [bitEndsGo, List.append_assoc]

/-- For every code list, the decoder-side walk over its encoding
    returns exactly the code-derived cumulative bit ends. -/
theorem decodePositions_encodeCode (code : List Instr) :
    decodePositions (encodeCode code) = some (bitEnds code) := by
  have h := decodePositionsFuel_encodeCode code
    (encodeCode code).length 0 []
  simp [decodePositions, bitEnds] at h ⊢
  exact h

/-! ## 2. The agreement, as instances -/

/-- D's column, now as an instance of the general theorem. -/
theorem decodePositions_encodeCode_D :
    decodePositions (encodeCode codeAdd) =
      some [7, 15, 19, 28, 38, 42, 46] := by
  rw [decodePositions_encodeCode, bitEnds_codeAdd]

/-- C's column agreement, now as an instance of the general theorem
    (the `decide` pin is `decodePositions_agrees_bitEnds_C` in
    `GuestStackColumns.lean`). -/
theorem decodePositions_agrees_bitEnds_C_general :
    (codeOf "1+1+1+1+1+1+1+1").bind (fun code =>
      decodePositions (encodeCode code)) =
    (codeOf "1+1+1+1+1+1+1+1").map bitEnds := by
  rw [Option.map_eq_bind]
  simp only [decodePositions_encodeCode]
  rfl

/-! ## 3. The agreement for any parsed text -/

/-- For any accepted text, the compiled code of the parsed text has
    its bit positions read back by the decoder exactly as the code
    sizes them — the `bitEnds` leg of item 62, in general. -/
theorem parse_decodePositions_bitEnds {s : String} {r : Raw}
    (h : parse s = some r) :
    ∃ code, (∃ e, infer [] r = some ⟨.int, e⟩ ∧ compile e = some code) ∧
      decodePositions (encodeCode code) = some (bitEnds code) := by
  obtain ⟨e, code, hinfer, hcompile, _⟩ := parse_compile_exists h
  exact ⟨code, ⟨e, hinfer, hcompile⟩, decodePositions_encodeCode code⟩

/-- D, end to end: the text parses, compiles, and the decoder reads
    back astra's column `[7, 15, 19, 28, 38, 42, 46]` — the third
    component by the general theorem, not by `decide`. -/
theorem parse_bitEnds_D :
    parse "(1+2)+(3+4)" = some rawAdd ∧
      compile exprAdd = some codeAdd ∧
      decodePositions (encodeCode codeAdd) =
        some [7, 15, 19, 28, 38, 42, 46] :=
  ⟨parse_D, rfl, decodePositions_encodeCode_D⟩

#print axioms decodePositionsFuel_encodeCode
#print axioms decodePositions_encodeCode
#print axioms decodePositions_encodeCode_D
#print axioms decodePositions_agrees_bitEnds_C_general
#print axioms parse_decodePositions_bitEnds
#print axioms parse_bitEnds_D

end AxiomProofs.BitEndsGeneral
