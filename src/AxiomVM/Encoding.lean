import AxiomVM.VM

/-!
# AxiomVM binary encoding (M2, third slice)

First two slices executed an abstract instruction list.  A Proof Gate
and (later) a bare-metal loader cannot consume an abstract list: they
consume bytes/bits from an untrusted source.  This slice fixes the
serialization interface and proves its round-trip:

- `encodeCode : List Instr → List Bool` (a bitstream; packing bits
  into bytes is a separate, mechanical step not done here);
- `decodeCode : List Bool → Option (List Instr)`, total, rejecting
  truncated input, unknown tags and the non-canonical negative zero
  with `none` instead of guessing;
- `decodeCode_encodeCode`: decoding an encoding returns exactly the
  original code (no instruction is lost, altered or invented);
- `runEncoded_encodeCode` / `budget_runEncoded_correct`: running the
  encoded form is running the code, so the M2 budget theorem applies
  to serialized programs unchanged.

Encoding v0 is deliberately simple, and its cost is stated honestly:
natural-number immediates are unary (`n` one-bits then a zero-bit),
so the encoding of `pushNat n` is `n + 5` bits.  That is exponential
in the bit-length of large literals and is NOT a suitable final
format for large immediates.  It is a verified reference format that
fixes the interface (`encode`/`decode` round-trip, rejection of
malformed input); a compact variable-length encoding (e.g. LEB128)
must prove the same interface theorems before replacing it.  No
claim is made here about byte packing, alignment, or a file format
header: those are not built yet (see `spec/VM.md`).
-/

namespace AxiomVM

/-! ## Natural numbers: unary, zero-terminated -/

/-- Unary encoding: `n` one-bits followed by a zero-bit. -/
def encodeNat (n : Nat) : List Bool :=
  List.replicate n true ++ [false]

/-- Decode a unary natural; `none` on truncation (no terminating
zero-bit before the input ends). -/
def decodeNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decodeNat rest).map fun (n, r) => (n + 1, r)

theorem decodeNat_encodeNat_append (n : Nat) (rest : List Bool) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show decodeNat (true :: (encodeNat n ++ rest)) = _
      simp [decodeNat, ih]

/-- The unary encoding is canonical: any successful decode consumed
exactly the encoding of the value it returned.  Together with the
tag/int canonicality below this gives `encodeCode_decodeCode`:
accepted bitstreams have exactly one meaning and one spelling. -/
theorem decodeNat_canonical {bits rest : List Bool} {n : Nat}
    (h : decodeNat bits = some (n, rest)) :
    bits = encodeNat n ++ rest := by
  induction bits generalizing n rest with
  | nil => simp [decodeNat] at h
  | cons b bits ih =>
      cases b with
      | false =>
          simp [decodeNat] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | true =>
          simp only [decodeNat, Option.map_eq_some_iff] at h
          obtain ⟨⟨m, r⟩, hm, hEq⟩ := h
          simp at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          rw [ih hm]
          rfl

theorem encodeNat_length (n : Nat) :
    (encodeNat n).length = n + 1 := by
  simp [encodeNat]

/-! ## Integers: sign bit + unary magnitude -/

/-- Sign bit (`false` = non-negative) then unary magnitude.
Negative zero has no encoding: `0` encodes with sign `false`. -/
def encodeInt : Int → List Bool
  | .ofNat n => false :: encodeNat n
  | .negSucc n => true :: encodeNat (n + 1)

/-- Decode a signed integer; rejects truncation and the
non-canonical negative zero (sign `true`, magnitude `0`). -/
def decodeInt : List Bool → Option (Int × List Bool)
  | [] => none
  | false :: rest => (decodeNat rest).map fun (n, r) => ((n : Int), r)
  | true :: rest =>
      (decodeNat rest).bind fun (n, r) =>
        if n = 0 then none else some (-(n : Int), r)

theorem decodeInt_encodeInt_append (i : Int) (rest : List Bool) :
    decodeInt (encodeInt i ++ rest) = some (i, rest) := by
  cases i with
  | ofNat n =>
      show decodeInt (false :: (encodeNat n ++ rest)) = _
      simp [decodeInt, decodeNat_encodeNat_append]
  | negSucc n =>
      show decodeInt (true :: (encodeNat (n + 1) ++ rest)) = _
      simp [decodeInt, decodeNat_encodeNat_append]
      omega

theorem decodeInt_canonical {bits rest : List Bool} {i : Int}
    (h : decodeInt bits = some (i, rest)) :
    bits = encodeInt i ++ rest := by
  cases bits with
  | nil => simp [decodeInt] at h
  | cons b bits =>
      cases b with
      | false =>
          simp only [decodeInt, Option.map_eq_some_iff] at h
          obtain ⟨⟨n, r⟩, hn, hEq⟩ := h
          simp at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          rw [decodeNat_canonical hn]
          rfl
      | true =>
          simp only [decodeInt, Option.bind_eq_some_iff] at h
          obtain ⟨⟨n, r⟩, hn, hEq⟩ := h
          split at hEq
          · simp at hEq
          · simp at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            rw [decodeNat_canonical hn]
            cases n with
            | zero => contradiction
            | succ n =>
                show true :: (encodeNat (n + 1) ++ r) =
                  encodeInt (-((n + 1 : Nat) : Int)) ++ r
                rfl

/-! ## Instructions: 4-bit tag + immediate -/

/-- 4-bit tag, then the immediate if any.  Tags `1010`–`1111` are
unassigned and rejected by `decodeInstr`. -/
def encodeInstr : Instr → List Bool
  | .pushNat n => [false, false, false, false] ++ encodeNat n
  | .pushInt i => [false, false, false, true] ++ encodeInt i
  | .pushBool b => [false, false, true, false, b]
  | .load i => [false, false, true, true] ++ encodeNat i
  | .add => [false, true, false, false]
  | .sub => [false, true, false, true]
  | .mul => [false, true, true, false]
  | .lt => [false, true, true, true]
  | .eqNat => [true, false, false, false]
  | .select => [true, false, false, true]

/-- Decode one instruction.  `none` on truncation (including a
truncated immediate) and on unassigned tags. -/
def decodeInstr : List Bool → Option (Instr × List Bool)
  | a :: b :: c :: d :: rest =>
      match a, b, c, d with
      | false, false, false, false =>
          (decodeNat rest).map fun (n, r) => (.pushNat n, r)
      | false, false, false, true =>
          (decodeInt rest).map fun (i, r) => (.pushInt i, r)
      | false, false, true, false =>
          match rest with
          | b :: r => some (.pushBool b, r)
          | [] => none
      | false, false, true, true =>
          (decodeNat rest).map fun (i, r) => (.load i, r)
      | false, true, false, false => some (.add, rest)
      | false, true, false, true => some (.sub, rest)
      | false, true, true, false => some (.mul, rest)
      | false, true, true, true => some (.lt, rest)
      | true, false, false, false => some (.eqNat, rest)
      | true, false, false, true => some (.select, rest)
      | _, _, _, _ => none
  | _ => none

theorem decodeInstr_encodeInstr_append (i : Instr) (rest : List Bool) :
    decodeInstr (encodeInstr i ++ rest) = some (i, rest) := by
  cases i with
  | pushNat n =>
      simp [encodeInstr, decodeInstr, decodeNat_encodeNat_append]
  | pushInt i =>
      simp [encodeInstr, decodeInstr, decodeInt_encodeInt_append]
  | pushBool b =>
      cases b <;> rfl
  | load i =>
      simp [encodeInstr, decodeInstr, decodeNat_encodeNat_append]
  | add => rfl
  | sub => rfl
  | mul => rfl
  | lt => rfl
  | eqNat => rfl
  | select => rfl

theorem decodeInstr_canonical {bits rest : List Bool} {i : Instr}
    (h : decodeInstr bits = some (i, rest)) :
    bits = encodeInstr i ++ rest := by
  match bits, h with
  | a :: b :: c :: d :: tail, h =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp only [decodeInstr] at h
      all_goals
        solve
          | simp at h
          | (obtain ⟨⟨n, r⟩, hn, hEq⟩ :=
              Option.map_eq_some_iff.mp h
             simp at hEq
             obtain ⟨rfl, rfl⟩ := hEq
             rw [decodeNat_canonical hn]
             rfl)
          | (obtain ⟨⟨n, r⟩, hn, hEq⟩ :=
              Option.map_eq_some_iff.mp h
             simp at hEq
             obtain ⟨rfl, rfl⟩ := hEq
             rw [decodeInt_canonical hn]
             rfl)
          | (cases tail with
             | nil => simp at h
             | cons b r =>
                 simp at h
                 obtain ⟨rfl, rfl⟩ := h
                 cases b <;> rfl)
          | (simp at h
             obtain ⟨h1, h2⟩ := h
             subst h1
             subst h2
             rfl)
  | [], h => simp [decodeInstr] at h
  | [_], h => simp [decodeInstr] at h
  | [_, _], h => simp [decodeInstr] at h
  | [_, _, _], h => simp [decodeInstr] at h

/-! ## Whole programs -/

/-- Encode a program as the concatenation of its instructions.
No header, no terminator: the bitstream ends where the code ends,
and trailing garbage is a decode error, not ignored. -/
def encodeCode (code : List Instr) : List Bool :=
  code.flatMap encodeInstr

/-- Fuel-bounded decoder.  Fuel is the input length in `decodeCode`;
each instruction consumes at least its 4-bit tag, so length fuel
never cuts off a well-formed program (proved below), while keeping
the decoder structurally total without well-founded recursion. -/
def decodeCodeFuel : Nat → List Bool → Option (List Instr)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, bits =>
      match decodeInstr bits with
      | some (i, rest) => (decodeCodeFuel fuel rest).map (i :: ·)
      | none => none

/-- Decode a whole program; `none` if any instruction is malformed
or truncated, or if trailing bits do not form an instruction. -/
def decodeCode (bits : List Bool) : Option (List Instr) :=
  decodeCodeFuel bits.length bits

theorem decodeCodeFuel_encodeCode :
    ∀ (code : List Instr) (fuel : Nat), code.length ≤ fuel →
      decodeCodeFuel fuel (encodeCode code) = some code := by
  intro code
  induction code with
  | nil =>
      intro fuel _
      cases fuel <;> rfl
  | cons i code ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hlen : code.length ≤ fuel := by
            simp at hfuel; omega
          have hne : encodeInstr i ++ encodeCode code ≠ [] := by
            cases i <;> simp [encodeInstr]
          show decodeCodeFuel (fuel + 1)
              (encodeInstr i ++ encodeCode code) = _
          cases hbits : encodeInstr i ++ encodeCode code with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (j, rest) =>
                        (decodeCodeFuel fuel rest).map (j :: ·)
                    | none => none) = _
              rw [← hbits, decodeInstr_encodeInstr_append]
              simp [ih fuel hlen]

/-- Round-trip: decoding an encoding returns the original program. -/
theorem decodeCode_encodeCode (code : List Instr) :
    decodeCode (encodeCode code) = some code := by
  apply decodeCodeFuel_encodeCode
  induction code with
  | nil => simp [encodeCode]
  | cons i code ih =>
      have htag : 4 ≤ (encodeInstr i).length := by
        cases i <;> simp [encodeInstr, encodeNat_length]
      simp [encodeCode, List.length_flatMap] at ih ⊢
      omega

theorem decodeCodeFuel_canonical :
    ∀ (fuel : Nat) {bits : List Bool} {code : List Instr},
      decodeCodeFuel fuel bits = some code →
      bits = encodeCode code := by
  intro fuel
  induction fuel with
  | zero =>
      intro bits code h
      cases bits with
      | nil =>
          simp [decodeCodeFuel] at h
          obtain rfl := h
          rfl
      | cons b bits => simp [decodeCodeFuel] at h
  | succ fuel ih =>
      intro bits code h
      cases bits with
      | nil =>
          simp [decodeCodeFuel] at h
          obtain rfl := h
          rfl
      | cons b bits =>
          simp only [decodeCodeFuel] at h
          cases hi : decodeInstr (b :: bits) with
          | none => simp [hi] at h
          | some p =>
              obtain ⟨i, rest⟩ := p
              simp only [hi, Option.map_eq_some_iff] at h
              obtain ⟨code', hcode', hEq⟩ := h
              obtain rfl := hEq
              rw [decodeInstr_canonical hi, ih hcode']
              rfl

/-- Canonicality (no malleability): any bitstream the decoder
accepts is exactly the encoding of the program it denotes.  A Proof
Gate therefore cannot be shown one spelling and execute another. -/
theorem encodeCode_decodeCode {bits : List Bool} {code : List Instr}
    (h : decodeCode bits = some code) :
    encodeCode code = bits :=
  (decodeCodeFuel_canonical bits.length h).symm

/-! ## Running serialized programs -/

/-- Decode, then run under the usual fuel/stack bounds.  Malformed
input is `none`, distinct from a trap or fuel exhaustion. -/
def runEncoded (maxStack fuel : Nat) (env : List Value)
    (bits : List Bool) : Option (Except Trap Value ⊕ Unit) :=
  (decodeCode bits).map (run maxStack fuel env)

/-- Running the encoding is running the code: serialization does
not change semantics, traps, or resource consumption. -/
theorem runEncoded_encodeCode (maxStack fuel : Nat) (env : List Value)
    (code : List Instr) :
    runEncoded maxStack fuel env (encodeCode code) =
      some (run maxStack fuel env code) := by
  simp [runEncoded, decodeCode_encodeCode]

/-- End-to-end: a compiled program, serialized and run with exactly
its closed-form budget, yields the encoding of `Expr.eval`.  This is
`budget_correct` transported across the serialization boundary. -/
theorem budget_runEncoded_correct {Γ : List AxiomLang.Ty}
    {τ : AxiomLang.Ty} (e : AxiomLang.Expr Γ τ)
    (env : AxiomLang.Env Γ) {vals : List Value} {val : Value}
    {fuel d : Nat}
    (henv : envValues env = some vals)
    (hbudget : budget e = some (fuel, d))
    (hval : valueOf τ (e.eval env) = some val) :
    ∃ code, compile e = some code ∧
      runEncoded d fuel vals (encodeCode code) =
        some (.inl (.ok val)) := by
  obtain ⟨code, hcomp, hexec⟩ := budget_correct e env henv hbudget hval
  refine ⟨code, hcomp, ?_⟩
  rw [runEncoded_encodeCode]
  simp [run, hexec]

/-! ## Examples (checked at build time) -/

example : decodeCode (encodeCode [.pushInt 1, .pushInt 2, .add]) =
    some [.pushInt 1, .pushInt 2, .add] := rfl

example : decodeCode (encodeCode [.pushNat 3, .pushBool true, .select]) =
    some [.pushNat 3, .pushBool true, .select] := rfl

/-- Truncated input is rejected, not guessed. -/
example : decodeCode [false, false] = none := rfl

/-- Unassigned tag `1111` is rejected. -/
example : decodeCode [true, true, true, true] = none := rfl

/-- Truncated immediate (unary natural with no terminating zero). -/
example : decodeCode [false, false, false, false, true, true] =
    none := rfl

/-- Negative zero is rejected as non-canonical. -/
example : decodeCode [false, false, false, true, true, false] =
    none := rfl

/-- Trailing garbage after a valid instruction is rejected. -/
example : decodeCode (encodeCode [.add] ++ [true]) = none := rfl

#print axioms decodeCode_encodeCode
#print axioms encodeCode_decodeCode
#print axioms budget_runEncoded_correct

end AxiomVM
