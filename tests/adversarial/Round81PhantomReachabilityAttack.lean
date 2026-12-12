import AxiomVM.Encoding
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.WireBoundary
import AxiomProofs.ReceiverRecompile
import AxiomProofs.DecoderTailGeneral
import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel

/- Lane 3 round 81: phantom reachability from Raw + tail-sweep cross-check.

Attacks (all executed, Lean 4.36.0):
- R81-1 (NEW): no expression compiles to `pre ++ [.pushNat 0]` for
  non-empty `pre` -- the phantom second reading `code ++ [.pushNat 0]`
  is never a compiler output. Closes lane1 r99's NOT-claimed item
  "phantom reachability from Raw" for the `.pushNat 0` case.
- R81-2 (NOT BROKEN, strengthening): brute-force sweep over ALL tails
  of length 4..8: the decodable-tail classification extends lane1 r99's
  4-bit table (6/16) to 5..8 bits (4/3/4/40) and matches the tag table
  in `src/AxiomVM/Encoding.lean` exactly; `decodeCode_append` holds
  computationally on every tail of length <= 5 for two programs.
- R81-3 (NEW, clarifies lane2 r85 R80-3): no `.int`-typed expression
  compiles to `pre ++ [.lt]` or `pre ++ [.eqNat]` -- the int entry's
  refusal of the `.lt`-tail program is forced by typing, not by an
  ad-hoc gate; `.select` IS reachable from an int-typed `ite`.
- R81-4 (NEW pins): wire-layer boundaries -- the 6-bit `.pushNat 1` /
  `.load 1` tails on A-prefix-4 decode ONLY at n=31 (unique reading,
  unlike `.pushNat 0`); `sessionBootRawAt 22` still refuses the
  weight-23 Raw (cap 23 is the exact boundary); prototype `decodeWire`
  refuses the R79-3 alias bytes; C decodes only at 84, A only at 73/78.

No `sorry` / `admit` / extra axioms. All pins are `decide` / `rfl` /
proved theorems; axioms are `[propext]` or none unless noted.
-/
open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverRecompile
open AxiomProofs.DecoderTailGeneral

set_option maxRecDepth 10000

/-! ## R81-2: brute-force tail sweep -/

def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allBoolLists k).flatMap fun t => [false :: t, true :: t]

/-- 4-bit tails that decode: exactly lane1 r99's 6
(`.eqNat`, `.add`, `.mul`, `.select`, `.sub`, `.lt`). -/
theorem tail4_decodable :
    ((allBoolLists 4).filter (fun t => (decodeCode t).isSome)) =
      [[true, false, false, false], [false, true, false, false],
       [false, true, true, false], [true, false, false, true],
       [false, true, false, true], [false, true, true, true]] := by
  decide

/-- 5-bit tails that decode: `.pushNat 0`, `.pushBool false`,
`.pushBool true`, `.load 0`. -/
theorem tail5_decodable :
    ((allBoolLists 5).filter (fun t => (decodeCode t).isSome)) =
      [[false, false, false, false, false], [false, false, true, false, false],
       [false, false, true, true, false], [false, false, true, false, true]] := by
  decide

/-- 6-bit tails that decode: `.pushInt 0`, `.pushNat 1`, `.load 2`. -/
theorem tail6_decodable :
    ((allBoolLists 6).filter (fun t => (decodeCode t).isSome)) =
      [[false, false, false, true, false, false],
       [false, false, false, false, true, false],
       [false, false, true, true, true, false]] := by
  decide

/-- 7-bit tails that decode: `.pushInt 1`, `.pushNat 2`,
`.pushInt (-1)`, `.load 3`. -/
theorem tail7_decodable :
    ((allBoolLists 7).filter (fun t => (decodeCode t).isSome)) =
      [[false, false, false, true, false, true, false],
       [false, false, false, false, true, true, false],
       [false, false, false, true, true, true, false],
       [false, false, true, true, true, true, false]] := by
  decide

/-- 8-bit tails that decode: 36 pairs of 4-bit ops + 4 single
instructions of exactly 8 bits (`.pushNat 3`, `.pushInt 2`,
`.pushInt (-2)`, `.load 4`). -/
theorem tail8_count :
    ((allBoolLists 8).filter (fun t => (decodeCode t).isSome)).length = 40 := by
  decide

/-- A-prefix after 4 instructions (25 bits). -/
def prefixP4A : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1]

def codeB1 : List Instr := [.pushInt 1]

/-- Computational cross-check of `decodeCode_append` (lane1 r99):
for every tail of length <= 5, appending it to a program decodes
exactly as the tail decodes on its own. -/
theorem append_check_small :
    ((List.range 6).all fun k =>
      ((allBoolLists k).all fun t =>
        decodeCode (encodeCode prefixP4A ++ t) =
          (decodeCode t).map (prefixP4A ++ ·))) = true ∧
    ((List.range 6).all fun k =>
      ((allBoolLists k).all fun t =>
        decodeCode (encodeCode codeB1 ++ t) =
          (decodeCode t).map (codeB1 ++ ·))) = true := by
  decide

/-! ## R81-4: wire-layer boundary pins -/

def pad8 (bits : List Bool) : List Bool :=
  bits ++ List.replicate (8 - bits.length) false

def bitsToByte (bits : List Bool) : Nat :=
  (pad8 bits).foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0

def packMSBGo : Nat → List Bool → List Nat
  | _, [] => []
  | 0, _ => []
  | n + 1, bits => bitsToByte (bits.take 8) :: packMSBGo n (bits.drop 8)

def packMSB (bits : List Bool) : List Nat :=
  packMSBGo ((bits.length + 7) / 8 + 1) bits

def byteToBits (b : Nat) : List Bool :=
  (List.range 8).map fun i => (b / 2 ^ (7 - i)) % 2 = 1

def unpackBytes (bytes : List Nat) : List Bool :=
  bytes.flatMap byteToBits

def unpackFirstN (bytes : List Nat) (n : Nat) : Option (List Bool) :=
  if bytes.length != (n + 7) / 8 then none
  else
    let bits := unpackBytes bytes
    if (bits.drop n).all (· == false) then some (bits.take n) else none

/-- Tests-side `decodeBounded` copy (attack model: intentionally the
old unguarded form, cf. R79-3; lane2's copies carry the byte-range
guard since `d1e1b81`). -/
def decodeBounded (bytes : List Nat) (n : Nat) : Option (List Instr) :=
  match unpackFirstN bytes n with
  | none => none
  | some bits =>
      match decodeCode bits with
      | none => none
      | some code => if (encodeCode code).length = n then some code else none

/-- 6-bit `.pushNat 1` tail on A-prefix-4: 25 + 6 = 31 bits, 4 bytes. -/
def tailPushNat1Bytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ [false, false, false, false, true, false])

/-- 6-bit `.load 1` tail on A-prefix-4. -/
def tailLoad1Bytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ [false, false, true, true, true, false])

/-- The `.pushNat 1` tail has a UNIQUE wire reading (n=31 only):
no second reading, unlike the `.pushNat 0` phantom. -/
theorem tailPushNat1_only31 :
    (List.range 33).filterMap (fun n =>
      (decodeBounded tailPushNat1Bytes n).map (fun c => (n, c.length))) =
        [(31, 5)] := by
  decide

/-- Same for the `.load 1` tail. -/
theorem tailLoad1_only31 :
    (List.range 33).filterMap (fun n =>
      (decodeBounded tailLoad1Bytes n).map (fun c => (n, c.length))) =
        [(31, 5)] := by
  decide

theorem run_pushNat1_traps :
    run 8 5 [] (prefixP4A ++ [.pushNat 1]) =
      Sum.inl (Except.error AxiomVM.Trap.badFinalStack) := by
  rfl

theorem run_load1_traps :
    run 8 5 [] (prefixP4A ++ [.load 1]) =
      Sum.inl (Except.error AxiomVM.Trap.unboundVar) := by
  rfl

theorem run_prefixP4A_traps :
    run 8 4 [] prefixP4A =
      Sum.inl (Except.error AxiomVM.Trap.badFinalStack) := by
  rfl

def rawOnes7e : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

def rawOnes8e : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

def aBytes84 : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

def cBytes84 : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64]

/-- Cap 23 is the EXACT boundary for the weight-23 Raw: still refused
at 22 (lane2 r84 pinned refusal at 20 and admission at 23 only). -/
theorem boot_rawOnes8_21 :
    (sessionBootRawAt 21 rawOnes8e).isSome = false := by decide

theorem boot_rawOnes8_22 :
    (sessionBootRawAt 22 rawOnes8e).isSome = false := by decide

theorem boot_rawOnes8_23 :
    (sessionBootRawAt 23 rawOnes8e).isSome = true := by decide

theorem boot_rawOnes7e_19 :
    (sessionBootRawAt 19 rawOnes7e).isSome = false := by decide

theorem boot_rawOnes7e_23 :
    (sessionBootRawAt 23 rawOnes7e).isSome = true := by decide

/-- Prototype `decodeWire` refuses the R79-3 alias bytes (guard (ii)). -/
theorem wire_alias_276_73 :
    decodeWire 73 [276, 41, 5, 32, 164, 20, 130, 144, 82, 0] = none := by decide

theorem wire_alias_256_78 :
    decodeWire 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 256] = none := by decide

theorem wire_alias_276_84 :
    decodeWire 84 [276, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64] = none := by decide

/-- C decodes at exactly one length (84); A at exactly two (73/78). -/
theorem wire_c_only84 :
    (List.range 97).filterMap (fun n =>
      (decodeWire n cBytes84).map (fun c => (n, c.length))) = [(84, 15)] := by
  decide

theorem wire_a_73_78 :
    (List.range 81).filterMap (fun n =>
      (decodeWire n aBytes84).map (fun c => (n, c.length))) =
        [(73, 13), (78, 14)] := by
  decide

/-! ## R81-1 / R81-3: which tail programs have a Raw preimage -/

theorem append_singleton_ne {α} [DecidableEq α] (xs ys : List α) (a b : α) (h : a ≠ b) :
    xs ++ [a] ≠ ys ++ [b] := by
  intro heq
  have hlen : xs.length = ys.length := by
    have h2 := congrArg List.length heq
    simpa using h2
  obtain ⟨-, h2⟩ := List.append_inj heq hlen
  exact h (by injection h2)

/-- R81-1: no expression compiles to `pre ++ [.pushNat 0]` when `pre`
is non-empty. The phantom second reading `code ++ [.pushNat 0]` is
never a compiler output: the only way to end a compilation in
`.pushNat 0` is the whole compilation being exactly `[.pushNat 0]`
(`litNat 0`), and every other head ends in a different instruction
(or in no instruction at all). -/
theorem noExpr_compiles_to_pushNat_end {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) (pre : List Instr) (hpre : 1 ≤ pre.length) :
    compile e ≠ some (pre ++ [.pushNat 0]) := by
  intro h
  cases e with
  | litNat n =>
      simp only [compile, Option.some.injEq] at h
      have hlen : 1 = pre.length + 1 := by
        have h2 := congrArg List.length h
        simpa using h2
      omega
  | litInt n =>
      simp only [compile, Option.some.injEq] at h
      have hlen : 1 = pre.length + 1 := by
        have h2 := congrArg List.length h
        simpa using h2
      omega
  | litBool b =>
      simp only [compile, Option.some.injEq] at h
      have hlen : 1 = pre.length + 1 := by
        have h2 := congrArg List.length h
        simpa using h2
      omega
  | var x =>
      simp only [compile] at h
      split at h
      · simp only [Option.some.injEq] at h
        have hlen : 1 = pre.length + 1 := by
          have h2 := congrArg List.length h
          simpa using h2
        omega
      · simp at h
  | lam body =>
      have hnone : compile (Expr.lam body) = none := rfl
      rw [hnone] at h
      simp at h
  | app f a =>
      have hnone : compile (Expr.app f a) = none := rfl
      rw [hnone] at h
      simp at h
  | ite c t e2 =>
      cases hc : compile c <;> cases ht : compile t <;> cases he : compile e2 <;>
        simp only [compile, hc, ht, he, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | add a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | sub a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | mul a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | lt a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | eqNat a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | «repeat» c s i =>
      have hnone : compile (Expr.repeat c s i) = none := rfl
      rw [hnone] at h
      simp at h

/-- R81-3a: no `.int`-typed expression compiles to `pre ++ [.lt]`.
The only head ending in `.lt` is `lt` itself, which is `.bool`-typed,
so the int entry's refusal of the `.lt`-tail program (lane2 r85 R80-3)
is forced by typing, not by an ad-hoc gate: no int Raw could ever
produce that code. -/
theorem noIntExpr_compiles_to_lt_end {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) (hτ : τ = .int) (pre : List Instr) (hpre : 1 ≤ pre.length) :
    compile e ≠ some (pre ++ [.lt]) := by
  intro h
  cases e with
  | litNat n => simp at hτ
  | litInt n =>
      simp only [compile, Option.some.injEq] at h
      have hlen : 1 = pre.length + 1 := by
        have h2 := congrArg List.length h
        simpa using h2
      omega
  | litBool b => simp at hτ
  | var x =>
      simp only [compile] at h
      split at h
      · simp only [Option.some.injEq] at h
        have hlen : 1 = pre.length + 1 := by
          have h2 := congrArg List.length h
          simpa using h2
        omega
      · simp at h
  | lam body => simp at hτ
  | app f a =>
      have hnone : compile (Expr.app f a) = none := rfl
      rw [hnone] at h
      simp at h
  | ite c t e2 =>
      cases hc : compile c <;> cases ht : compile t <;> cases he : compile e2 <;>
        simp only [compile, hc, ht, he, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | add a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | sub a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | mul a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | lt a b => simp at hτ
  | eqNat a b => simp at hτ
  | «repeat» c s i =>
      have hnone : compile (Expr.repeat c s i) = none := rfl
      rw [hnone] at h
      simp at h

/-- R81-3b: no `.int`-typed expression compiles to `pre ++ [.eqNat]`.
Same argument: the only head ending in `.eqNat` is `eqNat` itself,
which is `.bool`-typed. -/
theorem noIntExpr_compiles_to_eqNat_end {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) (hτ : τ = .int) (pre : List Instr) (hpre : 1 ≤ pre.length) :
    compile e ≠ some (pre ++ [.eqNat]) := by
  intro h
  cases e with
  | litNat n => simp at hτ
  | litInt n =>
      simp only [compile, Option.some.injEq] at h
      have hlen : 1 = pre.length + 1 := by
        have h2 := congrArg List.length h
        simpa using h2
      omega
  | litBool b => simp at hτ
  | var x =>
      simp only [compile] at h
      split at h
      · simp only [Option.some.injEq] at h
        have hlen : 1 = pre.length + 1 := by
          have h2 := congrArg List.length h
          simpa using h2
        omega
      · simp at h
  | lam body => simp at hτ
  | app f a =>
      have hnone : compile (Expr.app f a) = none := rfl
      rw [hnone] at h
      simp at h
  | ite c t e2 =>
      cases hc : compile c <;> cases ht : compile t <;> cases he : compile e2 <;>
        simp only [compile, hc, ht, he, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | add a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | sub a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | mul a b =>
      cases ha : compile a <;> cases hb : compile b <;>
        simp only [compile, ha, hb, Option.some.injEq] at h <;>
        first
          | exact append_singleton_ne _ _ _ _ (by decide) h
          | simp at h
  | lt a b => simp at hτ
  | eqNat a b => simp at hτ
  | «repeat» c s i =>
      have hnone : compile (Expr.repeat c s i) = none := rfl
      rw [hnone] at h
      simp at h

/-- Contrast: `.select` IS reachable from an `.int`-typed expression
(an `ite` head ends in `.select`). -/
theorem select_reachable_from_int :
    ∃ e : Expr [] .int, ∃ pre : List Instr, 1 ≤ pre.length ∧
      compile e = some (pre ++ [.select]) :=
  ⟨Expr.ite (Expr.litBool true) (Expr.litInt 1) (Expr.litInt 2),
   [.pushBool true, .pushInt 1, .pushInt 2], by decide, by rfl⟩

#print axioms noExpr_compiles_to_pushNat_end
#print axioms noIntExpr_compiles_to_lt_end
#print axioms noIntExpr_compiles_to_eqNat_end
#print axioms select_reachable_from_int
