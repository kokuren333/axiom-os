import AxiomVM.SessionEntry

/- Regression oracles for a 64-bit runtime port. No foreign code is trusted here. -/
namespace SessionRV64Boundary
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Multiply one unsigned limb, accumulate a digit and an incoming carry. -/
theorem mulCarry (a b d c : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hd : d < 2^64) (hc : c < 2^64) :
    a*b+d+c < 2^128 ∧ (a*b+d+c)/2^64 < 2^64 := by
  have h := Nat.mul_le_mul (show a ≤ 18446744073709551615 by omega)
    (show b ≤ 18446744073709551615 by omega)
  omega

theorem parityLow (e : Nat) : (e % 2^64) % 2 = e % 2 := by
  omega

private def deep : Nat → Raw
  | 0 => .litInt 0
  | k+1 => .add (.litInt 0) (deep k)

private def trace (r : Raw) (b : Nat) : Option (Nat × Nat × List (Nat × Trap)) :=
  (sessionRunRaw 1 25 b r).map fun (s,u) => (u,s.ready.length,s.trapped)

set_option maxRecDepth 4096 in
example : trace (deep 9) 9 = some (9,1,[]) := by decide

set_option maxRecDepth 4096 in
example : trace (deep 9) 10 = some (10,0,[(1,.stackOverflow)]) := by decide

example : trace (deep 10) 10 = none := by decide

/-- Narrowing a literal before weighing it would change admission. -/
example : trace (.litInt (2^64 + 19)) 0 = none ∧
    trace (.litInt 19) 0 = some (0,1,[]) := by decide

end SessionRV64Boundary

namespace SessionRV64Boundary
open AxiomLang AxiomVM AxiomVM.Kernel

-- Return-value model only. No foreign symbol or runtime hook is installed.
private def loopPow (a : Int) : Nat → Int → Int
  | 0, r => r
  | n+1, r => loopPow a n (r * a)

private theorem loop_ok (a : Int) (n : Nat) (r : Int) :
    loopPow a n r = r * a ^ n := by
  induction n generalizing r with
  | zero => simp [loopPow]
  | succ n ih => rw [loopPow, ih, Int.mul_assoc, Int.pow_succ']

private def replacement (a : @& Int) (n : @& Nat) := loopPow a n 1

theorem replacement_correct (a : Int) (n : Nat) :
    replacement a n = a ^ n := by
  simp [replacement, loop_ok]

#print axioms replacement_correct

-- The signed wire interval includes the lower endpoint only.
theorem signedPack (i : Int) :
    packValue (.int i) =
      if -(replacement 2 63) ≤ i ∧ i < replacement 2 63 then
        some (.int64 i) else none := by
  simp only [replacement_correct, packValue]

private def bound : Int := replacement 2 63

example : packValue (.int (-bound - 1)) = none := by decide
example : packValue (.int (-bound)) = some (.int64 (-bound)) := by decide
example : packValue (.int (bound - 1)) = some (.int64 (bound - 1)) := by decide
example : packValue (.int bound) = none := by decide

-- Independent pure calls, with the same quantum, tick count and fuel.
private def runAdd (a : Int) (b : Raw) :=
  (sessionRunRaw 8 8 64 (.add (.litInt a) b)).map fun (s, used) =>
    (used, s.ready.isEmpty, s.trapped.isEmpty, match s.finished with
      | [(1, [.int i])] => some i
      | _ => none)

example : runAdd 8 (.litBool true) = none := by decide
example : runAdd 8 (.litInt 9) = some (3, true, true, some 17) := by decide
example : runAdd 9 (.litInt 9) = none := by decide
example : runAdd 4 (.litInt 5) = some (3, true, true, some 9) := by decide

end SessionRV64Boundary
