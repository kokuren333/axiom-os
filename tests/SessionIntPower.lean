import AxiomVM.Kernel

/- Arithmetic obligations for computing the signed wire limit by repeated
   squaring. These lemmas concern mathematical Int, not foreign memory or locks. -/
namespace SessionIntPower
open AxiomVM AxiomVM.Kernel

theorem double (x p : Int) (k : Nat) (hp : p = x^k) :
    p*p = x^(k+k) := by
  rw [hp, Int.pow_add]

theorem advance (x acc p : Int) (n r k : Nat) (h : acc * x^r = x^n)
    (hp : p = x^k) (pos : 0 < k) (fits : k ≤ r) :
    (acc*p) * x^(r-k) = x^n ∧ r-k < r := by
  constructor
  · rw [hp, Int.mul_assoc, ← Int.pow_add, Nat.add_sub_of_le fits, h]
  · omega

theorem finish (x acc : Int) (n : Nat) (h : acc * x^(0 : Nat) = x^n) :
    acc = x^n := by
  simpa using h

theorem even (acc b : Int) (q : Nat) :
    acc * (b*b)^q = acc * b^(2*q) := by
  rw [Int.pow_mul, show b^2 = b*b by simp [Int.pow_succ]]

theorem odd (acc b : Int) (q : Nat) :
    (acc*b) * (b*b)^q = acc * b^(2*q+1) := by
  rw [Int.mul_assoc, Int.mul_comm b, ← Int.mul_assoc, even, Int.pow_succ,
    Int.mul_assoc]

-- Relate the actual bit split to the next iteration, including q = 0.
theorem shift (acc b : Int) (r : Nat) (hr : 0 < r) :
    (if r % 2 = 1 then acc*b else acc) * (b*b)^(r/2) = acc * b^r ∧
    r/2 < r := by
  constructor
  · split
    · rw [odd, show 2*(r/2)+1 = r by omega]
    · rw [even, show 2*(r/2) = r by omega]
  · omega

-- Independent decimal expectations catch both a shifted limit and an
-- inclusive upper endpoint. Check accepted payloads as well as rejection.
example : packValue (.int (-9223372036854775809)) = none := by decide
example : packValue (.int (-9223372036854775808)) =
    some (.int64 (-9223372036854775808)) := by decide
example : packValue (.int 9223372036854775807) =
    some (.int64 9223372036854775807) := by decide
example : packValue (.int 9223372036854775808) = none := by decide

end SessionIntPower
