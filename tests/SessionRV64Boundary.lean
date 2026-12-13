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

/-- Check both comparisons against the head and comparisons within the tail. -/
private def withPids (ids : List Nat) : KernelState :=
  let st := artifactState []
  { st with ready := ids.flatMap fun id => st.ready.map fun p => { p with pid := id } }

example : restoreCheck bootCfg (withPids [1,2,3]) = true := by decide
example : restoreCheck bootCfg (withPids [1,2,1]) = false := by decide
example : restoreCheck bootCfg (withPids [1,2,2]) = false := by decide

/-- A distinct ready list can still conflict with the trapped list. -/
example : restoreCheck bootCfg
    { withPids [1,2] with trapped := [(2, .stackOverflow)] } = false := by decide

/-- The extra restore check spans both terminal lists. -/
example : let st := { withPids [1] with finished := [(2, [])], trapped := [(2, .stackOverflow)] }
          checkBoot st = true ∧ restoreCheck bootCfg st = false := by decide

end SessionRV64Boundary
