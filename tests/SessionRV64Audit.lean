import AxiomVM.SessionEntry

open AxiomLang AxiomVM AxiomVM.Kernel
namespace SessionRV64Audit

-- Keep the regression calls observable at each invocation of the host probe.
set_option compiler.extract_closed false

private def deep : Nat → Raw
  | 0 => .litInt 0
  | n+1 => .add (.litInt 0) (deep n)

private def inspect (r : Raw) (t b : Nat) : Nat :=
  match sessionRunRaw 1 t b r with
  | none => 0
  | some (s, u) =>
    match s.ready, s.finished, s.trapped, u with
    | [_], [], [], 0 => 1
    | [_], [], [], 1 => 2
    | [], [(1, [.int 3])], [], 3 => 3
    | [_], [], [], 9 => 4
    | [], [], [(1, .stackOverflow)], 10 => 5
    | _, _, _, _ => 99

def probe (i : Nat) : Nat :=
  let sum := Raw.add (.litInt 1) (.litInt 2)
  match i with
  | 0 => inspect sum 0 3
  | 1 => inspect sum 1 3
  | 2 => inspect sum 3 3
  | 3 => inspect (.litInt 20) 3 3
  | 4 => inspect (.litBool true) 3 3
  | 5 => inspect (.var 0) 3 3
  | 6 => inspect (.litInt 19) 0 1
  | 7 => inspect (.litInt (-19)) 0 1
  | 8 => inspect (.litInt (-20)) 0 1
  | 9 => inspect (.litInt (2^64 + 19)) 3 3
  | 10 => inspect (deep 9) 10 9
  | 11 => inspect (deep 9) 10 10
  | 12 => inspect (.litInt (-((i : Int)^40))) 3 3
  | 13 => if (bootSession {artifactState [] with capacity := 0}).isSome then 99 else 0
  | 14 => if (bootSession {artifactState [] with finished := [(2, []), (2, [])]}).isSome then 99 else 0
  | 15 => if (bootSession {artifactState [] with finished := [(1, [])]}).isSome then 99 else 0
  -- The current boot check does not compare the population with maxProcesses.
  | 16 => if (bootSession {artifactState [] with maxProcesses := 0}).isSome then 6 else 99
  | _ => 99

#guard (List.range 17).map probe == [1,2,3,0,0,0,1,1,0,0,4,5,0,0,0,0,6]

theorem carryBound (a b c d : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hc : c < 2^64) (hd : d < 2^64) :
    a*b+c+d < 2^128 ∧ (a*b+c+d)/2^64 < 2^64 := by
  have h := Nat.mul_le_mul (show a ≤ 18446744073709551615 by omega)
    (show b ≤ 18446744073709551615 by omega)
  omega

end SessionRV64Audit

example : (bootSession {artifactState [] with maxProcesses := 0}).isSome = true := by
  decide
