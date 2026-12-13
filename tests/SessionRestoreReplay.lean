import AxiomVM.SessionEntry

namespace SessionRestoreReplay
open AxiomLang AxiomVM AxiomVM.Kernel

/-- A saved process can pass the local checks while its saved capacity
    disagrees with the receiver. Recheck against the boot configuration. -/
theorem wrongCapacity (s : KernelState) (h : s.capacity ≠ bootCfg.capacity) :
    bootSession s = none := by
  have hf : restoreCheck bootCfg s = false := by
    simp [restoreCheck, h]
  simp [bootSession, hf]

private def replay (capacity : Nat) : Option (Nat × Nat × List (Nat × List Value)) := do
  let (s, spent) ← sessionRunRaw 1 12 1 (.add (.litInt 1) (.litInt 2))
  let saved ← bootSession { s with capacity := capacity }
  let (t, extra) := runBootSession 1 2 2 saved
  return (spent, extra, t.finished)

set_option maxRecDepth 4096 in
example : replay 1 = some (1, 2, [(1, [.int 3])]) := by decide

set_option maxRecDepth 4096 in
example : replay 2 = none := by decide

/-- Equal low bits do not justify narrowing before admission. -/
example : (sessionRunRaw 1 12 12 (.litInt (-(2^64 + 19)))).isSome = false ∧
    (sessionRunRaw 1 12 12 (.litInt (-19))).isSome = true := by decide

end SessionRestoreReplay
