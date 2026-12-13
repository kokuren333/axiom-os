import AxiomVM.SessionEntry

/- Observable distinctions at the session boundary. These are result checks,
   not a claim about machine-level event order or external provenance. -/
namespace SessionAdmissionTrace
open AxiomLang AxiomVM AxiomVM.Kernel

private def observe (input : Option Raw) :=
  input.map fun r => (sessionRunRaw 3 1 3 r).isSome

example : observe none = none := by rfl

example : Raw.weight (.litBool true) ≤ sessionCap ∧
    observe (some (.litBool true)) = some false := by decide

example : Raw.weight (.litInt 20) = sessionCap + 1 ∧
    observe (some (.litInt 20)) = some false := by decide

example : (sessionRunRaw 3 1 3 (.litInt 19)).isSome = true ∧
    observe (some (.litInt 18446744073709551635)) = some false := by decide

example : (sessionRunRaw 3 1 3 (.add (.litInt 1) (.litInt 2))).map
    (fun (s, used) => (s.finished, s.ready.length, s.trapped.length, used)) =
      some ([(1, [.int 3])], 0, 0, 3) := by decide

private def snapshot (capacity : Nat) : KernelState :=
  { artifactState [.pushInt 3] with capacity := capacity }

example : restoreCheckBase (snapshot 2) = true ∧
    (bootSession (snapshot 2)).isSome = false ∧
    (bootSession (snapshot 1)).isSome = true := by decide

end SessionAdmissionTrace

namespace SessionAdmissionTrace
open AxiomLang AxiomVM AxiomVM.Kernel

private def twoPlusThree : Raw := .add (.litInt 2) (.litInt 3)

/-- Equal complete results cannot distinguish these two scheduler inputs.
    Pin the admitted state as well, so two refusals cannot satisfy the test.
    This is a single ready process with nonempty code. -/
theorem zeroBudgetAndZeroQuantum :
    sessionRunRaw 32 1 0 twoPlusThree = sessionRunRaw 0 1 32 twoPlusThree ∧
    sessionRunRaw 32 1 0 twoPlusThree =
      some (artifactState [.pushInt 2, .pushInt 3, .add], 0) :=
  ⟨rfl, rfl⟩

/-- At quantum one, check the remaining code and stack, not just the charge.
    The cost projection and the tick describe the same three instructions
    at full quantum. These equations do not count calls in generated C. -/
theorem oneTickProgress :
    (sessionRunRaw 1 1 32 twoPlusThree).map (fun (s, used) =>
      (used, s.ready.map (fun p => (p.pid, p.code, p.stack)), s.finished, s.trapped)) =
        some (1, [(1, [.pushInt 3, .add], [.int 2])], [], []) ∧
    tickUsed 32 (artifactState [.pushInt 2, .pushInt 3, .add]) = 3 ∧
    sessionRunRaw 32 1 32 twoPlusThree =
      some (tick 32 (artifactState [.pushInt 2, .pushInt 3, .add]), 3) ∧
    (sessionRunRaw 32 1 32 twoPlusThree).map (fun (s, used) =>
      (used, s.ready.length, s.finished, s.trapped)) =
        some (3, 0, [(1, [.int 5])], []) :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms zeroBudgetAndZeroQuantum
#print axioms oneTickProgress
end SessionAdmissionTrace
