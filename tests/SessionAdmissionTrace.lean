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
