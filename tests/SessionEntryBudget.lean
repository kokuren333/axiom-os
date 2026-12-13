import AxiomVM.SessionEntry

/- Compare independent runs from one admitted session. This checks the
   pure receiver and scheduler, without modelling C runtime initialization. -/
namespace SessionEntryBudget
open AxiomLang AxiomVM AxiomVM.Kernel

private def sum : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (sum n) (.litInt 1)

private structure Observation where
  used : Nat
  ready : List Nat
  finished : List (Nat × List Value)
  noTrap : Bool
  deriving DecidableEq

private def outcome (s : BootSession) (budget : Nat) :
    Observation :=
  let (st, used) := runBootSession 2 16 budget s
  ⟨used, st.ready.map Process.pid, st.finished, st.trapped.isEmpty⟩

private def expected : List Observation :=
  [⟨0, [1], [], true⟩, ⟨12, [1], [], true⟩,
   ⟨13, [], [(1, [.int 7])], true⟩, ⟨13, [], [(1, [.int 7])], true⟩]

theorem budget_boundary :
    (sessionBootRaw (sum 6)).map (fun s =>
      [0, 12, 13, 16].map (outcome s)) =
    some expected := by decide

-- Zero budget still performs admission. A well-typed application outside
-- the compiler fragment must not be confused with an idle, ready process.
private def application : Raw := .app (.lam .int (.litInt 1)) (.litInt 6)

theorem zero_budget_refusals :
    (checkClosedWeighted 20 .int application).isSome = true ∧
    acceptsAtCap 20 application = false ∧
    [Raw.litBool true, sum 7, application].map
      (fun r => (sessionRunRaw 2 16 0 r).isSome) = [false, false, false] := by
  decide

end SessionEntryBudget
