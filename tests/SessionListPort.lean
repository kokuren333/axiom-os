import AxiomVM.SessionEntry

namespace SessionListPort
open AxiomLang AxiomVM AxiomVM.Kernel

/- Pure specification of the list port. These proofs concern values only,
   including when the two arguments are equal. They do not model C ownership. -/
private def revInto {α : Type} : List α → List α → List α
  | [], acc => acc
  | h :: t, acc => revInto t (h :: acc)

private theorem revInto_spec {α : Type} (xs acc : List α) :
    revInto xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons h t ih => simp [revInto, ih]

theorem doubleReverseAppend {α : Type} (xs ys : List α) :
    revInto (revInto xs []) ys = xs ++ ys := by
  simp [revInto_spec]

private def lookup {α : Type} : List α → Nat → Option α
  | [], _ => none
  | h :: _, 0 => some h
  | _ :: t, i+1 => lookup t i

theorem lookup_spec {α : Type} (xs : List α) (i : Nat) :
    lookup xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons h t ih => cases i <;> simp [lookup, ih]

-- Truncating this index to a machine word would select the first element.
theorem sharedCases :
    (let xs : List Nat := [4, 7, 9]
     let reversed := revInto xs []
     let ys := revInto (revInto reversed []) (xs ++ xs)
     (ys.isEmpty, ys.length, lookup ys 0, lookup ys 2, lookup ys 3, lookup ys 8,
       lookup ys 9, lookup ys (2^80), xs) =
       (false, 9, some 9, some 4, some 4, some 9, none, none, [4, 7, 9])) := by
  rfl

private def sum (n : Int) : Raw := .add (.litInt 7) (.litInt n)

-- Distinguish refusal, suspension and completion without a numeric sentinel.
private def observe (r : Raw) (b : Nat) :=
  (sessionRunRaw 8 1 b r).map fun (s,u) =>
    (s.ready.length, s.finished, s.trapped, u)

theorem sessionCases :
    observe (sum 10) 0 = some (1, [], [], 0) ∧
    observe (sum 10) 2 = some (1, [], [], 2) ∧
    observe (sum 10) 8 = some (0, [(1, [.int 17])], [], 3) ∧
    observe (sum 11) 8 = none ∧
    observe (.add (.litBool true) (.litInt 1)) 8 = none ∧
    observe (.sub (.litInt 5) (.litInt 8)) 8 =
      some (0, [(1, [.int (-3)])], [], 3) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms doubleReverseAppend
#print axioms lookup_spec
#print axioms sharedCases
#print axioms sessionCases
end SessionListPort
