import AxiomVM.SessionEntry

namespace SessionListOrder
open AxiomLang AxiomVM AxiomVM.Kernel

/-- The two consuming passes keep operand order even with an existing suffix. -/
theorem subOrder {Γ : List Ty} {a b : Expr Γ .int} {xs ys : List Instr}
    (ha : compile a = some xs) (hb : compile b = some ys) (tail : List Instr) :
    (compile (.sub a b)).map (fun code => code ++ tail) =
      some (List.reverseAux xs.reverse (List.reverseAux ys.reverse (.sub :: tail))) := by
  simp [compile, ha, hb, List.append_assoc]

private def observe (a b : Int) :=
  (sessionRunRaw 3 1 3 (.sub (.litInt a) (.litInt b))).map fun (s, n) =>
    (s.finished, s.trapped, n)

example : observe 7 2 = some ([(1, [.int 5])], [], 3) := by decide
example : observe 2 7 = some ([(1, [.int (-5)])], [], 3) := by decide
example : (observe 19 0).isNone = true := by decide
example : (bootSession { artifactState [.pushInt 1] with capacity := 0 }).isNone =
    true := by decide

#print axioms subOrder
end SessionListOrder
