import AxiomVM.Branch

/-!
Lane 5 tests: one-branch `ite` (forward jumps) vs the `select` VM.

The regression case is the one from quest thread 11, seq 10:
`if true then 7 else (1 + 2)`.  Under the `select` VM the untaken
branch is executed, so the fuel needed depends on it.  Under the jump
VM it is skipped, so lengthening it changes nothing.
-/

open AxiomLang AxiomVM

/-- `if true then 7 else (1 + 2)` -/
def small : Expr [] .int :=
  .ite (.litBool true) (.litInt 7) (.add (.litInt 1) (.litInt 2))

/-- Same condition and then-branch; the untaken else-branch is longer. -/
def big : Expr [] .int :=
  .ite (.litBool true) (.litInt 7)
    (.mul (.add (.litInt 1) (.litInt 2)) (.sub (.litInt 5) (.litInt 4)))

/-! ### The `select` VM (unchanged): fuel depends on the untaken branch -/

example : compile small = some
    [.pushBool true, .pushInt 7, .pushInt 1, .pushInt 2, .add, .select] := rfl
example : exec 4 [] 5 [.pushBool true, .pushInt 7, .pushInt 1, .pushInt 2,
    .add, .select] [] = .outOfFuel := rfl
example : exec 4 [] 6 [.pushBool true, .pushInt 7, .pushInt 1, .pushInt 2,
    .add, .select] [] = .cont [.int 7] 0 := rfl

/-! ### The jump VM: only the taken path costs fuel -/

def smallCode : List BInstr :=
  [.op (.pushBool true), .jmpIfFalse 2, .op (.pushInt 7), .jmp 3,
   .op (.pushInt 1), .op (.pushInt 2), .op .add]

example : bcompile small = some smallCode := rfl

-- 4 instructions on the taken path: pushBool, jmpIfFalse, pushInt 7, jmp
example : bcost small .nil = 4 := rfl
example : bcost big .nil = 4 := rfl
example : brun 4 4 [] smallCode = .cont [.int 7] 0 := rfl
example : brun 4 3 [] smallCode = .outOfFuel := rfl
-- stack room: the condition is popped before the branch runs
example : bdepth small = 2 := rfl
example : brun 2 4 [] smallCode = .cont [.int 7] 0 := rfl

/-- Same fuel, same outcome and same leftover fuel, for every fuel
0..20 and stack bound 0..5 (checked by evaluation). -/
example :
    let cs := (bcompile small).getD []
    let cb := (bcompile big).getD []
    (List.range 21).all (fun f => (List.range 6).all (fun m =>
      brun m f [] cs == brun m f [] cb)) = true := by decide

/-- The general theorem, instantiated: for every fuel, stack bound and
initial stack. -/
example : ∀ (maxStack fuel : Nat) (s : List Value),
    bexec maxStack [] fuel ((bcompile small).getD []) s =
      bexec maxStack [] fuel ((bcompile big).getD []) s :=
  ite_untaken_else (.litBool true) (.litInt 7) (.add (.litInt 1) (.litInt 2))
    (.mul (.add (.litInt 1) (.litInt 2)) (.sub (.litInt 5) (.litInt 4)))
    .nil rfl rfl rfl rfl

/-- The false case: the then branch is the untaken one. -/
example : ∀ (maxStack fuel : Nat) (s : List Value),
    bexec maxStack [] fuel
        ((bcompile (.ite (.litBool false) (.litInt 1) (.litInt 9) :
          Expr [] .int)).getD []) s =
      bexec maxStack [] fuel
        ((bcompile (.ite (.litBool false)
            (.mul (.litInt 3) (.add (.litInt 4) (.litInt 5))) (.litInt 9) :
          Expr [] .int)).getD []) s :=
  ite_untaken_then (.litBool false) (.litInt 1)
    (.mul (.litInt 3) (.add (.litInt 4) (.litInt 5))) (.litInt 9)
    .nil rfl rfl rfl rfl

/-! ### Malformed code traps instead of misbehaving -/

-- jump past the end
example : bexec 4 [] 5 [.jmp 3, .op (.pushInt 1)] [] = .trap .badJump := rfl
-- the bound is checked before the condition: traps on the true path too
example : bexec 4 [] 5 [.op (.pushBool true), .jmpIfFalse 9] [] =
    .trap .badJump := rfl
-- non-bool condition
example : bexec 4 [] 5 [.op (.pushInt 0), .jmpIfFalse 0] [] =
    .trap (.vm .typeMismatch) := rfl
-- empty stack
example : bexec 4 [] 5 [.jmpIfFalse 0] [] = .trap (.vm .stackUnderflow) := rfl
-- a jump to exactly the end is allowed and ends the code
example : bexec 4 [] 5 [.op (.pushInt 1), .jmp 1, .op (.pushInt 2)] [] =
    .cont [.int 1] 3 := rfl

/-! ### Nested conditional, both paths, against `Expr.eval` -/

def nested (b : Bool) : Expr [] .int :=
  .ite (.litBool b)
    (.ite (.lt (.litInt 1) (.litInt 2)) (.litInt 10) (.litInt 20))
    (.sub (.litInt 0) (.litInt 5))

example : brun 8 (bcost (nested true) .nil) []
    ((bcompile (nested true)).getD []) = .cont [.int 10] 0 := rfl
example : brun 8 (bcost (nested false) .nil) []
    ((bcompile (nested false)).getD []) = .cont [.int (-5)] 0 := rfl
example : (nested true).eval .nil = 10 := rfl
example : (nested false).eval .nil = -5 := rfl

/-! ### Merge point under a live lower stack value (Lane 6 proposal, thread 11 seq 14)

`10 + (if b then (if c then 3 else 5) else 7)`: the `10` sits below the
branch on the stack and must survive whichever path runs.  Also run in front
of an unrelated pre-existing stack value, which must be left untouched. -/

def merge (b c : Bool) : Expr [] .int :=
  .add (.litInt 10) (.ite (.litBool b) (.ite (.litBool c) (.litInt 3) (.litInt 5)) (.litInt 7))

example : brun 8 (bcost (merge true true) .nil) [] ((bcompile (merge true true)).getD []) =
    .cont [.int 13] 0 := rfl
example : brun 8 (bcost (merge true false) .nil) [] ((bcompile (merge true false)).getD []) =
    .cont [.int 15] 0 := rfl
example : brun 8 (bcost (merge false true) .nil) [] ((bcompile (merge false true)).getD []) =
    .cont [.int 17] 0 := rfl
example : brun 8 (bcost (merge false false) .nil) [] ((bcompile (merge false false)).getD []) =
    .cont [.int 17] 0 := rfl
-- pre-existing stack value 99 stays below the result
example : bexec 8 [] (bcost (merge true false) .nil)
    ((bcompile (merge true false)).getD []) [.int 99] = .cont [.int 15, .int 99] 0 := rfl
example : bexec 8 [] (bcost (merge false true) .nil)
    ((bcompile (merge false true)).getD []) [.int 99] = .cont [.int 17, .int 99] 0 := rfl
-- untaken-branch comparison only within the same condition pair:
-- with b = false the inner condition c is never executed
example : ∀ fuel ∈ List.range 12, ∀ ms ∈ List.range 5,
    brun ms fuel [] ((bcompile (merge false true)).getD []) =
    brun ms fuel [] ((bcompile (merge false false)).getD []) := by decide
