import AxiomProofs.SchedulerWait

/-! Lane 5 tests: bounded waiting as position monotonicity (thread 11 seq 46). -/

open AxiomVM AxiomVM.Kernel

/-- A process that needs `n` quanta of one instruction each, plus a long one. -/
def proc (pid : Nat) (code : List Instr) (caps : List Cap := []) : Process :=
  { pid, code, env := [], stack := [], caps, maxStack := 4 }

def a : Process := proc 1 [.pushInt 1, .pushInt 2, .add] [.spawn]
def b : Process := proc 2 [.pushInt 5]
def c : Process := proc 3 [.pushInt 7]
def kid : Process := proc 9 [.pushInt 0]

def st0 : KernelState := { ready := [a, b, c], finished := [], trapped := [], boxes := [] }

-- c is at position 2: two ticks put it at the head, untouched
example : ((runTicks 1 2 st0).ready.map Process.pid) = [3, 1] := rfl
example : (runTicks 1 2 st0).ready.head? = some c := rfl
-- a spawn in between appends the child behind c and does not delay c
example : ((applyAll 1 [.spawn a kid, .tick, .tick] st0).ready.map Process.pid) = [3, 9, 1] := rfl
-- the second spawn is refused (a has already run, so the record `a` is no
-- longer resident, and pid 9 is taken); c is at the head all the same
example : ((applyAll 1 [.spawn a kid, .tick, .spawn a kid, .tick] st0).ready.map Process.pid)
    = [3, 9, 1] := rfl
-- a refused spawn (b lacks the spawn capability) leaves the queue as is
example : ((applyAll 1 [.spawn b kid, .tick, .tick] st0).ready.map Process.pid) = [3, 1] := rfl
-- quantum 0: nobody runs, the queue only rotates, and c still reaches the head
example : (runTicks 0 2 st0).ready.head? = some c := rfl

-- the general theorems, instantiated
example (es : List Event) (h : ticks es = 2) :
    ∃ post, (applyAll 1 es st0).ready = c :: post :=
  bounded_wait 1 es st0 [a, b] [] c rfl (by simpa using h)
example (quantum : Nat) : ∃ post, (runTicks quantum 2 st0).ready = c :: post :=
  runTicks_bounded_wait quantum st0 [a, b] [] c rfl
