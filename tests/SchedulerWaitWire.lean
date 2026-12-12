import AxiomProofs.SchedulerWaitWire

/-! Lane 5 tests: bounded waiting with raw and wire-checked sends (thread 11 seq 93 item 2). -/

open AxiomVM AxiomVM.Kernel

def swProc (pid : Nat) (caps : List Cap) : Process :=
  { pid, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [], caps, maxStack := 4 }

def swSt : KernelState :=
  { ready := [swProc 1 [.send 0], swProc 2 [], swProc 3 []], finished := [], trapped := [], boxes := [] }

-- a refused wire send (out of range), an accepted wire send, a raw send, then two ticks:
-- pid 3 started at position 2 and is at the head
def swEvents : List EventW :=
  [.sendWire 1 0 (.nat (2 ^ 64)), .sendWire 1 0 (.nat 5), .send 1 0 (.nat (2 ^ 64)), .tick, .tick]
example : ticksW swEvents = 2 := rfl
example : ((applyAllW 1 swEvents swSt).ready.map Process.pid).head? = some 3 := rfl
example : ∃ post', (applyAllW 1 swEvents swSt).ready = swProc 3 [] :: post' :=
  bounded_waitW 1 swEvents swSt [swProc 1 [.send 0], swProc 2 []] [] (swProc 3 []) rfl rfl
-- the raw send queued an out-of-range value, the refused wire send queued nothing
example : queueOf (applyAllW 1 swEvents swSt).boxes 0 = [.nat 5, .nat (2 ^ 64)] := rfl
-- old events embed with the same result
example (es : List Event) : applyAllW 1 (es.map Event.toW) swSt = applyAll 1 es swSt :=
  applyAllW_toW 1 es swSt

-- Lane 3 R19-2: replacing the raw send by a wire send
def swOld : List Event := [.send 1 0 (.nat 5), .send 1 0 (.nat (2 ^ 64)), .tick]
-- the out-of-range send is refused, and the refusal is visible with its reason
example : rejectsW (swOld.map Event.toWire) = [.outOfRange] := by decide
-- Ren seq370 #8 (lane 1 round 70): Event.apply .send now goes through
-- sendWire, so the old run refuses the out-of-range send too -- the
-- distinction this example used to pin (old run queued it, replaced
-- run did not) is gone by design. Both runs now queue only the
-- in-range value; the refusal is visible as [.outOfRange] above.
example : queueOf (applyAll 1 swOld swSt).boxes 0 = [.nat 5] := rfl
example : queueOf (applyAllW 1 (swOld.map Event.toWire) swSt).boxes 0 = [.nat 5] := rfl
-- with only packable values there is no refusal, and the runs are equal
def swPackable : List Event := [.send 1 0 (.nat 5), .tick, .send 1 0 (.int (-7)), .tick]
example : rejectsW (swPackable.map Event.toWire) = [] := by decide
example : applyAllW 1 (swPackable.map Event.toWire) swSt = applyAll 1 swPackable swSt :=
  applyAllW_toWire 1 swPackable swSt (by decide)
example : ticksW (swPackable.map Event.toWire) = 2 := rfl
