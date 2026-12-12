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
