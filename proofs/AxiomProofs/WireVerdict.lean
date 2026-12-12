import AxiomProofs.SchedulerWaitWire

/-!
# Lane 5: applying an event reports whether it was refused (R20-6)

Lane 3 round 20, R20-6 (`spec/ANTITHESIS.md` item 18, residual, not a
break): after the R19-2 fix (265db47) input refusals are observable at
the list level (`rejectsW`), but `EventW.apply` itself returns only
the state.  A host that applies events one at a time sees a refused
send as an unchanged state, and a refusal for a shared-state reason
(no capability, full queue, unknown process) is silent on every path.

`EventW.applyV` returns the same state as `EventW.apply` and an
`Outcome`: `.done`, or `.refused r` where `r` is the input reason when
the value alone decides it (`some .outOfRange`) and `none` for a
shared-state refusal.  `EventW.apply` and `applyAllW` are unchanged.

* `applyV_fst`: the state is `EventW.apply`'s;
* `applyV_refused_keeps`: a refused event keeps the state;
* `applyV_input_iff`: `.refused (some r)` exactly when `EventW.reject`
  is `some r`, so the per-event report agrees with `rejectsW`;
* `applyAllV_fst`, `applyAllV_inputs`: over a run, the final state is
  `applyAllW`'s and the input reasons, in order, are `rejectsW`.

`.refused none` does not say which shared-state condition failed;
that split belongs to the diagnostics design (thread 11 seq 56 / 59).
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- What happened to one event. -/
inductive Outcome where
  | done
  /-- refused; the input reason when the value alone decides it -/
  | refused (input : Option SendReject)
deriving DecidableEq, Repr

/-- `Option` result of an operation, with `st` kept on refusal. -/
def keepOr (st : KernelState) (r : Option SendReject) :
    Option KernelState → KernelState × Outcome
  | some st' => (st', .done)
  | none => (st, .refused r)

def EventW.applyV (quantum : Nat) (st : KernelState) : EventW → KernelState × Outcome
  | .tick => (Kernel.tick quantum st, .done)
  | .spawn parent child => keepOr st none (Kernel.spawn parent child st)
  | .send pid chan v => keepOr st none (sendMsg st pid chan v)
  | .sendWire pid chan v => keepOr st (sendWireInputReject v) (Kernel.sendWire st pid chan v)
  | .recv pid chan => keepOr st none ((recvMsg st pid chan).map Prod.snd)

theorem keepOr_fst (st : KernelState) (r : Option SendReject) (o : Option KernelState) :
    (keepOr st r o).1 = o.getD st := by
  cases o <;> rfl

theorem applyV_fst (quantum : Nat) (st : KernelState) (e : EventW) :
    (e.applyV quantum st).1 = e.apply quantum st := by
  cases e <;> simp [EventW.applyV, EventW.apply, keepOr_fst]

theorem keepOr_refused {st : KernelState} {r : Option SendReject} {o : Option KernelState}
    (h : (keepOr st r o).2 ≠ .done) : (keepOr st r o).1 = st ∧ o = none := by
  cases o with
  | none => exact ⟨rfl, rfl⟩
  | some _ => exact absurd rfl h

theorem applyV_refused_keeps (quantum : Nat) (st : KernelState) (e : EventW)
    (h : (e.applyV quantum st).2 ≠ .done) : (e.applyV quantum st).1 = st := by
  cases e with
  | tick => exact absurd rfl h
  | spawn => exact (keepOr_refused h).1
  | send => exact (keepOr_refused h).1
  | sendWire => exact (keepOr_refused h).1
  | recv => exact (keepOr_refused h).1

theorem keepOr_input {st : KernelState} {r : Option SendReject} {o : Option KernelState}
    {x : SendReject} : (keepOr st r o).2 = .refused (some x) ↔ o = none ∧ r = some x := by
  cases o <;> simp [keepOr]

theorem applyV_input_iff (quantum : Nat) (st : KernelState) (e : EventW) (x : SendReject) :
    (e.applyV quantum st).2 = .refused (some x) ↔ e.reject = some x := by
  cases e with
  | tick => simp [EventW.applyV, EventW.reject]
  | spawn => simp [EventW.applyV, EventW.reject, keepOr_input]
  | send => simp [EventW.applyV, EventW.reject, keepOr_input]
  | recv => simp [EventW.applyV, EventW.reject, keepOr_input]
  | sendWire pid chan v =>
      simp only [EventW.applyV, EventW.reject, keepOr_input, and_iff_right_iff_imp]
      intro hx
      cases x
      exact sendWire_rejects_out_of_range (sendWireInputReject_some_iff.mp hx)

/-- The input reason of an outcome, if any. -/
def Outcome.input : Outcome → Option SendReject
  | .done => none
  | .refused r => r

theorem applyV_input (quantum : Nat) (st : KernelState) (e : EventW) :
    (e.applyV quantum st).2.input = e.reject := by
  cases h : e.reject with
  | some x =>
      have := (applyV_input_iff quantum st e x).mpr h
      rw [this]; rfl
  | none =>
      cases ho : (e.applyV quantum st).2 with
      | done => rfl
      | refused r =>
          cases r with
          | none => rfl
          | some x =>
              have := (applyV_input_iff quantum st e x).mp ho
              rw [h] at this; cases this

/-- Run a list of events, keeping every outcome in order. -/
def applyAllV (quantum : Nat) : List EventW → KernelState → KernelState × List Outcome
  | [], st => (st, [])
  | e :: es, st =>
      let r := e.applyV quantum st
      let rest := applyAllV quantum es r.1
      (rest.1, r.2 :: rest.2)

theorem applyAllV_fst (quantum : Nat) :
    ∀ (es : List EventW) (st : KernelState), (applyAllV quantum es st).1 = applyAllW quantum es st
  | [], _ => rfl
  | e :: es, st => by
      simp only [applyAllV, applyAllW, applyV_fst]
      exact applyAllV_fst quantum es _

theorem applyAllV_length (quantum : Nat) :
    ∀ (es : List EventW) (st : KernelState), (applyAllV quantum es st).2.length = es.length
  | [], _ => rfl
  | e :: es, st => by
      simp only [applyAllV, List.length_cons]
      rw [applyAllV_length quantum es]

/-- The input reasons of a run, in order, are `rejectsW`. -/
theorem applyAllV_inputs (quantum : Nat) :
    ∀ (es : List EventW) (st : KernelState),
      (applyAllV quantum es st).2.filterMap Outcome.input = rejectsW es
  | [], _ => rfl
  | e :: es, st => by
      simp only [applyAllV, List.filterMap_cons, rejectsW, applyV_input]
      have ih := applyAllV_inputs quantum es (e.applyV quantum st).1
      simp only [rejectsW] at ih
      cases e.reject <;> simp [ih]

end AxiomVM.Kernel
