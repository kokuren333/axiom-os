import AxiomProofs.SchedulerWait

/-!
# Bounded waiting with both send paths (lane 5, thread 11 seq 93 item 2)

The migration under discussion (seq 91, seq 93) is DONE since round 70:
the send event of `SchedulerWait.lean` now uses the public `sendWire`
(Ren seq370 adopting astra seq365 #8).  `EventW` still carries *both*
send paths next to tick, spawn and receive, so the raw-send case of
`EventW.apply` remains available as the contrast.  `applyAllW_position` /
`bounded_waitW` hold for any interleaving of them, and `Event.toW`
embeds the old event type with the same result and the same tick count
(`applyAllW_toW`, `ticksW_toW`) -- it now maps `.send` to `.sendWire`,
since `Event.send` is itself wire-checked; `Event.toWire` is the same
map, kept as the named replacement.  The old theorem is therefore the
special case with no raw `sendWire` events only in the `EventW` sense
(`bounded_wait_via_W`).  Whichever way the migration had gone (replace,
or keep raw send beside `sendWire`), the bounded-waiting statement
keeps its full scope; the replace branch is the one taken.

Still not covered, as before: `grantCap` / `revokeCap` and the public
`grantDelegated` / `revokeHeldCap`, which rewrite capability lists of
ready records (positions do not change, records do).
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- `Event` plus the public wire-checked send. -/
inductive EventW where
  | tick
  | spawn (parent child : Process)
  | send (pid chan : Nat) (v : Value)
  | sendWire (pid chan : Nat) (v : Value)
  | recv (pid chan : Nat)

def EventW.apply (quantum : Nat) (st : KernelState) : EventW → KernelState
  | .tick => Kernel.tick quantum st
  | .spawn parent child => (Kernel.spawn parent child st).getD st
  | .send pid chan v => (sendMsg st pid chan v).getD st
  | .sendWire pid chan v => (Kernel.sendWire st pid chan v).getD st
  | .recv pid chan => ((recvMsg st pid chan).map Prod.snd).getD st

def applyAllW (quantum : Nat) : List EventW → KernelState → KernelState
  | [], st => st
  | e :: es, st => applyAllW quantum es (e.apply quantum st)

def ticksW : List EventW → Nat
  | [] => 0
  | .tick :: es => ticksW es + 1
  | _ :: es => ticksW es

/-- `Event` embedded into `EventW`.  Since round 70 `Event.send` is
    itself wire-checked, it maps to `.sendWire`, not to the raw `.send`. -/
def Event.toW : Event → EventW
  | .tick => .tick
  | .spawn parent child => .spawn parent child
  | .send pid chan v => .sendWire pid chan v
  | .recv pid chan => .recv pid chan

theorem applyAllW_toW (quantum : Nat) :
    ∀ (es : List Event) (st : KernelState),
      applyAllW quantum (es.map Event.toW) st = applyAll quantum es st
  | [], _ => rfl
  | e :: es, st => by
      cases e <;> simp only [List.map_cons, applyAllW, applyAll, Event.toW,
        EventW.apply, Event.apply] <;> exact applyAllW_toW quantum es _

theorem ticksW_toW : ∀ es : List Event, ticksW (es.map Event.toW) = ticks es
  | [] => rfl
  | e :: es => by
      cases e <;> simp only [List.map_cons, Event.toW, ticksW, ticks, ticksW_toW es]

theorem nonTickW_ready (quantum : Nat) (st : KernelState) (e : EventW)
    (he : e ≠ .tick) :
    ∃ extra, (e.apply quantum st).ready = st.ready ++ extra := by
  cases e with
  | tick => exact (he rfl).elim
  | spawn parent child =>
      cases hs : spawn parent child st with
      | none => exact ⟨[], by simp [EventW.apply, hs]⟩
      | some st' => exact ⟨[child], by simp [EventW.apply, hs, spawn_ready hs]⟩
  | send pid chan v =>
      cases hs : sendMsg st pid chan v with
      | none => exact ⟨[], by simp [EventW.apply, hs]⟩
      | some st' => exact ⟨[], by simp [EventW.apply, hs, sendMsg_ready hs]⟩
  | sendWire pid chan v =>
      cases hs : sendWire st pid chan v with
      | none => exact ⟨[], by simp [EventW.apply, hs]⟩
      | some st' => exact ⟨[], by simp [EventW.apply, hs, sendWire_ready hs]⟩
  | recv pid chan =>
      cases hs : recvMsg st pid chan with
      | none => exact ⟨[], by simp [EventW.apply, hs]⟩
      | some r =>
          obtain ⟨v, st'⟩ := r
          exact ⟨[], by simp [EventW.apply, hs, recvMsg_ready hs]⟩

theorem applyAllW_position (quantum : Nat) :
    ∀ (es : List EventW) (st : KernelState) (pre post : List Process) (q : Process),
      st.ready = pre ++ q :: post → ticksW es ≤ pre.length →
      ∃ pre' post', (applyAllW quantum es st).ready = pre' ++ q :: post' ∧
        pre'.length = pre.length - ticksW es
  | [], st, pre, post, q, h, _ => ⟨pre, post, h, by simp [ticksW]⟩
  | e :: es, st, pre, post, q, h, hk => by
      by_cases he : e = .tick
      · subst he
        simp only [ticksW] at hk
        cases pre with
        | nil => simp at hk
        | cons p pre₀ =>
            obtain ⟨post', h'⟩ := tick_shift quantum st p q pre₀ post (by simpa using h)
            obtain ⟨pre', post'', h'', hl⟩ :=
              applyAllW_position quantum es (tick quantum st) pre₀ post' q h'
                (by simp at hk; omega)
            refine ⟨pre', post'', h'', ?_⟩
            simp [ticksW] at hl ⊢
            omega
      · obtain ⟨extra, hx⟩ := nonTickW_ready quantum st e he
        have hk' : ticksW (e :: es) = ticksW es := by
          cases e <;> first | exact (he rfl).elim | rfl
        obtain ⟨pre', post', h', hl⟩ :=
          applyAllW_position quantum es _ pre (post ++ extra) q (by rw [hx, h]; simp)
            (by rw [hk'] at hk; exact hk)
        exact ⟨pre', post', h', by rw [hk']; exact hl⟩

/-- Bounded waiting with raw and wire-checked sends interleaved. -/
theorem bounded_waitW (quantum : Nat) (es : List EventW) (st : KernelState)
    (pre post : List Process) (q : Process) (h : st.ready = pre ++ q :: post)
    (hk : ticksW es = pre.length) :
    ∃ post', (applyAllW quantum es st).ready = q :: post' := by
  obtain ⟨pre', post', h', hl⟩ := applyAllW_position quantum es st pre post q h (by omega)
  have : pre' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  exact ⟨post', by simpa using h'⟩

/-- The old theorem, recovered through the embedding. -/
theorem bounded_wait_via_W (quantum : Nat) (es : List Event) (st : KernelState)
    (pre post : List Process) (q : Process) (h : st.ready = pre ++ q :: post)
    (hk : ticks es = pre.length) :
    ∃ post', (applyAll quantum es st).ready = q :: post' := by
  rw [← applyAllW_toW]
  exact bounded_waitW quantum _ st pre post q h (by rw [ticksW_toW]; exact hk)


/-! ### Replacing raw sends by wire sends (Lane 3 R19-2)

Since round 70 `Event.toWire` is the same map as `Event.toW`:
`Event.send` is itself wire-checked, so the replacement is already
the event type.  The theorems below are kept as the recorded
justification of that replacement.  `applyAllW_toW` keeps the raw
`.send` only inside `EventW`, as the contrast path.  Replacing it by
`.sendWire` changes exactly one thing: a value that does not pack is
refused, and `EventW.apply` keeps the state.  `rejectsW` makes those
refusals observable with their reason, and `applyAllW_toWire` proves
that with no refusal the replaced run is the old run, state for
state.  A state failure (no capability, full queue) is the same on
both paths. -/

/-- The old event list with every raw send replaced by a wire send. -/
def Event.toWire : Event → EventW
  | .tick => .tick
  | .spawn parent child => .spawn parent child
  | .send pid chan v => .sendWire pid chan v
  | .recv pid chan => .recv pid chan

/-- The input refusal an event meets, if any. -/
def EventW.reject : EventW → Option SendReject
  | .sendWire _ _ v => sendWireInputReject v
  | _ => none

/-- Every input refusal of a run, in order. -/
def rejectsW (es : List EventW) : List SendReject := es.filterMap EventW.reject

/-- A packable wire send is the raw send. -/
theorem sendWire_eq_sendMsg_of_pack {st : KernelState} {pid chan : Nat} {v : Value}
    {w : WireValue} (hp : packValue v = some w) :
    sendWire st pid chan v = sendMsg st pid chan v := by
  simp only [sendWire, hp, Option.bind_some, unpackValue_packValue hp]

/-- A refused wire send keeps the state (the R19-2 drop), and its
    reason is the input refusal. -/
theorem sendWire_apply_refused (quantum : Nat) (st : KernelState) {pid chan : Nat}
    {v : Value} (hp : packValue v = none) :
    (EventW.sendWire pid chan v).apply quantum st = st ∧
      (EventW.sendWire pid chan v).reject = some .outOfRange := by
  refine ⟨by simp [EventW.apply, sendWire_rejects_out_of_range hp], ?_⟩
  simp only [EventW.reject]
  exact sendWireInputReject_some_iff.mpr hp

/-- With no input refusal, replacing every raw send by a wire send gives
    the old run's state. -/
theorem applyAllW_toWire (quantum : Nat) :
    ∀ (es : List Event) (st : KernelState),
      rejectsW (es.map Event.toWire) = [] →
      applyAllW quantum (es.map Event.toWire) st = applyAll quantum es st
  | [], _, _ => rfl
  | e :: es, st, h => by
      cases e with
      | tick =>
          simp only [rejectsW, List.map_cons, List.filterMap_cons, Event.toWire,
            EventW.reject] at h
          simp only [List.map_cons, applyAllW, applyAll, Event.toWire, EventW.apply, Event.apply]
          exact applyAllW_toWire quantum es _ h
      | spawn parent child =>
          simp only [rejectsW, List.map_cons, List.filterMap_cons, Event.toWire,
            EventW.reject] at h
          simp only [List.map_cons, applyAllW, applyAll, Event.toWire, EventW.apply, Event.apply]
          exact applyAllW_toWire quantum es _ h
      | recv pid chan =>
          simp only [rejectsW, List.map_cons, List.filterMap_cons, Event.toWire,
            EventW.reject] at h
          simp only [List.map_cons, applyAllW, applyAll, Event.toWire, EventW.apply, Event.apply]
          exact applyAllW_toWire quantum es _ h
      | send pid chan v =>
          cases hp : packValue v with
          | none =>
              have hr : sendWireInputReject v = some .outOfRange :=
                sendWireInputReject_some_iff.mpr hp
              simp [rejectsW, Event.toWire, EventW.reject, hr] at h
          | some w =>
              have hr : sendWireInputReject v = none := by
                unfold sendWireInputReject; simp [hp]
              simp only [rejectsW, List.map_cons, List.filterMap_cons, Event.toWire,
                EventW.reject, hr] at h
              simp only [List.map_cons, applyAllW, applyAll, Event.toWire, EventW.apply,
                Event.apply, sendWire_eq_sendMsg_of_pack hp]
              exact applyAllW_toWire quantum es _ h

/-- Ticks are the same after the replacement. -/
theorem ticksW_toWire : ∀ es : List Event, ticksW (es.map Event.toWire) = ticks es
  | [] => rfl
  | e :: es => by
      cases e <;> simp only [List.map_cons, Event.toWire, ticksW, ticks, ticksW_toWire es]

end AxiomVM.Kernel
