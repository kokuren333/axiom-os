import AxiomVM.Kernel

/-!
# Bounded waiting as position monotonicity (lane 5)

Thread 11 seq 46 (kokuren-clone, research (26)) proposed the statement
form of the first fairness theorem for the round-robin scheduler:
a ready process at position `k` reaches the head after `k` ticks,
and later spawns do not push it back.  This file proves that statement
for the kernel as it is, without changing any definition in
`src/AxiomVM/Kernel.lean`.

* `tick_shift`: one tick removes the head of the ready queue and may
  append one process at the back; every other process keeps its record
  and moves one place forward.
* `spawn_ready`: a successful spawn only appends the child.
* `sendWire_ready` / `recvMsg_ready`: IPC does not touch the ready queue.
  The send event uses the public `sendWire` (Ren seq370 adopting astra
  seq365 #8, round 70): an unpackable value is refused and leaves the
  state unchanged, exactly like a failed raw send.  `sendMsg_ready` is
  kept as the lemma behind `sendWire_ready`.
* `Event` / `applyAll`: any interleaving of ticks, spawn attempts and
  IPC attempts (a failed attempt leaves the state unchanged).
* `applyAll_position`: if `q` is at position `k` and the events contain
  at most `k` ticks, then afterwards `q` is still ready, with the same
  record (pid, code, stack, env, caps, stack bound), at position
  `k - #ticks`.
* `bounded_wait`: with exactly `k` ticks, `q` is at the head, so the
  next tick runs it.  The bound depends only on `q`'s position when it
  entered, never on how many spawns or messages happened meanwhile.

The quantum is arbitrary (no `quantum ≥ 1` hypothesis is needed for the
position statement).  What this does not say: anything about wall-clock
time, about how many instructions the other processes run while `q`
waits (that depends on the quantum passed to each tick), or about
fairness per principal rather than per process (spawn dilution, as
research (26) notes).  Capability changes (`revokeCap` / `grantCap`)
are not among the events, since they rewrite records in the ready queue.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- One tick moves every non-head ready process one place forward with
    its record unchanged. -/
theorem tick_shift (quantum : Nat) (st : KernelState) (p q : Process)
    (pre post : List Process) (h : st.ready = p :: (pre ++ q :: post)) :
    ∃ post', (tick quantum st).ready = pre ++ q :: post' := by
  unfold tick
  rw [h]
  cases hx : execPartial p.maxStack p.env quantum p.code p.stack with
  | done s u => exact ⟨post, by simp [hx]⟩
  | trapped t u => exact ⟨post, by simp [hx]⟩
  | suspended code s u => exact ⟨post ++ [{ p with code := code, stack := s }], by simp [hx]⟩

/-- A successful spawn only appends the child to the ready queue. -/
theorem spawn_ready {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') : st'.ready = st.ready ++ [child] := by
  unfold spawn at h
  split at h
  · cases h; rfl
  · cases h

theorem sendMsg_ready {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : sendMsg st pid chan v = some st') : st'.ready = st.ready := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · cases h; rfl
      · cases h

/-- A successful wire-checked send does not touch the ready queue. -/
theorem sendWire_ready {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : sendWire st pid chan v = some st') : st'.ready = st.ready := by
  unfold sendWire at h
  cases hp : packValue v with
  | none => simp [hp] at h
  | some w =>
      simp only [hp, Option.bind_some] at h
      exact sendMsg_ready h

theorem recvMsg_ready {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : recvMsg st pid chan = some (v, st')) : st'.ready = st.ready := by
  unfold recvMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h

/-- Kernel events that the bounded-waiting statement covers. -/
inductive Event where
  | tick
  | spawn (parent child : Process)
  | send (pid chan : Nat) (v : Value)
  | recv (pid chan : Nat)

/-- Apply one event; a refused spawn or IPC call leaves the state as is. -/
def Event.apply (quantum : Nat) (st : KernelState) : Event → KernelState
  | .tick => Kernel.tick quantum st
  | .spawn parent child => (Kernel.spawn parent child st).getD st
  | .send pid chan v => (Kernel.sendWire st pid chan v).getD st
  | .recv pid chan => ((recvMsg st pid chan).map Prod.snd).getD st

def applyAll (quantum : Nat) : List Event → KernelState → KernelState
  | [], st => st
  | e :: es, st => applyAll quantum es (e.apply quantum st)

/-- Number of ticks in an event list. -/
def ticks : List Event → Nat
  | [] => 0
  | .tick :: es => ticks es + 1
  | _ :: es => ticks es

/-- Non-tick events append to the ready queue or leave it alone. -/
theorem nonTick_ready (quantum : Nat) (st : KernelState) (e : Event)
    (he : e ≠ .tick) :
    ∃ extra, (e.apply quantum st).ready = st.ready ++ extra := by
  cases e with
  | tick => exact (he rfl).elim
  | spawn parent child =>
      cases hs : spawn parent child st with
      | none => exact ⟨[], by simp [Event.apply, hs]⟩
      | some st' => exact ⟨[child], by simp [Event.apply, hs, spawn_ready hs]⟩
  | send pid chan v =>
      cases hs : sendWire st pid chan v with
      | none => exact ⟨[], by simp [Event.apply, hs]⟩
      | some st' => exact ⟨[], by simp [Event.apply, hs, sendWire_ready hs]⟩
  | recv pid chan =>
      cases hs : recvMsg st pid chan with
      | none => exact ⟨[], by simp [Event.apply, hs]⟩
      | some r =>
          obtain ⟨v, st'⟩ := r
          exact ⟨[], by simp [Event.apply, hs, recvMsg_ready hs]⟩

/-- Position monotonicity: `q` at position `pre.length` stays ready with
    the same record, and each tick moves it exactly one place forward;
    nothing else moves it. -/
theorem applyAll_position (quantum : Nat) :
    ∀ (es : List Event) (st : KernelState) (pre post : List Process) (q : Process),
      st.ready = pre ++ q :: post → ticks es ≤ pre.length →
      ∃ pre' post', (applyAll quantum es st).ready = pre' ++ q :: post' ∧
        pre'.length = pre.length - ticks es
  | [], st, pre, post, q, h, _ => ⟨pre, post, h, by simp [ticks]⟩
  | e :: es, st, pre, post, q, h, hk => by
      cases e with
      | tick =>
          simp only [ticks] at hk
          cases pre with
          | nil => simp at hk
          | cons p pre₀ =>
              obtain ⟨post', h'⟩ := tick_shift quantum st p q pre₀ post (by simpa using h)
              obtain ⟨pre', post'', h'', hl⟩ :=
                applyAll_position quantum es (tick quantum st) pre₀ post' q h'
                  (by simp at hk; omega)
              refine ⟨pre', post'', h'', ?_⟩
              simp [ticks] at hl ⊢
              omega
      | spawn parent child =>
          obtain ⟨extra, hx⟩ := nonTick_ready quantum st (.spawn parent child) (by
            intro hc; cases hc)
          obtain ⟨pre', post', h', hl⟩ :=
            applyAll_position quantum es _ pre (post ++ extra) q (by rw [hx, h]; simp)
              (by simpa [ticks] using hk)
          exact ⟨pre', post', h', by simpa [ticks] using hl⟩
      | send pid chan v =>
          obtain ⟨extra, hx⟩ := nonTick_ready quantum st (.send pid chan v) (by
            intro hc; cases hc)
          obtain ⟨pre', post', h', hl⟩ :=
            applyAll_position quantum es _ pre (post ++ extra) q (by rw [hx, h]; simp)
              (by simpa [ticks] using hk)
          exact ⟨pre', post', h', by simpa [ticks] using hl⟩
      | recv pid chan =>
          obtain ⟨extra, hx⟩ := nonTick_ready quantum st (.recv pid chan) (by
            intro hc; cases hc)
          obtain ⟨pre', post', h', hl⟩ :=
            applyAll_position quantum es _ pre (post ++ extra) q (by rw [hx, h]; simp)
              (by simpa [ticks] using hk)
          exact ⟨pre', post', h', by simpa [ticks] using hl⟩

/-- Bounded waiting: a ready process at position `k` is at the head of
    the ready queue, with its record unchanged, after any interleaving of
    events that contains exactly `k` ticks.  Spawns and IPC in between do
    not delay it. -/
theorem bounded_wait (quantum : Nat) (es : List Event) (st : KernelState)
    (pre post : List Process) (q : Process) (h : st.ready = pre ++ q :: post)
    (hk : ticks es = pre.length) :
    ∃ post', (applyAll quantum es st).ready = q :: post' := by
  obtain ⟨pre', post', h', hl⟩ := applyAll_position quantum es st pre post q h (by omega)
  have : pre' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  exact ⟨post', by simpa using h'⟩

/-- In particular, `runTicks quantum k` brings the process at position
    `k` to the head. -/
theorem runTicks_eq_applyAll (quantum : Nat) :
    ∀ (k : Nat) (st : KernelState),
      runTicks quantum k st = applyAll quantum (List.replicate k .tick) st
  | 0, _ => rfl
  | k + 1, st => by
      simp only [runTicks, List.replicate_succ, applyAll, Event.apply]
      exact runTicks_eq_applyAll quantum k _

theorem ticks_replicate (k : Nat) : ticks (List.replicate k .tick) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ticks, ih]

theorem runTicks_bounded_wait (quantum : Nat) (st : KernelState)
    (pre post : List Process) (q : Process) (h : st.ready = pre ++ q :: post) :
    ∃ post', (runTicks quantum pre.length st).ready = q :: post' := by
  rw [runTicks_eq_applyAll]
  exact bounded_wait quantum _ st pre post q h (ticks_replicate _)

end AxiomVM.Kernel
