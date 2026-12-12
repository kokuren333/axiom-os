import AxiomVM.VM

/-!
# AxiomVM.Kernel (M3, first slice): deterministic scheduler + capabilities

A *model* of the virtual-OS layer, not yet an enforcement mechanism in
the language or Proof Gate.  Integrating this capability model into the
trust boundary is a proposal for human approval in the quest thread
(see `spec/KERNEL.md`); nothing here silently changes the existing
verifier or permission model, because none exists yet to change.

What is modelled:
- processes running VM bytecode (`Instr`) with their own environment,
  stack, stack bound, and a list of capabilities;
- `execPartial`: run at most `quantum` instructions, returning the
  remaining code on suspension (the existing `exec` cannot resume,
  since it drops the remaining code on `outOfFuel`);
- `tick`: one deterministic round-robin step -- run the head of the
  ready queue for one quantum, move it to the back if suspended, or
  to `finished`/`trapped` if it completed or trapped;
- `spawn`: a parent holding the `spawn` capability may add a child
  only if the child's capabilities are a subset of the parent's
  (attenuation only; no amplification, no self-extension).

Proved here (no `sorry`, no added axioms):
- `execPartial_used_le`: a quantum never executes more instructions
  than its fuel;
- `execPartial_suspended_suffix`: suspended remaining code is a suffix
  of the original code, and the used count is exactly the executed
  prefix length;
- `execPartial_done_exec`: completing under `execPartial` agrees with
  the existing `exec` (same final stack, residual fuel `fuel - used`);
- `execPartial_stack_bound`: the stack bound is preserved;
- `tick_caps_preserved`: scheduling never changes any ready process's
  capabilities or pid -- every ready process after a tick is a ready
  process from before, with identical caps (the head may have advanced
  code/stack, nothing else);
- `tick_count_preserved` / `runTicks_count_preserved`: processes are
  never created or lost by scheduling;
- `spawn_caps_subset` / `spawn_no_amplify`: a spawned child's
  capabilities are a subset of its parent's, and spawn adds no other
  process.

Second slice: capability-checked FIFO IPC mailboxes (below).
Not modelled (see `spec/KERNEL.md`): capability grant
or revocation between running processes, blocking receive, queue bounds, priority/fairness beyond
round-robin order, heap bounds, effects in the language, and any
hardware (M4).  Determinism of `tick` is by construction (it is a
plain function); no separate determinism theorem is claimed as a
result.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- Capabilities a process may hold.  `send`/`recv` name a channel;
    IPC itself is not modelled in this slice. -/
inductive Cap where
  | send (chan : Nat)
  | recv (chan : Nat)
  | spawn
  | emitLog
deriving DecidableEq, Repr

/-- Capability attenuation order: every capability in `a` is in `b`. -/
def CapSubset (a b : List Cap) : Prop := ∀ c ∈ a, c ∈ b

/-- Decidable check for `CapSubset`. -/
def capsSubset (a b : List Cap) : Bool :=
  a.all (fun c => b.contains c)

theorem capsSubset_iff {a b : List Cap} :
    capsSubset a b = true ↔ CapSubset a b := by
  simp [capsSubset, CapSubset, List.all_eq_true]

theorem CapSubset.refl (a : List Cap) : CapSubset a a :=
  fun _ h => h

theorem CapSubset.trans {a b c : List Cap} :
    CapSubset a b → CapSubset b c → CapSubset a c :=
  fun hab hbc x hx => hbc x (hab x hx)

/-- A process: VM code plus its private environment, stack, stack
    bound, and capabilities.  Environments/stacks are per-process
    values, so no process can name another's memory in this model. -/
structure Process where
  pid : Nat
  code : List Instr
  env : List Value
  stack : List Value
  caps : List Cap
  maxStack : Nat
deriving Repr

/-- Kernel state: ready queue in scheduling order, plus records of
    finished (pid, final stack) and trapped (pid, trap) processes. -/
structure KernelState where
  ready : List Process
  finished : List (Nat × List Value)
  trapped : List (Nat × Trap)
deriving Repr

/-- Outcome of running a bounded quantum.  `used` counts executed
    instructions. -/
inductive Partial where
  | done (stack : List Value) (used : Nat)
  | suspended (code : List Instr) (stack : List Value) (used : Nat)
  | trapped (t : Trap) (used : Nat)
deriving Repr

/-- Instructions executed by a partial run. -/
def Partial.used : Partial → Nat
  | .done _ u => u
  | .suspended _ _ u => u
  | .trapped _ u => u

/-- Run at most `fuel` instructions, keeping the remaining code on
    suspension so the process can resume next quantum.  Total by
    structural recursion on fuel. -/
def execPartial (maxStack : Nat) (env : List Value) :
    Nat → List Instr → List Value → Partial
  | _, [], s => .done s 0
  | 0, code@(_ :: _), s => .suspended code s 0
  | fuel + 1, i :: code, s =>
      match step maxStack env i s with
      | .error t => .trapped t 1
      | .ok s' =>
          match execPartial maxStack env fuel code s' with
          | .done s'' u => .done s'' (u + 1)
          | .suspended c s'' u => .suspended c s'' (u + 1)
          | .trapped t u => .trapped t (u + 1)

/-- Empty code completes immediately at any fuel. -/
theorem execPartial_nil (maxStack : Nat) (env : List Value)
    (fuel : Nat) (s : List Value) :
    execPartial maxStack env fuel [] s = .done s 0 := by
  cases fuel <;> rfl

/-- A quantum never executes more instructions than its fuel. -/
theorem execPartial_used_le (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s : List Value),
    (execPartial maxStack env fuel code s).used ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s
      cases code <;> simp [execPartial, Partial.used]
  | succ fuel ih =>
      intro code s
      cases code with
      | nil => simp [execPartial, Partial.used]
      | cons i code =>
          simp only [execPartial]
          cases hstep : step maxStack env i s with
          | error t => simp [Partial.used]
          | ok s' =>
              have h := ih code s'
              cases hrec : execPartial maxStack env fuel code s' <;>
                simp [hrec, Partial.used] at h ⊢ <;> omega

/-- Suspended remaining code is a suffix of the original code, and
    `used` is exactly the executed prefix length: resuming neither
    replays nor skips instructions. -/
theorem execPartial_suspended_suffix (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s : List Value)
      (rest : List Instr) (s' : List Value) (u : Nat),
    execPartial maxStack env fuel code s = .suspended rest s' u →
    ∃ pre : List Instr, pre ++ rest = code ∧ pre.length = u := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s rest s' u h
      cases code with
      | nil => simp [execPartial] at h
      | cons i code =>
          simp [execPartial] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨[], rfl, rfl⟩
  | succ fuel ih =>
      intro code s rest s' u h
      cases code with
      | nil => simp [execPartial] at h
      | cons i code =>
          simp only [execPartial] at h
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              cases hrec : execPartial maxStack env fuel code s'' with
              | done s''' u' => simp [hrec] at h
              | trapped t u' => simp [hrec] at h
              | suspended rest' s''' u' =>
                  simp [hrec] at h
                  obtain ⟨rfl, -, rfl⟩ := h
                  obtain ⟨pre, hpre, hlen⟩ := ih code s'' rest' s''' u' hrec
                  exact ⟨i :: pre, by simp [hpre], by simp [hlen]⟩

/-- Completing under `execPartial` agrees with the existing `exec`:
    same final stack, residual fuel `fuel - used`. -/
theorem execPartial_done_exec (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (u : Nat),
    execPartial maxStack env fuel code s = .done s' u →
    exec maxStack env fuel code s = .cont s' (fuel - u) := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' u h
      cases code with
      | nil =>
          simp [execPartial] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [exec_nil]
      | cons i code => simp [execPartial] at h
  | succ fuel ih =>
      intro code s s' u h
      cases code with
      | nil =>
          simp [execPartial] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [exec_nil]
      | cons i code =>
          simp only [execPartial] at h
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              cases hrec : execPartial maxStack env fuel code s'' with
              | suspended rest s''' u' => simp [hrec] at h
              | trapped t u' => simp [hrec] at h
              | done s''' u' =>
                  simp [hrec] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hexec := ih code s'' s''' u' hrec
                  have hle := execPartial_used_le maxStack env fuel code s''
                  simp [hrec, Partial.used] at hle
                  simp only [exec, hstep]
                  rw [hexec]
                  congr 1
                  omega

/-- The stack bound is preserved by a partial run (done or
    suspended), given it held initially. -/
theorem execPartial_stack_bound (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s : List Value),
    s.length ≤ maxStack →
    (∀ s' u, execPartial maxStack env fuel code s = .done s' u →
      s'.length ≤ maxStack) ∧
    (∀ rest s' u,
      execPartial maxStack env fuel code s = .suspended rest s' u →
      s'.length ≤ maxStack) := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s hs
      cases code with
      | nil =>
          constructor
          · intro s' u h
            rw [execPartial_nil] at h
            injection h with h1 _
            subst h1; exact hs
          · intro rest s' u h
            rw [execPartial_nil] at h
            cases h
      | cons i code =>
          constructor
          · intro s' u h; simp [execPartial] at h
          · intro rest s' u h
            simp [execPartial] at h
            obtain ⟨-, rfl, -⟩ := h; exact hs
  | succ fuel ih =>
      intro code s hs
      cases code with
      | nil =>
          constructor
          · intro s' u h
            simp [execPartial] at h
            obtain ⟨rfl, -⟩ := h; exact hs
          · intro rest s' u h
            rw [execPartial_nil] at h
            cases h
      | cons i code =>
          simp only [execPartial]
          cases hstep : step maxStack env i s with
          | error t =>
              constructor
              · intro s' u h; cases h
              · intro rest s' u h; cases h
          | ok s'' =>
              have hs'' := step_stack_bound hs hstep
              obtain ⟨hdone, hsusp⟩ := ih code s'' hs''
              constructor
              · intro s' u h
                cases hrec : execPartial maxStack env fuel code s'' with
                | done s''' u' =>
                    simp [hrec] at h
                    obtain ⟨rfl, -⟩ := h
                    exact hdone s''' u' hrec
                | suspended rest s''' u' => simp [hrec] at h
                | trapped t u' => simp [hrec] at h
              · intro rest s' u h
                cases hrec : execPartial maxStack env fuel code s'' with
                | done s''' u' => simp [hrec] at h
                | suspended rest' s''' u' =>
                    simp [hrec] at h
                    obtain ⟨-, rfl, -⟩ := h
                    exact hsusp rest' s''' u' hrec
                | trapped t u' => simp [hrec] at h

/-- One deterministic round-robin scheduling step: run the head
    process for at most `quantum` instructions.  Suspended processes
    go to the back of the queue with advanced code/stack and
    *unchanged* pid, env, caps, and stack bound. -/
def tick (quantum : Nat) (st : KernelState) : KernelState :=
  match st.ready with
  | [] => st
  | p :: rest =>
      match execPartial p.maxStack p.env quantum p.code p.stack with
      | .done s _ =>
          { st with ready := rest, finished := (p.pid, s) :: st.finished }
      | .trapped t _ =>
          { st with ready := rest, trapped := (p.pid, t) :: st.trapped }
      | .suspended code s _ =>
          { st with
            ready := rest ++ [{ p with code := code, stack := s }] }

/-- Run `n` scheduling ticks. -/
def runTicks (quantum : Nat) : Nat → KernelState → KernelState
  | 0, st => st
  | n + 1, st => runTicks quantum n (tick quantum st)

/-- Scheduling never changes capabilities: every ready process after
    a tick corresponds to a ready process before it with the same pid
    and the same capability list.  (The head process may have
    advanced code/stack; no other field changes.) -/
theorem tick_caps_preserved (quantum : Nat) (st : KernelState)
    (q : Process) (hq : q ∈ (tick quantum st).ready) :
    ∃ p ∈ st.ready, p.pid = q.pid ∧ p.caps = q.caps := by
  unfold tick at hq
  cases hready : st.ready with
  | nil => simp [hready] at hq
  | cons p rest =>
      simp only [hready] at hq
      cases hrun : execPartial p.maxStack p.env quantum p.code p.stack with
      | done s u =>
          simp [hrun] at hq
          exact ⟨q, by simp [hq], rfl, rfl⟩
      | trapped t u =>
          simp [hrun] at hq
          exact ⟨q, by simp [hq], rfl, rfl⟩
      | suspended code s u =>
          simp [hrun] at hq
          rcases hq with hq | hq
          · exact ⟨q, by simp [hq], rfl, rfl⟩
          · subst hq
            exact ⟨p, by simp, rfl, rfl⟩

/-- Scheduling neither creates nor loses processes: ready + finished
    + trapped counts are preserved by a tick. -/
theorem tick_count_preserved (quantum : Nat) (st : KernelState) :
    (tick quantum st).ready.length + (tick quantum st).finished.length
      + (tick quantum st).trapped.length
    = st.ready.length + st.finished.length + st.trapped.length := by
  unfold tick
  cases hready : st.ready with
  | nil => simp [hready]
  | cons p rest =>
      cases hrun : execPartial p.maxStack p.env quantum p.code p.stack <;>
        simp [hrun] <;> omega

/-- The same invariant over any number of ticks. -/
theorem runTicks_count_preserved (quantum : Nat) :
    ∀ (n : Nat) (st : KernelState),
    (runTicks quantum n st).ready.length
      + (runTicks quantum n st).finished.length
      + (runTicks quantum n st).trapped.length
    = st.ready.length + st.finished.length + st.trapped.length := by
  intro n
  induction n with
  | zero => intro st; rfl
  | succ n ih =>
      intro st
      simp only [runTicks]
      rw [ih (tick quantum st), tick_count_preserved]

/-- Spawn a child process.  Succeeds only if the parent holds the
    `spawn` capability and the child's capabilities are a subset of
    the parent's (attenuation only).  The child is appended to the
    ready queue; nothing else changes. -/
def spawn (parent child : Process) (st : KernelState) :
    Option KernelState :=
  if capsSubset child.caps parent.caps
      && parent.caps.contains .spawn then
    some { st with ready := st.ready ++ [child] }
  else
    none

/-- A successful spawn implies the child's capabilities are a subset
    of the parent's and the parent held `spawn`. -/
theorem spawn_caps_subset {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') :
    CapSubset child.caps parent.caps ∧ Cap.spawn ∈ parent.caps := by
  unfold spawn at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    exact ⟨capsSubset_iff.mp hcond.1,
      by simpa using hcond.2⟩
  · simp at h

/-- Spawn adds exactly the child and no other process, and the added
    child's capabilities do not amplify beyond the parent's. -/
theorem spawn_no_amplify {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') :
    ∀ q ∈ st'.ready,
      q ∈ st.ready ∨ (q = child ∧ CapSubset q.caps parent.caps) := by
  unfold spawn at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    injection h with h
    subst h
    intro q hq
    simp at hq
    rcases hq with hq | rfl
    · exact Or.inl hq
    · exact Or.inr ⟨rfl, capsSubset_iff.mp hcond.1⟩
  · simp at h

/-- Attenuation: a process may drop capabilities, never gain them.
    This is the only capability-changing operation on an existing
    process in this slice, and it is subset-only by construction. -/
def attenuate (p : Process) (keep : List Cap) : Option Process :=
  if capsSubset keep p.caps then some { p with caps := keep } else none

theorem attenuate_subset {p q : Process} {keep : List Cap}
    (h : attenuate p keep = some q) :
    CapSubset q.caps p.caps ∧ q.pid = p.pid := by
  unfold attenuate at h
  split at h
  · rename_i hcond
    injection h with h
    subst h
    exact ⟨capsSubset_iff.mp hcond, rfl⟩
  · simp at h


/-! ## IPC mailboxes (M3, second slice)

Bounded-scope model: one FIFO queue per channel, held as an
association list.  Sending requires `Cap.send chan`, receiving
requires `Cap.recv chan`; there is no operation that creates a
capability, so IPC cannot amplify authority.  Messages are VM
`Value`s only -- a message cannot carry a capability in this slice
(capability grant/revocation remains unmodelled).  Queues are
unbounded here; a per-channel bound is future work, stated in
`spec/KERNEL.md`, not silently assumed. -/

/-- Channel queues as an association list (channel, FIFO queue). -/
abbrev Mailboxes := List (Nat × List Value)

/-- Queue for a channel; absent channels have the empty queue. -/
def queueOf : Mailboxes → Nat → List Value
  | [], _ => []
  | (c, q) :: rest, chan => if c = chan then q else queueOf rest chan

/-- Replace (or create) a channel's queue, leaving others untouched. -/
def setQueue : Mailboxes → Nat → List Value → Mailboxes
  | [], chan, q => [(chan, q)]
  | (c, q₀) :: rest, chan, q =>
      if c = chan then (c, q) :: rest
      else (c, q₀) :: setQueue rest chan q

theorem queueOf_setQueue_same (boxes : Mailboxes) (chan : Nat)
    (q : List Value) :
    queueOf (setQueue boxes chan q) chan = q := by
  induction boxes with
  | nil => simp [setQueue, queueOf]
  | cons hd rest ih =>
      obtain ⟨c, q₀⟩ := hd
      by_cases h : c = chan
      · simp [setQueue, queueOf, h]
      · simp [setQueue, queueOf, h, ih]

theorem queueOf_setQueue_other (boxes : Mailboxes) {chan other : Nat}
    (h : other ≠ chan) (q : List Value) :
    queueOf (setQueue boxes chan q) other = queueOf boxes other := by
  induction boxes with
  | nil => simp [setQueue, queueOf, Ne.symm h]
  | cons hd rest ih =>
      obtain ⟨c, q₀⟩ := hd
      by_cases hc : c = chan
      · subst hc
        simp [setQueue, queueOf, Ne.symm h]
      · by_cases ho : c = other
        · subst ho; simp [setQueue, queueOf, hc]
        · simp [setQueue, queueOf, hc, ho, ih]

/-- Send a value to a channel.  Requires the `send` capability for
    exactly that channel; appends at the tail (FIFO). -/
def sendMsg (p : Process) (chan : Nat) (v : Value)
    (boxes : Mailboxes) : Option Mailboxes :=
  if Cap.send chan ∈ p.caps then
    some (setQueue boxes chan (queueOf boxes chan ++ [v]))
  else
    none

/-- Receive the head value from a channel.  Requires the `recv`
    capability for exactly that channel; empty queue gives `none`
    (non-blocking model; blocking/wait queues are not modelled). -/
def recvMsg (p : Process) (chan : Nat)
    (boxes : Mailboxes) : Option (Value × Mailboxes) :=
  if Cap.recv chan ∈ p.caps then
    match queueOf boxes chan with
    | [] => none
    | v :: rest => some (v, setQueue boxes chan rest)
  else
    none

theorem sendMsg_requires_cap {p : Process} {chan : Nat} {v : Value}
    {boxes boxes' : Mailboxes}
    (h : sendMsg p chan v boxes = some boxes') :
    Cap.send chan ∈ p.caps := by
  unfold sendMsg at h
  split at h
  · assumption
  · simp at h

theorem sendMsg_no_cap {p : Process} {chan : Nat} {v : Value}
    {boxes : Mailboxes} (h : Cap.send chan ∉ p.caps) :
    sendMsg p chan v boxes = none := by
  simp [sendMsg, h]

theorem sendMsg_queue {p : Process} {chan : Nat} {v : Value}
    {boxes boxes' : Mailboxes}
    (h : sendMsg p chan v boxes = some boxes') :
    queueOf boxes' chan = queueOf boxes chan ++ [v] := by
  unfold sendMsg at h
  split at h
  · injection h with h
    subst h
    exact queueOf_setQueue_same boxes chan _
  · simp at h

theorem sendMsg_other_unchanged {p : Process} {chan other : Nat}
    {v : Value} {boxes boxes' : Mailboxes} (hne : other ≠ chan)
    (h : sendMsg p chan v boxes = some boxes') :
    queueOf boxes' other = queueOf boxes other := by
  unfold sendMsg at h
  split at h
  · injection h with h
    subst h
    exact queueOf_setQueue_other boxes hne _
  · simp at h

theorem recvMsg_requires_cap {p : Process} {chan : Nat}
    {boxes : Mailboxes} {v : Value} {boxes' : Mailboxes}
    (h : recvMsg p chan boxes = some (v, boxes')) :
    Cap.recv chan ∈ p.caps := by
  unfold recvMsg at h
  split at h
  · assumption
  · simp at h

theorem recvMsg_no_cap {p : Process} {chan : Nat}
    {boxes : Mailboxes} (h : Cap.recv chan ∉ p.caps) :
    recvMsg p chan boxes = none := by
  simp [recvMsg, h]

theorem recvMsg_empty {p : Process} {chan : Nat} {boxes : Mailboxes}
    (h : queueOf boxes chan = []) :
    recvMsg p chan boxes = none := by
  unfold recvMsg
  split
  · simp [h]
  · rfl

/-- FIFO: a successful receive returns the queue head and leaves
    exactly the tail; other channels are unchanged. -/
theorem recvMsg_fifo {p : Process} {chan : Nat}
    {boxes : Mailboxes} {v : Value} {boxes' : Mailboxes}
    (h : recvMsg p chan boxes = some (v, boxes')) :
    ∃ rest, queueOf boxes chan = v :: rest
      ∧ queueOf boxes' chan = rest
      ∧ ∀ other ≠ chan, queueOf boxes' other = queueOf boxes other := by
  unfold recvMsg at h
  split at h
  · cases hq : queueOf boxes chan with
    | nil => simp [hq] at h
    | cons w rest =>
        simp [hq] at h
        obtain ⟨rfl, h'⟩ := h
        subst h'
        exact ⟨rest, rfl, queueOf_setQueue_same boxes chan rest,
          fun other hne => queueOf_setQueue_other boxes hne rest⟩
  · simp at h

/-- Send then receive on an initially empty channel returns the sent
    value and leaves the channel empty (no duplication, no loss). -/
theorem sendMsg_recvMsg_empty {sender receiver : Process}
    {chan : Nat} {v : Value} {boxes boxes' : Mailboxes}
    (hrecv : Cap.recv chan ∈ receiver.caps)
    (hempty : queueOf boxes chan = [])
    (hsend : sendMsg sender chan v boxes = some boxes') :
    ∃ boxes'', recvMsg receiver chan boxes' = some (v, boxes'')
      ∧ queueOf boxes'' chan = [] := by
  have hq : queueOf boxes' chan = [v] := by
    rw [sendMsg_queue hsend, hempty]; rfl
  unfold recvMsg
  simp only [hrecv, hq]
  exact ⟨setQueue boxes' chan [], rfl,
    queueOf_setQueue_same boxes' chan []⟩

/-- IPC example: authorised send/receive round-trip; a process
    without the channel capability can neither send nor receive. -/
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let receiver : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.recv 7], maxStack := 4 }
    let outsider : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [.send 8, .recv 8], maxStack := 4 }
    (sendMsg outsider 7 (.nat 42) []).isNone = true
      ∧ (recvMsg outsider 7 [(7, [.nat 42])]).isNone = true
      ∧ ((sendMsg sender 7 (.nat 42) []).bind
           fun boxes => (recvMsg receiver 7 boxes).map Prod.fst)
          = some (.nat 42) := by
  decide

/-! ## Examples (checked at build time) -/

/-- Two processes, quantum 1: head suspends and rotates to the back
    with caps unchanged. -/
example :
    let p₁ : Process :=
      { pid := 1, code := [.pushNat 1, .pushNat 2, .eqNat], env := [],
        stack := [], caps := [.emitLog], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [.pushBool true], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState := { ready := [p₁, p₂], finished := [], trapped := [] }
    (tick 1 st).ready.map Process.pid = [2, 1]
      ∧ ((tick 1 st).ready.getLast?).map Process.caps = some [.emitLog] := by
  decide

/-- Spawn with amplified capabilities is rejected; attenuated spawn
    with the `spawn` capability succeeds. -/
example :
    let parent : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn, .emitLog], maxStack := 4 }
    let greedy : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let modest : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [.emitLog], maxStack := 4 }
    let st : KernelState := { ready := [parent], finished := [], trapped := [] }
    (spawn parent greedy st).isNone = true
      ∧ (spawn parent modest st).isSome = true := by
  decide

end AxiomVM.Kernel
