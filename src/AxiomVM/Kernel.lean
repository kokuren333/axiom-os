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
- `spawn`: a parent *resident in the ready queue* holding the
  `spawn` capability may add a child only if the child's
  capabilities are a subset of the parent's (attenuation only; no
  amplification, no self-extension), the child's pid is fresh
  against ready/finished/trapped, and the child's initial stack
  is within its own bound.  (Lane 3 round 3, `spec/ANTITHESIS.md`
  §H, showed the earlier value-only interface admitted a fabricated
  parent, duplicate pids, and over-bound children; the checks
  above are the interface strengthening that closes those.)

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
- `spawn_caps_subset` / `spawn_no_amplify` / `spawn_requires`:
  a spawned child's capabilities are a subset of its parent's,
  spawn adds no other process, and success implies the parent was
  resident in `ready`, the child pid was fresh, and the child's
  stack was within its bound;
- `tick_measure_lt` / `runTicks_ready_empty_of_measure_le`:
  with `quantum ≥ 1` every tick on a non-empty ready queue strictly
  decreases the progress measure (total remaining code length plus
  ready count), so enough ticks drain the queue.  Quantum 0 is
  outside this guarantee (it rotates without executing);
- `WellFormed` (ready pids unique, channel entries unique, every
  ready stack within bound, every channel queue within the
  kernel-fixed `capacity`) is preserved by `tick`, `spawn`,
  `sendMsg`, and `recvMsg`; no operation changes `capacity`.

Second slice: capability-checked FIFO IPC mailboxes (below),
strengthened after Lane 3 round 3: send/receive take a pid and
read capabilities from the resident process record in the state
(a fabricated process value confers no authority), mailboxes live
inside `KernelState`, and duplicate channel entries are
normalised by `queueOf`/`setQueue` instead of shadowing messages.
Queues are bounded: `sendMsg` fails when the channel already holds
`st.capacity` messages, where `capacity` is kernel configuration
fixed in the state at creation and changed by no operation (the
bounded-queue option (a) of lane 4 research (8), `spec/RESEARCH.md`;
the bound is per channel -- the number of channels itself is not
bounded, and one message's `Value` size is not bounded either).
Not modelled (see `spec/KERNEL.md`): capability grant
or revocation between running processes, blocking receive, priority/fairness beyond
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
deriving DecidableEq, Repr

/-- Channel queues as an association list (channel, FIFO queue).
    Duplicate entries for one channel are not a distinct state:
    `queueOf` reads them as one concatenated queue and `setQueue`
    rewrites them into a single entry, so a duplicated entry can
    neither shadow nor lose messages (Lane 3 round 3, §H.5). -/
abbrev Mailboxes := List (Nat × List Value)

/-- Queue for a channel: concatenation, in entry order, of every
    entry for that channel; absent channels have the empty queue. -/
def queueOf : Mailboxes → Nat → List Value
  | [], _ => []
  | (c, q) :: rest, chan =>
      if c = chan then q ++ queueOf rest chan else queueOf rest chan

/-- Replace a channel's queue with a single entry, dropping every
    previous entry for that channel and leaving others untouched. -/
def setQueue (boxes : Mailboxes) (chan : Nat) (q : List Value) :
    Mailboxes :=
  boxes.filter (fun e => !(e.1 == chan)) ++ [(chan, q)]

theorem queueOf_append (a b : Mailboxes) (chan : Nat) :
    queueOf (a ++ b) chan = queueOf a chan ++ queueOf b chan := by
  induction a with
  | nil => simp [queueOf]
  | cons hd rest ih =>
      obtain ⟨c, q⟩ := hd
      by_cases h : c = chan <;> simp [queueOf, h, ih, List.append_assoc]

theorem queueOf_filter_ne (boxes : Mailboxes) (chan : Nat) :
    queueOf (boxes.filter (fun e => !(e.1 == chan))) chan = [] := by
  induction boxes with
  | nil => simp [queueOf]
  | cons hd rest ih =>
      obtain ⟨c, q⟩ := hd
      by_cases h : c = chan
      · simp [h, ih]
      · simp [h, queueOf, ih]

theorem queueOf_setQueue_same (boxes : Mailboxes) (chan : Nat)
    (q : List Value) :
    queueOf (setQueue boxes chan q) chan = q := by
  simp [setQueue, queueOf_append, queueOf_filter_ne, queueOf]

theorem queueOf_filter_other (boxes : Mailboxes) {chan other : Nat}
    (h : other ≠ chan) :
    queueOf (boxes.filter (fun e => !(e.1 == chan))) other
      = queueOf boxes other := by
  induction boxes with
  | nil => simp [queueOf]
  | cons hd rest ih =>
      obtain ⟨c, q⟩ := hd
      by_cases hc : c = chan
      · subst hc; simp [queueOf, Ne.symm h, ih]
      · by_cases ho : c = other
        · subst ho; simp [queueOf, hc, ih]
        · simp [queueOf, hc, ho, ih]

theorem queueOf_setQueue_other (boxes : Mailboxes) {chan other : Nat}
    (h : other ≠ chan) (q : List Value) :
    queueOf (setQueue boxes chan q) other = queueOf boxes other := by
  simp [setQueue, queueOf_append, queueOf_filter_other boxes h, queueOf,
    Ne.symm h]

/-- `setQueue` leaves at most one entry per channel it touches:
    channel uniqueness of the whole list follows from uniqueness
    before, and the touched channel is unique afterwards even if
    it was duplicated before. -/
theorem setQueue_chan_nodup {boxes : Mailboxes} (chan : Nat)
    (q : List Value)
    (h : (boxes.map Prod.fst).Nodup) :
    ((setQueue boxes chan q).map Prod.fst).Nodup := by
  unfold setQueue
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · exact ((List.filter_sublist).map Prod.fst).nodup h
  · intro a ha b hb
    simp at hb
    subst hb
    simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨⟨c, q₀⟩, ⟨-, hne⟩, rfl⟩ := ha
    simp at hne
    simpa using hne

/-- Kernel state: ready queue in scheduling order, records of
    finished (pid, final stack) and trapped (pid, trap) processes,
    and the IPC mailboxes.  Mailboxes live inside the state so
    send/receive authority is read from resident process records,
    never from a caller-supplied process value. -/
structure KernelState where
  ready : List Process
  finished : List (Nat × List Value)
  trapped : List (Nat × Trap)
  boxes : Mailboxes
  /-- Per-channel IPC queue capacity: kernel configuration fixed
      when the state is created.  No operation in this file changes
      it (`tick_capacity` / `spawn_capacity` / `sendMsg_capacity` /
      `recvMsg_capacity`), so a process cannot raise its own bound.
      The literal default only keeps existing state literals
      elaborating; a real kernel initialisation sets it explicitly. -/
  capacity : Nat := 1024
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

/-- Progress measure: total remaining code length over the ready
    queue, plus the ready count.  A tick with `quantum ≥ 1` on a
    non-empty queue strictly decreases it (below), so scheduling
    cannot rotate forever without executing.  Quantum 0 is
    outside the guarantee: it suspends immediately and only
    rotates the queue (Lane 3 round 3, §H.6). -/
def measure (st : KernelState) : Nat :=
  (st.ready.map (fun p => p.code.length)).sum + st.ready.length

/-- A suspended partial run with at least one fuel executed at
    least one instruction. -/
theorem execPartial_suspended_used_pos {maxStack : Nat}
    {env : List Value} {fuel : Nat} {code : List Instr}
    {s : List Value} {rest : List Instr} {s' : List Value} {u : Nat}
    (hfuel : 1 ≤ fuel)
    (h : execPartial maxStack env fuel code s = .suspended rest s' u) :
    1 ≤ u := by
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  cases code with
  | nil => simp [execPartial] at h
  | cons i code =>
      simp only [execPartial] at h
      cases hstep : step maxStack env i s with
      | error t => simp [hstep] at h
      | ok s'' =>
          simp only [hstep] at h
          cases hrec : execPartial maxStack env fuel code s'' <;>
            simp [hrec] at h
          omega

/-- Every tick with `quantum ≥ 1` on a non-empty ready queue
    strictly decreases the progress measure: the head either
    leaves the queue (done/trapped) or resumes with strictly
    shorter remaining code. -/
theorem tick_measure_lt {quantum : Nat} (hq : 1 ≤ quantum)
    {st : KernelState} (hne : st.ready ≠ []) :
    measure (tick quantum st) < measure st := by
  obtain ⟨p, rest, hready⟩ : ∃ p rest, st.ready = p :: rest := by
    cases hr : st.ready with
    | nil => exact absurd hr hne
    | cons p rest => exact ⟨p, rest, rfl⟩
  unfold tick measure
  rw [hready]
  simp only []
  cases hrun : execPartial p.maxStack p.env quantum p.code p.stack with
  | done s u =>
      simp [List.map_cons, List.sum_cons]
      omega
  | trapped t u =>
      simp [List.map_cons, List.sum_cons]
      omega
  | suspended code s u =>
      have hused := execPartial_suspended_used_pos hq hrun
      obtain ⟨pre, hpre, hlen⟩ :=
        execPartial_suspended_suffix p.maxStack p.env quantum p.code
          p.stack code s u hrun
      have hcode : code.length < p.code.length := by
        have := congrArg List.length hpre
        simp [List.length_append, hlen] at this
        omega
      simp [List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.length_append]
      omega

theorem runTicks_ready_nil (quantum : Nat) :
    ∀ (n : Nat) (st : KernelState), st.ready = [] →
    (runTicks quantum n st).ready = [] := by
  intro n
  induction n with
  | zero => intro st h; exact h
  | succ n ih =>
      intro st h
      simp only [runTicks]
      apply ih
      simp [tick, h]

/-- Liveness: with `quantum ≥ 1`, at most `measure st` ticks drain
    the ready queue (every process finishes or traps).  Fairness
    beyond this, and any bound at quantum 0, are not claimed. -/
theorem runTicks_ready_empty_of_measure_le {quantum : Nat}
    (hq : 1 ≤ quantum) :
    ∀ (n : Nat) (st : KernelState), measure st ≤ n →
    (runTicks quantum n st).ready = [] := by
  intro n
  induction n with
  | zero =>
      intro st h
      unfold measure at h
      cases hr : st.ready with
      | nil => exact hr
      | cons p rest => simp [hr] at h
  | succ n ih =>
      intro st h
      by_cases hne : st.ready = []
      · exact runTicks_ready_nil quantum (n + 1) st hne
      · simp only [runTicks]
        apply ih
        have := tick_measure_lt hq hne
        omega

/-- Spawn a child process.  Succeeds only if all of the following
    hold (Lane 3 round 3, §H.1/3/4 interface strengthening):
    the parent value is *resident* in `st.ready` (a fabricated
    parent confers no authority), the parent holds the `spawn`
    capability, the child's capabilities are a subset of the
    parent's (attenuation only), the child's pid is fresh against
    ready, finished, and trapped records, and the child's initial
    stack is within its own `maxStack` (establishing the premise
    of `execPartial_stack_bound`).  The child is appended to the
    ready queue; nothing else changes.  No bound on child code/env
    length is checked: the model has no such budget parameter yet
    (recorded in `spec/KERNEL.md`, not silently assumed). -/
def spawn (parent child : Process) (st : KernelState) :
    Option KernelState :=
  if st.ready.contains parent
      && capsSubset child.caps parent.caps
      && parent.caps.contains .spawn
      && !(st.ready.map Process.pid).contains child.pid
      && !(st.finished.map Prod.fst).contains child.pid
      && !(st.trapped.map Prod.fst).contains child.pid
      && child.stack.length ≤ child.maxStack then
    some { st with ready := st.ready ++ [child] }
  else
    none

/-- Everything a successful spawn checked, as one statement:
    resident parent, capability subset, parent held `spawn`,
    fresh child pid, and child stack within bound. -/
theorem spawn_requires {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') :
    parent ∈ st.ready
      ∧ CapSubset child.caps parent.caps
      ∧ Cap.spawn ∈ parent.caps
      ∧ child.pid ∉ st.ready.map Process.pid
      ∧ child.pid ∉ st.finished.map Prod.fst
      ∧ child.pid ∉ st.trapped.map Prod.fst
      ∧ child.stack.length ≤ child.maxStack := by
  unfold spawn at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨hres, hsub⟩, hspawn⟩, hready⟩, hfin⟩, htrap⟩, hstack⟩ :=
      hcond
    exact ⟨hres, capsSubset_iff.mp hsub, hspawn,
      fun hm => by simp [hm] at hready,
      fun hm => by simp [hm] at hfin,
      fun hm => by simp [hm] at htrap, hstack⟩
  · simp at h

/-- A successful spawn implies the child's capabilities are a subset
    of the parent's and the parent held `spawn`. -/
theorem spawn_caps_subset {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') :
    CapSubset child.caps parent.caps ∧ Cap.spawn ∈ parent.caps :=
  ⟨(spawn_requires h).2.1, (spawn_requires h).2.2.1⟩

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
    · exact Or.inr ⟨rfl, capsSubset_iff.mp hcond.1.1.1.1.1.2⟩
  · simp at h

/-- A non-resident (fabricated) parent cannot spawn, whatever
    capabilities the fabricated value claims. -/
theorem spawn_not_resident {parent child : Process} {st : KernelState}
    (h : parent ∉ st.ready) : spawn parent child st = none := by
  unfold spawn
  simp [h]

/-- A child reusing a pid already in the ready queue is rejected. -/
theorem spawn_duplicate_pid {parent child : Process} {st : KernelState}
    (h : child.pid ∈ st.ready.map Process.pid) :
    spawn parent child st = none := by
  unfold spawn
  simp [h]

/-- A child whose initial stack already exceeds its bound is
    rejected. -/
theorem spawn_stack_over {parent child : Process} {st : KernelState}
    (h : child.maxStack < child.stack.length) :
    spawn parent child st = none := by
  unfold spawn
  simp [Nat.not_le.mpr h]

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


/-! ## IPC mailboxes (M3, second slice; strengthened after round 3)

Bounded-scope model: one FIFO queue per channel, held inside
`KernelState.boxes`.  Sending/receiving take a *pid* and read
capabilities from the resident process record in `st.ready` --
a caller-supplied process value confers no authority, and a pid
with no resident process can neither send nor receive (Lane 3
round 3, §H.2).  There is no operation that creates a
capability, so IPC cannot amplify authority.  Messages are VM
`Value`s only -- a message cannot carry a capability in this slice
(capability grant/revocation remains unmodelled).  Queues are
unbounded here; a per-channel bound is future work, stated in
`spec/KERNEL.md`, not silently assumed. -/

/-- Look up a resident process by pid (first match; pid uniqueness
    is the `WellFormed` invariant below, and `spawn` preserves it). -/
def findProcess : List Process → Nat → Option Process
  | [], _ => none
  | p :: rest, pid => if p.pid = pid then some p else findProcess rest pid

theorem findProcess_some_mem {l : List Process} {pid : Nat}
    {p : Process} (h : findProcess l pid = some p) :
    p ∈ l ∧ p.pid = pid := by
  induction l with
  | nil => simp [findProcess] at h
  | cons q rest ih =>
      simp only [findProcess] at h
      by_cases hq : q.pid = pid
      · simp [hq] at h
        obtain rfl := h
        exact ⟨by simp, hq⟩
      · simp [hq] at h
        obtain ⟨hmem, hpid⟩ := ih h
        exact ⟨by simp [hmem], hpid⟩

theorem findProcess_none_iff {l : List Process} {pid : Nat} :
    findProcess l pid = none ↔ ∀ p ∈ l, p.pid ≠ pid := by
  induction l with
  | nil => simp [findProcess]
  | cons q rest ih =>
      simp only [findProcess]
      by_cases hq : q.pid = pid
      · simp [hq]
      · simp only [hq, ↓reduceIte, ih, List.mem_cons]
        constructor
        · intro h p hp
          rcases hp with rfl | hp
          · exact hq
          · exact h p hp
        · intro h p hp
          exact h p (Or.inr hp)

/-- With unique pids, lookup by a resident process's pid returns
    exactly that process. -/
theorem findProcess_eq_some_of_mem :
    ∀ {l : List Process}, (l.map Process.pid).Nodup →
      ∀ {p : Process}, p ∈ l → findProcess l p.pid = some p := by
  intro l
  induction l with
  | nil => intro _ p hmem; simp at hmem
  | cons q rest ih =>
      intro hnodup p hmem
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [findProcess]
      by_cases hq : q.pid = p.pid
      · have hqp : q = p := by
          by_cases hne : q = p
          · exact hne
          · exfalso
            apply hnodup.1
            rw [hq]
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd rfl hne
            · exact List.mem_map.mpr ⟨p, hmem, rfl⟩
        simp [hqp]
      · simp only [hq, ↓reduceIte]
        apply ih hnodup.2
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact absurd rfl hq
        · exact hmem

/-- Send a value to a channel as the resident process `pid`.
    Requires that process to hold `Cap.send chan` and the channel
    queue to be below the kernel-fixed `st.capacity` (a full queue
    fails the send; nothing is dropped or overwritten); appends at
    the tail (FIFO).  Only `boxes` changes. -/
def sendMsg (st : KernelState) (pid chan : Nat) (v : Value) :
    Option KernelState :=
  match findProcess st.ready pid with
  | some p =>
      if Cap.send chan ∈ p.caps
          ∧ (queueOf st.boxes chan).length < st.capacity then
        some { st with
          boxes := setQueue st.boxes chan (queueOf st.boxes chan ++ [v]) }
      else none
  | none => none

/-- Receive the head value from a channel as the resident process
    `pid`.  Requires that process to hold `Cap.recv chan`; empty
    queue gives `none` (non-blocking model; blocking/wait queues
    are not modelled).  Only `boxes` changes. -/
def recvMsg (st : KernelState) (pid chan : Nat) :
    Option (Value × KernelState) :=
  match findProcess st.ready pid with
  | some p =>
      if Cap.recv chan ∈ p.caps then
        match queueOf st.boxes chan with
        | [] => none
        | v :: rest =>
            some (v, { st with boxes := setQueue st.boxes chan rest })
      else none
  | none => none

theorem sendMsg_requires_cap {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : sendMsg st pid chan v = some st') :
    ∃ p ∈ st.ready, p.pid = pid ∧ Cap.send chan ∈ p.caps := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · rename_i hcond
        obtain ⟨hmem, hpid⟩ := findProcess_some_mem hfind
        exact ⟨p, hmem, hpid, hcond.1⟩
      · simp at h

theorem recvMsg_requires_cap {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : recvMsg st pid chan = some (v, st')) :
    ∃ p ∈ st.ready, p.pid = pid ∧ Cap.recv chan ∈ p.caps := by
  unfold recvMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · rename_i hcap
        obtain ⟨hmem, hpid⟩ := findProcess_some_mem hfind
        exact ⟨p, hmem, hpid, hcap⟩
      · simp at h

/-- No resident process with that pid: no send, whatever
    capabilities a fabricated value might claim. -/
theorem sendMsg_not_resident {st : KernelState} {pid chan : Nat}
    {v : Value} (h : ∀ p ∈ st.ready, p.pid ≠ pid) :
    sendMsg st pid chan v = none := by
  unfold sendMsg
  rw [findProcess_none_iff.mpr h]

theorem recvMsg_not_resident {st : KernelState} {pid chan : Nat}
    (h : ∀ p ∈ st.ready, p.pid ≠ pid) :
    recvMsg st pid chan = none := by
  unfold recvMsg
  rw [findProcess_none_iff.mpr h]

theorem sendMsg_no_cap {st : KernelState} {pid chan : Nat} {v : Value}
    (h : ∀ p ∈ st.ready, p.pid = pid → Cap.send chan ∉ p.caps) :
    sendMsg st pid chan v = none := by
  unfold sendMsg
  cases hfind : findProcess st.ready pid with
  | none => rfl
  | some p =>
      obtain ⟨hmem, hpid⟩ := findProcess_some_mem hfind
      simp [h p hmem hpid]

theorem recvMsg_no_cap {st : KernelState} {pid chan : Nat}
    (h : ∀ p ∈ st.ready, p.pid = pid → Cap.recv chan ∉ p.caps) :
    recvMsg st pid chan = none := by
  unfold recvMsg
  cases hfind : findProcess st.ready pid with
  | none => rfl
  | some p =>
      obtain ⟨hmem, hpid⟩ := findProcess_some_mem hfind
      simp [h p hmem hpid]

theorem sendMsg_queue {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : sendMsg st pid chan v = some st') :
    queueOf st'.boxes chan = queueOf st.boxes chan ++ [v]
      ∧ st'.ready = st.ready
      ∧ st'.finished = st.finished
      ∧ st'.trapped = st.trapped := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · injection h with h
        subst h
        exact ⟨queueOf_setQueue_same st.boxes chan _, rfl, rfl, rfl⟩
      · simp at h

theorem sendMsg_other_unchanged {st st' : KernelState}
    {pid chan other : Nat} {v : Value} (hne : other ≠ chan)
    (h : sendMsg st pid chan v = some st') :
    queueOf st'.boxes other = queueOf st.boxes other := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · injection h with h
        subst h
        exact queueOf_setQueue_other st.boxes hne _
      · simp at h

/-- A full channel rejects the send: at or above `capacity` queued
    messages, `sendMsg` is `none` whatever capabilities the sender
    holds.  Nothing is dropped or overwritten to make room. -/
theorem sendMsg_full {st : KernelState} {pid chan : Nat} {v : Value}
    (h : st.capacity ≤ (queueOf st.boxes chan).length) :
    sendMsg st pid chan v = none := by
  unfold sendMsg
  cases findProcess st.ready pid with
  | none => rfl
  | some p => simp [Nat.not_lt.mpr h]

/-- A successful send leaves the channel queue within capacity:
    the bound is enforced by the send itself, not assumed of the
    initial state. -/
theorem sendMsg_queue_length_le {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : sendMsg st pid chan v = some st') :
    (queueOf st'.boxes chan).length ≤ st.capacity
      ∧ st'.capacity = st.capacity := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · rename_i hcond
        injection h with h
        subst h
        refine ⟨?_, rfl⟩
        rw [queueOf_setQueue_same]
        simp only [List.length_append, List.length_singleton]
        omega
      · simp at h

/-- No operation changes the kernel-fixed capacity: a process
    cannot raise its own queue bound by scheduling, spawning, or
    sending/receiving. -/
theorem tick_capacity (quantum : Nat) (st : KernelState) :
    (tick quantum st).capacity = st.capacity := by
  unfold tick
  split
  · rfl
  · split <;> rfl

theorem spawn_capacity {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') :
    st'.capacity = st.capacity := by
  unfold spawn at h
  split at h
  · injection h with h
    subst h
    rfl
  · simp at h

theorem recvMsg_capacity {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : recvMsg st pid chan = some (v, st')) :
    st'.capacity = st.capacity := by
  unfold recvMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · cases hq : queueOf st.boxes chan with
        | nil => simp [hq] at h
        | cons w rest =>
            simp [hq] at h
            obtain ⟨-, h'⟩ := h
            subst h'
            rfl
      · simp at h

theorem recvMsg_empty {st : KernelState} {pid chan : Nat}
    (h : queueOf st.boxes chan = []) :
    recvMsg st pid chan = none := by
  unfold recvMsg
  cases findProcess st.ready pid with
  | none => rfl
  | some p =>
      split
      · simp [h]
      · rfl

/-- FIFO: a successful receive returns the queue head and leaves
    exactly the tail; other channels and the process lists are
    unchanged.  With duplicate channel entries the queue is their
    concatenation, so no message is shadowed or lost. -/
theorem recvMsg_fifo {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : recvMsg st pid chan = some (v, st')) :
    ∃ rest, queueOf st.boxes chan = v :: rest
      ∧ queueOf st'.boxes chan = rest
      ∧ (∀ other ≠ chan,
          queueOf st'.boxes other = queueOf st.boxes other)
      ∧ st'.ready = st.ready := by
  unfold recvMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · cases hq : queueOf st.boxes chan with
        | nil => simp [hq] at h
        | cons w rest =>
            simp [hq] at h
            obtain ⟨rfl, h'⟩ := h
            subst h'
            exact ⟨rest, rfl, queueOf_setQueue_same st.boxes chan rest,
              fun other hne => queueOf_setQueue_other st.boxes hne rest,
              rfl⟩
      · simp at h

/-- Send then receive on an initially empty channel returns the
    sent value and leaves the channel empty (no duplication, no
    loss).  Sender and receiver are resident pids. -/
theorem sendMsg_recvMsg_empty {st st' : KernelState}
    {sender receiver chan : Nat} {v : Value}
    (hrecv : ∃ p ∈ st.ready, p.pid = receiver ∧ Cap.recv chan ∈ p.caps)
    (hnodup : (st.ready.map Process.pid).Nodup)
    (hempty : queueOf st.boxes chan = [])
    (hsend : sendMsg st sender chan v = some st') :
    ∃ st'', recvMsg st' receiver chan = some (v, st'')
      ∧ queueOf st''.boxes chan = [] := by
  obtain ⟨p, hmem, hpid, hcap⟩ := hrecv
  have hready : st'.ready = st.ready := (sendMsg_queue hsend).2.1
  have hq : queueOf st'.boxes chan = [v] := by
    rw [(sendMsg_queue hsend).1, hempty]; rfl
  have hfind : findProcess st'.ready receiver = some p := by
    rw [hready, ← hpid]
    exact findProcess_eq_some_of_mem hnodup hmem
  unfold recvMsg
  rw [hfind]
  simp only [hcap, hq]
  exact ⟨{ st' with boxes := setQueue st'.boxes chan [] }, rfl,
    queueOf_setQueue_same st'.boxes chan []⟩

/-! ## Well-formedness invariant

Ready pids unique, channel entries unique, every ready stack
within its bound, every channel queue within the kernel-fixed
capacity.  Each operation preserves it; `spawn`'s checks
additionally keep the new pid fresh against finished/trapped.
An initially malformed state is not repaired by this invariant
(duplicate channel entries are still handled losslessly by
`queueOf`/`setQueue`), and no claim is made that every reachable
state from an arbitrary initial state is well-formed -- only
preservation from a well-formed one. -/

def WellFormed (st : KernelState) : Prop :=
  (st.ready.map Process.pid).Nodup
    ∧ (st.boxes.map Prod.fst).Nodup
    ∧ (∀ p ∈ st.ready, p.stack.length ≤ p.maxStack)
    ∧ ∀ chan, (queueOf st.boxes chan).length ≤ st.capacity

theorem tick_wellFormed {quantum : Nat} {st : KernelState}
    (hwf : WellFormed st) : WellFormed (tick quantum st) := by
  obtain ⟨hnodup, hchan, hstack, hqueue⟩ := hwf
  unfold tick
  cases hready : st.ready with
  | nil => exact ⟨by simp [hready], hchan, by simp [hready], hqueue⟩
  | cons p rest =>
      have hpstack : p.stack.length ≤ p.maxStack :=
        hstack p (by rw [hready]; simp)
      have hrestnodup : (rest.map Process.pid).Nodup := by
        rw [hready] at hnodup
        simp only [List.map_cons, List.nodup_cons] at hnodup
        exact hnodup.2
      have hprest : p.pid ∉ rest.map Process.pid := by
        rw [hready] at hnodup
        simp only [List.map_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      have hreststack : ∀ q ∈ rest, q.stack.length ≤ q.maxStack :=
        fun q hq => hstack q (by rw [hready]; simp [hq])
      cases hrun : execPartial p.maxStack p.env quantum p.code p.stack with
      | done s u =>
          simp only [hrun]
          exact ⟨hrestnodup, hchan, hreststack, hqueue⟩
      | trapped t u =>
          simp only [hrun]
          exact ⟨hrestnodup, hchan, hreststack, hqueue⟩
      | suspended code s u =>
          simp only [hrun]
          have hsbound : s.length ≤ p.maxStack :=
            (execPartial_stack_bound p.maxStack p.env quantum p.code
              p.stack hpstack).2 code s u hrun
          refine ⟨?_, hchan, ?_, hqueue⟩
          · simp only [List.map_append, List.map_cons, List.map_nil,
              List.nodup_append]
            refine ⟨hrestnodup, by simp, ?_⟩
            intro a ha b hb
            simp at hb
            subst hb
            exact fun he => hprest (he ▸ ha)
          · intro q hq
            simp at hq
            rcases hq with hq | rfl
            · exact hreststack q hq
            · exact hsbound

theorem spawn_wellFormed {parent child : Process}
    {st st' : KernelState} (hwf : WellFormed st)
    (h : spawn parent child st = some st') : WellFormed st' := by
  obtain ⟨hnodup, hchan, hstack, hqueue⟩ := hwf
  obtain ⟨-, -, -, hfresh, -, -, hchildstack⟩ := spawn_requires h
  unfold spawn at h
  split at h
  · injection h with h
    subst h
    refine ⟨?_, hchan, ?_, hqueue⟩
    · simp only [List.map_append, List.map_cons, List.map_nil,
        List.nodup_append]
      exact ⟨hnodup, by simp,
        fun a ha b hb => by
          simp at hb; subst hb
          exact fun he => hfresh (he ▸ ha)⟩
    · intro q hq
      simp at hq
      rcases hq with hq | rfl
      · exact hstack q hq
      · exact hchildstack
  · simp at h

theorem sendMsg_wellFormed {st st' : KernelState} {pid chan : Nat}
    {v : Value} (hwf : WellFormed st)
    (h : sendMsg st pid chan v = some st') : WellFormed st' := by
  obtain ⟨hnodup, hchan, hstack, hqueue⟩ := hwf
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · rename_i hcond
        injection h with h
        subst h
        refine ⟨hnodup, setQueue_chan_nodup chan _ hchan, hstack, ?_⟩
        intro c
        by_cases hc : c = chan
        · subst hc
          rw [queueOf_setQueue_same]
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [queueOf_setQueue_other st.boxes hc]
          exact hqueue c
      · simp at h

theorem recvMsg_wellFormed {st st' : KernelState} {pid chan : Nat}
    {v : Value} (hwf : WellFormed st)
    (h : recvMsg st pid chan = some (v, st')) : WellFormed st' := by
  obtain ⟨hnodup, hchan, hstack, hqueue⟩ := hwf
  unfold recvMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · cases hq : queueOf st.boxes chan with
        | nil => simp [hq] at h
        | cons w rest =>
            simp [hq] at h
            obtain ⟨-, h'⟩ := h
            subst h'
            refine ⟨hnodup, setQueue_chan_nodup chan _ hchan, hstack,
              ?_⟩
            intro c
            by_cases hc : c = chan
            · subst hc
              rw [queueOf_setQueue_same]
              show rest.length ≤ st.capacity
              have hle := hqueue c
              rw [hq] at hle
              simp only [List.length_cons] at hle
              omega
            · rw [queueOf_setQueue_other st.boxes hc]
              exact hqueue c
      · simp at h

/-- IPC example: authorised resident send/receive round-trip; a
    resident without the channel capability, and a non-resident
    pid, can neither send nor receive. -/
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
    let st : KernelState :=
      { ready := [sender, receiver, outsider], finished := [],
        trapped := [], boxes := [(7, [.nat 42])] }
    (sendMsg st 3 7 (.nat 1)).isNone = true
      ∧ (recvMsg st 3 7).isNone = true
      ∧ (sendMsg st 99 7 (.nat 1)).isNone = true
      ∧ (recvMsg st 99 7).isNone = true
      ∧ ((sendMsg { st with boxes := [] } 1 7 (.nat 42)).bind
           fun st' => (recvMsg st' 2 7).map Prod.fst)
          = some (.nat 42) := by
  decide

/-- Bounded queue: capacity 1, one message queued -- a further
    authorised send is rejected (nothing dropped); after a receive
    drains the channel, sending succeeds again. -/
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let receiver : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.recv 7], maxStack := 4 }
    let st : KernelState :=
      { ready := [sender, receiver], finished := [], trapped := [],
        boxes := [(7, [.nat 1])], capacity := 1 }
    (sendMsg st 1 7 (.nat 2)).isNone = true
      ∧ ((recvMsg st 2 7).bind
           fun r => (sendMsg r.2 1 7 (.nat 2)).map
             (fun st' => queueOf st'.boxes 7))
          = some [.nat 2] := by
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
    let st : KernelState := { ready := [p₁, p₂], finished := [], trapped := [], boxes := [] }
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
    let st : KernelState := { ready := [parent], finished := [], trapped := [], boxes := [] }
    (spawn parent greedy st).isNone = true
      ∧ (spawn parent modest st).isSome = true := by
  decide

end AxiomVM.Kernel
