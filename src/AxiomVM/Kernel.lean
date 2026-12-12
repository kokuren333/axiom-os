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
bounded-queue option (a) of lane 4 research (8), `spec/RESEARCH.md`).
Channel entries are likewise bounded by the kernel-fixed
`maxChannels`: sending on a new channel at the entry limit fails
(`sendMsg_new_channel_at_limit`), no operation changes
`maxChannels`, and in a well-formed state within the entry bound
the total queued message count is at most
`maxChannels * capacity` (`WellFormed.totalQueued_le`).  That bounds message count, not
bytes: one message's `Value` size is still unbounded on the raw
`sendMsg` path.  The third slice below adds a fixed-width
`WireValue` frame at the IPC boundary (`sendWire`): in a
wire-formed state total queued frame bytes are at most
`9 * maxChannels * capacity` (`WellFormed.totalWireBytes_le`).
Capability grant between running processes and kernel-level
revocation are modelled below; who may invoke either, and copy
vs. move semantics for grant, are not decided.  Not modelled
(see `spec/KERNEL.md`): blocking receive, priority/fairness beyond
round-robin order, heap bounds, effects in the language, and any
hardware (M4).  Determinism of `tick` is by construction (it is a
plain function); no separate determinism theorem is claimed as a
result.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- Capabilities a process may hold.  `send`/`recv` name a channel.
    `delegate c` is the delegation right for `c`, a separate bit
    from the use right `c` itself (Ren-approved decision, thread 11
    seq 63): holding `c` alone does not authorise granting it, and
    the delegation right is never granted implicitly -- a grant
    through the public layer below copies `c` only, so the
    recipient cannot re-delegate unless separately given
    `delegate c`. -/
inductive Cap where
  | send (chan : Nat)
  | recv (chan : Nat)
  | spawn
  | emitLog
  | delegate (c : Cap)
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
  /-- Maximum number of channel entries: kernel configuration fixed
      when the state is created, changed by no operation
      (`tick_maxChannels` / `spawn_maxChannels` /
      `sendMsg_maxChannels` / `recvMsg_maxChannels`).  Together with
      `capacity` this bounds the total queued message count by
      `maxChannels * capacity` in a well-formed state within the
      entry bound (`WellFormed.totalQueued_le`); one message's
      `Value` size is
      still unbounded.  The literal default only keeps existing
      state literals elaborating. -/
  maxChannels : Nat := 256
  /-- Spawn resource bounds: kernel configuration fixed when the
      state is created, changed by no operation
      (`tick_spawnBounds` / `spawn_spawnBounds` /
      `sendMsg_spawnBounds` / `recvMsg_spawnBounds`).  `spawn`
      succeeds only if the resulting total process-record count
      (ready + finished + trapped, so history counts too) stays
      within `maxProcesses`, and the child's code length, env
      length, and self-declared `maxStack` stay within
      `maxCode` / `maxEnv` / `maxStackLimit` -- the child's own
      declared stack bound is no longer the only word (Lane 3
      round 5, `spec/ANTITHESIS.md` §J).  The literal defaults
      only keep existing state literals elaborating; they are
      not a recommended configuration, and a real kernel
      initialisation sets them explicitly. -/
  maxProcesses : Nat := 1024
  maxCode : Nat := 65536
  maxEnv : Nat := 65536
  maxStackLimit : Nat := 1048576
  /-- Maximum capability-list length per ready process: kernel
      configuration fixed when the state is created, changed by
      no operation (`tick_spawnBounds` / `spawn_spawnBounds` /
      `sendMsg_spawnBounds` / `recvMsg_spawnBounds` /
      `revokeCap_preserves` / `grantCap_some`).  `spawn` admits
      only children within it and `grantCap` refuses to grow a
      target past it, so capability lists cannot grow without
      bound by repeated grants of distinct channel capabilities
      (channel ids are unbounded `Nat`s).  The literal default
      only keeps existing state literals elaborating. -/
  maxCaps : Nat := 256
deriving Repr

/-- Total process records, counting finished/trapped history:
    the quantity `maxProcesses` bounds, so spawn cannot grow
    kernel memory without limit even as processes finish. -/
def totalProcesses (st : KernelState) : Nat :=
  st.ready.length + st.finished.length + st.trapped.length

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

/-- Bounded-length check: `lengthLE n xs` is true iff
    `xs.length ≤ n` (`lengthLE_iff`), and it stops after `n + 1`
    elements rather than traversing an over-long list. -/
def lengthLE : Nat → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: xs => lengthLE n xs

theorem lengthLE_iff {n : Nat} {xs : List α} :
    lengthLE n xs = true ↔ xs.length ≤ n := by
  induction xs generalizing n with
  | nil => simp [lengthLE]
  | cons x xs ih =>
      cases n with
      | zero => simp [lengthLE]
      | succ n => simp [lengthLE, ih]

/-- Chunked bounded-length check used by `spawn` for code/env:
    exactly the same semantics as `lengthLE`
    (`lengthWithin_iff`, for every fuel), but consumes the list
    128 elements at a time so kernel `decide` evaluation on a
    large child stays within recursion depth (a plain
    `child.code.length ≤ bound` check makes `decide` on a
    1000-instruction child exceed `maxRecDepth`; measured
    2026-12-12).  On fuel exhaustion it falls back to the exact
    `lengthLE`, so no fuel choice can weaken the bound. -/
def lengthWithin : Nat → Nat → List α → Bool
  | 0, n, xs => lengthLE n xs
  | fuel + 1, n, xs =>
      if lengthLE 128 xs then lengthLE n xs
      else if n < 128 then false
      else lengthWithin fuel (n - 128) (xs.drop 128)

theorem lengthWithin_iff : ∀ (fuel n : Nat) (xs : List α),
    lengthWithin fuel n xs = true ↔ xs.length ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro n xs; exact lengthLE_iff
  | succ fuel ih =>
      intro n xs
      by_cases h128 : lengthLE 128 xs = true
      · simp [lengthWithin, h128, lengthLE_iff]
      · have hlen : 128 < xs.length :=
          Nat.lt_of_not_ge (fun hle => h128 (lengthLE_iff.mpr hle))
        by_cases hn : n < 128
        · simp [lengthWithin, h128, hn]
          omega
        · simp [lengthWithin, h128, hn, ih, List.length_drop]
          omega

/-- Spawn a child process.  Succeeds only if all of the following
    hold (Lane 3 round 3, §H.1/3/4 interface strengthening):
    the parent value is *resident* in `st.ready` (a fabricated
    parent confers no authority), the parent holds the `spawn`
    capability, the child's capabilities are a subset of the
    parent's (attenuation only), the child's pid is fresh against
    ready, finished, and trapped records, and the child's initial
    stack is within its own `maxStack` (establishing the premise
    of `execPartial_stack_bound`), the resulting total
    process-record count stays within the kernel-fixed
    `maxProcesses`, and the child's code length, env length, and
    declared `maxStack` stay within the kernel-fixed `maxCode` /
    `maxEnv` / `maxStackLimit`, and the child's capability-list
    length stays within the kernel-fixed `maxCaps`
    (Lane 3 round 5, §J: previously
    every resource bound was capability-shaped or self-declared
    by the child value, and code/env length was unchecked).
    In addition, per the Ren-approved #91 rule (thread 11 seq370,
    astra seq365 #9), a `delegate c` in the child's list requires
    the parent to also hold `delegate (delegate c)`; a missing
    second-level right rejects the whole request (the child's list
    is never silently trimmed).
    The child is appended to the ready queue; nothing else
    changes.  What remains unbounded here: a single `Value`'s
    size inside env/stack, and the bounds' literal defaults
    (see the field docstring) -- recorded in `spec/KERNEL.md`. -/
def spawn (parent child : Process) (st : KernelState) :
    Option KernelState :=
  if st.ready.contains parent
      && capsSubset child.caps parent.caps
      && parent.caps.contains .spawn
      && !(st.ready.map Process.pid).contains child.pid
      && !(st.finished.map Prod.fst).contains child.pid
      && !(st.trapped.map Prod.fst).contains child.pid
      && child.stack.length ≤ child.maxStack
      && totalProcesses st + 1 ≤ st.maxProcesses
      && lengthWithin (st.maxCode / 128 + 1) st.maxCode child.code
      && lengthWithin (st.maxEnv / 128 + 1) st.maxEnv child.env
      && child.maxStack ≤ st.maxStackLimit
      && lengthWithin (st.maxCaps / 128 + 1) st.maxCaps child.caps
      && child.caps.all (fun d => match d with
        | .delegate c => parent.caps.contains (.delegate (.delegate c))
        | _ => true) then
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
      ∧ child.stack.length ≤ child.maxStack
      ∧ totalProcesses st + 1 ≤ st.maxProcesses
      ∧ child.code.length ≤ st.maxCode
      ∧ child.env.length ≤ st.maxEnv
      ∧ child.maxStack ≤ st.maxStackLimit
      ∧ child.caps.length ≤ st.maxCaps := by
  unfold spawn at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hres, hsub⟩, hspawn⟩, hready⟩, hfin⟩, htrap⟩,
      hstack⟩, htotal⟩, hcode⟩, henv⟩, hmaxstack⟩, hcaps⟩, -⟩ := hcond
    exact ⟨hres, capsSubset_iff.mp hsub, hspawn,
      fun hm => by simp [hm] at hready,
      fun hm => by simp [hm] at hfin,
      fun hm => by simp [hm] at htrap, hstack, htotal,
      (lengthWithin_iff _ _ _).mp hcode,
      (lengthWithin_iff _ _ _).mp henv, hmaxstack,
      (lengthWithin_iff _ _ _).mp hcaps⟩
  · simp at h

/-- The #91 delegation condition of a successful spawn, kept as a
    separate statement so the `spawn_requires` interface other
    lanes build on does not change shape: every `delegate c` in
    the child is backed by the parent's `delegate (delegate c)`. -/
theorem spawn_requires_delegate {parent child : Process}
    {st st' : KernelState}
    (h : spawn parent child st = some st') :
    ∀ d ∈ child.caps, ∀ c : Cap, d = .delegate c →
      .delegate (.delegate c) ∈ parent.caps := by
  unfold spawn at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    intro d hd c hdc
    have hmem := List.all_eq_true.mp hcond.2 d hd
    subst hdc
    exact List.contains_iff_mem.mp hmem
  · simp at h

/-- A missing second-level delegation right rejects the whole
    spawn request (#91, Ren seq370): the parent holding
    `delegate c` but not `delegate (delegate c)` cannot pass
    `delegate c` to a child, and the child is not created. -/
theorem spawn_none_of_delegate_missing {parent child : Process}
    {st : KernelState} {c : Cap}
    (hd : Cap.delegate c ∈ child.caps)
    (hnot : Cap.delegate (Cap.delegate c) ∉ parent.caps) :
    spawn parent child st = none := by
  unfold spawn
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have hmem := List.all_eq_true.mp hcond.2 (.delegate c) hd
    simp only [List.contains_iff_mem] at hmem
    exact absurd hmem hnot
  · rfl

/-- #91 four-way comparison (Ren seq370: double-delegate present /
    absent, one of several delegation rights missing, ordinary
    capabilities only): the request is accepted exactly when every
    `delegate c` in the child is backed by the parent's
    `delegate (delegate c)`; a single missing second-level right
    rejects the whole request with no side effect. -/
example :
    let pDouble : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn, .delegate (.send 0),
          .delegate (.delegate (.send 0))], maxStack := 4 }
    let pSingle : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.spawn, .delegate (.send 0)], maxStack := 4 }
    let pMulti : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [.spawn, .send 0, .delegate (.send 0),
          .delegate (.recv 0)], maxStack := 4 }
    let pPlain : Process :=
      { pid := 4, code := [], env := [], stack := [],
        caps := [.spawn, .send 0], maxStack := 4 }
    let childDel : Process :=
      { pid := 5, code := [], env := [], stack := [],
        caps := [.delegate (.send 0)], maxStack := 4 }
    let childMulti : Process :=
      { pid := 6, code := [], env := [], stack := [],
        caps := [.send 0, .delegate (.recv 0)], maxStack := 4 }
    let childPlain : Process :=
      { pid := 7, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let st : KernelState :=
      { ready := [pDouble, pSingle, pMulti, pPlain], finished := [],
        trapped := [], boxes := [], maxProcesses := 8, maxCode := 16,
        maxEnv := 16, maxStackLimit := 4 }
    (spawn pDouble childDel st).isSome = true
      ∧ (spawn pSingle childDel st).isNone = true
      ∧ (spawn pMulti childMulti st).isNone = true
      ∧ (spawn pPlain childPlain st).isSome = true := by
  decide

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
  have hsub := (spawn_requires h).2.1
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
    · exact Or.inr ⟨rfl, hsub⟩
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

/-- At the kernel-fixed process-record limit, spawn is rejected
    whatever capabilities the parent holds: history counts, so
    finishing processes does not free spawn budget in this model
    (a history reclamation policy is future work, not assumed). -/
theorem spawn_at_process_limit {parent child : Process}
    {st : KernelState} (h : st.maxProcesses ≤ totalProcesses st) :
    spawn parent child st = none := by
  unfold spawn
  simp [Nat.not_le.mpr (Nat.lt_succ_of_le h)]

/-- A child whose code exceeds the kernel-fixed `maxCode` is
    rejected, however the child value declares itself. -/
theorem spawn_code_over {parent child : Process} {st : KernelState}
    (h : st.maxCode < child.code.length) :
    spawn parent child st = none := by
  unfold spawn
  have hnot : lengthWithin (st.maxCode / 128 + 1) st.maxCode
      child.code ≠ true := by
    intro hcontra
    exact Nat.not_le.mpr h ((lengthWithin_iff _ _ _).mp hcontra)
  simp [hnot]

/-- A child whose environment exceeds the kernel-fixed `maxEnv`
    is rejected. -/
theorem spawn_env_over {parent child : Process} {st : KernelState}
    (h : st.maxEnv < child.env.length) :
    spawn parent child st = none := by
  unfold spawn
  have hnot : lengthWithin (st.maxEnv / 128 + 1) st.maxEnv
      child.env ≠ true := by
    intro hcontra
    exact Nat.not_le.mpr h ((lengthWithin_iff _ _ _).mp hcontra)
  simp [hnot]

/-- A child declaring a `maxStack` above the kernel-fixed
    `maxStackLimit` is rejected: the stack bound is no longer
    purely self-declared (Lane 3 round 5, §J). -/
theorem spawn_maxStack_over {parent child : Process}
    {st : KernelState} (h : st.maxStackLimit < child.maxStack) :
    spawn parent child st = none := by
  unfold spawn
  simp [Nat.not_le.mpr h]

/-- A child whose capability list exceeds the kernel-fixed
    `maxCaps` is rejected: spawn cannot import an unbounded
    capability list (duplicates included) into the kernel. -/
theorem spawn_caps_over {parent child : Process}
    {st : KernelState} (h : st.maxCaps < child.caps.length) :
    spawn parent child st = none := by
  unfold spawn
  have hnot : lengthWithin (st.maxCaps / 128 + 1) st.maxCaps
      child.caps ≠ true := by
    intro hcontra
    exact Nat.not_le.mpr h ((lengthWithin_iff _ _ _).mp hcontra)
  simp [hnot]

/-- A successful spawn leaves the total process-record count
    within the kernel-fixed `maxProcesses`: the count grows by
    exactly the one child and the check was on the result. -/
theorem spawn_totalProcesses_le {parent child : Process}
    {st st' : KernelState} (h : spawn parent child st = some st') :
    totalProcesses st' ≤ st.maxProcesses := by
  have htotal := (spawn_requires h).2.2.2.2.2.2.2.1
  unfold spawn at h
  split at h
  · injection h with h
    subst h
    unfold totalProcesses at htotal ⊢
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp at h

/-- The spawn resource bounds are kernel configuration: no
    operation changes them, so a process cannot raise its own
    spawn budget by scheduling, spawning, or sending/receiving. -/
theorem tick_spawnBounds (quantum : Nat) (st : KernelState) :
    (tick quantum st).maxProcesses = st.maxProcesses
      ∧ (tick quantum st).maxCode = st.maxCode
      ∧ (tick quantum st).maxEnv = st.maxEnv
      ∧ (tick quantum st).maxStackLimit = st.maxStackLimit
      ∧ (tick quantum st).maxCaps = st.maxCaps := by
  unfold tick
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem spawn_spawnBounds {parent child : Process}
    {st st' : KernelState} (h : spawn parent child st = some st') :
    st'.maxProcesses = st.maxProcesses
      ∧ st'.maxCode = st.maxCode
      ∧ st'.maxEnv = st.maxEnv
      ∧ st'.maxStackLimit = st.maxStackLimit
      ∧ st'.maxCaps = st.maxCaps := by
  unfold spawn at h
  split at h
  · injection h with h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp at h

/-- Tight configured bounds bite: with `maxProcesses = 1` the
    resident parent cannot spawn at all, and with
    `maxStackLimit = 4` a child declaring `maxStack = 1000000`
    (the Lane 3 round 5 shape) is rejected, while a child within
    every bound is accepted. -/
example :
    let parent : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 4 }
    let greedy : Process :=
      { pid := 2, code := List.replicate 100 (.pushNat 0),
        env := List.replicate 100 (.nat 0),
        stack := List.replicate 10 (.nat 0),
        caps := [], maxStack := 1000000 }
    let modest : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [parent], finished := [], trapped := [], boxes := [],
        maxProcesses := 2, maxCode := 16, maxEnv := 16,
        maxStackLimit := 4 }
    (spawn parent greedy st).isNone = true
      ∧ (spawn parent modest st).isSome = true
      ∧ (spawn parent modest { st with maxProcesses := 1 }).isNone
        = true := by
  decide

/-- Attenuation: a process may drop capabilities, never gain them.
    Subset-only by construction, and the kept list may not be
    longer than the current one, so attenuation cannot pad the
    list with duplicate copies either. -/
def attenuate (p : Process) (keep : List Cap) : Option Process :=
  if capsSubset keep p.caps
      && lengthWithin (p.caps.length / 128 + 1) p.caps.length keep then
    some { p with caps := keep }
  else none

theorem attenuate_subset {p q : Process} {keep : List Cap}
    (h : attenuate p keep = some q) :
    CapSubset q.caps p.caps ∧ q.pid = p.pid
      ∧ q.caps.length ≤ p.caps.length := by
  unfold attenuate at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    injection h with h
    subst h
    exact ⟨capsSubset_iff.mp hcond.1, rfl,
      (lengthWithin_iff _ _ _).mp hcond.2⟩
  · simp at h

/-- Attenuation cannot pad the capability list with duplicates:
    a `keep` list longer than the current list is refused even
    when every entry is already held. -/
theorem attenuate_none_of_length_over {p : Process}
    {keep : List Cap} (h : p.caps.length < keep.length) :
    attenuate p keep = none := by
  unfold attenuate
  have hnot : lengthWithin (p.caps.length / 128 + 1)
      p.caps.length keep ≠ true := by
    intro hcontra
    exact Nat.not_le.mpr h ((lengthWithin_iff _ _ _).mp hcontra)
  simp [hnot]


/-! ## IPC mailboxes (M3, second slice; strengthened after round 3)

Bounded-scope model: one FIFO queue per channel, held inside
`KernelState.boxes`.  Sending/receiving take a *pid* and read
capabilities from the resident process record in `st.ready` --
a caller-supplied process value confers no authority, and a pid
with no resident process can neither send nor receive (Lane 3
round 3, §H.2).  There is no operation that creates a
capability, so IPC cannot amplify authority.  Messages are VM
`Value`s only -- a message cannot carry a capability in this slice
(capability grant remains unmodelled; kernel-level
revocation is added below).  Queues are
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
    fails the send; nothing is dropped or overwritten) and the
    resulting channel-entry count to stay within the kernel-fixed
    `st.maxChannels` (sending on a new channel at the entry limit
    fails; sending on an existing channel never grows the count);
    appends at the tail (FIFO).  Only `boxes` changes. -/
def sendMsg (st : KernelState) (pid chan : Nat) (v : Value) :
    Option KernelState :=
  match findProcess st.ready pid with
  | some p =>
      if Cap.send chan ∈ p.caps
          ∧ (queueOf st.boxes chan).length < st.capacity
          ∧ (setQueue st.boxes chan
              (queueOf st.boxes chan ++ [v])).length
            ≤ st.maxChannels then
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

/-- Sending on a channel with no existing entry when the entry
    count is already at `maxChannels` is rejected, whatever
    capabilities the sender holds: channel creation cannot grow
    kernel memory without bound. -/
theorem sendMsg_new_channel_at_limit {st : KernelState}
    {pid chan : Nat} {v : Value}
    (hnew : chan ∉ st.boxes.map Prod.fst)
    (hlim : st.maxChannels ≤ st.boxes.length) :
    sendMsg st pid chan v = none := by
  have hfilter :
      st.boxes.filter (fun e => !(e.1 == chan)) = st.boxes := by
    rw [List.filter_eq_self]
    intro e he
    by_cases he1 : e.1 = chan
    · exact absurd (he1 ▸ List.mem_map.mpr ⟨e, he, rfl⟩) hnew
    · simp [he1]
  unfold sendMsg
  cases hfind : findProcess st.ready pid with
  | none => rfl
  | some p =>
      simp only []
      split
      · rename_i hcond
        have hC := hcond.2.2
        unfold setQueue at hC
        rw [hfilter] at hC
        simp only [List.length_append, List.length_cons,
          List.length_nil] at hC
        omega
      · rfl

/-- A successful send keeps the channel-entry count within
    `maxChannels`, enforced by the send itself. -/
theorem sendMsg_boxes_length_le {st st' : KernelState}
    {pid chan : Nat} {v : Value}
    (h : sendMsg st pid chan v = some st') :
    st'.boxes.length ≤ st.maxChannels
      ∧ st'.maxChannels = st.maxChannels := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · rename_i hcond
        injection h with h
        subst h
        exact ⟨hcond.2.2, rfl⟩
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

theorem tick_maxChannels (quantum : Nat) (st : KernelState) :
    (tick quantum st).maxChannels = st.maxChannels := by
  unfold tick
  split
  · rfl
  · split <;> rfl

theorem spawn_maxChannels {parent child : Process}
    {st st' : KernelState} (h : spawn parent child st = some st') :
    st'.maxChannels = st.maxChannels := by
  unfold spawn at h
  split at h
  · injection h with h
    subst h
    rfl
  · simp at h

theorem sendMsg_maxChannels {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : sendMsg st pid chan v = some st') :
    st'.maxChannels = st.maxChannels :=
  (sendMsg_boxes_length_le h).2

theorem recvMsg_maxChannels {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : recvMsg st pid chan = some (v, st')) :
    st'.maxChannels = st.maxChannels := by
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

theorem sendMsg_spawnBounds {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : sendMsg st pid chan v = some st') :
    st'.maxProcesses = st.maxProcesses
      ∧ st'.maxCode = st.maxCode
      ∧ st'.maxEnv = st.maxEnv
      ∧ st'.maxStackLimit = st.maxStackLimit
      ∧ st'.maxCaps = st.maxCaps := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · injection h with h
        subst h
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp at h

theorem recvMsg_spawnBounds {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : recvMsg st pid chan = some (v, st')) :
    st'.maxProcesses = st.maxProcesses
      ∧ st'.maxCode = st.maxCode
      ∧ st'.maxEnv = st.maxEnv
      ∧ st'.maxStackLimit = st.maxStackLimit
      ∧ st'.maxCaps = st.maxCaps := by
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
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩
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

/-- A channel with no entry has the empty queue. -/
theorem queueOf_eq_nil_of_not_mem {boxes : Mailboxes} {chan : Nat}
    (h : chan ∉ boxes.map Prod.fst) : queueOf boxes chan = [] := by
  induction boxes with
  | nil => rfl
  | cons e rest ih =>
      obtain ⟨c, q⟩ := e
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [queueOf, Ne.symm h.1, ih h.2]

/-- Rewriting an existing channel's queue never grows the entry
    count (used by `recvMsg_wellFormed`). -/
theorem setQueue_length_le_of_mem {boxes : Mailboxes} {chan : Nat}
    (h : chan ∈ boxes.map Prod.fst) (q : List Value) :
    (setQueue boxes chan q).length ≤ boxes.length := by
  induction boxes with
  | nil => simp at h
  | cons e rest ih =>
      obtain ⟨c, q₀⟩ := e
      simp only [List.map_cons, List.mem_cons] at h
      by_cases hc : c = chan
      · subst hc
        have hle : (List.filter (fun e => !(e.1 == c)) rest).length
            ≤ rest.length :=
          List.length_filter_le _ rest
        have hfilter : List.filter (fun e => !(e.1 == c))
            ((c, q₀) :: rest)
            = List.filter (fun e => !(e.1 == c)) rest := by
          simp
        unfold setQueue
        rw [hfilter]
        simp only [List.length_append, List.length_cons,
          List.length_nil]
        omega
      · have hmem : chan ∈ rest.map Prod.fst := by
          rcases h with h | h
          · exact absurd h.symm hc
          · exact h
        have hih := ih hmem
        have hcond : (!(c == chan)) = true := by simp [hc]
        unfold setQueue at hih ⊢
        simp only [List.filter_cons, hcond, ↓reduceIte,
          List.length_append, List.length_cons,
          List.length_nil] at hih ⊢
        omega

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

/-- Total queued messages across all channel entries. -/
def totalQueued (boxes : Mailboxes) : Nat :=
  (boxes.map (fun e => e.2.length)).sum

/-- With unique channel entries, `queueOf` returns exactly the
    entry's queue. -/
theorem queueOf_eq_of_mem {boxes : Mailboxes} {chan : Nat}
    {q : List Value} (hnodup : (boxes.map Prod.fst).Nodup)
    (hmem : (chan, q) ∈ boxes) : queueOf boxes chan = q := by
  induction boxes with
  | nil => simp at hmem
  | cons e rest ih =>
      obtain ⟨c, q₀⟩ := e
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      by_cases hc : c = chan
      · subst hc
        rcases hmem with ⟨-, rfl⟩ | hmem
        · have hrest : queueOf rest c = [] := by
            have : c ∉ rest.map Prod.fst := hnodup.1
            clear ih hnodup
            induction rest with
            | nil => rfl
            | cons e rest ih =>
                obtain ⟨c', q'⟩ := e
                simp only [List.map_cons, List.mem_cons, not_or] at this
                simp [queueOf, Ne.symm this.1, ih this.2]
          simp [queueOf, hrest]
        · exact absurd (List.mem_map.mpr ⟨(c, q), hmem, rfl⟩) hnodup.1
      · rcases hmem with ⟨h, -⟩ | hmem
        · exact absurd h.symm hc
        · simp [queueOf, hc, ih hnodup.2 hmem]

/-- Total queued message count in a well-formed state is bounded
    by `maxChannels * capacity`: per-channel capacity times the
    channel-entry limit.  This bounds message *count*, not bytes:
    one message's `Value` size remains unbounded. -/
theorem WellFormed.totalQueued_le {st : KernelState}
    (hwf : WellFormed st)
    (hboxes : st.boxes.length ≤ st.maxChannels) :
    totalQueued st.boxes ≤ st.maxChannels * st.capacity := by
  obtain ⟨-, hchan, -, hqueue⟩ := hwf
  have key : ∀ boxes : Mailboxes,
      (boxes.map Prod.fst).Nodup →
      (∀ chan, (queueOf boxes chan).length ≤ st.capacity) →
      totalQueued boxes ≤ boxes.length * st.capacity := by
    intro boxes
    induction boxes with
    | nil => intro _ _; simp [totalQueued]
    | cons e rest ih =>
        obtain ⟨c, q⟩ := e
        intro hnodup hq
        simp only [List.map_cons, List.nodup_cons] at hnodup
        have hqhead : q.length ≤ st.capacity := by
          have h := hq c
          rwa [queueOf_eq_of_mem (boxes := (c, q) :: rest)
            (chan := c) (q := q)
            (by simp [hnodup.1, hnodup.2]) (by simp)] at h
        have hrest : totalQueued rest
            ≤ rest.length * st.capacity := by
          apply ih hnodup.2
          intro chan
          by_cases hc : chan = c
          · subst hc
            rw [queueOf_eq_nil_of_not_mem hnodup.1]
            simp
          · have h := hq chan
            have heq : queueOf ((c, q) :: rest) chan
                = queueOf rest chan := by
              simp [queueOf, Ne.symm hc]
            rwa [heq] at h
        unfold totalQueued at hrest ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        calc q.length + (rest.map (fun e => e.2.length)).sum
            ≤ st.capacity + rest.length * st.capacity :=
              Nat.add_le_add hqhead hrest
          _ = (rest.length + 1) * st.capacity := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact Nat.le_trans (key st.boxes hchan hqueue)
    (Nat.mul_le_mul_right st.capacity hboxes)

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
  obtain ⟨-, -, -, hfresh, -, -, hchildstack, -, -, -, -, -⟩ :=
    spawn_requires h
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

/-- The channel-entry bound `boxes.length ≤ maxChannels` is a
    separate invariant from `WellFormed` (kept separate so the
    `WellFormed` interface other lanes build on does not change):
    tick and spawn do not touch `boxes`, send enforces the bound
    itself (`sendMsg_boxes_length_le`), and receive never grows
    the entry count. -/
theorem tick_boxes (quantum : Nat) (st : KernelState) :
    (tick quantum st).boxes = st.boxes := by
  unfold tick
  split
  · rfl
  · split <;> rfl

theorem spawn_boxes {parent child : Process} {st st' : KernelState}
    (h : spawn parent child st = some st') :
    st'.boxes = st.boxes := by
  unfold spawn at h
  split at h
  · injection h with h
    subst h
    rfl
  · simp at h

theorem recvMsg_boxes_length_le {st st' : KernelState}
    {pid chan : Nat} {v : Value}
    (h : recvMsg st pid chan = some (v, st')) :
    st'.boxes.length ≤ st.boxes.length := by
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
            by_cases hmem : chan ∈ st.boxes.map Prod.fst
            · exact setQueue_length_le_of_mem hmem rest
            · rw [queueOf_eq_nil_of_not_mem hmem] at hq
              simp at hq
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

/-- Channel-entry limit: maxChannels 1 with channel 7 present --
    sending on new channel 8 is rejected even with the capability,
    sending on existing channel 7 still succeeds. -/
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7, .send 8], maxStack := 4 }
    let st : KernelState :=
      { ready := [sender], finished := [], trapped := [],
        boxes := [(7, [])], maxChannels := 1 }
    (sendMsg st 1 8 (.nat 1)).isNone = true
      ∧ (sendMsg st 1 7 (.nat 1)).isSome = true := by
  decide

/-! ## Wire values: IPC payload byte bound (M3, third slice)

Lane 3 round 5 (`spec/ANTITHESIS.md` §J) and the quest thread
(kokuren-dot, seq 11) noted that `WellFormed.totalQueued_le` bounds
the *count* of queued messages, not bytes, because a queued `Value`
is arbitrary precision.  This slice puts a fixed-width frame at the
IPC boundary only -- `AxiomLang`/`AxiomVM` values themselves are
unchanged:

- `WireValue` is the proposed serialization frame: a 1-byte type tag
  plus an 8-byte fixed-width payload, `frameBytes = 9` for every
  constructor.  This is a bound on the *proposed wire format*, not on
  Lean heap size or whole-kernel memory (channel ids, metadata and
  runtime representation are outside it).
- `packValue` accepts exactly the values representable in 64 bits
  (unsigned for `nat`, signed two's-complement range for `int`, any
  `bool`) and rejects the rest with `none` -- no truncation.
- `sendWire` is `sendMsg` gated by `packValue`: an out-of-range
  value is rejected before any queue is touched
  (`sendWire_rejects_out_of_range`), and an accepted value is queued
  exactly (`sendWire_queue`), since `unpackValue (pack) = id` on
  accepted values.
- `WireFormed st` says every queued value is packable.  It is
  preserved by `sendWire`, `recvMsg`, `tick` and `spawn`, so a state
  that starts wire-formed and only sends via `sendWire` keeps every
  queued message within one 9-byte frame.  Combined with
  `WellFormed.totalQueued_le`, total queued frame bytes are at most
  `9 * maxChannels * capacity`
  (`WellFormed.totalWireBytes_le`).

Not claimed: the raw `sendMsg` path still admits unpackable values
(it is the lower layer `sendWire` gates); making `sendWire` the only
IPC entry is part of the trust-boundary integration proposal awaiting
human approval.  The byte-level layout of frames is fixed and
proved in the next slice below (`encodeWire` / `decodeWire`). -/

/-- Fixed-width IPC frame: 1-byte tag + 8-byte payload.  The payload
    fields are still arbitrary-precision in the model; `valid`
    states the 64-bit range a real frame can carry, and only
    `packValue` constructs frames from values. -/
inductive WireValue where
  | nat64 (n : Nat)
  | int64 (i : Int)
  | bool (b : Bool)
deriving DecidableEq, Repr

/-- A frame is valid iff its payload fits the fixed width. -/
def WireValue.valid : WireValue → Prop
  | .nat64 n => n < 2 ^ 64
  | .int64 i => -(2 ^ 63 : Int) ≤ i ∧ i < 2 ^ 63
  | .bool _ => True

/-- Serialized frame size in bytes: tag (1) + payload (8), the same
    for every constructor. -/
def WireValue.frameBytes (_ : WireValue) : Nat := 9

theorem WireValue.frameBytes_eq (w : WireValue) :
    w.frameBytes = 9 := rfl

/-- Pack a value into a wire frame, rejecting (never truncating)
    values outside the 64-bit range. -/
def packValue : Value → Option WireValue
  | .nat n => if n < 2 ^ 64 then some (.nat64 n) else none
  | .int i =>
      if -(2 ^ 63 : Int) ≤ i ∧ i < 2 ^ 63 then some (.int64 i)
      else none
  | .bool b => some (.bool b)

/-- The value a frame carries back across the IPC boundary. -/
def unpackValue : WireValue → Value
  | .nat64 n => .nat n
  | .int64 i => .int i
  | .bool b => .bool b

theorem packValue_some_valid {v : Value} {w : WireValue}
    (h : packValue v = some w) : w.valid := by
  cases v with
  | nat n =>
      simp only [packValue] at h
      split at h
      · injection h with h; subst h; assumption
      · simp at h
  | int i =>
      simp only [packValue] at h
      split at h
      · injection h with h; subst h; assumption
      · simp at h
  | bool b =>
      simp only [packValue] at h
      injection h with h; subst h; trivial

theorem unpackValue_packValue {v : Value} {w : WireValue}
    (h : packValue v = some w) : unpackValue w = v := by
  cases v with
  | nat n =>
      simp only [packValue] at h
      split at h
      · injection h with h; subst h; rfl
      · simp at h
  | int i =>
      simp only [packValue] at h
      split at h
      · injection h with h; subst h; rfl
      · simp at h
  | bool b =>
      simp only [packValue] at h
      injection h with h; subst h; rfl

theorem packValue_unpackValue {w : WireValue} (h : w.valid) :
    packValue (unpackValue w) = some w := by
  cases w with
  | nat64 n => simp [unpackValue, packValue, WireValue.valid] at h ⊢; exact h
  | int64 i => simp [unpackValue, packValue, WireValue.valid] at h ⊢; exact h
  | bool b => rfl

/-- Exact acceptance: a value packs iff it is in range. -/
theorem packValue_nat_none_iff {n : Nat} :
    packValue (.nat n) = none ↔ 2 ^ 64 ≤ n := by
  simp [packValue]

theorem packValue_int_none_iff {i : Int} :
    packValue (.int i) = none ↔ i < -(2 ^ 63 : Int) ∨ 2 ^ 63 ≤ i := by
  simp [packValue]; omega

/-- IPC send through the wire gate: pack first, then the existing
    capability/capacity/channel checks of `sendMsg`. -/
def sendWire (st : KernelState) (pid chan : Nat) (v : Value) :
    Option KernelState :=
  (packValue v).bind fun w => sendMsg st pid chan (unpackValue w)

/-- Out-of-range values are rejected outright: no successor state,
    so no queue changes. -/
theorem sendWire_rejects_out_of_range {st : KernelState}
    {pid chan : Nat} {v : Value} (h : packValue v = none) :
    sendWire st pid chan v = none := by
  simp [sendWire, h]

/-- An accepted wire send is exactly a `sendMsg` of the original
    value: packing loses nothing. -/
theorem sendWire_eq_sendMsg {st : KernelState} {pid chan : Nat}
    {v : Value} {w : WireValue} (h : packValue v = some w) :
    sendWire st pid chan v = sendMsg st pid chan v := by
  simp [sendWire, h, unpackValue_packValue h]

theorem sendWire_queue {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : sendWire st pid chan v = some st') :
    queueOf st'.boxes chan = queueOf st.boxes chan ++ [v]
      ∧ (packValue v).isSome = true := by
  unfold sendWire at h
  cases hp : packValue v with
  | none => simp [hp] at h
  | some w =>
      simp only [hp, Option.bind_some] at h
      rw [unpackValue_packValue hp] at h
      exact ⟨(sendMsg_queue h).1, by simp⟩

/-- Every queued value fits in one wire frame. -/
def WireFormed (st : KernelState) : Prop :=
  ∀ chan v, v ∈ queueOf st.boxes chan → (packValue v).isSome = true

theorem sendWire_wireFormed {st st' : KernelState} {pid chan : Nat}
    {v : Value} (hw : WireFormed st)
    (h : sendWire st pid chan v = some st') : WireFormed st' := by
  obtain ⟨hqueue, hpack⟩ := sendWire_queue h
  have hsend : sendMsg st pid chan v = some st' := by
    unfold sendWire at h
    cases hp : packValue v with
    | none => simp [hp] at h
    | some w =>
        simp only [hp, Option.bind_some] at h
        rwa [unpackValue_packValue hp] at h
  intro c x hx
  by_cases hc : c = chan
  · rw [hc, hqueue] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw chan x hx
    · exact hpack
  · rw [sendMsg_other_unchanged hc hsend] at hx
    exact hw c x hx

theorem recvMsg_wireFormed {st st' : KernelState} {pid chan : Nat}
    {v : Value} (hw : WireFormed st)
    (h : recvMsg st pid chan = some (v, st')) : WireFormed st' := by
  obtain ⟨rest, hold, hnew, hother, -⟩ := recvMsg_fifo h
  intro c x hx
  by_cases hc : c = chan
  · rw [hc, hnew] at hx
    exact hw chan x (by rw [hold]; exact List.mem_cons_of_mem v hx)
  · rw [hother c hc] at hx
    exact hw c x hx

theorem tick_wireFormed (quantum : Nat) {st : KernelState}
    (hw : WireFormed st) : WireFormed (tick quantum st) := by
  intro c x hx
  rw [tick_boxes] at hx
  exact hw c x hx

theorem spawn_wireFormed {parent child : Process}
    {st st' : KernelState} (hw : WireFormed st)
    (h : spawn parent child st = some st') : WireFormed st' := by
  intro c x hx
  rw [spawn_boxes h] at hx
  exact hw c x hx

/-- Total serialized size of all queued frames, at 9 bytes each.
    Meaningful as a byte bound for `WireFormed` states, where every
    queued value really does fit in one frame. -/
def totalWireBytes (boxes : Mailboxes) : Nat :=
  9 * totalQueued boxes

/-- The byte bound the count bound could not give: in a well-formed,
    wire-formed state within the channel-entry bound, all queued
    frames together serialize to at most
    `9 * maxChannels * capacity` bytes.  This bounds the proposed
    wire format only, not heap or whole-kernel memory. -/
theorem WellFormed.totalWireBytes_le {st : KernelState}
    (hwf : WellFormed st) (_hw : WireFormed st)
    (hboxes : st.boxes.length ≤ st.maxChannels) :
    totalWireBytes st.boxes ≤ 9 * st.maxChannels * st.capacity := by
  unfold totalWireBytes
  have h := hwf.totalQueued_le hboxes
  calc 9 * totalQueued st.boxes
      ≤ 9 * (st.maxChannels * st.capacity) :=
        Nat.mul_le_mul_left 9 h
    _ = 9 * st.maxChannels * st.capacity := (Nat.mul_assoc 9 _ _).symm

/-- Boundary values: the largest/smallest representable payloads
    pack, the first values outside do not. -/
example :
    (packValue (.nat (2 ^ 64 - 1))).isSome = true
      ∧ packValue (.nat (2 ^ 64)) = none
      ∧ (packValue (.int (-(2 ^ 63 : Int)))).isSome = true
      ∧ (packValue (.int (2 ^ 63 - 1))).isSome = true
      ∧ packValue (.int (2 ^ 63 : Int)) = none
      ∧ packValue (.int (-(2 ^ 63 : Int) - 1)) = none := by
  decide

/-- Wire gate end to end: an out-of-range send is rejected with the
    queue untouched (no successor state), an in-range send queues
    the exact value. -/
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let st : KernelState :=
      { ready := [sender], finished := [], trapped := [],
        boxes := [(7, [])] }
    (sendWire st 1 7 (.nat (2 ^ 64))).isNone = true
      ∧ ((sendWire st 1 7 (.int (-5))).map
          (fun st' => queueOf st'.boxes 7)) = some [.int (-5)] := by
  decide


/-! ## Wire frame byte layout (M3, fourth slice)

The previous slice fixed the frame shape and range but no byte
layout.  This slice fixes one: tag byte (0 nat / 1 int / 2 bool)
plus the payload as 8 little-endian bytes, signed payloads stored
as the two's-complement residue `i % 2^64`.  Bytes are modelled as
`Nat` values below 256 (not `UInt8`), so the bound is part of what
is proved rather than part of the type.

Proved: every encoded frame is exactly 9 bytes with each byte
below 256 (`encodeWire_length`, `encodeWire_mem_lt`); a valid frame
round-trips (`decodeWire_encodeWire`); decoding is canonical --
anything `decodeWire` accepts re-encodes to exactly the input bytes
and is valid (`encodeWire_decodeWire`), so there is no second,
malleable spelling of a frame; wrong length, unknown tag, a byte
at or above 256, and a bool payload other than 0/1 are rejected.

Not claimed: this is still the proposed serialization format of the
model.  No socket/file/device performs this encoding, `sendWire`
is still not the only IPC entry (trust-boundary integration awaits
human approval), and channel ids/metadata remain outside the
9-byte bound. -/

def bytesLE : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % 256) :: bytesLE k (n / 256)

def decodeLE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * decodeLE bs

theorem bytesLE_length (k n : Nat) : (bytesLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bytesLE, ih]

theorem bytesLE_mem_lt {k n b : Nat} (h : b ∈ bytesLE k n) : b < 256 := by
  induction k generalizing n with
  | zero => simp [bytesLE] at h
  | succ k ih =>
      simp only [bytesLE, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact ih h

theorem decodeLE_bytesLE (k n : Nat) :
    decodeLE (bytesLE k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => show (0 : Nat) = n % 256 ^ 0; omega
  | succ k ih =>
      have hpow : (256 : Nat) ^ (k + 1) = 256 * 256 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hr : n % 256 < 256 := Nat.mod_lt _ (by decide)
      have ht : (n / 256) % 256 ^ k < 256 ^ k :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hlt : n % 256 + 256 * ((n / 256) % 256 ^ k) < 256 * 256 ^ k := by
        omega
      have hdecomp : n = ((n / 256) / 256 ^ k) * (256 * 256 ^ k)
          + (n % 256 + 256 * ((n / 256) % 256 ^ k)) := by
        calc n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
          _ = 256 * (256 ^ k * ((n / 256) / 256 ^ k) + (n / 256) % 256 ^ k)
              + n % 256 := by rw [Nat.div_add_mod (n / 256) (256 ^ k)]
          _ = ((n / 256) / 256 ^ k) * (256 * 256 ^ k)
              + (n % 256 + 256 * ((n / 256) % 256 ^ k)) := by
              rw [Nat.mul_add]; ac_rfl
      simp only [bytesLE, decodeLE, ih, hpow]
      have hmod : n % (256 * 256 ^ k)
          = n % 256 + 256 * ((n / 256) % 256 ^ k) := by
        calc n % (256 * 256 ^ k)
            = (((n / 256) / 256 ^ k) * (256 * 256 ^ k)
                + (n % 256 + 256 * ((n / 256) % 256 ^ k))) % (256 * 256 ^ k) := by
              rw [← hdecomp]
          _ = n % 256 + 256 * ((n / 256) % 256 ^ k) :=
              Nat.mul_add_mod_of_lt hlt
      exact hmod.symm

theorem decodeLE_lt {bs : List Nat} (h : ∀ b ∈ bs, b < 256) :
    decodeLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decodeLE]
  | cons b bs ih =>
      have hb : b < 256 := h b (by simp)
      have hrest : decodeLE bs < 256 ^ bs.length :=
        ih (fun x hx => h x (List.mem_cons_of_mem b hx))
      simp only [decodeLE, List.length_cons]
      have hpow : (256 : Nat) ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

theorem bytesLE_decodeLE {bs : List Nat} (h : ∀ b ∈ bs, b < 256) :
    bytesLE bs.length (decodeLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have hb : b < 256 := h b (by simp)
      have hrest : bytesLE bs.length (decodeLE bs) = bs :=
        ih (fun x hx => h x (List.mem_cons_of_mem b hx))
      simp only [List.length_cons, decodeLE, bytesLE]
      have hmod : (b + 256 * decodeLE bs) % 256 = b := by omega
      have hdiv : (b + 256 * decodeLE bs) / 256 = decodeLE bs := by omega
      rw [hmod, hdiv, hrest]

/-- Byte layout: tag byte (0 nat / 1 int / 2 bool) followed by the
    payload as 8 little-endian bytes.  Signed payloads are stored as
    the two's-complement residue `i % 2^64`. -/
def encodeWire : WireValue → List Nat
  | .nat64 n => 0 :: bytesLE 8 n
  | .int64 i => 1 :: bytesLE 8 (i % (2 ^ 64 : Int)).toNat
  | .bool b => 2 :: bytesLE 8 (if b then 1 else 0)

/-- Decode a frame, rejecting anything that is not exactly one tag
    byte plus 8 payload bytes each below 256, an unknown tag, or a
    bool payload other than 0/1. -/
def decodeWire : List Nat → Option WireValue
  | tag :: payload =>
      if payload.length = 8 ∧ ∀ b ∈ payload, b < 256 then
        let p := decodeLE payload
        if tag = 0 then some (.nat64 p)
        else if tag = 1 then
          some (.int64 (if p < 2 ^ 63 then (p : Int) else (p : Int) - 2 ^ 64))
        else if tag = 2 then
          if p = 0 then some (.bool false)
          else if p = 1 then some (.bool true)
          else none
        else none
      else none
  | [] => none

theorem encodeWire_length (w : WireValue) :
    (encodeWire w).length = 9 := by
  cases w <;> simp [encodeWire, bytesLE_length]

theorem encodeWire_mem_lt {w : WireValue} {b : Nat}
    (h : b ∈ encodeWire w) : b < 256 := by
  cases w <;> simp only [encodeWire, List.mem_cons] at h <;>
    rcases h with rfl | h
  all_goals first | decide | exact bytesLE_mem_lt h

private theorem decodeLE_bytesLE8 {u : Nat} (hu : u < 2 ^ 64) :
    decodeLE (bytesLE 8 u) = u := by
  rw [decodeLE_bytesLE]
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [h256]
  exact Nat.mod_eq_of_lt hu

theorem decodeWire_encodeWire {w : WireValue} (h : w.valid) :
    decodeWire (encodeWire w) = some w := by
  cases w with
  | nat64 n =>
      have hcond : (bytesLE 8 n).length = 8
          ∧ ∀ b ∈ bytesLE 8 n, b < 256 :=
        ⟨bytesLE_length 8 n, fun _ hb => bytesLE_mem_lt hb⟩
      simp only [encodeWire, decodeWire]
      rw [ite_eq_left hcond]
      simp [decodeLE_bytesLE8 h]
  | int64 i =>
      obtain ⟨hlo, hhi⟩ := h
      have hcond : (bytesLE 8 (i % (2 ^ 64 : Int)).toNat).length = 8
          ∧ ∀ b ∈ bytesLE 8 (i % (2 ^ 64 : Int)).toNat, b < 256 :=
        ⟨bytesLE_length 8 _, fun _ hb => bytesLE_mem_lt hb⟩
      have hu : (i % (2 ^ 64 : Int)).toNat < 2 ^ 64 := by omega
      have hInt : (if (i % (2 ^ 64 : Int)).toNat < 2 ^ 63
            then ((i % (2 ^ 64 : Int)).toNat : Int)
            else ((i % (2 ^ 64 : Int)).toNat : Int) - 2 ^ 64) = i := by
        split <;> omega
      simp only [encodeWire, decodeWire]
      rw [ite_eq_left hcond]
      show some (WireValue.int64 (if decodeLE (bytesLE 8 (i % (2 ^ 64 : Int)).toNat)
            < 2 ^ 63
          then (decodeLE (bytesLE 8 (i % (2 ^ 64 : Int)).toNat) : Int)
          else (decodeLE (bytesLE 8 (i % (2 ^ 64 : Int)).toNat) : Int)
            - 2 ^ 64)) = some (WireValue.int64 i)
      rw [decodeLE_bytesLE8 hu, hInt]
  | bool b =>
      have hcond : (bytesLE 8 (if b then 1 else 0)).length = 8
          ∧ ∀ x ∈ bytesLE 8 (if b then 1 else 0), x < 256 :=
        ⟨bytesLE_length 8 _, fun _ hb => bytesLE_mem_lt hb⟩
      have h0 : decodeLE (bytesLE 8 0) = 0 :=
        decodeLE_bytesLE8 (by decide)
      have h1 : decodeLE (bytesLE 8 1) = 1 :=
        decodeLE_bytesLE8 (by decide)
      simp only [encodeWire, decodeWire]
      rw [ite_eq_left hcond]
      cases b <;> simp [h0, h1]

theorem encodeWire_decodeWire {bs : List Nat} {w : WireValue}
    (h : decodeWire bs = some w) : encodeWire w = bs ∧ w.valid := by
  cases bs with
  | nil => simp [decodeWire] at h
  | cons tag payload =>
      simp only [decodeWire] at h
      split at h
      · rename_i hcond
        obtain ⟨hlen, hbytes⟩ := hcond
        have hp : decodeLE payload < 2 ^ 64 := by
          have hlt := decodeLE_lt hbytes
          rw [hlen] at hlt
          have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
          rwa [h256] at hlt
        have hcanon : bytesLE 8 (decodeLE payload) = payload := by
          have := bytesLE_decodeLE hbytes
          rwa [hlen] at this
        split at h
        · rename_i htag
          injection h with h
          subst h; subst htag
          exact ⟨by simp [encodeWire, hcanon], hp⟩
        · split at h
          · rename_i htag
            injection h with h
            subst h; subst htag
            constructor
            · simp only [encodeWire]
              have hu : (((if decodeLE payload < 2 ^ 63
                    then (decodeLE payload : Int)
                    else (decodeLE payload : Int) - 2 ^ 64)
                  % (2 ^ 64 : Int)).toNat) = decodeLE payload := by
                split <;> omega
              rw [hu, hcanon]
            · show WireValue.valid _
              simp only [WireValue.valid]
              split <;> omega
          · split at h
            · rename_i htag
              split at h
              · rename_i hp0
                injection h with h
                subst h; subst htag
                refine ⟨?_, trivial⟩
                show 2 :: bytesLE 8 0 = 2 :: payload
                rw [← hp0, hcanon]
              · split at h
                · rename_i hp1
                  injection h with h
                  subst h; subst htag
                  refine ⟨?_, trivial⟩
                  show 2 :: bytesLE 8 1 = 2 :: payload
                  rw [← hp1, hcanon]
                · simp at h
            · simp at h
      · simp at h

theorem decodeWire_length_ne {bs : List Nat} (h : bs.length ≠ 9) :
    decodeWire bs = none := by
  cases bs with
  | nil => rfl
  | cons tag payload =>
      simp only [List.length_cons] at h
      simp only [decodeWire]
      split
      · rename_i hcond
        omega
      · rfl

example : decodeWire [3, 0, 0, 0, 0, 0, 0, 0, 0] = none := by decide
example : decodeWire [2, 2, 0, 0, 0, 0, 0, 0, 0] = none := by decide
example : decodeWire [0, 256, 0, 0, 0, 0, 0, 0, 0] = none := by decide
example : encodeWire (.int64 (-1)) = [1, 255, 255, 255, 255, 255, 255, 255, 255] := by
  decide
example : encodeWire (.nat64 258) = [0, 2, 1, 0, 0, 0, 0, 0, 0] := by decide

theorem encodeWire_length_frameBytes (w : WireValue) :
    (encodeWire w).length = w.frameBytes := by
  rw [encodeWire_length, WireValue.frameBytes_eq]

/-- End to end at the IPC boundary: a value that packs encodes to a
    frame that decodes back to the same frame, whose unpacked value
    is the original. -/
theorem decodeWire_encodeWire_pack {v : Value} {w : WireValue}
    (h : packValue v = some w) :
    decodeWire (encodeWire w) = some w ∧ unpackValue w = v :=
  ⟨decodeWire_encodeWire (packValue_some_valid h),
    unpackValue_packValue h⟩

/-! ## Capability revocation (M3)

Kernel-level revocation: remove every copy of one capability from
every ready process with the target pid.  This is a kernel state
transition (like `tick`), not a process syscall: the model still
has no operation by which a process grants, transfers, or revokes
another process's capability, and who may invoke revocation in a
real system (owner, parent, Proof Gate policy) is a trust-boundary
question left for human approval, not decided here.  Revocation
only ever removes authority: afterwards the target cannot exercise
the revoked capability (`revokeCap_sendMsg_none` /
`revokeCap_recvMsg_none`), no process gains a capability
(`revokeCap_caps_subset`), other processes are untouched, and
repeating the revocation is a no-op (`revokeCap_idempotent`).
Finished/trapped records carry no capabilities, so there is
nothing to revoke there; a capability already exercised (a queued
message) is not recalled. -/

/-- Remove every copy of `cap` from every ready process whose pid
    is `pid`.  Only `ready` changes, and within it only the
    `caps` field of target processes. -/
def revokeCap (st : KernelState) (pid : Nat) (cap : Cap) :
    KernelState :=
  { st with
    ready := st.ready.map fun p =>
      if p.pid = pid then
        { p with caps := p.caps.filter (fun c => c ≠ cap) }
      else p }

/-- Membership in the post-revocation ready queue, unfolded. -/
theorem mem_revokeCap_ready {st : KernelState} {pid : Nat}
    {cap : Cap} {q : Process} :
    q ∈ (revokeCap st pid cap).ready ↔
      ∃ p ∈ st.ready,
        q = if p.pid = pid then
              { p with caps := p.caps.filter (fun c => c ≠ cap) }
            else p := by
  simp only [revokeCap, List.mem_map]
  constructor <;> rintro ⟨p, hp, h⟩ <;> exact ⟨p, hp, h.symm⟩

/-- After revocation, no ready process with the target pid holds
    the revoked capability (all copies are removed, duplicates
    included). -/
theorem revokeCap_target_not_mem {st : KernelState} {pid : Nat}
    {cap : Cap} {q : Process}
    (hq : q ∈ (revokeCap st pid cap).ready) (hpid : q.pid = pid) :
    cap ∉ q.caps := by
  rw [mem_revokeCap_ready] at hq
  obtain ⟨p, -, rfl⟩ := hq
  by_cases hp : p.pid = pid
  · simp [hp]
  · simp [hp] at hpid

/-- Revocation never amplifies: every process afterwards comes
    from a process before with the same pid, code, env, stack and
    stack bound, and a capability subset of it. -/
theorem revokeCap_caps_subset {st : KernelState} {pid : Nat}
    {cap : Cap} {q : Process}
    (hq : q ∈ (revokeCap st pid cap).ready) :
    ∃ p ∈ st.ready, p.pid = q.pid ∧ CapSubset q.caps p.caps
      ∧ p.code = q.code ∧ p.env = q.env ∧ p.stack = q.stack
      ∧ p.maxStack = q.maxStack := by
  rw [mem_revokeCap_ready] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  by_cases hpid : p.pid = pid
  · refine ⟨p, hp, by simp [hpid], ?_, by simp [hpid],
      by simp [hpid], by simp [hpid], by simp [hpid]⟩
    intro c hc
    simp only [hpid, ↓reduceIte] at hc
    exact (List.mem_filter.mp hc).1
  · exact ⟨p, hp, by simp [hpid], by simp [hpid, CapSubset],
      by simp [hpid], by simp [hpid], by simp [hpid],
      by simp [hpid]⟩

/-- Processes other than the target are exactly unchanged. -/
theorem revokeCap_other_unchanged {st : KernelState} {pid : Nat}
    {cap : Cap} {q : Process}
    (hq : q ∈ (revokeCap st pid cap).ready) (hpid : q.pid ≠ pid) :
    q ∈ st.ready := by
  rw [mem_revokeCap_ready] at hq
  obtain ⟨p, hp, hq⟩ := hq
  by_cases hp' : p.pid = pid
  · simp only [hp', ↓reduceIte] at hq
    subst hq
    simp at hpid
  · simp only [hp', ↓reduceIte] at hq
    subst hq
    exact hp

/-- Revocation changes nothing but target caps: ready length,
    total process records, mailboxes, history and every kernel
    configuration bound are preserved. -/
theorem revokeCap_preserves {st : KernelState} {pid : Nat}
    {cap : Cap} :
    (revokeCap st pid cap).ready.length = st.ready.length
      ∧ totalProcesses (revokeCap st pid cap) = totalProcesses st
      ∧ (revokeCap st pid cap).boxes = st.boxes
      ∧ (revokeCap st pid cap).finished = st.finished
      ∧ (revokeCap st pid cap).trapped = st.trapped
      ∧ (revokeCap st pid cap).capacity = st.capacity
      ∧ (revokeCap st pid cap).maxChannels = st.maxChannels
      ∧ (revokeCap st pid cap).maxProcesses = st.maxProcesses
      ∧ (revokeCap st pid cap).maxCode = st.maxCode
      ∧ (revokeCap st pid cap).maxEnv = st.maxEnv
      ∧ (revokeCap st pid cap).maxStackLimit
        = st.maxStackLimit
      ∧ (revokeCap st pid cap).maxCaps = st.maxCaps := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [revokeCap]
  · simp [totalProcesses, revokeCap]

/-- Revoking twice is the same as revoking once. -/
theorem revokeCap_idempotent (st : KernelState) (pid : Nat)
    (cap : Cap) :
    revokeCap (revokeCap st pid cap) pid cap
      = revokeCap st pid cap := by
  cases st
  simp only [revokeCap, KernelState.mk.injEq, true_and]
  rw [List.map_map]
  refine ⟨?_, trivial⟩
  apply List.map_congr_left
  intro p _
  by_cases hp : p.pid = pid <;> simp [hp, List.filter_filter]

/-- Well-formedness is preserved: pids, stack bounds and queues
    are untouched. -/
theorem revokeCap_wellFormed {st : KernelState} {pid : Nat}
    {cap : Cap} (h : WellFormed st) :
    WellFormed (revokeCap st pid cap) := by
  obtain ⟨hnodup, hboxes, hstack, hcap⟩ := h
  refine ⟨?_, hboxes, ?_, hcap⟩
  · have : ((revokeCap st pid cap).ready.map Process.pid)
        = st.ready.map Process.pid := by
      simp only [revokeCap]
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      by_cases hp : p.pid = pid <;> simp [hp]
    rwa [this]
  · intro q hq
    obtain ⟨p, hp, -, -, -, -, hst, hms⟩ :=
      revokeCap_caps_subset hq
    rw [← hst, ← hms]
    exact hstack p hp

/-- Consequence: after `Cap.send chan` is revoked from `pid`,
    that pid can no longer send on `chan`, whatever the queue
    state.  Already-queued messages are not recalled. -/
theorem revokeCap_sendMsg_none (st : KernelState) (pid chan : Nat)
    (v : Value) :
    sendMsg (revokeCap st pid (Cap.send chan)) pid chan v
      = none := by
  unfold sendMsg
  cases hfind : findProcess (revokeCap st pid (Cap.send chan)).ready
      pid with
  | none => rfl
  | some p =>
      have hmem := (findProcess_some_mem hfind).1
      have hpid := (findProcess_some_mem hfind).2
      have hnot := revokeCap_target_not_mem hmem hpid
      simp [hnot]

/-- Consequence: after `Cap.recv chan` is revoked from `pid`,
    that pid can no longer receive on `chan`, even if messages
    are queued. -/
theorem revokeCap_recvMsg_none (st : KernelState) (pid chan : Nat) :
    recvMsg (revokeCap st pid (Cap.recv chan)) pid chan = none := by
  unfold recvMsg
  cases hfind : findProcess (revokeCap st pid (Cap.recv chan)).ready
      pid with
  | none => rfl
  | some p =>
      have hmem := (findProcess_some_mem hfind).1
      have hpid := (findProcess_some_mem hfind).2
      have hnot := revokeCap_target_not_mem hmem hpid
      simp [hnot]

/-- Revocation example: duplicate copies are all removed, the
    other process is untouched, and the revoked sender can no
    longer send. -/
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0, .emitLog, .send 0], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₂], finished := [], trapped := [],
        boxes := [] }
    (revokeCap st 1 (.send 0)).ready.map Process.caps
        = [[.emitLog], [.send 0]]
      ∧ sendMsg (revokeCap st 1 (.send 0)) 1 0 (.nat 7) = none
      ∧ (sendMsg st 1 0 (.nat 7)).isSome = true := by
  decide


/-! ## Capability grant (M3)

Kernel-level grant: a resident source process that actually holds
`cap` may copy it to a resident target process.  Authority is read
from the resident source record (`findProcess`), never from a
caller-supplied process value, so a fabricated source confers
nothing -- the same interface discipline as `spawn`/`sendMsg`
(Lane 3 round 3, §H).  Copy semantics: the source keeps its copy
(this model does not decide copy vs. move, nor who may invoke a
grant in a real system -- consent of source/target and Proof Gate
policy are trust-boundary questions for human approval).  What is
proved is the safety core: no capability is created ex nihilo
(`grantCap_no_creation`: every capability held afterwards was
held by some ready process before), a source that does not hold
the capability (or is not resident, or whose target is not
resident) grants nothing, non-target processes are untouched, and
all kernel configuration, boxes and history are preserved. -/

/-- Add `cap` to every ready process with pid `dst` that does not
    already hold it (no duplicate copies are introduced). -/
def addCap (ready : List Process) (dst : Nat) (cap : Cap) :
    List Process :=
  ready.map fun p =>
    if p.pid = dst ∧ cap ∉ p.caps then
      { p with caps := cap :: p.caps }
    else p

/-- Membership in the post-`addCap` ready queue, unfolded. -/
theorem mem_addCap {ready : List Process} {dst : Nat} {cap : Cap}
    {q : Process} :
    q ∈ addCap ready dst cap ↔
      ∃ p ∈ ready,
        q = if p.pid = dst ∧ cap ∉ p.caps then
              { p with caps := cap :: p.caps }
            else p := by
  simp only [addCap, List.mem_map]
  constructor <;> rintro ⟨p, hp, h⟩ <;> exact ⟨p, hp, h.symm⟩

/-- After `addCap`, every target process holds `cap`. -/
theorem addCap_target_mem {ready : List Process} {dst : Nat}
    {cap : Cap} {q : Process}
    (hq : q ∈ addCap ready dst cap) (hpid : q.pid = dst) :
    cap ∈ q.caps := by
  rw [mem_addCap] at hq
  obtain ⟨p, -, rfl⟩ := hq
  by_cases hp : p.pid = dst ∧ cap ∉ p.caps
  · simp [hp]
  · rw [ite_eq_right hp]
    rw [ite_eq_right hp] at hpid
    by_cases hcap : cap ∈ p.caps
    · exact hcap
    · exact absurd ⟨hpid, hcap⟩ hp

/-- `addCap` grows a process's capabilities by at most the granted
    one, and changes no other field. -/
theorem addCap_caps_subset_cons {ready : List Process} {dst : Nat}
    {cap : Cap} {q : Process}
    (hq : q ∈ addCap ready dst cap) :
    ∃ p ∈ ready, p.pid = q.pid ∧ CapSubset q.caps (cap :: p.caps)
      ∧ p.code = q.code ∧ p.env = q.env ∧ p.stack = q.stack
      ∧ p.maxStack = q.maxStack := by
  rw [mem_addCap] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  by_cases hcond : p.pid = dst ∧ cap ∉ p.caps
  · refine ⟨p, hp, by simp [hcond], ?_, by simp [hcond],
      by simp [hcond], by simp [hcond], by simp [hcond]⟩
    intro c hc
    rw [ite_eq_left hcond] at hc
    exact hc
  · refine ⟨p, hp, by simp [hcond], ?_, by simp [hcond],
      by simp [hcond], by simp [hcond], by simp [hcond]⟩
    intro c hc
    rw [ite_eq_right hcond] at hc
    exact List.mem_cons_of_mem cap hc

/-- Non-target processes are exactly unchanged by `addCap`. -/
theorem addCap_other_unchanged {ready : List Process} {dst : Nat}
    {cap : Cap} {q : Process}
    (hq : q ∈ addCap ready dst cap) (hpid : q.pid ≠ dst) :
    q ∈ ready := by
  rw [mem_addCap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  by_cases hcond : p.pid = dst ∧ cap ∉ p.caps
  · rw [ite_eq_left hcond] at hq
    subst hq
    exact (hpid hcond.1).elim
  · rw [ite_eq_right hcond] at hq
    subst hq
    exact hp

/-- Adding twice is the same as adding once (no duplicates). -/
theorem addCap_idempotent (ready : List Process) (dst : Nat)
    (cap : Cap) :
    addCap (addCap ready dst cap) dst cap = addCap ready dst cap := by
  unfold addCap
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hcond : p.pid = dst ∧ cap ∉ p.caps
  · simp [hcond]
  · simp [hcond]

/-- Grant `cap` from resident source `src` to resident target
    `dst`.  Succeeds only if the source record found in `ready`
    actually holds `cap`, the target is resident, and no target
    record would grow past the kernel-fixed `maxCaps` (a target
    already holding `cap` does not grow, so re-granting at the
    limit still succeeds and changes nothing).  The source
    keeps its copy.  Only the target's `caps` field changes. -/
def grantCap (st : KernelState) (src dst : Nat) (cap : Cap) :
    Option KernelState :=
  match findProcess st.ready src, findProcess st.ready dst with
  | some s, some _ =>
      if cap ∈ s.caps
          ∧ ∀ p ∈ st.ready, p.pid = dst →
            cap ∈ p.caps ∨ p.caps.length < st.maxCaps then
        some { st with ready := addCap st.ready dst cap }
      else none
  | _, _ => none

/-- A non-resident source grants nothing. -/
theorem grantCap_none_of_source_absent {st : KernelState}
    {src dst : Nat} {cap : Cap}
    (h : findProcess st.ready src = none) :
    grantCap st src dst cap = none := by
  unfold grantCap
  rw [h]

/-- A non-resident target receives nothing. -/
theorem grantCap_none_of_target_absent {st : KernelState}
    {src dst : Nat} {cap : Cap}
    (h : findProcess st.ready dst = none) :
    grantCap st src dst cap = none := by
  unfold grantCap
  cases hs : findProcess st.ready src with
  | none => rfl
  | some s => simp [h]

/-- A source that does not hold the capability cannot grant it:
    authority is never fabricated. -/
theorem grantCap_none_of_not_held {st : KernelState}
    {src dst : Nat} {cap : Cap} {s : Process}
    (hs : findProcess st.ready src = some s)
    (hnot : cap ∉ s.caps) :
    grantCap st src dst cap = none := by
  unfold grantCap
  rw [hs]
  cases findProcess st.ready dst with
  | none => rfl
  | some t => simp [hnot]

/-- A target already at the kernel-fixed `maxCaps` limit that
    does not hold `cap` receives nothing: repeated grants of
    distinct capabilities cannot grow a capability list without
    bound. -/
theorem grantCap_none_of_target_at_limit {st : KernelState}
    {src dst : Nat} {cap : Cap} {t : Process}
    (ht : findProcess st.ready dst = some t)
    (hnot : cap ∉ t.caps)
    (hlimit : st.maxCaps ≤ t.caps.length) :
    grantCap st src dst cap = none := by
  unfold grantCap
  cases hs : findProcess st.ready src with
  | none => rfl
  | some s =>
      simp only [ht]
      have hcond : ¬ (cap ∈ s.caps
          ∧ ∀ p ∈ st.ready, p.pid = dst →
            cap ∈ p.caps ∨ p.caps.length < st.maxCaps) := by
        rintro ⟨-, hall⟩
        rcases hall t (findProcess_some_mem ht).1
            (findProcess_some_mem ht).2 with hmem | hlt
        · exact hnot hmem
        · omega
      simp [hcond]

/-- Unfold a successful grant: source held the capability, target
    was resident, and the successor ready queue is `addCap`. -/
theorem grantCap_some {st st' : KernelState} {src dst : Nat}
    {cap : Cap} (h : grantCap st src dst cap = some st') :
    ∃ s ∈ st.ready, s.pid = src ∧ cap ∈ s.caps
      ∧ st'.ready = addCap st.ready dst cap
      ∧ st'.boxes = st.boxes ∧ st'.finished = st.finished
      ∧ st'.trapped = st.trapped
      ∧ st'.capacity = st.capacity
      ∧ st'.maxChannels = st.maxChannels
      ∧ st'.maxProcesses = st.maxProcesses
      ∧ st'.maxCode = st.maxCode ∧ st'.maxEnv = st.maxEnv
      ∧ st'.maxStackLimit = st.maxStackLimit
      ∧ st'.maxCaps = st.maxCaps
      ∧ ∀ p ∈ st.ready, p.pid = dst →
        cap ∈ p.caps ∨ p.caps.length < st.maxCaps := by
  unfold grantCap at h
  cases hs : findProcess st.ready src with
  | none => simp [hs] at h
  | some s =>
      cases hd : findProcess st.ready dst with
      | none => simp [hs, hd] at h
      | some t =>
          simp only [hs, hd] at h
          by_cases hcond : cap ∈ s.caps
              ∧ ∀ p ∈ st.ready, p.pid = dst →
                cap ∈ p.caps ∨ p.caps.length < st.maxCaps
          · rw [ite_eq_left hcond] at h
            injection h with h
            subst h
            exact ⟨s, (findProcess_some_mem hs).1,
              (findProcess_some_mem hs).2, hcond.1,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, hcond.2⟩
          · simp [hcond] at h

/-- After a successful grant, every target process holds `cap`. -/
theorem grantCap_target_mem {st st' : KernelState} {src dst : Nat}
    {cap : Cap} (h : grantCap st src dst cap = some st')
    {q : Process} (hq : q ∈ st'.ready) (hpid : q.pid = dst) :
    cap ∈ q.caps := by
  obtain ⟨-, -, -, -, hready, -⟩ := grantCap_some h
  rw [hready] at hq
  exact addCap_target_mem hq hpid

/-- No creation ex nihilo: every capability held by any ready
    process after a grant was already held by some ready process
    before it.  Grant redistributes existing authority only. -/
theorem grantCap_no_creation {st st' : KernelState} {src dst : Nat}
    {cap : Cap} (h : grantCap st src dst cap = some st')
    {q : Process} (hq : q ∈ st'.ready) {c : Cap}
    (hc : c ∈ q.caps) :
    ∃ p ∈ st.ready, c ∈ p.caps := by
  obtain ⟨s, hs_mem, -, hs_cap, hready, -⟩ := grantCap_some h
  rw [hready] at hq
  obtain ⟨p, hp, -, hsub, -⟩ := addCap_caps_subset_cons hq
  rcases List.mem_cons.mp (hsub c hc) with rfl | hc'
  · exact ⟨s, hs_mem, hs_cap⟩
  · exact ⟨p, hp, hc'⟩

/-- Grant changes nothing but target caps: ready length and total
    process records are preserved (the rest is in `grantCap_some`). -/
theorem grantCap_preserves {st st' : KernelState} {src dst : Nat}
    {cap : Cap} (h : grantCap st src dst cap = some st') :
    st'.ready.length = st.ready.length
      ∧ totalProcesses st' = totalProcesses st := by
  obtain ⟨-, -, -, -, hready, -, hfin, htrap, -⟩ := grantCap_some h
  constructor
  · rw [hready]; simp [addCap]
  · unfold totalProcesses
    rw [hready, hfin, htrap]
    simp [addCap]

/-- Well-formedness is preserved by grant: pids, stack bounds and
    queues are untouched. -/
theorem grantCap_wellFormed {st st' : KernelState} {src dst : Nat}
    {cap : Cap} (h : grantCap st src dst cap = some st')
    (hwf : WellFormed st) : WellFormed st' := by
  obtain ⟨-, -, -, -, hready, hboxes, -, -, hcapacity, -⟩ :=
    grantCap_some h
  obtain ⟨hnodup, hboxes_wf, hstack, hcap_wf⟩ := hwf
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpidmap : (st'.ready.map Process.pid)
        = st.ready.map Process.pid := by
      rw [hready]
      unfold addCap
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      by_cases hcond : p.pid = dst ∧ cap ∉ p.caps <;> simp [hcond]
    rwa [hpidmap]
  · rw [hboxes]; exact hboxes_wf
  · intro q hq
    rw [hready] at hq
    obtain ⟨p, hp, -, -, -, -, hst, hms⟩ :=
      addCap_caps_subset_cons hq
    rw [← hst, ← hms]
    exact hstack p hp
  · intro chan
    rw [hboxes, hcapacity]
    exact hcap_wf chan

/-! ## Capability-list bound invariant (M3)

`CapsBounded` is kept separate from `WellFormed` (same reason as
the channel-entry bound: the `WellFormed` interface other lanes
build on does not change).  Every operation preserves it: `tick`
keeps capability lists identical, `spawn` admits only children
within `maxCaps`, `sendMsg`/`recvMsg` do not touch `ready`,
`revokeCap` only filters, and `grantCap` refuses to grow a
target past the limit.  Together with a total process-record
bound this caps the total number of capability entries in the
kernel by `maxProcesses * maxCaps`.  This bounds entry *count*,
not bytes: a channel id inside one `Cap` is an unbounded `Nat`
in the model (the wire frame bounds message values, not
capability ids). -/

/-- Every ready process's capability list is within the
    kernel-fixed `maxCaps`. -/
def CapsBounded (st : KernelState) : Prop :=
  ∀ p ∈ st.ready, p.caps.length ≤ st.maxCaps

theorem tick_capsBounded {quantum : Nat} {st : KernelState}
    (h : CapsBounded st) : CapsBounded (tick quantum st) := by
  intro q hq
  obtain ⟨p, hp, -, hcap⟩ := tick_caps_preserved quantum st q hq
  rw [← hcap, (tick_spawnBounds quantum st).2.2.2.2]
  exact h p hp

theorem spawn_capsBounded {parent child : Process}
    {st st' : KernelState} (hbound : CapsBounded st)
    (h : spawn parent child st = some st') : CapsBounded st' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hchildcaps⟩ :=
    spawn_requires h
  intro q hq
  rw [(spawn_spawnBounds h).2.2.2.2]
  rcases spawn_no_amplify h q hq with hq' | ⟨rfl, -⟩
  · exact hbound q hq'
  · exact hchildcaps

theorem sendMsg_capsBounded {st st' : KernelState}
    {pid chan : Nat} {v : Value} (hbound : CapsBounded st)
    (h : sendMsg st pid chan v = some st') : CapsBounded st' := by
  unfold sendMsg at h
  cases hfind : findProcess st.ready pid with
  | none => simp [hfind] at h
  | some p =>
      simp only [hfind] at h
      split at h
      · injection h with h
        subst h
        exact hbound
      · simp at h

theorem recvMsg_capsBounded {st st' : KernelState}
    {pid chan : Nat} {v : Value} (hbound : CapsBounded st)
    (h : recvMsg st pid chan = some (v, st')) : CapsBounded st' := by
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
            exact hbound
      · simp at h

theorem revokeCap_capsBounded {st : KernelState} {pid : Nat}
    {cap : Cap} (hbound : CapsBounded st) :
    CapsBounded (revokeCap st pid cap) := by
  intro q hq
  rw [mem_revokeCap_ready] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  by_cases hpid : p.pid = pid
  · simp only [hpid, ↓reduceIte]
    exact Nat.le_trans
      (List.length_filter_le _ _) (hbound p hp)
  · simp only [hpid, ↓reduceIte]
    exact hbound p hp

theorem grantCap_capsBounded {st st' : KernelState}
    {src dst : Nat} {cap : Cap} (hbound : CapsBounded st)
    (h : grantCap st src dst cap = some st') : CapsBounded st' := by
  obtain ⟨-, -, -, -, hready, -, -, -, -, -, -, -, -, -,
    hmaxcaps, hgrow⟩ := grantCap_some h
  intro q hq
  rw [hready] at hq
  rw [hmaxcaps]
  rw [mem_addCap] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  by_cases hcond : p.pid = dst ∧ cap ∉ p.caps
  · rw [ite_eq_left hcond]
    simp only [List.length_cons]
    rcases hgrow p hp hcond.1 with hmem | hlt
    · exact absurd hmem hcond.2
    · omega
  · rw [ite_eq_right hcond]
    exact hbound p hp

/-- Total capability entries across the ready queue are bounded
    by ready count times `maxCaps`. -/
theorem CapsBounded.totalCaps_le {st : KernelState}
    (h : CapsBounded st) :
    (st.ready.map (fun p => p.caps.length)).sum
      ≤ st.ready.length * st.maxCaps := by
  have key : ∀ l : List Process,
      (∀ p ∈ l, p.caps.length ≤ st.maxCaps) →
      (l.map (fun p => p.caps.length)).sum
        ≤ l.length * st.maxCaps := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p rest ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hp := hl p (by simp)
        have hrest := ih (fun q hq => hl q (by simp [hq]))
        calc p.caps.length
              + (rest.map (fun p => p.caps.length)).sum
            ≤ st.maxCaps + rest.length * st.maxCaps :=
              Nat.add_le_add hp hrest
          _ = (rest.length + 1) * st.maxCaps := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact key st.ready h

/-- With the total process-record count also within its kernel
    bound, total capability entries are at most
    `maxProcesses * maxCaps`. -/
theorem CapsBounded.totalCaps_le_maxProcesses {st : KernelState}
    (h : CapsBounded st)
    (htotal : totalProcesses st ≤ st.maxProcesses) :
    (st.ready.map (fun p => p.caps.length)).sum
      ≤ st.maxProcesses * st.maxCaps := by
  refine Nat.le_trans h.totalCaps_le ?_
  apply Nat.mul_le_mul_right
  unfold totalProcesses at htotal
  omega

/-- Tight `maxCaps` bites: with `maxCaps = 1` a holder cannot
    grant a second distinct capability to a process already
    holding one, re-granting the held capability still succeeds
    (no growth), and a child importing two capabilities is
    refused at spawn. -/
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0, .send 1], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let parent : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [.spawn, .send 0, .send 1], maxStack := 4 }
    let child : Process :=
      { pid := 4, code := [], env := [], stack := [],
        caps := [.send 0, .send 1], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₂], finished := [], trapped := [],
        boxes := [], maxCaps := 1 }
    grantCap st 1 2 (.send 1) = none
      ∧ (grantCap st 1 2 (.send 0)).isSome = true
      ∧ spawn parent child
          { st with ready := [parent] } = none := by
  decide

/-- Grant example: a holder copies `send 0` to a process without
    it (which can then send), a capability the source does not
    hold cannot be granted, and an absent source grants nothing. -/
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₂], finished := [], trapped := [],
        boxes := [] }
    (grantCap st 1 2 (.send 0)).map
        (fun st' => st'.ready.map Process.caps)
        = some [[.send 0], [.send 0]]
      ∧ grantCap st 1 2 (.recv 0) = none
      ∧ grantCap st 9 2 (.send 0) = none
      ∧ (sendMsg st 2 0 (.nat 7)).isNone = true := by
  decide


/-! ## Kernel-wide lifetime instruction budget (M3)

`tick` bounds one quantum; nothing so far bounds the *total* number
of instructions the kernel executes over its lifetime (a suspended
process rotates back and runs again next round).  `runBudget` is the
additive wrapper: at most `ticks` ticks, each tick's quantum capped
by the remaining budget, stopping when the budget is exhausted.  It
does not change `tick`, the capability model, or any trust boundary;
per-process lifetime budgets (charging each pid separately, and what
happens to a process whose budget runs out mid-code) remain
undecided and unimplemented. -/

/-- Instructions the head process would execute in one tick of the
    given quantum (0 on an empty ready queue).  This is exactly the
    `used` count `tick` itself discards. -/
def tickUsed (quantum : Nat) (st : KernelState) : Nat :=
  match st.ready with
  | [] => 0
  | p :: _ =>
      (execPartial p.maxStack p.env quantum p.code p.stack).used

theorem tickUsed_le (quantum : Nat) (st : KernelState) :
    tickUsed quantum st ≤ quantum := by
  unfold tickUsed
  cases st.ready with
  | nil => exact Nat.zero_le _
  | cons p rest => exact execPartial_used_le _ _ _ _ _

/-- Run at most `ticks` ticks under a kernel-wide lifetime budget:
    each tick runs with quantum `min quantum budget`, the executed
    instruction count is charged against the budget, and execution
    stops (state unchanged) once the budget reaches 0.  Returns the
    final state and the total instructions executed. -/
def runBudget (quantum : Nat) : Nat → Nat → KernelState →
    KernelState × Nat
  | 0, _, st => (st, 0)
  | _ + 1, 0, st => (st, 0)
  | ticks + 1, budget + 1, st =>
      let q := min quantum (budget + 1)
      let u := tickUsed q st
      let r := runBudget quantum ticks (budget + 1 - u) (tick q st)
      (r.1, u + r.2)

/-- The lifetime budget is a hard bound: total executed instructions
    never exceed it, whatever the quantum and tick count. -/
theorem runBudget_spent_le_budget (quantum : Nat) :
    ∀ (ticks budget : Nat) (st : KernelState),
    (runBudget quantum ticks budget st).2 ≤ budget := by
  intro ticks
  induction ticks with
  | zero => intro budget st; exact Nat.zero_le _
  | succ ticks ih =>
      intro budget st
      cases budget with
      | zero => exact Nat.zero_le _
      | succ budget =>
          simp only [runBudget]
          have hu : tickUsed (min quantum (budget + 1)) st
              ≤ budget + 1 :=
            Nat.le_trans (tickUsed_le _ _) (Nat.min_le_right _ _)
          have h := ih (budget + 1
            - tickUsed (min quantum (budget + 1)) st)
            (tick (min quantum (budget + 1)) st)
          omega

/-- The tick/quantum bound also still applies: total executed
    instructions are at most `ticks * quantum`. -/
theorem runBudget_spent_le_ticks_mul (quantum : Nat) :
    ∀ (ticks budget : Nat) (st : KernelState),
    (runBudget quantum ticks budget st).2 ≤ ticks * quantum := by
  intro ticks
  induction ticks with
  | zero => intro budget st; exact Nat.zero_le _
  | succ ticks ih =>
      intro budget st
      cases budget with
      | zero => exact Nat.zero_le _
      | succ budget =>
          simp only [runBudget]
          have hu : tickUsed (min quantum (budget + 1)) st
              ≤ quantum :=
            Nat.le_trans (tickUsed_le _ _) (Nat.min_le_left _ _)
          have h := ih (budget + 1
            - tickUsed (min quantum (budget + 1)) st)
            (tick (min quantum (budget + 1)) st)
          have hmul : (ticks + 1) * quantum
              = ticks * quantum + quantum := by
            rw [Nat.add_mul, Nat.one_mul]
          omega

/-- A budget that covers every quantum is no restriction at all:
    the resulting state is exactly `runTicks`'s.  So `runBudget`
    only ever *stops earlier* than plain scheduling; it never
    changes what a tick does.  (`quantum ≥ 1` is needed: at
    quantum 0 a zero budget stops `runBudget` while `runTicks`
    still rotates.) -/
theorem runBudget_state_eq_runTicks {quantum : Nat}
    (hquantum : 1 ≤ quantum) :
    ∀ (ticks budget : Nat) (st : KernelState),
    ticks * quantum ≤ budget →
    (runBudget quantum ticks budget st).1
      = runTicks quantum ticks st := by
  intro ticks
  induction ticks with
  | zero => intro budget st _; rfl
  | succ ticks ih =>
      intro budget st hbudget
      cases budget with
      | zero =>
          have hmul : (ticks + 1) * quantum
              = ticks * quantum + quantum := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      | succ budget =>
          have hq : min quantum (budget + 1) = quantum := by
            apply Nat.min_eq_left
            have hmul : (ticks + 1) * quantum
                = ticks * quantum + quantum := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          have hu : tickUsed quantum st ≤ quantum :=
            tickUsed_le _ _
          have hrem : ticks * quantum
              ≤ budget + 1 - tickUsed quantum st := by
            have hmul : (ticks + 1) * quantum
                = ticks * quantum + quantum := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          simp only [runBudget, hq]
          exact ih _ _ hrem

/-- Zero budget means no tick runs at all (in particular no
    zero-quantum rotation). -/
theorem runBudget_zero_budget (quantum ticks : Nat)
    (st : KernelState) :
    runBudget quantum ticks 0 st = (st, 0) := by
  cases ticks <;> rfl

theorem runBudget_wellFormed (quantum : Nat) :
    ∀ (ticks budget : Nat) {st : KernelState},
    WellFormed st → WellFormed (runBudget quantum ticks budget st).1 := by
  intro ticks
  induction ticks with
  | zero => intro budget st h; exact h
  | succ ticks ih =>
      intro budget st h
      cases budget with
      | zero => exact h
      | succ budget =>
          simp only [runBudget]
          exact ih _ (tick_wellFormed h)

theorem runBudget_capsBounded (quantum : Nat) :
    ∀ (ticks budget : Nat) {st : KernelState},
    CapsBounded st →
    CapsBounded (runBudget quantum ticks budget st).1 := by
  intro ticks
  induction ticks with
  | zero => intro budget st h; exact h
  | succ ticks ih =>
      intro budget st h
      cases budget with
      | zero => exact h
      | succ budget =>
          simp only [runBudget]
          exact ih _ (tick_capsBounded h)

/-- The budget bites: quantum 100 and 5 ticks available, but a
    lifetime budget of 3 executes exactly 3 instructions and stops
    with 7 of 10 instructions remaining; a budget of 0 runs no tick
    at all. -/
example :
    let p : Process :=
      { pid := 1, code := List.replicate 10 (.pushNat 0), env := [],
        stack := [], caps := [], maxStack := 16 }
    let st : KernelState :=
      { ready := [p], finished := [], trapped := [], boxes := [] }
    (runBudget 100 5 3 st).2 = 3
      ∧ ((runBudget 100 5 3 st).1.ready.map
          (fun q => q.code.length)) = [7]
      ∧ runBudget 100 5 0 st = (st, 0) := by
  refine ⟨?_, ?_, runBudget_zero_budget 100 5 _⟩ <;> decide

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

/-! ## Public layer: Ren-approved decisions (thread 11, seq 63)

Five trust-boundary decisions were approved by Ren on 2026-12-12
(thread 11 seq 63), after discussion with kokuren-dot (seq 59) and
kokuren-duet (seq 61).  This section implements the kernel-side
parts additively; the lower transitions above are unchanged.

1. Capability/language integration: before any effect types, fix
   how language-level operations name authority.  Authority is
   never a value a program can fabricate: the public API names an
   `Effect` and its required capability, and the kernel looks the
   capability up in the resident process record (`holdsEffect`).
2. `sendWire` is the only *new public* IPC send.  The raw
   `sendMsg` lower layer still exists in the model and is still
   reachable by name, so this file does **not** claim it is the
   only entry overall; that claim waits for the reachability
   audit and migration of existing callers.  Rejection reasons
   exposed to the sender are only those determined by the
   sender's own input (`sendWireInputReject`, currently only
   out-of-range values); every other failure -- shared-state
   failures (queue full, channel limit) and, in this slice,
   a missing capability too -- returns plain `none` with no
   reason, so a sender cannot probe other processes' state
   through error detail.  Exposing a missing-capability reason
   (the sender's own record, seq 61) is left open, not claimed.
3. Delegation is a separate bit (`Cap.delegate`), off by
   default: `grantDelegated` requires the source to hold both
   the capability and its delegation right, and copies only the
   capability, so re-delegation is not inherited.  Revocation
   through the public layer is holder-scoped
   (`revokeHeldCap`): it removes the capability from the named
   holder only; derivation-chain revocation is a separate
   specification and proof, not claimed here.  Recipient consent
   is deferred, as approved.
4. Pid uniqueness across ready/finished/trapped is part of the
   boot/restore invariant (`BootWellFormed`), checked once by
   `checkBoot` at admission; operations preserve `WellFormed`
   as already proved, and no per-tick full scan is introduced.
5. No loop-count cap: fuel is the single resource knob (the
   loop VM and its fuel accounting live in `AxiomVM.Loop` /
   `AxiomVM.Diagnose`; adding the failing loop's position to
   the fuel report remains open there, not in this file). -/

/-- Effects the public API can name.  Each effect has exactly one
    required capability; a program names the effect, never the
    capability value. -/
inductive Effect where
  | send (chan : Nat)
  | recv (chan : Nat)
  | spawn
  | emitLog
deriving DecidableEq, Repr

/-- The capability an effect requires. -/
def Effect.requiredCap : Effect → Cap
  | .send chan => .send chan
  | .recv chan => .recv chan
  | .spawn => .spawn
  | .emitLog => .emitLog

/-- Kernel-side authority lookup: `pid` may perform `effect` iff
    the resident record found in `ready` holds the required
    capability.  The caller supplies only a pid and an effect
    name; there is no capability value to forge. -/
def holdsEffect (st : KernelState) (pid : Nat) (effect : Effect) :
    Prop :=
  ∃ p ∈ st.ready, p.pid = pid ∧ effect.requiredCap ∈ p.caps

/-- A successful public wire send implies the sender held the
    send effect, by kernel lookup. -/
theorem sendWire_holdsEffect {st st' : KernelState}
    {pid chan : Nat} {v : Value}
    (h : sendWire st pid chan v = some st') :
    holdsEffect st pid (.send chan) := by
  have hsend : sendMsg st pid chan v = some st' := by
    unfold sendWire at h
    cases hp : packValue v with
    | none => simp [hp] at h
    | some w =>
        simp only [hp, Option.bind_some] at h
        rwa [unpackValue_packValue hp] at h
  obtain ⟨p, hp, hpid, hcap⟩ := sendMsg_requires_cap hsend
  exact ⟨p, hp, hpid, hcap⟩

/-- Sender-input rejection reasons for the public wire send.
    Only facts about the sender's own value are exposed. -/
inductive SendReject where
  | outOfRange
deriving DecidableEq, Repr

/-- The rejection reason determined by the value alone, if any.
    Shared-state failures deliberately have no constructor here. -/
def sendWireInputReject (v : Value) : Option SendReject :=
  if packValue v = none then some .outOfRange else none

theorem sendWireInputReject_some_iff {v : Value} :
    sendWireInputReject v = some .outOfRange
      ↔ packValue v = none := by
  unfold sendWireInputReject
  by_cases h : packValue v = none <;> simp [h]

/-- An input-rejected value is rejected by `sendWire` in every
    state: the reason really is a function of the input alone. -/
theorem sendWire_none_of_inputReject {st : KernelState}
    {pid chan : Nat} {v : Value}
    (h : sendWireInputReject v = some .outOfRange) :
    sendWire st pid chan v = none :=
  sendWire_rejects_out_of_range
    (sendWireInputReject_some_iff.mp h)

/-- Grant through the public layer: the source must hold both
    the capability and its separate delegation right.  Only the
    capability is copied; the delegation right stays with the
    source, so the recipient cannot re-delegate by default. -/
def grantDelegated (st : KernelState) (src dst : Nat) (cap : Cap) :
    Option KernelState :=
  match findProcess st.ready src with
  | some s =>
      if cap ∈ s.caps ∧ Cap.delegate cap ∈ s.caps then
        grantCap st src dst cap
      else none
  | none => none

/-- Holding the use right alone is not enough to grant: without
    the delegation bit the public grant refuses. -/
theorem grantDelegated_none_of_no_delegation
    {st : KernelState} {src dst : Nat} {cap : Cap} {s : Process}
    (hs : findProcess st.ready src = some s)
    (hnot : Cap.delegate cap ∉ s.caps) :
    grantDelegated st src dst cap = none := by
  unfold grantDelegated
  rw [hs]
  simp [hnot]

/-- A non-resident source grants nothing through the public
    layer either. -/
theorem grantDelegated_none_of_source_absent
    {st : KernelState} {src dst : Nat} {cap : Cap}
    (h : findProcess st.ready src = none) :
    grantDelegated st src dst cap = none := by
  unfold grantDelegated
  rw [h]

/-- A successful public grant means the source held both the
    capability and its delegation right, and the transition is
    exactly the underlying `grantCap`. -/
theorem grantDelegated_some {st st' : KernelState}
    {src dst : Nat} {cap : Cap}
    (h : grantDelegated st src dst cap = some st') :
    ∃ s ∈ st.ready, s.pid = src ∧ cap ∈ s.caps
      ∧ Cap.delegate cap ∈ s.caps
      ∧ grantCap st src dst cap = some st' := by
  unfold grantDelegated at h
  cases hs : findProcess st.ready src with
  | none => simp [hs] at h
  | some s =>
      simp only [hs] at h
      by_cases hcond : cap ∈ s.caps ∧ Cap.delegate cap ∈ s.caps
      · rw [ite_eq_left hcond] at h
        exact ⟨s, (findProcess_some_mem hs).1,
          (findProcess_some_mem hs).2, hcond.1, hcond.2, h⟩
      · simp [hcond] at h

/-- The recipient of a public grant holds the capability
    afterwards (inherited from `grantCap_target_mem`). -/
theorem grantDelegated_target_mem {st st' : KernelState}
    {src dst : Nat} {cap : Cap}
    (h : grantDelegated st src dst cap = some st')
    {q : Process} (hq : q ∈ st'.ready) (hpid : q.pid = dst) :
    cap ∈ q.caps := by
  obtain ⟨-, -, -, -, -, hgrant⟩ := grantDelegated_some h
  exact grantCap_target_mem hgrant hq hpid

/-- Public revocation is holder-scoped by construction: it is
    `revokeCap` under its approved name.  It removes the
    capability from the named holder's record(s) only; copies
    already granted to other holders are untouched, and
    derivation-chain revocation is not claimed. -/
def revokeHeldCap (st : KernelState) (pid : Nat) (cap : Cap) :
    KernelState :=
  revokeCap st pid cap

theorem revokeHeldCap_target_not_mem {st : KernelState}
    {pid : Nat} {cap : Cap} {q : Process}
    (hq : q ∈ (revokeHeldCap st pid cap).ready)
    (hpid : q.pid = pid) :
    cap ∉ q.caps :=
  revokeCap_target_not_mem hq hpid

theorem revokeHeldCap_other_unchanged {st : KernelState}
    {pid : Nat} {cap : Cap} {q : Process}
    (hq : q ∈ (revokeHeldCap st pid cap).ready)
    (hpid : q.pid ≠ pid) :
    q ∈ st.ready :=
  revokeCap_other_unchanged hq hpid

/-- Public calls.  Note there is deliberately no raw-send
    constructor: the only IPC send the public layer exposes is
    the wire-gated one.  (The lower `sendMsg` still exists in
    the model; see the section header for the audit caveat.) -/
inductive PublicCall where
  | sendWire (pid chan : Nat) (v : Value)
  | recv (pid chan : Nat)
  | grant (src dst : Nat) (cap : Cap)
  | revoke (pid : Nat) (cap : Cap)
deriving DecidableEq, Repr

/-- Dispatch a public call.  Receive returns only the successor
    state here; delivering the value to the caller is the host
    boundary's concern, outside this model. -/
def dispatch (st : KernelState) : PublicCall → Option KernelState
  | .sendWire pid chan v => sendWire st pid chan v
  | .recv pid chan => (recvMsg st pid chan).map Prod.snd
  | .grant src dst cap => grantDelegated st src dst cap
  | .revoke pid cap => some (revokeHeldCap st pid cap)

/-- A successful public send queues a packable value and
    preserves wire-formedness. -/
theorem dispatch_sendWire_wireFormed {st st' : KernelState}
    {pid chan : Nat} {v : Value} (hw : WireFormed st)
    (h : dispatch st (.sendWire pid chan v) = some st') :
    WireFormed st' ∧ (packValue v).isSome = true :=
  ⟨sendWire_wireFormed hw h, (sendWire_queue h).2⟩

/-- A successful public grant required the delegation bit. -/
theorem dispatch_grant_delegation {st st' : KernelState}
    {src dst : Nat} {cap : Cap}
    (h : dispatch st (.grant src dst cap) = some st') :
    ∃ s ∈ st.ready, s.pid = src ∧ Cap.delegate cap ∈ s.caps := by
  obtain ⟨s, hs, hpid, -, hdel, -⟩ := grantDelegated_some h
  exact ⟨s, hs, hpid, hdel⟩

/-- Grant and revoke do not touch mailboxes, so they preserve
    wire-formedness (the gap noted in seq 61 for the
    `sendWire`-only public layer). -/
theorem grantDelegated_wireFormed {st st' : KernelState}
    {src dst : Nat} {cap : Cap} (hw : WireFormed st)
    (h : grantDelegated st src dst cap = some st') :
    WireFormed st' := by
  obtain ⟨-, -, -, -, -, hgrant⟩ := grantDelegated_some h
  obtain ⟨-, -, -, -, -, hboxes, -⟩ := grantCap_some hgrant
  intro c x hx
  rw [hboxes] at hx
  exact hw c x hx

theorem revokeHeldCap_wireFormed {st : KernelState}
    {pid : Nat} {cap : Cap} (hw : WireFormed st) :
    WireFormed (revokeHeldCap st pid cap) := by
  intro c x hx
  have hboxes : (revokeHeldCap st pid cap).boxes = st.boxes := rfl
  rw [hboxes] at hx
  exact hw c x hx

/-- Every public call preserves wire-formedness: a state that
    starts wire-formed and is driven only through `dispatch`
    keeps every queued value packable, so the
    `9 * maxChannels * capacity` byte bound keeps applying.
    This is a statement about the public layer only; the raw
    lower-layer `sendMsg` remains reachable by name in the
    model (audit caveat in the section header). -/
theorem dispatch_wireFormed {st st' : KernelState}
    {call : PublicCall} (hw : WireFormed st)
    (h : dispatch st call = some st') : WireFormed st' := by
  cases call with
  | sendWire pid chan v => exact sendWire_wireFormed hw h
  | recv pid chan =>
      simp only [dispatch, Option.map_eq_some_iff] at h
      obtain ⟨⟨v, st''⟩, hrecv, hst⟩ := h
      simp only at hst
      subst hst
      exact recvMsg_wireFormed hw hrecv
  | grant src dst cap => exact grantDelegated_wireFormed hw h
  | revoke pid cap =>
      simp only [dispatch, Option.some.injEq] at h
      subst h
      exact revokeHeldCap_wireFormed hw

/-- Ready pids do not collide with finished/trapped history:
    the cross-list uniqueness `WellFormed` alone does not state
    (Lane 3 round 5, `spec/ANTITHESIS.md` §J). -/
def PidDisjoint (st : KernelState) : Prop :=
  ∀ p ∈ st.ready,
    p.pid ∉ st.finished.map Prod.fst
      ∧ p.pid ∉ st.trapped.map Prod.fst

/-- The boot/restore invariant: well-formedness, cross-list pid
    uniqueness, and the capability-list bound, established once
    at admission.  Operations preserve `WellFormed` and
    `CapsBounded` (proved above); `spawn` additionally keeps new
    pids fresh against history, so admission is the only place
    the full invariant must be established. -/
def BootWellFormed (st : KernelState) : Prop :=
  WellFormed st ∧ PidDisjoint st ∧ CapsBounded st

/-- Decidable boot/restore admission check over the finite
    parts of `BootWellFormed` (the queue bound is checked per
    channel entry; with unique entries that covers every
    channel). -/
def checkBoot (st : KernelState) : Bool :=
  decide ((st.ready.map Process.pid).Nodup
    ∧ (st.boxes.map Prod.fst).Nodup
    ∧ (∀ p ∈ st.ready, p.stack.length ≤ p.maxStack)
    ∧ (∀ e ∈ st.boxes, e.2.length ≤ st.capacity)
    ∧ (∀ p ∈ st.ready,
        p.pid ∉ st.finished.map Prod.fst
          ∧ p.pid ∉ st.trapped.map Prod.fst)
    ∧ (∀ p ∈ st.ready, p.caps.length ≤ st.maxCaps))

/-- Admission is sound: a state passing `checkBoot` satisfies
    the full boot invariant, including the per-channel queue
    bound for channels with no entry (empty queue). -/
theorem checkBoot_sound {st : KernelState}
    (h : checkBoot st = true) : BootWellFormed st := by
  unfold checkBoot at h
  obtain ⟨hnodup, hboxes, hstack, hentry, hdisjoint, hbound⟩ :=
    of_decide_eq_true h
  refine ⟨⟨hnodup, hboxes, hstack, ?_⟩, hdisjoint, hbound⟩
  intro chan
  by_cases hmem : chan ∈ st.boxes.map Prod.fst
  · obtain ⟨⟨c, q⟩, hq, hc⟩ := List.mem_map.mp hmem
    simp only at hc
    subst hc
    rw [queueOf_eq_of_mem hboxes hq]
    exact hentry (c, q) hq
  · rw [queueOf_eq_nil_of_not_mem hmem]
    exact Nat.zero_le _

/-- Admit a state at boot/restore, or refuse it.  The admitted
    state is the state itself; admission adds no authority. -/
def admitBoot (st : KernelState) : Option KernelState :=
  if checkBoot st = true then some st else none

theorem admitBoot_some {st st' : KernelState}
    (h : admitBoot st = some st') :
    st' = st ∧ BootWellFormed st' := by
  unfold admitBoot at h
  by_cases hc : checkBoot st = true
  · rw [ite_eq_left hc] at h
    injection h with h
    subst h
    exact ⟨rfl, checkBoot_sound hc⟩
  · rw [ite_eq_right hc] at h
    simp at h

/-- The empty kernel state is admitted. -/
example :
    let st : KernelState :=
      { ready := [], finished := [], trapped := [], boxes := [] }
    admitBoot st = some st := by
  rfl

/-- A state with a pid both ready and finished is refused at
    admission, closing the §J overlap at the boundary instead
    of scanning every tick. -/
example :
    let p : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p], finished := [(1, [])], trapped := [],
        boxes := [] }
    admitBoot st = none := by
  rfl

/-- Delegation bit example: holding `send 0` alone cannot grant
    it through the public layer; holding `delegate (send 0)` as
    well can, and the recipient receives `send 0` without the
    delegation right, so it cannot re-grant. -/
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.send 0, .delegate (.send 0)], maxStack := 4 }
    let p₃ : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₂, p₃], finished := [], trapped := [],
        boxes := [] }
    grantDelegated st 1 3 (.send 0) = none
      ∧ (grantDelegated st 2 3 (.send 0)).map
          (fun st' => st'.ready.map Process.caps)
        = some [[.send 0], [.send 0, .delegate (.send 0)],
            [.send 0]] := by
  decide

end AxiomVM.Kernel
