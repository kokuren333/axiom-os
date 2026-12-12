import AxiomProofs.KernelSlices
import AxiomVM.TickCounted

/-!
# Quantum split independence lifted to `tick` (lane 5)

Research (27) (`spec/RESEARCH.md`, kokuren-clone, reply to thread 11
seq 45) states the next step after `execQuanta_eq`: with no external
operation between ticks, each process's final stack, trap reason and
executed count should not depend on how the scheduler split its run
into quanta, and the scheduler only changes the order of completions.
It left the Lean proof open.  This file proves it for the kernel's
`tick`, with a possibly different quantum at every tick, without
changing any definition.

* `runQuanta ks st`: run one tick per entry of `ks`, the `i`-th tick
  with quantum `ks[i]`.  `runTicks q n = runQuanta (replicate n q)`.
* `traced_runQuanta`: every process in the ready queue is either an
  initial process or a suspension of one (same pid, env, caps, stack
  bound; code and stack are what `execPartial` reaches from the
  initial process at some fuel); every new `finished` / `trapped`
  record is what `execPartial` reaches from the initial process with
  that pid at some fuel.
* `execPartial_done_add` / `execPartial_trapped_add`: once finished or
  trapped at fuel `n`, the same result (stack or trap, and executed
  count) at every fuel above `n`.
* `schedule_independent`: from a state whose ready pids are distinct
  and whose `finished` / `trapped` lists are empty, any two quantum
  sequences agree on every pid: equal final stacks, equal trap
  reasons, and never finished under one and trapped under the other.
* `finished_exec`: a finished stack is the stack `exec` computes for
  that process at some fuel.
* `PidsFresh`: ready pids distinct and disjoint from the pids of
  `finished` / `trapped` (what `spawn` checks for one child).
  Preserved by `tick`, `runQuanta`, `spawn`, `sendMsg`, `sendWire`,
  `recvMsg`, `revokeCap` and `grantCap`.
* `schedule_independent_fresh` / `finished_exec_fresh`: the two
  results above from any `PidsFresh` state, for every pid in its
  ready queue.  `schedule_outside_ready`: for a pid outside the
  ready queue, its `finished` / `trapped` records after any run are
  exactly the earlier ones.
* `runBudget_eq_runQuanta`: a budget-capped run (`runBudget`) is
  `runQuanta` of some quantum sequence, so it is covered too.

Not covered: send / recv / spawn / grant / revoke between ticks
(they preserve `PidsFresh`, so the agreement restarts from the state
after each of them, but a message changes what the receiver computes) (they
are the interference that research (27) separates out), the order of
`finished`, and wall-clock time.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- One tick per entry, with that entry as the quantum. -/
def runQuanta : List Nat → KernelState → KernelState
  | [], st => st
  | k :: ks, st => runQuanta ks (tick k st)

theorem runTicks_eq_runQuanta (quantum : Nat) :
    ∀ (n : Nat) (st : KernelState),
      runTicks quantum n st = runQuanta (List.replicate n quantum) st
  | 0, _ => rfl
  | n + 1, st => by
      simp only [runTicks, List.replicate_succ, runQuanta]
      exact runTicks_eq_runQuanta quantum n _

theorem Partial.addUsed_zero (p : Partial) : p.addUsed 0 = p := by
  cases p <;> rfl

/-- `q` is the initial process `p` or a suspension of it. -/
def Descends (p q : Process) : Prop :=
  q.pid = p.pid ∧ q.env = p.env ∧ q.caps = p.caps ∧ q.maxStack = p.maxStack ∧
    (q = p ∨ ∃ n u, execPartial p.maxStack p.env n p.code p.stack = .suspended q.code q.stack u)

/-- Running a descendant for `k` more is running the ancestor for some
    larger fuel, up to the executed count. -/
theorem Descends.step {p q : Process} (h : Descends p q) (k : Nat) :
    ∃ n u, execPartial p.maxStack p.env n p.code p.stack =
      (execPartial q.maxStack q.env k q.code q.stack).addUsed u := by
  obtain ⟨-, henv, -, hms, hq⟩ := h
  rcases hq with rfl | ⟨n, u, hn⟩
  · exact ⟨k, 0, (Partial.addUsed_zero _).symm⟩
  · refine ⟨n + k, u, ?_⟩
    rw [execPartial_add, hn, henv, hms]
    rfl

/-- What a run from the initial state can have produced. -/
def Traced (st0 st : KernelState) : Prop :=
  (∀ q ∈ st.ready, ∃ p ∈ st0.ready, Descends p q) ∧
  (∀ x ∈ st.finished, x ∈ st0.finished ∨
    ∃ p ∈ st0.ready, p.pid = x.1 ∧ ∃ n u,
      execPartial p.maxStack p.env n p.code p.stack = .done x.2 u) ∧
  (∀ x ∈ st.trapped, x ∈ st0.trapped ∨
    ∃ p ∈ st0.ready, p.pid = x.1 ∧ ∃ n u,
      execPartial p.maxStack p.env n p.code p.stack = .trapped x.2 u)

theorem traced_refl (st0 : KernelState) : Traced st0 st0 :=
  ⟨fun q hq => ⟨q, hq, rfl, rfl, rfl, rfl, Or.inl rfl⟩,
   fun _ hx => Or.inl hx, fun _ hx => Or.inl hx⟩

theorem traced_tick {st0 st : KernelState} (h : Traced st0 st) (k : Nat) :
    Traced st0 (tick k st) := by
  obtain ⟨hr, hf, ht⟩ := h
  unfold tick
  cases hready : st.ready with
  | nil => exact ⟨hr, hf, ht⟩
  | cons q rest =>
      rw [hready] at hr
      obtain ⟨p, hp, hd⟩ := hr q (by simp)
      obtain ⟨n, u, hn⟩ := hd.step k
      obtain ⟨hpid, henv, hcaps, hms, -⟩ := hd
      have hrest : ∀ q' ∈ rest, ∃ p ∈ st0.ready, Descends p q' :=
        fun q' hq' => hr q' (by simp [hq'])
      cases hx : execPartial q.maxStack q.env k q.code q.stack with
      | done s u' =>
          simp only [hx]
          refine ⟨hrest, ?_, ht⟩
          intro x hxm
          simp only [List.mem_cons] at hxm
          rcases hxm with rfl | hxm
          · refine Or.inr ⟨p, hp, hpid.symm, n, u' + u, ?_⟩
            rw [hn, hx]; rfl
          · exact hf x hxm
      | trapped t u' =>
          simp only [hx]
          refine ⟨hrest, hf, ?_⟩
          intro x hxm
          simp only [List.mem_cons] at hxm
          rcases hxm with rfl | hxm
          · refine Or.inr ⟨p, hp, hpid.symm, n, u' + u, ?_⟩
            rw [hn, hx]; rfl
          · exact ht x hxm
      | suspended code s u' =>
          simp only [hx]
          refine ⟨?_, hf, ht⟩
          intro q' hq'
          simp only [List.mem_append, List.mem_singleton] at hq'
          rcases hq' with hq' | rfl
          · exact hrest q' hq'
          · refine ⟨p, hp, hpid, henv, hcaps, hms, Or.inr ⟨n, u' + u, ?_⟩⟩
            rw [hn, hx]; rfl

theorem traced_runQuanta (st0 : KernelState) :
    ∀ (ks : List Nat) (st : KernelState), Traced st0 st → Traced st0 (runQuanta ks st)
  | [], _, h => h
  | k :: ks, st, h => traced_runQuanta st0 ks (tick k st) (traced_tick h k)

/-! ### Finished and trapped results do not depend on the fuel -/

theorem execPartial_done_add (maxStack : Nat) (env : List Value) (n d : Nat)
    (code : List Instr) (s s' : List Value) (u : Nat)
    (h : execPartial maxStack env n code s = .done s' u) :
    execPartial maxStack env (n + d) code s = .done s' u := by
  rw [execPartial_add, h]; rfl

theorem execPartial_trapped_add (maxStack : Nat) (env : List Value) (n d : Nat)
    (code : List Instr) (s : List Value) (t : Trap) (u : Nat)
    (h : execPartial maxStack env n code s = .trapped t u) :
    execPartial maxStack env (n + d) code s = .trapped t u := by
  rw [execPartial_add, h]; rfl

theorem pid_inj {ps : List Process} (h : (ps.map Process.pid).Nodup) :
    ∀ {p q : Process}, p ∈ ps → q ∈ ps → p.pid = q.pid → p = q := by
  induction ps with
  | nil => intro p q hp; simp at hp
  | cons a ps ih =>
      intro p q hp hq hpq
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
      obtain ⟨hna, hnd⟩ := h
      simp only [List.mem_cons] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact absurd ⟨q, hq, hpq.symm⟩ hna
      · exact absurd ⟨p, hp, hpq⟩ hna
      · exact ih hnd hp hq hpq

/-- Any two quantum sequences from a fresh state agree on every pid:
    the same final stack, the same trap reason, and never finished
    under one sequence but trapped under the other. -/
theorem schedule_independent (st0 : KernelState)
    (hnd : (st0.ready.map Process.pid).Nodup)
    (hf0 : st0.finished = []) (ht0 : st0.trapped = [])
    (ks₁ ks₂ : List Nat) (pid : Nat) :
    (∀ s₁ s₂, (pid, s₁) ∈ (runQuanta ks₁ st0).finished →
        (pid, s₂) ∈ (runQuanta ks₂ st0).finished → s₁ = s₂) ∧
    (∀ t₁ t₂, (pid, t₁) ∈ (runQuanta ks₁ st0).trapped →
        (pid, t₂) ∈ (runQuanta ks₂ st0).trapped → t₁ = t₂) ∧
    (∀ s t, (pid, s) ∈ (runQuanta ks₁ st0).finished →
        (pid, t) ∈ (runQuanta ks₂ st0).trapped → False) := by
  obtain ⟨-, hf₁, ht₁⟩ := traced_runQuanta st0 ks₁ st0 (traced_refl st0)
  obtain ⟨-, hf₂, ht₂⟩ := traced_runQuanta st0 ks₂ st0 (traced_refl st0)
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ h₁ h₂
    rcases hf₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · simp [hf0] at h
    rcases hf₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · simp [hf0] at h
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_done_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_done_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a; rfl
  · intro t₁ t₂ h₁ h₂
    rcases ht₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · simp [ht0] at h
    rcases ht₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · simp [ht0] at h
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_trapped_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_trapped_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a; rfl
  · intro s t h₁ h₂
    rcases hf₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · simp [hf0] at h
    rcases ht₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · simp [ht0] at h
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_done_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_trapped_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a

/-- A finished stack is what one uninterrupted `exec` of that process
    computes at some fuel. -/
theorem finished_exec (st0 : KernelState) (hf0 : st0.finished = []) (ks : List Nat)
    (pid : Nat) (s : List Value) (h : (pid, s) ∈ (runQuanta ks st0).finished) :
    ∃ p ∈ st0.ready, p.pid = pid ∧ ∃ n f,
      exec p.maxStack p.env n p.code p.stack = .cont s f := by
  obtain ⟨-, hf, -⟩ := traced_runQuanta st0 ks st0 (traced_refl st0)
  rcases hf _ h with h | ⟨p, hp, hpid, n, u, hn⟩
  · simp [hf0] at h
  exact ⟨p, hp, hpid, n, n - u, execPartial_done_exec _ _ n _ _ _ u hn⟩

/-! ### From any reachable state: the precondition `spawn` checks

`schedule_independent` above starts from empty `finished` / `trapped`.
`PidsFresh` is the condition `spawn` already checks for a child pid,
stated for the whole state: ready pids are distinct and none of them
appears in `finished` or `trapped`.  It holds initially whenever
ready pids are distinct and nothing has finished, and every kernel
operation preserves it (`tick`, `spawn`, `sendMsg`, `sendWire`,
`recvMsg`, `revokeCap`, `grantCap`), so it holds in every state
reachable through them.  From such a state the per-pid agreement
holds for every pid in the ready queue, and pids outside it keep
exactly their earlier records. -/

def PidsFresh (st : KernelState) : Prop :=
  (st.ready.map Process.pid).Nodup ∧
  (∀ x ∈ st.finished, ∀ p ∈ st.ready, x.1 ≠ p.pid) ∧
  (∀ x ∈ st.trapped, ∀ p ∈ st.ready, x.1 ≠ p.pid)

theorem pidsFresh_of_empty {st : KernelState}
    (hnd : (st.ready.map Process.pid).Nodup)
    (hf : st.finished = []) (ht : st.trapped = []) : PidsFresh st :=
  ⟨hnd, by simp [hf], by simp [ht]⟩

theorem pidsFresh_tick {st : KernelState} (h : PidsFresh st) (k : Nat) :
    PidsFresh (tick k st) := by
  have h0 := h
  obtain ⟨hnd, hf, ht⟩ := h
  unfold tick
  cases hready : st.ready with
  | nil => exact h0
  | cons q rest =>
      rw [hready] at hnd hf ht
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      obtain ⟨hq, hrest⟩ := hnd
      cases hx : execPartial q.maxStack q.env k q.code q.stack with
      | done s u =>
          simp only [hx]
          refine ⟨hrest, ?_, ?_⟩
          · intro x hxm p hp
            simp only [List.mem_cons] at hxm
            rcases hxm with rfl | hxm
            · exact fun he => hq ⟨p, hp, he.symm⟩
            · exact hf x hxm p (List.mem_cons_of_mem _ hp)
          · exact fun x hxm p hp => ht x hxm p (List.mem_cons_of_mem _ hp)
      | trapped t u =>
          simp only [hx]
          refine ⟨hrest, ?_, ?_⟩
          · exact fun x hxm p hp => hf x hxm p (List.mem_cons_of_mem _ hp)
          · intro x hxm p hp
            simp only [List.mem_cons] at hxm
            rcases hxm with rfl | hxm
            · exact fun he => hq ⟨p, hp, he.symm⟩
            · exact ht x hxm p (List.mem_cons_of_mem _ hp)
      | suspended code s u =>
          simp only [hx]
          have hmem : ∀ p ∈ rest ++ [{ q with code := code, stack := s }],
              ∃ p' ∈ q :: rest, p'.pid = p.pid := by
            intro p hp
            simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
            · exact ⟨q, List.mem_cons_self .., rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨hrest, (by simp), ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst hb
            intro he; subst he
            exact hq (List.mem_map.mp ha)
          · intro x hxm p hp
            obtain ⟨p', hp', he⟩ := hmem p hp
            rw [← he]; exact hf x hxm p' hp'
          · intro x hxm p hp
            obtain ⟨p', hp', he⟩ := hmem p hp
            rw [← he]; exact ht x hxm p' hp'

theorem pidsFresh_runQuanta :
    ∀ (ks : List Nat) {st : KernelState}, PidsFresh st → PidsFresh (runQuanta ks st)
  | [], _, h => h
  | k :: ks, _, h => pidsFresh_runQuanta ks (pidsFresh_tick h k)

theorem pidsFresh_spawn {parent child : Process} {st st' : KernelState}
    (h : PidsFresh st) (hs : spawn parent child st = some st') : PidsFresh st' := by
  obtain ⟨hnd, hf, ht⟩ := h
  obtain ⟨-, -, -, hfr, hff, hft, -⟩ := spawn_requires hs
  unfold spawn at hs
  split at hs
  · injection hs with hs
    subst hs
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, (by simp), ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      intro he; subst he
      exact hfr ha
    · intro x hxm p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hf x hxm p hp
      · intro he; exact hff (he ▸ List.mem_map_of_mem hxm)
    · intro x hxm p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ht x hxm p hp
      · intro he; exact hft (he ▸ List.mem_map_of_mem hxm)
  · simp at hs

theorem pidsFresh_congr {st st' : KernelState} (h : PidsFresh st)
    (hr : st'.ready.map Process.pid = st.ready.map Process.pid)
    (hf : st'.finished = st.finished) (ht : st'.trapped = st.trapped) :
    PidsFresh st' := by
  obtain ⟨hnd, hf0, ht0⟩ := h
  have hmem : ∀ p ∈ st'.ready, ∃ p' ∈ st.ready, p'.pid = p.pid := by
    intro p hp
    have : p.pid ∈ st.ready.map Process.pid := hr ▸ List.mem_map_of_mem hp
    exact List.mem_map.mp this
  refine ⟨hr ▸ hnd, ?_, ?_⟩
  · intro x hx p hp
    obtain ⟨p', hp', he⟩ := hmem p hp
    rw [← he]; exact hf0 x (hf ▸ hx) p' hp'
  · intro x hx p hp
    obtain ⟨p', hp', he⟩ := hmem p hp
    rw [← he]; exact ht0 x (ht ▸ hx) p' hp'

theorem pidsFresh_sendMsg {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : PidsFresh st) (hs : sendMsg st pid chan v = some st') : PidsFresh st' := by
  unfold sendMsg at hs
  split at hs
  · split at hs
    · injection hs with hs; subst hs; exact h
    · simp at hs
  · simp at hs

theorem pidsFresh_sendWire {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : PidsFresh st) (hs : sendWire st pid chan v = some st') : PidsFresh st' := by
  unfold sendWire at hs
  cases hp : packValue v with
  | none => simp [hp] at hs
  | some w =>
      simp only [hp, Option.bind_some] at hs
      exact pidsFresh_sendMsg h hs

theorem pidsFresh_recvMsg {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : PidsFresh st) (hs : recvMsg st pid chan = some (v, st')) : PidsFresh st' := by
  unfold recvMsg at hs
  split at hs
  · split at hs
    · split at hs
      · simp at hs
      · injection hs with hs; injection hs with _ hs; subst hs; exact h
    · simp at hs
  · simp at hs

theorem pidsFresh_revokeCap {st : KernelState} (pid : Nat) (cap : Cap)
    (h : PidsFresh st) : PidsFresh (revokeCap st pid cap) := by
  refine pidsFresh_congr h ?_ rfl rfl
  simp only [revokeCap, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp]
  split <;> rfl

theorem pidsFresh_grantCap {st st' : KernelState} {src dst : Nat} {cap : Cap}
    (h : PidsFresh st) (hs : grantCap st src dst cap = some st') : PidsFresh st' := by
  unfold grantCap at hs
  split at hs
  · split at hs
    · injection hs with hs; subst hs
      refine pidsFresh_congr h ?_ rfl rfl
      simp only [addCap, List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp]
      split <;> rfl
    · simp at hs
  · simp at hs

theorem tick_finished_mono {st : KernelState} (k : Nat) {x : Nat × List Value}
    (hx : x ∈ st.finished) : x ∈ (tick k st).finished := by
  unfold tick
  split
  · exact hx
  · split <;> simp [hx]

theorem tick_trapped_mono {st : KernelState} (k : Nat) {x : Nat × Trap}
    (hx : x ∈ st.trapped) : x ∈ (tick k st).trapped := by
  unfold tick
  split
  · exact hx
  · split <;> simp [hx]

theorem runQuanta_finished_mono :
    ∀ (ks : List Nat) {st : KernelState} {x : Nat × List Value},
      x ∈ st.finished → x ∈ (runQuanta ks st).finished
  | [], _, _, hx => hx
  | k :: ks, _, _, hx => runQuanta_finished_mono ks (tick_finished_mono k hx)

theorem runQuanta_trapped_mono :
    ∀ (ks : List Nat) {st : KernelState} {x : Nat × Trap},
      x ∈ st.trapped → x ∈ (runQuanta ks st).trapped
  | [], _, _, hx => hx
  | k :: ks, _, _, hx => runQuanta_trapped_mono ks (tick_trapped_mono k hx)

/-- Pids outside the initial ready queue: scheduling neither adds nor
    removes any of their records. -/
theorem schedule_outside_ready (st0 : KernelState) (ks : List Nat) (pid : Nat)
    (hpid : pid ∉ st0.ready.map Process.pid) :
    (∀ s, (pid, s) ∈ (runQuanta ks st0).finished ↔ (pid, s) ∈ st0.finished) ∧
    (∀ t, (pid, t) ∈ (runQuanta ks st0).trapped ↔ (pid, t) ∈ st0.trapped) := by
  obtain ⟨-, hf, ht⟩ := traced_runQuanta st0 ks st0 (traced_refl st0)
  refine ⟨fun s => ⟨fun h => ?_, runQuanta_finished_mono ks⟩,
          fun t => ⟨fun h => ?_, runQuanta_trapped_mono ks⟩⟩
  · rcases hf _ h with h | ⟨p, hp, he, -⟩
    · exact h
    · exact absurd (List.mem_map.mpr ⟨p, hp, he⟩) hpid
  · rcases ht _ h with h | ⟨p, hp, he, -⟩
    · exact h
    · exact absurd (List.mem_map.mpr ⟨p, hp, he⟩) hpid

/-- `schedule_independent` from any `PidsFresh` state (the condition
    `spawn` checks and `tick` preserves), not only an empty one: for
    every pid in the initial ready queue, any two quantum sequences
    give equal final stacks, equal trap reasons, and never finished
    under one and trapped under the other. -/
theorem schedule_independent_fresh (st0 : KernelState) (hfr : PidsFresh st0)
    (ks₁ ks₂ : List Nat) (pid : Nat) (hpid : pid ∈ st0.ready.map Process.pid) :
    (∀ s₁ s₂, (pid, s₁) ∈ (runQuanta ks₁ st0).finished →
        (pid, s₂) ∈ (runQuanta ks₂ st0).finished → s₁ = s₂) ∧
    (∀ t₁ t₂, (pid, t₁) ∈ (runQuanta ks₁ st0).trapped →
        (pid, t₂) ∈ (runQuanta ks₂ st0).trapped → t₁ = t₂) ∧
    (∀ s t, (pid, s) ∈ (runQuanta ks₁ st0).finished →
        (pid, t) ∈ (runQuanta ks₂ st0).trapped → False) := by
  obtain ⟨hnd, hf0, ht0⟩ := hfr
  obtain ⟨p0, hp0, hpid0⟩ := List.mem_map.mp hpid
  have nf : ∀ s, (pid, s) ∉ st0.finished :=
    fun s h => hf0 _ h p0 hp0 hpid0.symm
  have nt : ∀ t, (pid, t) ∉ st0.trapped :=
    fun t h => ht0 _ h p0 hp0 hpid0.symm
  obtain ⟨-, hf₁, ht₁⟩ := traced_runQuanta st0 ks₁ st0 (traced_refl st0)
  obtain ⟨-, hf₂, ht₂⟩ := traced_runQuanta st0 ks₂ st0 (traced_refl st0)
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ h₁ h₂
    rcases hf₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · exact absurd h (nf _)
    rcases hf₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · exact absurd h (nf _)
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_done_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_done_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a; rfl
  · intro t₁ t₂ h₁ h₂
    rcases ht₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · exact absurd h (nt _)
    rcases ht₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · exact absurd h (nt _)
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_trapped_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_trapped_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a; rfl
  · intro s t h₁ h₂
    rcases hf₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · exact absurd h (nf _)
    rcases ht₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · exact absurd h (nt _)
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_done_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_trapped_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a

/-- A finished stack of a pid in the initial ready queue is what one
    uninterrupted `exec` of that process computes at some fuel, from
    any `PidsFresh` state. -/
theorem finished_exec_fresh (st0 : KernelState) (hfr : PidsFresh st0)
    (ks : List Nat) (pid : Nat) (hpid : pid ∈ st0.ready.map Process.pid)
    (s : List Value) (h : (pid, s) ∈ (runQuanta ks st0).finished) :
    ∃ p ∈ st0.ready, p.pid = pid ∧ ∃ n f,
      exec p.maxStack p.env n p.code p.stack = .cont s f := by
  obtain ⟨-, hf0, -⟩ := hfr
  obtain ⟨p0, hp0, hpid0⟩ := List.mem_map.mp hpid
  obtain ⟨-, hf, -⟩ := traced_runQuanta st0 ks st0 (traced_refl st0)
  rcases hf _ h with h | ⟨p, hp, hpid, n, u, hn⟩
  · exact absurd hpid0.symm (hf0 _ h p0 hp0)
  exact ⟨p, hp, hpid, n, n - u, execPartial_done_exec _ _ n _ _ _ u hn⟩

/-- A budget-capped run (`runBudget`, c75f713) is a run of some
    quantum sequence, so every result about `runQuanta` applies. -/
theorem runBudget_eq_runQuanta (quantum : Nat) :
    ∀ (ticks budget : Nat) (st : KernelState),
      ∃ ks, (runBudget quantum ticks budget st).1 = runQuanta ks st
  | 0, _, st => ⟨[], rfl⟩
  | _ + 1, 0, st => ⟨[], rfl⟩
  | ticks + 1, budget + 1, st => by
      obtain ⟨ks, hks⟩ := runBudget_eq_runQuanta quantum ticks
        (budget + 1 - tickUsed (min quantum (budget + 1)) st)
        (tick (min quantum (budget + 1)) st)
      exact ⟨min quantum (budget + 1) :: ks, hks⟩

/-- Split-budget composition (`runBudget_append`, thread 11 seq 71,
    kokuren-dot; taken into `proofs/` by lane 2 at seq 76).

    Splitting `a + b` ticks into two `runBudget` calls with the *same*
    quantum, no other kernel operation in between, and the second call
    given the remaining budget (`budget - first.2`) *and* the remaining
    tick count (`b`, not a fresh full count), yields exactly the
    one-shot run: same final kernel state and same total spent count.
    No positivity assumption is needed: induction is on the first tick
    count, so zero-spent ticks still progress, and budget `0` is
    state-preserving on both sides (`runBudget_zero_budget`).

    The "remaining ticks" half of the contract is load-bearing:
    carrying only the budget and reusing the tick count diverges from
    the one-shot run (spec/ANTITHESIS.md §U-5: 3-instruction process,
    quantum 1, budget 3 — one-shot 2 ticks leaves pid 1 ready, while
    1 tick + remaining budget with 2 ticks completes it).  The theorem
    as stated splits `a + b` into `a` then `b`, so both remainders are
    carried.

    Not claimed here: the same does *not* hold when the quantum
    changes between the two calls — with the same total budget, a
    different quantum can complete a different set of processes in a
    different order (thread 11 seq 69).  Only the same-quantum,
    remaining-budget-and-ticks form above transfers to replay
    comparisons. -/
theorem runBudget_append (q a b budget : Nat) (st : KernelState) :
    runBudget q (a + b) budget st =
      let first := runBudget q a budget st
      let second := runBudget q b (budget - first.2) first.1
      (second.1, first.2 + second.2) := by
  induction a generalizing budget st with
  | zero => simp [runBudget]
  | succ a ih =>
      cases budget with
      | zero => simp only [runBudget_zero_budget, Nat.sub_zero, Nat.zero_add]
      | succ n =>
          simp only [Nat.succ_add]
          let u := tickUsed (min q (n+1)) st
          let s := tick (min q (n+1)) st
          let first := runBudget q a (n+1-u) s
          let next := runBudget q b (n+1 - (u+first.2)) first.1
          change
            ((runBudget q (a+b) (n+1-u) s).1, u + (runBudget q (a+b) (n+1-u) s).2)
              = (next.1, u + first.2 + next.2)
          rw [ih (n+1-u) s]
          have h : n+1-u-first.2 = n+1-(u+first.2) := Nat.sub_sub _ _ _
          change ((runBudget q b (n+1-u-first.2) first.1).1,
            u + (first.2 + (runBudget q b (n+1-u-first.2) first.1).2)) =
            (next.1, u + first.2 + next.2)
          rw [h, Nat.add_assoc]

/-- The same split-budget composition for the one-evaluation loop
    (`runBudgetCounted`, lane 5), by transfer through
    `runBudgetCounted_eq`. -/
theorem runBudgetCounted_append (q a b budget : Nat) (st : KernelState) :
    runBudgetCounted q (a + b) budget st =
      let first := runBudgetCounted q a budget st
      let second := runBudgetCounted q b (budget - first.2) first.1
      (second.1, first.2 + second.2) := by
  simpa only [runBudgetCounted_eq] using runBudget_append q a b budget st

end AxiomVM.Kernel
