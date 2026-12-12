import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.EndToEnd

/-! Lane 2 round 90: prefix traces (R69-3) and environment-aware
    traces (R69-4), as a comparison model over the repo's own `step`.

    Lane 3 round 69 (R69-3/R69-4, executed) found two gaps in
    `traceStacks` (tests/StackTrace.lean, lane 2 round 69):
    * R69-3: `traceStacks` returns `none` if ANY step traps, and
      discards the trap kind, so a trapping program leaves no trace
      at all -- the 4-entry prefix trace of D under maxStack 2 is
      computable, but the full call returns `none`.
    * R69-4: `traceStacks` always passes `env []` to `step`, so any
      program containing `.load` traces to `none`, including compiled
      programs, since `compile` emits `.load x.index` for first-order
      variables (VM.lean:550-551).

    This file adds:
    * `tracePrefixAux` / `tracePrefix`: fold `step`, recording the
      stack after each successful instruction and stopping at the
      first trap, returning the trace so far together with the trap
      kind (`none` when the program completes). On a trap the trace
      contains only the successful steps -- the failing instruction
      contributes no entry.
    * `traceEnv`: the same fold with an explicit environment, so
      `.load` programs trace instead of returning `none`.

    Pins (`decide`): D under maxStack 2 stops after 4 entries with
    `.stackOverflow` (exactly lane 3's R69-3 example); D completes
    under maxStack 20 with the same 7-entry trace `traceStacks`
    pins; D' under maxStack 2 stops after 2 entries; the R69-4
    example `compile (.var .zero) = some [.load 0]` traces under
    `env [.int 5]` and traps `.unboundVar` under `env []`.

    General: a completed prefix trace has exactly one entry per
    instruction and agrees with `traceStacks` (same execution, not
    a second one); a trapped prefix trace is strictly shorter than
    the code. Environment `[]` recovers `traceStacks` exactly.

    Scope, stated not hidden: host-side Lean check only, comparison
    model only; no `src/` change, so R69-3/R69-4 stay OPEN as
    product items. No guest execution (the test ELF is not in the
    repo). No verifier or trust-boundary change. The prefix trace
    is a record of `step`, not an attestation that a guest trapped
    there -- guest agreement is Dot's side. -/

open AxiomLang AxiomVM AxiomProofs.EndToEnd

/-- Verbatim copy of `traceStacksAux` / `traceStacks` from
    tests/StackTrace.lean (lane 2 round 69): test files are run
    standalone and cannot import each other, so the agreement
    theorems below are stated against this identical copy. -/
def traceStacksAux (maxStack : Nat) :
    List Instr → List Value → List (List Value) → Option (List (List Value))
  | [], _, acc => some acc.reverse
  | i :: rest, s, acc =>
      match step maxStack [] i s with
      | .error _ => none
      | .ok s' => traceStacksAux maxStack rest s' (s' :: acc)

/-- The per-instruction stack trace of a program, from the empty
    stack. `none` if any step traps. (Verbatim copy, see above.) -/
def traceStacks (maxStack : Nat) (code : List Instr) :
    Option (List (List Value)) :=
  traceStacksAux maxStack code [] []

/-- Fold `step` over the instruction list, recording the stack after
    each successful instruction and stopping at the first trap.
    `acc` holds the stacks seen so far, newest first; the result
    trace is in execution order. -/
def tracePrefixAux (maxStack : Nat) (env : List Value) :
    List Instr → List Value → List (List Value) →
    List (List Value) × Option Trap
  | [], _, acc => (acc.reverse, none)
  | i :: rest, s, acc =>
      match step maxStack env i s with
      | .error t => (acc.reverse, some t)
      | .ok s' => tracePrefixAux maxStack env rest s' (s' :: acc)

/-- The prefix trace of a program from the empty stack, with an
    empty environment: the trace of the successful prefix together
    with the trap kind, or `none` when the program completes. -/
def tracePrefix (maxStack : Nat) (code : List Instr) :
    List (List Value) × Option Trap :=
  tracePrefixAux maxStack [] code [] []

/-- The prefix trace of a program under an explicit environment, so
    `.load` programs trace instead of returning `none`. -/
def traceEnv (maxStack : Nat) (env : List Value) (code : List Instr) :
    List (List Value) × Option Trap :=
  tracePrefixAux maxStack env code [] []

/-- R69-3's example, pinned: D under maxStack 2 stops after 4
    entries with `.stackOverflow` (push 1, push 2, add, push 3
    succeed; the second push 3 overflows). -/
theorem tracePrefix_D_maxStack2 :
    tracePrefix 2 codeAdd =
      ([[.int 1], [.int 2, .int 1], [.int 3], [.int 3, .int 3]],
       some .stackOverflow) := by
  decide

/-- D completes under maxStack 20 with the same 7-entry trace
    `traceStacks` pins (StackTrace.lean `traceStacks_D`). -/
theorem tracePrefix_D_full :
    tracePrefix 20 codeAdd =
      ([[.int 1], [.int 2, .int 1], [.int 3], [.int 3, .int 3],
        [.int 4, .int 3, .int 3], [.int 7, .int 3], [.int 10]],
       none) := by
  decide

/-- D' under maxStack 2 stops after 2 entries: push 1, push 2
    succeed; push 3 overflows. -/
theorem tracePrefix_D'_maxStack2 :
    tracePrefix 2 codeAdd' =
      ([[.int 1], [.int 2, .int 1]], some .stackOverflow) := by
  decide

/-- R69-4's example: `compile` emits `.load 0` for the variable,
    and `traceStacks` (empty environment) returns `none` for it. -/
theorem traceStacks_load_none :
    compile (.var .zero : Expr [.int] .int) = some [.load 0] ∧
    traceStacks 20 [.pushInt 1, .load 0] = none := by
  decide

/-- The same program traces under an explicit environment: `.load 0`
    pushes the environment's first value on top of `[.int 1]`. -/
theorem traceEnv_load :
    traceEnv 20 [.int 5] [.pushInt 1, .load 0] =
      ([[.int 1], [.int 5, .int 1]], none) := by
  decide

/-- Under the empty environment the env-aware trace traps exactly
    where `traceStacks` gives up, and names the trap. -/
theorem traceEnv_load_empty :
    traceEnv 20 [] [.pushInt 1, .load 0] =
      ([[.int 1]], some .unboundVar) := by
  decide

/-- A completed prefix trace has exactly one entry per instruction. -/
theorem tracePrefixAux_length {maxStack : Nat} {env : List Value} :
    ∀ (code : List Instr) (s : List Value) (acc : List (List Value))
      (tr : List (List Value)),
    tracePrefixAux maxStack env code s acc = (tr, none) →
    tr.length = acc.length + code.length := by
  intro code
  induction code with
  | nil =>
      intro s acc tr h
      simp only [tracePrefixAux] at h
      injection h with h
      subst h
      simp
  | cons i code ih =>
      intro s acc tr h
      simp only [tracePrefixAux] at h
      cases hstep : step maxStack env i s with
      | error _ => simp [hstep] at h
      | ok s' =>
          simp only [hstep] at h
          have hlen := ih s' (s' :: acc) tr h
          simp only [List.length_cons] at hlen ⊢
          omega

theorem tracePrefix_length {maxStack : Nat} {code : List Instr}
    {tr : List (List Value)}
    (h : tracePrefix maxStack code = (tr, none)) :
    tr.length = code.length := by
  have hlen := tracePrefixAux_length code [] [] tr h
  simpa using hlen

/-- A completed prefix trace agrees with `traceStacks`: the same
    execution, not a second one. Proved via the auxiliary folds. -/
theorem tracePrefixAux_agrees_traceStacksAux {maxStack : Nat} :
    ∀ (code : List Instr) (s : List Value) (acc : List (List Value))
      (tr : List (List Value)),
    tracePrefixAux maxStack [] code s acc = (tr, none) →
    traceStacksAux maxStack code s acc = some tr := by
  intro code
  induction code with
  | nil =>
      intro s acc tr h
      simp only [tracePrefixAux, traceStacksAux] at h ⊢
      injection h with h
      subst h
      rfl
  | cons i code ih =>
      intro s acc tr h
      simp only [tracePrefixAux] at h
      cases hstep : step maxStack [] i s with
      | error _ => simp [hstep] at h
      | ok s' =>
          simp only [hstep] at h
          simp only [traceStacksAux, hstep]
          exact ih s' (s' :: acc) tr h

theorem tracePrefix_agrees_traceStacks {maxStack : Nat} {code : List Instr}
    {tr : List (List Value)}
    (h : tracePrefix maxStack code = (tr, none)) :
    traceStacks maxStack code = some tr :=
  tracePrefixAux_agrees_traceStacksAux code [] [] tr h

/-- A trapped prefix trace is strictly shorter than the code: the
    trapping instruction contributes no entry. -/
theorem tracePrefixAux_trap_length {maxStack : Nat} {env : List Value} :
    ∀ (code : List Instr) (s : List Value) (acc : List (List Value))
      (tr : List (List Value)) (t : Trap),
    tracePrefixAux maxStack env code s acc = (tr, some t) →
    tr.length < acc.length + code.length := by
  intro code
  induction code with
  | nil =>
      intro s acc tr t h
      simp only [tracePrefixAux] at h
      injection h with _ h2
      exact absurd h2 (by simp)
  | cons i code ih =>
      intro s acc tr t h
      simp only [tracePrefixAux] at h
      cases hstep : step maxStack env i s with
      | error _ =>
          simp only [hstep] at h
          injection h with h _
          subst h
          rw [List.length_reverse]
          simp only [List.length_cons]
          omega
      | ok s' =>
          simp only [hstep] at h
          have hlt := ih s' (s' :: acc) tr t h
          simp only [List.length_cons] at hlt ⊢
          omega

theorem tracePrefix_trap_length {maxStack : Nat} {code : List Instr}
    {tr : List (List Value)} {t : Trap}
    (h : tracePrefix maxStack code = (tr, some t)) :
    tr.length < code.length := by
  have hlt := tracePrefixAux_trap_length code [] [] tr t h
  simpa using hlt

/-- Summary: the R69-3/R69-4 comparison model. D's trapping prefix
    is 4 entries ending in `.stackOverflow`; the variable program
    traces under an explicit environment. -/
theorem tracePrefix90 :
    tracePrefix 2 codeAdd =
      ([[.int 1], [.int 2, .int 1], [.int 3], [.int 3, .int 3]],
       some .stackOverflow) ∧
    traceEnv 20 [.int 5] [.pushInt 1, .load 0] =
      ([[.int 1], [.int 5, .int 1]], none) := by
  exact ⟨tracePrefix_D_maxStack2, traceEnv_load⟩
