import AxiomVM.SessionEntry
import AxiomLang.Entry
import AxiomProofs.CompileInjectiveFull

/-! Lane 3 round 91 adversarial: the R89-2 cross-context collision
    code is executable with an attacker-chosen value once the state
    is hand-built (executed with Lean 4.36.0; base c965056).

    R91-1 (NEW, executed): lane 2 round 102 (tests/CrossContextEntry.lean,
    re-run this patrol: lake env lean exit 0, summary [propext,
    Classical.choice, Quot.sound]) machine-checks the ENTRY side of
    R89-2 / unverified item 102: `sessionBootRawAt` refuses the
    colliding open Raws (`.var 0`, `.add (.var 0) (.litInt 1)`) at
    cap 20 AND cap 1000, while closed D is admitted and runs to 10.
    That claim stands -- this file does not break it. What it shows
    is that the claim is entry-relative: the colliding CODE itself,
    `[.load 0]`, is executable with an attacker-chosen typed value
    through the already-known R60-3 bypass family, so the collision
    is not merely a static scope limitation.

    (a) No admitted program's code can contain `.load` at all.
        `no_load_of_closed_compile` (general, [propext, Quot.sound]):
        for every closed expression `e : Expr [] τ`, if `compile e =
        some code` then no element of `code` is a `.load`. The
        `.var` case is vacuous (`Var [] τ` is uninhabited -- a de
        Bruijn index needs a non-empty context); `lam`/`app`/
        `repeat` compile to `none`; the rest follows by induction
        over the appends. Concrete instance: D's compiled code is
        exactly `[.pushInt 1, .pushInt 2, .add, .pushInt 3,
        .pushInt 4, .add, .add]` (decide pin below). So the entry
        can never admit a program whose code contains the colliding
        instruction -- the code-level collision has no admitted
        producer.

    (b) With the empty environment the colliding code traps.
        Re-pin of the existing src pin (`src/AxiomVM/VM.lean:1401`):
        `run 8 100 [] [.load 0] = .inl (.error .unboundVar)`.
        Every product-constructed process carries `env := []`
        (`artifactState`, the `sessionSpawn`/`sessionSpawnRaw`
        child, all `KernelState` fixtures in `src/AxiomVM/
        Kernel.lean`); the only non-empty `env` in `src/` is
        `Kernel.lean:1040`, inside a spawn-bounds `example`, not a
        product path (grep-verified this patrol). So on every
        product path the colliding code is dead code.

    (c) But the environment is never inspected by the check, so a
        hand-built state makes the same code execute with a chosen
        value. `restoreCheck` (`src/AxiomVM/Restore.lean:63-72`)
        checks pids/stacks/caps/boxes/limits only; `checkBoot`
        (`src/AxiomVM/Kernel.lean:3655-3663`) checks pid nodup,
        box nodup, `stack.length ≤ maxStack`, queue lengths,
        pid disjointness and `caps.length ≤ maxCaps` only --
        neither inspects `env` or `code` at all. The two forged
        states below (same code `[.load 0]`, envs `[.nat 7]` and
        `[.int 5]`) both pass `bootSession` (decide pins), and
        `tick` finishes pid 1 with the env value in each case;
        `runBootSession` on the admitted forged session does the
        same. The identical code `[.load 0]` therefore loads
        `.nat 7` under one forged env and `.int 5` under the
        other -- the two colliding contexts of R89-2 (`var .zero`
        in `[.int]` vs `[.nat]`) produce different runtime values
        from identical code, as soon as the env is supplied by
        hand. This is the R60-3 bypass family (`bootSession` is a
        wrapper the host may use, not a gate the engine enforces;
        direction (a) wiring is unwired and needs Ren approval),
        specialised to the collision: the entry refuses the Raw,
        the engine still runs the code.

    Scope: r102's entry-side claim is NOT broken -- `sessionBootRawAt`
    still refuses both colliding Raws at every cap, and (a) shows no
    admitted program's code contains `.load`. What is live is the
    code-plus-forged-env path: any component that accepts a
    hand-built `KernelState` (or a future decoder-side re-inference
    that also supplies an env) inherits the collision executably.
    Fix direction is lane 2 / astra / Ren scope (direction (a)
    wiring, or an env/code check in `restoreCheck`/`checkBoot`);
    not a spec-weakening proposal. Unverified item 101 stays OPEN
    with its text narrowed to this; new unverified item 102 records
    the forged-env executability.

    R91-2 (NOT BROKEN): lane 4 research (155) addendum's drift
    caveat for the round-90 file -- "round-90 file verbatim-copies
    the round-100 model (drift possible, R89-1 pattern)". Measured
    this patrol by a comment-stripped definition-by-definition
    comparison (script kept out of the repo; comparison over
    `tests/HeldBoundResumeCheck.lean` vs
    `tests/adversarial/Round90ReholdSubstitutionAttack.lean`): all
    9 shared definitions are byte-identical modulo comments and
    whitespace -- `BoundHeld`, `BoundSlot`, `boundDoneValue`,
    `boundHold`, `boundReholdSingle`, `boundResume`,
    `boundResumeChecked`, `bslotSingle`, `slotEmpty20`. The
    round-90 file copies only the needed subset (it does not copy
    `deepCode`/`slotSmuggle`/`boundRehold`/`boundResumeFromSlot`);
    nothing drifted. The caveat is closed by measurement; no new
    item. No `sorry` / `admit`.
-/

namespace AxiomVM.Round91ForgedEnv

open AxiomLang AxiomVM AxiomVM.Kernel

/-- (a) A closed expression never compiles to code containing
    `.load`: the `.var` case is vacuous at the empty context, and
    `lam`/`app`/`repeat` do not compile. -/
theorem no_load_of_closed_compile {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    Γ = [] → ∀ code, compile e = some code →
      ∀ i ∈ code, ∀ n, i ≠ AxiomVM.Instr.load n := by
  induction e with
  | litNat n => intro _ code h; simp [compile] at h; subst h; simp
  | litInt n => intro _ code h; simp [compile] at h; subst h; simp
  | litBool b => intro _ code h; simp [compile] at h; subst h; simp
  | var x => intro hΓ _ _; subst hΓ; cases x
  | lam body ih => intro _ code h; simp [compile] at h
  | app f a ihf iha => intro _ code h; simp [compile] at h
  | ite c t e ihc iht ihe =>
      intro hΓ code h
      simp only [compile] at h
      cases hc : compile c with
      | none => simp [hc] at h
      | some cc =>
        cases ht : compile t with
        | none => simp [ht] at h
        | some ct =>
          cases he : compile e with
          | none => simp [he] at h
          | some ce =>
            simp [hc, ht, he] at h; subst h
            intro i hi n hload
            simp only [List.mem_append] at hi
            rcases hi with hi | hi | hi | hi
            · exact ihc hΓ cc hc i hi n hload
            · exact iht hΓ ct ht i hi n hload
            · exact ihe hΓ ce he i hi n hload
            · simp only [List.mem_singleton] at hi; subst hi
              exact Instr.noConfusion hload
  | add a b iha ihb =>
      intro hΓ code h
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
        cases hb : compile b with
        | none => simp [hb] at h
        | some cb =>
          simp [ha, hb] at h; subst h
          intro i hi n hload
          simp only [List.mem_append] at hi
          rcases hi with hi | hi | hi
          · exact iha hΓ ca ha i hi n hload
          · exact ihb hΓ cb hb i hi n hload
          · simp only [List.mem_singleton] at hi; subst hi
            exact Instr.noConfusion hload
  | sub a b iha ihb =>
      intro hΓ code h
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
        cases hb : compile b with
        | none => simp [hb] at h
        | some cb =>
          simp [ha, hb] at h; subst h
          intro i hi n hload
          simp only [List.mem_append] at hi
          rcases hi with hi | hi | hi
          · exact iha hΓ ca ha i hi n hload
          · exact ihb hΓ cb hb i hi n hload
          · simp only [List.mem_singleton] at hi; subst hi
            exact Instr.noConfusion hload
  | mul a b iha ihb =>
      intro hΓ code h
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
        cases hb : compile b with
        | none => simp [hb] at h
        | some cb =>
          simp [ha, hb] at h; subst h
          intro i hi n hload
          simp only [List.mem_append] at hi
          rcases hi with hi | hi | hi
          · exact iha hΓ ca ha i hi n hload
          · exact ihb hΓ cb hb i hi n hload
          · simp only [List.mem_singleton] at hi; subst hi
            exact Instr.noConfusion hload
  | lt a b iha ihb =>
      intro hΓ code h
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
        cases hb : compile b with
        | none => simp [hb] at h
        | some cb =>
          simp [ha, hb] at h; subst h
          intro i hi n hload
          simp only [List.mem_append] at hi
          rcases hi with hi | hi | hi
          · exact iha hΓ ca ha i hi n hload
          · exact ihb hΓ cb hb i hi n hload
          · simp only [List.mem_singleton] at hi; subst hi
            exact Instr.noConfusion hload
  | eqNat a b iha ihb =>
      intro hΓ code h
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
        cases hb : compile b with
        | none => simp [hb] at h
        | some cb =>
          simp [ha, hb] at h; subst h
          intro i hi n hload
          simp only [List.mem_append] at hi
          rcases hi with hi | hi | hi
          · exact iha hΓ ca ha i hi n hload
          · exact ihb hΓ cb hb i hi n hload
          · simp only [List.mem_singleton] at hi; subst hi
            exact Instr.noConfusion hload
  | «repeat» c s i ihc ihs ihi => intro _ code h; simp [compile] at h

/-- (a) Concrete instance: D's compiled code has no `.load` in it. -/
example : (Option.bind (checkClosedWeighted 20 .int
    (Raw.add (Raw.add (Raw.litInt 1) (Raw.litInt 2))
      (Raw.add (Raw.litInt 3) (Raw.litInt 4)))) compile)
    = some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4,
      .add, .add] := by decide

/-- (b) With the empty environment the colliding code traps
    (re-pin of the existing src pin `src/AxiomVM/VM.lean:1401`). -/
example : run 8 100 [] [.load 0] = .inl (.error .unboundVar) := rfl

/-- (c) Forged state: the colliding code `[.load 0]` with a
    hand-built `.nat` environment. -/
def stForgedNat : KernelState :=
  { ready := [{ pid := 1, code := [.load 0], env := [.nat 7], stack := [],
                caps := [], maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := 1, maxEnv := 1, maxStackLimit := 9,
    maxCaps := 0 }

/-- (c) Forged state: the same code `[.load 0]` with a hand-built
    `.int` environment. -/
def stForgedInt : KernelState :=
  { ready := [{ pid := 1, code := [.load 0], env := [.int 5], stack := [],
                caps := [], maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := 1, maxEnv := 1, maxStackLimit := 9,
    maxCaps := 0 }

/-- (c) Both forged states pass the fixed check: `restoreCheck`
    never inspects `env`. -/
example : (bootSession stForgedNat).isSome = true := by decide

example : (bootSession stForgedInt).isSome = true := by decide

/-- (c) Same code, two envs, two values: the collision executes. -/
example : (run 8 100 [Value.nat 7] [.load 0])
    = .inl (.ok (Value.nat 7)) := rfl

example : (run 8 100 [Value.int 5] [.load 0])
    = .inl (.ok (Value.int 5)) := rfl

/-- (c) Through `tick`, the forged sessions finish with the env value. -/
example : (tick 1 stForgedNat).finished = [(1, [.nat 7])] := by decide

example : (tick 1 stForgedInt).finished = [(1, [.int 5])] := by decide

/-- (c) Through `runBootSession` on the `bootSession`-admitted
    forged state, same result. -/
example : ((bootSession stForgedNat).map (runBootSession 16 1 16)).map
    (fun p => p.1.finished) = some [(1, [.nat 7])] := by decide

/-- Summary: the entry refuses the colliding Raws at every cap
    (lane 2 round 102, re-run this patrol), no admitted program's
    code contains `.load`, and the colliding code traps under the
    empty environment -- but the same code executes with an
    attacker-chosen typed value through a hand-built environment
    admitted by `bootSession`, because the check never inspects
    `env`. -/
theorem forgedEnvExecutesCollision91 :
    (∀ {τ : Ty} (e : Expr [] τ) (code : List Instr),
      compile e = some code →
        ∀ i ∈ code, ∀ n, i ≠ AxiomVM.Instr.load n) ∧
      run 8 100 [] [.load 0] = .inl (.error .unboundVar) ∧
      (bootSession stForgedNat).isSome = true ∧
      (bootSession stForgedInt).isSome = true ∧
      (tick 1 stForgedNat).finished = [(1, [.nat 7])] ∧
      (tick 1 stForgedInt).finished = [(1, [.int 5])] :=
  ⟨fun e code h => no_load_of_closed_compile e rfl code h,
   rfl, by decide, by decide, by decide, by decide⟩

#print axioms no_load_of_closed_compile
#print axioms forgedEnvExecutesCollision91

end AxiomVM.Round91ForgedEnv
