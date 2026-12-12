import AxiomVM.Branch

/-!
# Lane 5: structured bounded loops on the jump VM (`repeat`)

Extends the lane 5 jump VM (`AxiomVM.Branch`) with the `repeat`
construct of AxiomLang, for the case where the loop step is written
as a literal `lam` and the accumulator type is first-order.

Design (lane 4 research (18) obligations, `spec/RESEARCH.md`):

* **No code addresses.**  The loop is a *structured* instruction
  `loop body` that carries its body, as in WebAssembly's structured
  control flow; there is no backward jump and no instruction that
  takes a code position from the stack, so code positions cannot be
  forged from integers.
* **Termination by the iteration counter and fuel.**  `loop body`
  pops a `nat` count `n`.  For `n = 0` it falls through.  For
  `n + 1` it runs `body`, then `nip` (drop the old accumulator), then
  pushes `n` back and re-enters `loop body`.  The count only
  decreases; `lexec` is still structural in fuel and every executed
  instruction (including each `loop` entry) costs one unit.
* **Loop-bound variables live on the stack.**  The accumulator is
  read with `pick d` (copy the `d`-th stack slot), so no mutable
  environment is needed.  The compiler tracks, for every variable of
  the context, whether it is an outer-environment slot (`load i`) or a
  stack slot (`pick d`).

Proved here (axioms: see `spec/STATUS.json`):

* `lcompile_spec` / `lrun_correct`: for every expression `lcompile`
  accepts, code jumps stay inside their block, and with fuel
  `lcost e env + f` and stack room `ldepth e` the code pushes the VM
  encoding of `Expr.eval` and leaves exactly `f` fuel, also in front
  of arbitrary following code.
* `lcost` is value-dependent for loops (each iteration costs the
  body's own cost at that iteration's accumulator, plus 3), as lane 4
  research (18) §3 requires: no static code-length budget is claimed.

Not covered: `lam`/`app` outside a `repeat` step (closures), loop
steps that are not a literal `lam`, fuel minimality and the
untaken-branch theorems for loop code (proved for loop-free code in
`AxiomVM.Branch` only), binary encoding of `LInstr`, and any
connection to `AxiomVM.compile` or the kernel (still `select`).
-/

namespace AxiomVM
open AxiomLang

/-- Jump-VM instructions plus stack access and a structured loop. -/
inductive LInstr where
  | op (i : Instr)
  | jmp (k : Nat)
  | jmpIfFalse (k : Nat)
  /-- Copy the `d`-th stack slot (0 = top) onto the top. -/
  | pick (d : Nat)
  /-- Drop the slot just below the top. -/
  | nip
  /-- Pop a `nat` count and run `body` that many times. -/
  | loop (body : List LInstr)

/-- Execute loop code with a step bound and a stack bound.  Structural
in fuel; every executed instruction costs one unit. -/
def lexec (maxStack : Nat) (env : List Value) :
    Nat → List LInstr → List Value → BOutcome
  | fuel, [], s => .cont s fuel
  | 0, _ :: _, _ => .outOfFuel
  | fuel + 1, .op i :: code, s =>
      match step maxStack env i s with
      | .error t => .trap (.vm t)
      | .ok s' => lexec maxStack env fuel code s'
  | fuel + 1, .jmp k :: code, s =>
      if k ≤ code.length then lexec maxStack env fuel (code.drop k) s
      else .trap .badJump
  | fuel + 1, .jmpIfFalse k :: code, s =>
      if k ≤ code.length then
        match s with
        | .bool true :: s' => lexec maxStack env fuel code s'
        | .bool false :: s' => lexec maxStack env fuel (code.drop k) s'
        | _ :: _ => .trap (.vm .typeMismatch)
        | [] => .trap (.vm .stackUnderflow)
      else .trap .badJump
  | fuel + 1, .pick d :: code, s =>
      match s[d]? with
      | none => .trap (.vm .stackUnderflow)
      | some v =>
          if s.length < maxStack then lexec maxStack env fuel code (v :: s)
          else .trap (.vm .stackOverflow)
  | fuel + 1, .nip :: code, a :: _ :: s => lexec maxStack env fuel code (a :: s)
  | _ + 1, .nip :: _, _ => .trap (.vm .stackUnderflow)
  | fuel + 1, .loop _ :: code, .nat 0 :: s => lexec maxStack env fuel code s
  | fuel + 1, .loop body :: code, .nat (n + 1) :: s =>
      lexec maxStack env fuel
        (body ++ (.nip :: .op (.pushNat n) :: .loop body :: code)) s
  | _ + 1, .loop _ :: _, _ :: _ => .trap (.vm .typeMismatch)
  | _ + 1, .loop _ :: _, [] => .trap (.vm .stackUnderflow)

/-- Top-level run: empty stack, exactly one result. -/
def lrun (maxStack fuel : Nat) (env : List Value) (code : List LInstr) :
    BOutcome :=
  match lexec maxStack env fuel code [] with
  | .cont [v] f => .cont [v] f
  | .cont _ _ => .trap (.vm .badFinalStack)
  | o => o

mutual
/-- An instruction followed by `n` more instructions of its block
keeps its jumps inside the block; a loop body is its own block. -/
def LInstr.ok : LInstr → Nat → Bool
  | .jmp k, n => decide (k ≤ n)
  | .jmpIfFalse k, n => decide (k ≤ n)
  | .loop body, _ => lcontained body
  | .op _, _ => true
  | .pick _, _ => true
  | .nip, _ => true

/-- Every jump lands inside its own block (or exactly at its end). -/
def lcontained : List LInstr → Bool
  | [] => true
  | i :: rest => i.ok rest.length && lcontained rest
end

/-! ## Structural lemmas -/

theorem LInstr.ok_mono {i : LInstr} {n m : Nat} (h : i.ok n = true)
    (hnm : n ≤ m) : i.ok m = true := by
  cases i <;> simp_all [LInstr.ok] <;> omega

theorem lcontained_cons {i : LInstr} {p : List LInstr} :
    lcontained (i :: p) = true ↔ i.ok p.length = true ∧ lcontained p = true := by
  simp [lcontained]

theorem lcontained_drop : ∀ (p : List LInstr) (k : Nat),
    lcontained p = true → lcontained (p.drop k) = true
  | [], _, _ => by simp [lcontained]
  | _ :: _, 0, h => by simpa using h
  | _ :: p, k + 1, h => by
      simpa using lcontained_drop p k (lcontained_cons.1 h).2

theorem lcontained_append : ∀ (p q : List LInstr),
    lcontained p = true → lcontained q = true → lcontained (p ++ q) = true
  | [], _, _, hq => by simpa using hq
  | i :: p, q, hp, hq => by
      rw [lcontained_cons] at hp
      rw [List.cons_append, lcontained_cons, List.length_append]
      exact ⟨LInstr.ok_mono hp.1 (by omega), lcontained_append p q hp.2 hq⟩

/-- Append decomposition under containment. -/
theorem lexec_append (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (p r : List LInstr) (s : List Value),
      lcontained p = true →
      lexec maxStack env fuel (p ++ r) s =
        (lexec maxStack env fuel p s).andThen
          (fun s' f' => lexec maxStack env f' r s')
  | fuel, [], r, s, _ => by simp [lexec, BOutcome.andThen]
  | 0, _ :: _, r, s, _ => by simp [lexec, BOutcome.andThen]
  | fuel + 1, .op i :: p, r, s, h => by
      have hp := (lcontained_cons.1 h).2
      simp only [List.cons_append, lexec]
      cases step maxStack env i s with
      | error t => rfl
      | ok s' => exact lexec_append maxStack env fuel p r s' hp
  | fuel + 1, .jmp k :: p, r, s, h => by
      obtain ⟨hk, hp⟩ := lcontained_cons.1 h
      simp only [LInstr.ok, decide_eq_true_eq] at hk
      have hk' : k ≤ p.length + r.length := by omega
      simp only [List.cons_append, lexec, List.length_append, hk', hk,
        ↓reduceIte]
      rw [List.drop_append_of_le_length hk]
      exact lexec_append maxStack env fuel (p.drop k) r s
        (lcontained_drop p k hp)
  | fuel + 1, .jmpIfFalse k :: p, r, s, h => by
      obtain ⟨hk, hp⟩ := lcontained_cons.1 h
      simp only [LInstr.ok, decide_eq_true_eq] at hk
      have hk' : k ≤ p.length + r.length := by omega
      simp only [List.cons_append, lexec, List.length_append, hk', hk,
        ↓reduceIte]
      match s with
      | .bool true :: s' => exact lexec_append maxStack env fuel p r s' hp
      | .bool false :: s' =>
          rw [List.drop_append_of_le_length hk]
          exact lexec_append maxStack env fuel (p.drop k) r s'
            (lcontained_drop p k hp)
      | .nat _ :: _ => rfl
      | .int _ :: _ => rfl
      | [] => rfl
  | fuel + 1, .pick d :: p, r, s, h => by
      have hp := (lcontained_cons.1 h).2
      simp only [List.cons_append, lexec]
      cases s[d]? with
      | none => rfl
      | some v =>
          by_cases hs : s.length < maxStack
          · simp only [hs, ↓reduceIte]
            exact lexec_append maxStack env fuel p r (v :: s) hp
          · simp only [hs, ↓reduceIte]; rfl
  | fuel + 1, .nip :: p, r, s, h => by
      have hp := (lcontained_cons.1 h).2
      match s with
      | a :: _ :: s =>
          simp only [List.cons_append, lexec]
          exact lexec_append maxStack env fuel p r (a :: s) hp
      | [] => simp [lexec, BOutcome.andThen]
      | [_] => simp [lexec, BOutcome.andThen]
  | fuel + 1, .loop body :: p, r, s, h => by
      obtain ⟨hb, hp⟩ := lcontained_cons.1 h
      simp only [LInstr.ok] at hb
      match s with
      | .nat 0 :: s =>
          simp only [List.cons_append, lexec]
          exact lexec_append maxStack env fuel p r s hp
      | .nat (n + 1) :: s =>
          simp only [List.cons_append, lexec]
          have hc : lcontained
              (body ++ (.nip :: .op (.pushNat n) :: .loop body :: p)) = true := by
            apply lcontained_append _ _ hb
            simp [lcontained, LInstr.ok, hb, hp]
          have := lexec_append maxStack env fuel _ r s hc
          simpa using this
      | .int _ :: _ => simp [lexec, BOutcome.andThen]
      | .bool _ :: _ => simp [lexec, BOutcome.andThen]
      | [] => simp [lexec, BOutcome.andThen]

/-! ## Compiler -/

/-- Where a context variable lives at run time. -/
inductive Slot where
  /-- Outer environment slot, read with `load i`. -/
  | env (i : Nat)
  /-- Stack slot `d` below the top, read with `pick d`. -/
  | stk (d : Nat)
deriving DecidableEq, Repr

/-- One more value was pushed. -/
def Slot.shift : Slot → Slot
  | .env i => .env i
  | .stk d => .stk (d + 1)

def Slot.get (vals s : List Value) : Slot → Option Value
  | .env i => vals[i]?
  | .stk d => s[d]?

/-- Compile with a slot map `ρ` (indexed by de Bruijn index).
`repeat` compiles when its step is a literal `lam` and the
accumulator is first-order; other closures do not compile. -/
def lcompile : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → List Slot →
    Option (List LInstr)
  | _, _, .litNat n, _ => some [.op (.pushNat n)]
  | _, _, .litInt n, _ => some [.op (.pushInt n)]
  | _, _, .litBool b, _ => some [.op (.pushBool b)]
  | _, τ, .var x, ρ =>
      if firstOrder τ then
        match ρ[x.index]? with
        | some (.env i) => some [.op (.load i)]
        | some (.stk d) => some [.pick d]
        | none => none
      else none
  | _, _, .lam _, _ => none
  | _, _, .app _ _, _ => none
  | _, _, .ite c t e, ρ =>
      match lcompile c ρ, lcompile t ρ, lcompile e ρ with
      | some cc, some ct, some ce =>
          some (cc ++ (.jmpIfFalse (ct.length + 1) ::
            (ct ++ (.jmp ce.length :: ce))))
      | _, _, _ => none
  | _, _, .add a b, ρ =>
      match lcompile a ρ, lcompile b (ρ.map Slot.shift) with
      | some ca, some cb => some (ca ++ (cb ++ [.op .add]))
      | _, _ => none
  | _, _, .sub a b, ρ =>
      match lcompile a ρ, lcompile b (ρ.map Slot.shift) with
      | some ca, some cb => some (ca ++ (cb ++ [.op .sub]))
      | _, _ => none
  | _, _, .mul a b, ρ =>
      match lcompile a ρ, lcompile b (ρ.map Slot.shift) with
      | some ca, some cb => some (ca ++ (cb ++ [.op .mul]))
      | _, _ => none
  | _, _, .lt a b, ρ =>
      match lcompile a ρ, lcompile b (ρ.map Slot.shift) with
      | some ca, some cb => some (ca ++ (cb ++ [.op .lt]))
      | _, _ => none
  | _, _, .eqNat a b, ρ =>
      match lcompile a ρ, lcompile b (ρ.map Slot.shift) with
      | some ca, some cb => some (ca ++ (cb ++ [.op .eqNat]))
      | _, _ => none
  | _, τ, .repeat count (.lam body) init, ρ =>
      if firstOrder τ then
        match lcompile init ρ, lcompile count (ρ.map Slot.shift),
            lcompile body (.stk 0 :: ρ.map Slot.shift) with
        | some ci, some cc, some cb => some (ci ++ (cc ++ [.loop cb]))
        | _, _, _ => none
      else none
  | _, _, .repeat _ _ _, _ => none

/-- Fuel of a loop: one `loop` entry per iteration plus the final
fall-through, and per iteration the body's own cost at that
iteration's accumulator plus `nip` and the counter push. -/
def loopCost {α : Type} (f : α → Nat) (g : α → α) : Nat → α → Nat
  | 0, _ => 1
  | n + 1, a => 1 + f a + 2 + loopCost f g n (g a)

/-- Exact fuel of the path actually taken. -/
def lcost : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Env Γ → Nat
  | _, _, .litNat _, _ => 1
  | _, _, .litInt _, _ => 1
  | _, _, .litBool _, _ => 1
  | _, _, .var _, _ => 1
  | _, _, .lam _, _ => 0
  | _, _, .app _ _, _ => 0
  | _, _, .ite c t e, env =>
      match c.eval env with
      | true => lcost c env + 1 + (lcost t env + 1)
      | false => lcost c env + 1 + lcost e env
  | _, _, .add a b, env => lcost a env + lcost b env + 1
  | _, _, .sub a b, env => lcost a env + lcost b env + 1
  | _, _, .mul a b, env => lcost a env + lcost b env + 1
  | _, _, .lt a b, env => lcost a env + lcost b env + 1
  | _, _, .eqNat a b, env => lcost a env + lcost b env + 1
  | _, _, .repeat count (.lam body) init, env =>
      lcost init env + lcost count env +
        loopCost (fun a => lcost body (.cons a env))
          (fun a => body.eval (.cons a env)) (count.eval env) (init.eval env)
  | _, _, .repeat _ _ _, _ => 0

/-- Stack room needed above the initial stack. -/
def ldepth : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Nat
  | _, _, .litNat _ => 1
  | _, _, .litInt _ => 1
  | _, _, .litBool _ => 1
  | _, _, .var _ => 1
  | _, _, .lam _ => 0
  | _, _, .app _ _ => 0
  | _, _, .ite c t e => max (ldepth c) (max (ldepth t) (ldepth e))
  | _, _, .add a b => max (ldepth a) (ldepth b + 1)
  | _, _, .sub a b => max (ldepth a) (ldepth b + 1)
  | _, _, .mul a b => max (ldepth a) (ldepth b + 1)
  | _, _, .lt a b => max (ldepth a) (ldepth b + 1)
  | _, _, .eqNat a b => max (ldepth a) (ldepth b + 1)
  | _, _, .repeat count (.lam body) init =>
      max (ldepth init) (max (ldepth count + 1) (max (ldepth body + 1) 2))
  | _, _, .repeat _ _ _ => 0

/-- Slot map of a top-level context: variable `i` is outer slot `i`. -/
def topSlots (n : Nat) : List Slot := (List.range n).map Slot.env

/-! ## Slot invariant -/

/-- Every first-order variable's slot holds the encoding of its
denotational value. -/
def LocOK {Γ : List Ty} (ρ : List Slot) (env : Env Γ) (vals s : List Value) :
    Prop :=
  ∀ (σ : Ty) (x : Var Γ σ) (sl : Slot) (v : Value),
    ρ[x.index]? = some sl → valueOf σ (x.lookup env) = some v →
      sl.get vals s = some v

theorem LocOK.shift {Γ : List Ty} {ρ : List Slot} {env : Env Γ}
    {vals s : List Value} (H : LocOK ρ env vals s) (w : Value) :
    LocOK (ρ.map Slot.shift) env vals (w :: s) := by
  intro σ x sl v h hv
  rw [List.getElem?_map] at h
  cases h0 : ρ[x.index]? with
  | none => simp [h0] at h
  | some sl0 =>
      simp only [h0, Option.map_some, Option.some.injEq] at h
      subst h
      have := H σ x sl0 v h0 hv
      cases sl0 <;> simpa [Slot.shift, Slot.get] using this

theorem LocOK.bind {Γ : List Ty} {τ : Ty} {ρ : List Slot} {env : Env Γ}
    {vals s : List Value} (H : LocOK ρ env vals s) {a : τ.denote}
    {av : Value} (ha : valueOf τ a = some av) :
    LocOK (.stk 0 :: ρ.map Slot.shift) (.cons a env) vals (av :: s) := by
  intro σ x sl v h hv
  cases x with
  | zero =>
      simp only [Var.index, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [Var.lookup] at hv
      rw [ha] at hv
      simp [Slot.get, hv]
  | succ x =>
      simp only [Var.index, List.getElem?_cons_succ] at h
      exact H.shift av σ x sl v h (by simpa [Var.lookup] using hv)

theorem LocOK.top {Γ : List Ty} {env : Env Γ} {vals : List Value}
    (henv : envValues env = some vals) (s : List Value) :
    LocOK (topSlots Γ.length) env vals s := by
  intro σ x sl v h hv
  simp only [topSlots, List.getElem?_map] at h
  cases hr : (List.range Γ.length)[x.index]? with
  | none => simp [hr] at h
  | some j =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      have hj : x.index = j := by
        simp [List.getElem?_eq_some_iff] at hr; omega
      subst hj
      exact envValues_lookup x env henv hv

/-! ## Correctness -/

theorem lexec_seq {maxStack : Nat} {vals : List Value} {p r : List LInstr}
    {s s₁ : List Value} {F G : Nat} (hp : lcontained p = true)
    (h : lexec maxStack vals F p s = .cont s₁ G) :
    lexec maxStack vals F (p ++ r) s = lexec maxStack vals G r s₁ := by
  rw [lexec_append _ _ _ _ _ _ hp, h]; rfl

/-- Compiler correctness with exact fuel, in front of any following
code (via `lexec_append`). -/
theorem lcompile_spec : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (ρ : List Slot) (env : Env Γ) (vals : List Value)
    {code : List LInstr} {val : Value},
    lcompile e ρ = some code → valueOf τ (e.eval env) = some val →
    lcontained code = true ∧
      ∀ (maxStack fuel : Nat) (s : List Value), LocOK ρ env vals s →
        s.length + ldepth e ≤ maxStack →
        lexec maxStack vals (lcost e env + fuel) code s = .cont (val :: s) fuel
  | _, _, .litNat n, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨rfl, fun maxStack fuel s _ hs => ?_⟩
      simp only [ldepth] at hs
      rw [show lcost (Expr.litNat (Γ := _) n) env + fuel = fuel + 1 by simp [lcost]; omega]
      simp [lexec, step, show s.length < maxStack by omega]
  | _, _, .litInt n, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨rfl, fun maxStack fuel s _ hs => ?_⟩
      simp only [ldepth] at hs
      rw [show lcost (Expr.litInt (Γ := _) n) env + fuel = fuel + 1 by simp [lcost]; omega]
      simp [lexec, step, show s.length < maxStack by omega]
  | _, _, .litBool b, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨rfl, fun maxStack fuel s _ hs => ?_⟩
      simp only [ldepth] at hs
      rw [show lcost (Expr.litBool (Γ := _) b) env + fuel = fuel + 1 by simp [lcost]; omega]
      simp [lexec, step, show s.length < maxStack by omega]
  | _, σ, .var x, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      split at hcomp
      · cases hsl : ρ[x.index]? with
        | none => simp [hsl] at hcomp
        | some sl =>
          cases sl with
          | env i =>
              simp only [hsl, Option.some.injEq] at hcomp; subst hcomp
              refine ⟨rfl, fun maxStack fuel s H hs => ?_⟩
              have hg := H σ x (.env i) val hsl hval
              simp only [Slot.get] at hg
              simp only [ldepth] at hs
              rw [show lcost (Expr.var x) env + fuel = fuel + 1 by simp [lcost]; omega]
              simp [lexec, step, hg, show s.length < maxStack by omega]
          | stk d =>
              simp only [hsl, Option.some.injEq] at hcomp; subst hcomp
              refine ⟨rfl, fun maxStack fuel s H hs => ?_⟩
              have hg := H σ x (.stk d) val hsl hval
              simp only [Slot.get] at hg
              simp only [ldepth] at hs
              rw [show lcost (Expr.var x) env + fuel = fuel + 1 by simp [lcost]; omega]
              simp [lexec, hg, show s.length < maxStack by omega]
      · simp at hcomp
  | _, _, .lam _, _, _, _, _, _, hcomp, _ => by simp [lcompile] at hcomp
  | _, _, .app _ _, _, _, _, _, _, hcomp, _ => by simp [lcompile] at hcomp
  | _, _, .ite c t e, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      cases hcc : lcompile c ρ with
      | none => simp [hcc] at hcomp
      | some cc =>
      cases hct : lcompile t ρ with
      | none => simp [hcc, hct] at hcomp
      | some ct =>
      cases hce : lcompile e ρ with
      | none => simp [hcc, hct, hce] at hcomp
      | some ce =>
      simp only [hcc, hct, hce, Option.some.injEq] at hcomp
      subst hcomp
      have hfo := firstOrder_of_valueOf hval
      obtain ⟨vt, hvt⟩ := valueOf_some_of_firstOrder hfo (t.eval env)
      obtain ⟨ve, hve⟩ := valueOf_some_of_firstOrder hfo (e.eval env)
      obtain ⟨Cc, Rc⟩ := lcompile_spec c ρ env vals hcc (val := .bool (c.eval env)) rfl
      obtain ⟨Ct, Rt⟩ := lcompile_spec t ρ env vals hct hvt
      obtain ⟨Ce, Re⟩ := lcompile_spec e ρ env vals hce hve
      have hC : lcontained (cc ++ (.jmpIfFalse (ct.length + 1) ::
          (ct ++ (.jmp ce.length :: ce)))) = true := by
        apply lcontained_append _ _ Cc
        rw [lcontained_cons]
        refine ⟨by simp [LInstr.ok], lcontained_append _ _ Ct ?_⟩
        rw [lcontained_cons]
        exact ⟨by simp [LInstr.ok], Ce⟩
      refine ⟨hC, fun maxStack fuel s H hs => ?_⟩
      simp only [ldepth] at hs
      cases hb : c.eval env with
      | true =>
          have hv : val = vt := by
            rw [Expr.eval, hb] at hval; simp only at hval; rw [hval] at hvt
            exact Option.some.inj hvt
          subst hv
          simp only [lcost, hb]
          rw [show lcost c env + 1 + (lcost t env + 1) + fuel =
              lcost c env + ((lcost t env + (fuel + 1)) + 1) by omega,
            lexec_seq Cc (Rc maxStack _ s H (by omega))]
          rw [hb]
          simp only [lexec, List.length_append, List.length_cons,
            show ct.length + 1 ≤ ct.length + (ce.length + 1) by omega, ↓reduceIte]
          rw [lexec_seq Ct (Rt maxStack _ s H (by omega))]
          simp [lexec]
      | false =>
          have hv : val = ve := by
            rw [Expr.eval, hb] at hval; simp only at hval; rw [hval] at hve
            exact Option.some.inj hve
          subst hv
          simp only [lcost, hb]
          rw [show lcost c env + 1 + lcost e env + fuel =
              lcost c env + ((lcost e env + fuel) + 1) by omega,
            lexec_seq Cc (Rc maxStack _ s H (by omega))]
          rw [hb]
          simp only [lexec, List.length_append, List.length_cons,
            show ct.length + 1 ≤ ct.length + (ce.length + 1) by omega, ↓reduceIte]
          rw [show ct.length + 1 = (ct ++ [LInstr.jmp ce.length]).length by simp,
            show ct ++ LInstr.jmp ce.length :: ce = (ct ++ [LInstr.jmp ce.length]) ++ ce by simp,
            List.drop_left]
          exact Re maxStack fuel s H (by omega)
  | _, _, .add a b, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨Ca, Ra⟩ := lcompile_spec a ρ env vals hca (val := .int (a.eval env)) rfl
      obtain ⟨Cb, Rb⟩ := lcompile_spec b (ρ.map Slot.shift) env vals hcb (val := .int (b.eval env)) rfl
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨lcontained_append _ _ Ca (lcontained_append _ _ Cb (by simp [lcontained, LInstr.ok])), ?_⟩
      intro maxStack fuel s H hs
      simp only [ldepth] at hs
      simp only [lcost]
      rw [show lcost a env + lcost b env + 1 + fuel = lcost a env + (lcost b env + (fuel + 1)) by omega,
        lexec_seq Ca (Ra maxStack _ s H (by omega)),
        lexec_seq Cb (Rb maxStack _ _ (H.shift _) (by simp; omega))]
      simp [lexec, step]
  | _, _, .sub a b, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨Ca, Ra⟩ := lcompile_spec a ρ env vals hca (val := .int (a.eval env)) rfl
      obtain ⟨Cb, Rb⟩ := lcompile_spec b (ρ.map Slot.shift) env vals hcb (val := .int (b.eval env)) rfl
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨lcontained_append _ _ Ca (lcontained_append _ _ Cb (by simp [lcontained, LInstr.ok])), ?_⟩
      intro maxStack fuel s H hs
      simp only [ldepth] at hs
      simp only [lcost]
      rw [show lcost a env + lcost b env + 1 + fuel = lcost a env + (lcost b env + (fuel + 1)) by omega,
        lexec_seq Ca (Ra maxStack _ s H (by omega)),
        lexec_seq Cb (Rb maxStack _ _ (H.shift _) (by simp; omega))]
      simp [lexec, step]
  | _, _, .mul a b, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨Ca, Ra⟩ := lcompile_spec a ρ env vals hca (val := .int (a.eval env)) rfl
      obtain ⟨Cb, Rb⟩ := lcompile_spec b (ρ.map Slot.shift) env vals hcb (val := .int (b.eval env)) rfl
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨lcontained_append _ _ Ca (lcontained_append _ _ Cb (by simp [lcontained, LInstr.ok])), ?_⟩
      intro maxStack fuel s H hs
      simp only [ldepth] at hs
      simp only [lcost]
      rw [show lcost a env + lcost b env + 1 + fuel = lcost a env + (lcost b env + (fuel + 1)) by omega,
        lexec_seq Ca (Ra maxStack _ s H (by omega)),
        lexec_seq Cb (Rb maxStack _ _ (H.shift _) (by simp; omega))]
      simp [lexec, step]
  | _, _, .lt a b, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨Ca, Ra⟩ := lcompile_spec a ρ env vals hca (val := .int (a.eval env)) rfl
      obtain ⟨Cb, Rb⟩ := lcompile_spec b (ρ.map Slot.shift) env vals hcb (val := .int (b.eval env)) rfl
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨lcontained_append _ _ Ca (lcontained_append _ _ Cb (by simp [lcontained, LInstr.ok])), ?_⟩
      intro maxStack fuel s H hs
      simp only [ldepth] at hs
      simp only [lcost]
      rw [show lcost a env + lcost b env + 1 + fuel = lcost a env + (lcost b env + (fuel + 1)) by omega,
        lexec_seq Ca (Ra maxStack _ s H (by omega)),
        lexec_seq Cb (Rb maxStack _ _ (H.shift _) (by simp; omega))]
      simp [lexec, step]
  | _, _, .eqNat a b, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨Ca, Ra⟩ := lcompile_spec a ρ env vals hca (val := .nat (a.eval env)) rfl
      obtain ⟨Cb, Rb⟩ := lcompile_spec b (ρ.map Slot.shift) env vals hcb (val := .nat (b.eval env)) rfl
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨lcontained_append _ _ Ca (lcontained_append _ _ Cb (by simp [lcontained, LInstr.ok])), ?_⟩
      intro maxStack fuel s H hs
      simp only [ldepth] at hs
      simp only [lcost]
      rw [show lcost a env + lcost b env + 1 + fuel = lcost a env + (lcost b env + (fuel + 1)) by omega,
        lexec_seq Ca (Ra maxStack _ s H (by omega)),
        lexec_seq Cb (Rb maxStack _ _ (H.shift _) (by simp; omega))]
      simp [lexec, step]
  | _, τ, .repeat count (.lam body) init, ρ, env, vals, code, val, hcomp, hval => by
      simp only [lcompile] at hcomp
      split at hcomp
      case isFalse => simp at hcomp
      case isTrue hfo =>
      cases hci : lcompile init ρ with
      | none => simp [hci] at hcomp
      | some ci =>
      cases hcc : lcompile count (ρ.map Slot.shift) with
      | none => simp [hci, hcc] at hcomp
      | some cc =>
      cases hcb : lcompile body (.stk 0 :: ρ.map Slot.shift) with
      | none => simp [hci, hcc, hcb] at hcomp
      | some cb =>
      simp only [hci, hcc, hcb, Option.some.injEq] at hcomp; subst hcomp
      obtain ⟨vi, hvi⟩ := valueOf_some_of_firstOrder hfo (init.eval env)
      obtain ⟨Ci, Ri⟩ := lcompile_spec init ρ env vals hci hvi
      obtain ⟨Cc, Rc⟩ := lcompile_spec count (ρ.map Slot.shift) env vals hcc
        (val := .nat (count.eval env)) rfl
      have Cb : lcontained cb = true := by
        obtain ⟨vb, hvb⟩ := valueOf_some_of_firstOrder hfo
          (body.eval (.cons (init.eval env) env))
        exact (lcompile_spec body _ _ vals hcb hvb).1
      refine ⟨lcontained_append _ _ Ci (lcontained_append _ _ Cc
        (by simp [lcontained, LInstr.ok, Cb])), ?_⟩
      intro maxStack fuel s H hs
      simp only [ldepth] at hs
      -- the loop itself, by induction on the remaining count
      have loopRun : ∀ (n : Nat) (a : τ.denote) (av : Value) (fv : Value) (rest : List LInstr) (F : Nat),
          valueOf τ a = some av →
          valueOf τ (iterate n (fun v => body.eval (.cons v env)) a) = some fv →
          lexec maxStack vals
            (loopCost (fun a => lcost body (.cons a env))
              (fun a => body.eval (.cons a env)) n a + F)
            (.loop cb :: rest) (.nat n :: av :: s) =
            lexec maxStack vals F rest (fv :: s) := by
        intro n
        induction n with
        | zero =>
            intro a av fv rest F ha hf
            simp only [iterate] at hf
            rw [ha] at hf; cases hf
            rw [show loopCost (fun a => lcost body (.cons a env))
              (fun a => body.eval (.cons a env)) 0 a + F = F + 1 by simp [loopCost]; omega]
            simp [lexec]
        | succ n ih =>
            intro a av fv rest F ha hf
            obtain ⟨av', ha'⟩ := valueOf_some_of_firstOrder hfo
              (body.eval (.cons a env))
            obtain ⟨-, Rb⟩ := lcompile_spec body _ _ vals hcb ha'
            simp only [loopCost]
            rw [show 1 + lcost body (.cons a env) + 2 +
                loopCost (fun a => lcost body (.cons a env))
                  (fun a => body.eval (.cons a env)) n (body.eval (.cons a env)) + F =
                (lcost body (.cons a env) +
                  ((loopCost (fun a => lcost body (.cons a env))
                  (fun a => body.eval (.cons a env)) n (body.eval (.cons a env)) + F) + 1 + 1)) + 1
                by omega]
            simp only [lexec]
            rw [lexec_seq Cb (Rb maxStack _ (av :: s) (H.bind ha) (by simp; omega))]
            simp only [lexec, step, List.length_cons,
              show s.length + 1 < maxStack by omega, ↓reduceIte]
            exact ih _ av' fv rest F ha' (by simpa [iterate] using hf)
      simp only [lcost]
      rw [show lcost init env + lcost count env +
            loopCost (fun a => lcost body (.cons a env))
              (fun a => body.eval (.cons a env)) (count.eval env) (init.eval env) + fuel =
          lcost init env + (lcost count env +
            (loopCost (fun a => lcost body (.cons a env))
              (fun a => body.eval (.cons a env)) (count.eval env) (init.eval env) + fuel)) by omega,
        lexec_seq Ci (Ri maxStack _ s H (by omega)),
        lexec_seq Cc (Rc maxStack _ _ (H.shift _) (by simp; omega)),
        loopRun _ _ _ val [] fuel hvi (by simpa [Expr.eval] using hval)]
      simp [lexec]
  | _, _, .repeat _ (.var _) _, _, _, _, _, _, hcomp, _ => by simp [lcompile] at hcomp
  | _, _, .repeat _ (.app _ _) _, _, _, _, _, _, hcomp, _ => by simp [lcompile] at hcomp
  | _, _, .repeat _ (.ite _ _ _) _, _, _, _, _, _, hcomp, _ => by simp [lcompile] at hcomp
  | _, _, .repeat _ (.repeat _ _ _) _, _, _, _, _, _, hcomp, _ => by simp [lcompile] at hcomp

/-- Top-level run: exactly `lcost e env` fuel is consumed. -/
theorem lrun_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack fuel : Nat) (hs : ldepth e ≤ maxStack) :
    lrun maxStack (lcost e env + fuel) vals code = .cont [val] fuel := by
  obtain ⟨-, R⟩ := lcompile_spec e _ env vals hcomp hval
  simp only [lrun, R maxStack fuel [] (LocOK.top henv []) (by simpa using hs)]

/-- Correctness in front of arbitrary following code. -/
theorem lcompile_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack fuel : Nat) (rest : List LInstr) (s : List Value)
    (hs : s.length + ldepth e ≤ maxStack) :
    lexec maxStack vals (lcost e env + fuel) (code ++ rest) s =
      lexec maxStack vals fuel rest (val :: s) := by
  obtain ⟨C, R⟩ := lcompile_spec e _ env vals hcomp hval
  exact lexec_seq C (R maxStack fuel s (LocOK.top henv s) hs)

/-! ### Fuel minimality -/

/-- Extra fuel is passed through unchanged: a continuation at fuel `f`
is the same continuation at `f + d` with `d` more left. -/
theorem lexec_shift (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List LInstr) (s s' : List Value) (fuel' d : Nat),
      lexec maxStack env fuel code s = .cont s' fuel' →
      lexec maxStack env (fuel + d) code s = .cont s' (fuel' + d) := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' d h
      cases code with
      | nil =>
          simp only [lexec, BOutcome.cont.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, by omega⟩
      | cons i code => cases i <;> simp [lexec] at h
  | succ f ih =>
      intro code s s' fuel' d h
      rw [show f + 1 + d = (f + d) + 1 by omega]
      cases code with
      | nil =>
          simp only [lexec, BOutcome.cont.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, by omega⟩
      | cons i code =>
          cases i with
          | op i =>
              simp only [lexec] at h ⊢
              cases hs : step maxStack env i s with
              | error t => simp [hs] at h
              | ok s'' => simp only [hs] at h ⊢; exact ih _ _ _ _ _ h
          | jmp k =>
              simp only [lexec] at h ⊢
              split at h
              · rename_i hk; simp only [hk, ↓reduceIte]; exact ih _ _ _ _ _ h
              · simp at h
          | jmpIfFalse k =>
              simp only [lexec] at h ⊢
              split at h
              · rename_i hk; simp only [hk, ↓reduceIte]
                match s, h with
                | .bool true :: _, h => exact ih _ _ _ _ _ h
                | .bool false :: _, h => exact ih _ _ _ _ _ h
                | .nat _ :: _, h => simp at h
                | .int _ :: _, h => simp at h
                | [], h => simp at h
              · simp at h
          | pick k =>
              simp only [lexec] at h ⊢
              cases hk : s[k]? with
              | none => simp [hk] at h
              | some v =>
                  simp only [hk] at h ⊢
                  split at h
                  · rename_i hk; simp only [hk, ↓reduceIte]; exact ih _ _ _ _ _ h
                  · simp at h
          | nip =>
              match s, h with
              | a :: _ :: _, h => simp only [lexec] at h ⊢; exact ih _ _ _ _ _ h
              | [_], h => simp [lexec] at h
              | [], h => simp [lexec] at h
          | loop body =>
              match s, h with
              | .nat 0 :: _, h => simp only [lexec] at h ⊢; exact ih _ _ _ _ _ h
              | .nat (_ + 1) :: _, h => simp only [lexec] at h ⊢; exact ih _ _ _ _ _ h
              | .int _ :: _, h => simp [lexec] at h
              | .bool _ :: _, h => simp [lexec] at h
              | [], h => simp [lexec] at h

/-- Fuel minimality: with less than `lcost e env` fuel the compiled
program never finishes (it runs out of fuel or traps), so `lcost` is
the exact fuel the jump VM needs for this program and input. -/
theorem lrun_fuel_minimal {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack fuel : Nat) (hs : ldepth e ≤ maxStack)
    (hf : fuel < lcost e env) (s' : List Value) (fuel' : Nat) :
    lrun maxStack fuel vals code ≠ .cont s' fuel' := by
  intro h
  have h₁ : lexec maxStack vals fuel code [] = .cont s' fuel' := by
    simp only [lrun] at h
    split at h <;> simp_all
  have h₂ := lexec_shift maxStack vals fuel code [] s' fuel' (lcost e env) h₁
  obtain ⟨-, R⟩ := lcompile_spec e _ env vals hcomp hval
  have h₃ := R maxStack fuel [] (LocOK.top henv []) (by simpa using hs)
  rw [Nat.add_comm fuel] at h₂
  rw [h₂] at h₃
  simp only [BOutcome.cont.injEq] at h₃
  omega

end AxiomVM
