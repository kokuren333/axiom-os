import AxiomVM.Loop

/-!
# Resumable, frame-sliced execution of loop-VM code (lane 5)

Thread 13 (axiom-engine middleware): a host calls the judgement core
once per frame with a fuel slice `k`.  `lexec` reports `outOfFuel` and
forgets where it was; `lresume` instead returns `yield code stack`, the
exact machine state to continue from.

* `lresume_toOutcome`: forgetting the yielded state gives `lexec`
  back exactly (`yield` ↦ `outOfFuel`), so every `lexec` theorem
  (correctness, exact cost `lcost`, minimality) applies.
* `lresume_add`: running `a + b` fuel in one call is the same as
  running `a`, then resuming the yielded state with `b`
  (finished and trapped runs keep the extra fuel or the trap).
* `runSlices_eq`: any list of per-frame slices `k₁, …, kₙ` gives the
  same result as one call with `k₁ + ⋯ + kₙ`: result, leftover fuel,
  trap reason and yielded state do not depend on how the host splits
  the fuel across frames.
* `runSlices_correct`: for `lcompile`d code, slices summing to at
  least `lcost e env` finish with the denotational value.
-/

namespace AxiomVM

/-- Result of a resumable run. -/
inductive LResult where
  /-- The code ran to its end with this stack and fuel to spare. -/
  | done (stack : List Value) (fuel : Nat)
  /-- Fuel ran out; resume with this code and stack. -/
  | yield (code : List LInstr) (stack : List Value)
  /-- Machine-readable stop reason. -/
  | trap (t : BTrap)

/-- `lexec` that returns its state instead of `outOfFuel`. -/
def lresume (maxStack : Nat) (env : List Value) :
    Nat → List LInstr → List Value → LResult
  | fuel, [], s => .done s fuel
  | 0, code@(_ :: _), s => .yield code s
  | fuel + 1, .op i :: code, s =>
      match step maxStack env i s with
      | .error t => .trap (.vm t)
      | .ok s' => lresume maxStack env fuel code s'
  | fuel + 1, .jmp k :: code, s =>
      if k ≤ code.length then lresume maxStack env fuel (code.drop k) s
      else .trap .badJump
  | fuel + 1, .jmpIfFalse k :: code, s =>
      if k ≤ code.length then
        match s with
        | .bool true :: s' => lresume maxStack env fuel code s'
        | .bool false :: s' => lresume maxStack env fuel (code.drop k) s'
        | _ :: _ => .trap (.vm .typeMismatch)
        | [] => .trap (.vm .stackUnderflow)
      else .trap .badJump
  | fuel + 1, .pick d :: code, s =>
      match s[d]? with
      | none => .trap (.vm .stackUnderflow)
      | some v =>
          if s.length < maxStack then lresume maxStack env fuel code (v :: s)
          else .trap (.vm .stackOverflow)
  | fuel + 1, .nip :: code, a :: _ :: s => lresume maxStack env fuel code (a :: s)
  | _ + 1, .nip :: _, _ => .trap (.vm .stackUnderflow)
  | fuel + 1, .loop _ :: code, .nat 0 :: s => lresume maxStack env fuel code s
  | fuel + 1, .loop body :: code, .nat (n + 1) :: s =>
      lresume maxStack env fuel
        (body ++ (.nip :: .op (.pushNat n) :: .loop body :: code)) s
  | _ + 1, .loop _ :: _, _ :: _ => .trap (.vm .typeMismatch)
  | _ + 1, .loop _ :: _, [] => .trap (.vm .stackUnderflow)

/-- Forget the yielded state. -/
def LResult.toOutcome : LResult → BOutcome
  | .done s f => .cont s f
  | .yield _ _ => .outOfFuel
  | .trap t => .trap t

/-- Continue a result with `b` more fuel. -/
def LResult.resume (maxStack : Nat) (env : List Value) (b : Nat) :
    LResult → LResult
  | .done s f => .done s (f + b)
  | .yield code s => lresume maxStack env b code s
  | .trap t => .trap t

theorem lresume_toOutcome (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List LInstr) (s : List Value),
      (lresume maxStack env fuel code s).toOutcome = lexec maxStack env fuel code s := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s
      cases code with
      | nil => simp [lresume, lexec, LResult.toOutcome]
      | cons i code => cases i <;> simp [lresume, lexec, LResult.toOutcome]
  | succ f ih =>
      intro code s
      cases code with
      | nil => simp [lresume, lexec, LResult.toOutcome]
      | cons i code =>
          cases i with
          | op i =>
              simp only [lresume, lexec]
              cases hs : step maxStack env i s with
              | error t => simp [LResult.toOutcome]
              | ok s' => exact ih _ _
          | jmp k =>
              simp only [lresume, lexec]
              by_cases hk : k ≤ code.length
              · simp only [hk, ↓reduceIte]; exact ih _ _
              · simp [hk, LResult.toOutcome]
          | jmpIfFalse k =>
              simp only [lresume, lexec]
              by_cases hk : k ≤ code.length
              · simp only [hk, ↓reduceIte]
                match s with
                | .bool true :: _ => exact ih _ _
                | .bool false :: _ => exact ih _ _
                | .nat _ :: _ => simp [LResult.toOutcome]
                | .int _ :: _ => simp [LResult.toOutcome]
                | [] => simp [LResult.toOutcome]
              · simp [hk, LResult.toOutcome]
          | pick d =>
              simp only [lresume, lexec]
              cases hd : s[d]? with
              | none => simp [LResult.toOutcome]
              | some v =>
                  by_cases hl : s.length < maxStack
                  · simp only [hl, ↓reduceIte]; exact ih _ _
                  · simp [hl, LResult.toOutcome]
          | nip =>
              match s with
              | _ :: _ :: _ => simp only [lresume, lexec]; exact ih _ _
              | [_] => simp [lresume, lexec, LResult.toOutcome]
              | [] => simp [lresume, lexec, LResult.toOutcome]
          | loop body =>
              match s with
              | .nat 0 :: _ => simp only [lresume, lexec]; exact ih _ _
              | .nat (_ + 1) :: _ => simp only [lresume, lexec]; exact ih _ _
              | .int _ :: _ => simp [lresume, lexec, LResult.toOutcome]
              | .bool _ :: _ => simp [lresume, lexec, LResult.toOutcome]
              | [] => simp [lresume, lexec, LResult.toOutcome]

/-- Splitting the fuel of one call into two consecutive calls changes
nothing. -/
theorem lresume_add (maxStack : Nat) (env : List Value) :
    ∀ (a b : Nat) (code : List LInstr) (s : List Value),
      lresume maxStack env (a + b) code s =
        (lresume maxStack env a code s).resume maxStack env b := by
  intro a
  induction a with
  | zero =>
      intro b code s
      cases code with
      | nil => simp [lresume, LResult.resume]
      | cons i code => simp [lresume, LResult.resume]
  | succ f ih =>
      intro b code s
      rw [show f + 1 + b = (f + b) + 1 by omega]
      cases code with
      | nil => simp [lresume, LResult.resume]; omega
      | cons i code =>
          cases i with
          | op i =>
              simp only [lresume]
              cases hs : step maxStack env i s with
              | error t => simp [LResult.resume]
              | ok s' => exact ih _ _ _
          | jmp k =>
              simp only [lresume]
              by_cases hk : k ≤ code.length
              · simp only [hk, ↓reduceIte]; exact ih _ _ _
              · simp [hk, LResult.resume]
          | jmpIfFalse k =>
              simp only [lresume]
              by_cases hk : k ≤ code.length
              · simp only [hk, ↓reduceIte]
                match s with
                | .bool true :: _ => exact ih _ _ _
                | .bool false :: _ => exact ih _ _ _
                | .nat _ :: _ => simp [LResult.resume]
                | .int _ :: _ => simp [LResult.resume]
                | [] => simp [LResult.resume]
              · simp [hk, LResult.resume]
          | pick d =>
              simp only [lresume]
              cases hd : s[d]? with
              | none => simp [LResult.resume]
              | some v =>
                  by_cases hl : s.length < maxStack
                  · simp only [hl, ↓reduceIte]; exact ih _ _ _
                  · simp [hl, LResult.resume]
          | nip =>
              match s with
              | _ :: _ :: _ => simp only [lresume]; exact ih _ _ _
              | [_] => simp [lresume, LResult.resume]
              | [] => simp [lresume, LResult.resume]
          | loop body =>
              match s with
              | .nat 0 :: _ => simp only [lresume]; exact ih _ _ _
              | .nat (_ + 1) :: _ => simp only [lresume]; exact ih _ _ _
              | .int _ :: _ => simp [lresume, LResult.resume]
              | .bool _ :: _ => simp [lresume, LResult.resume]
              | [] => simp [lresume, LResult.resume]

/-- The host's frame loop: start a run, then resume it once per slice. -/
def runSlices (maxStack : Nat) (env : List Value) :
    List Nat → List LInstr → List Value → LResult
  | [], code, s => lresume maxStack env 0 code s
  | k :: ks, code, s =>
      runSlicesFrom maxStack env ks (lresume maxStack env k code s)
where
  runSlicesFrom (maxStack : Nat) (env : List Value) :
      List Nat → LResult → LResult
    | [], r => r
    | k :: ks, r => runSlicesFrom maxStack env ks (r.resume maxStack env k)

theorem runSlicesFrom_eq (maxStack : Nat) (env : List Value) :
    ∀ (ks : List Nat) (a : Nat) (code : List LInstr) (s : List Value),
      runSlices.runSlicesFrom maxStack env ks (lresume maxStack env a code s) =
        lresume maxStack env (a + ks.sum) code s := by
  intro ks
  induction ks with
  | nil => intro a code s; simp [runSlices.runSlicesFrom]
  | cons k ks ih =>
      intro a code s
      simp only [runSlices.runSlicesFrom, List.sum_cons]
      rw [← lresume_add, ih]
      congr 1
      omega

/-- Slicing invariance: any split of the fuel into frames gives the
same result as one call with the total. -/
theorem runSlices_eq (maxStack : Nat) (env : List Value) :
    ∀ (ks : List Nat) (code : List LInstr) (s : List Value),
      runSlices maxStack env ks code s = lresume maxStack env ks.sum code s
  | [], code, s => by simp [runSlices]
  | k :: ks, code, s => by
      simp only [runSlices, List.sum_cons]
      exact runSlicesFrom_eq maxStack env ks k code s

open AxiomLang in
/-- For `lcompile`d code, slices whose sum reaches `lcost e env`
finish with the denotational value and the surplus fuel. -/
theorem runSlices_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack : Nat) (hs : ldepth e ≤ maxStack)
    (ks : List Nat) (hk : lcost e env ≤ ks.sum) :
    (runSlices maxStack vals ks code []).toOutcome =
      .cont [val] (ks.sum - lcost e env) := by
  rw [runSlices_eq, lresume_toOutcome]
  obtain ⟨-, R⟩ := lcompile_spec e _ env vals hcomp hval
  have := R maxStack (ks.sum - lcost e env) [] (LocOK.top henv []) (by simpa using hs)
  rwa [show lcost e env + (ks.sum - lcost e env) = ks.sum by omega] at this

end AxiomVM
