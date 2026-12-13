import AxiomProofs.PeakFormula
import AxiomProofs.GuestStackColumns
import AxiomProofs.PrettyPrint
import AxiomLang.Parser

/-! Lane 3 round 92 adversarial: attack lane 4 research (157) on
    dot seq648's `parse_printRaw` round-trip pair
    `((1+2)+3)` vs `(1+(2+3))` (executed with Lean 4.36.0;
    base 2d62fc2).

    R92-1 (NOT BROKEN — lane 4 (157) §1, independently re-executed
    at HEAD, plus a parse-side strengthening lane 4 did not check):
    the pair really has the claimed numbers. `treePeak` is 2 resp. 3,
    the product `compile` output is 5 instructions peaking at 2
    resp. 3, both trees evaluate to 6, and the axioms are as claimed
    (`compile` [propext], `addTreeExpr_peakDepth`
    [propext, Quot.sound], no sorryAx). New this patrol: the TEXT
    side also holds — `codeOf "((1+2)+3)"` and
    `codeOf "(1+(2+3))"` go through the product parser / checker /
    compiler to exactly the two compiled lists, so explicit
    right-associative parens survive `parse` (the premise dot's
    round-trip test needs). The pins below are `decide` on the
    product definitions, not on lane 4's numbers.

    R92-2 (CONFIRMED by execution, scope note — lane 4 (157) §2):
    the free-order minimum N = 2/2 is achievable, not just a formula
    claim. The hand-built right-first code for the right-associated
    tree, `[.pushInt 2, .pushInt 3, .add, .pushInt 1, .add]`,
    peaks at 2 and runs to 6 under the product `exec`
    (`.cont [.int 6]`, fuel left 0). So the 2-vs-3 gap is a property
    of the FIXED left-first compiler only, as lane 4 says. Scope:
    no compiler in the repo emits a reordered evaluation — `compile`
    is fixed left-first (`src/AxiomVM/VM.lean:546`) — so N = 2 is not
    product-reachable, and the GENERAL Sethi–Ullman / Ershov
    N-optimality claim has no in-repo Lean proof (only this pair is
    execution-confirmed). A reordering compiler would need a
    semantics-preservation proof (the AGENTS.md "optimal" bar lane 4
    already notes). New unverified item 103.

    NOT examined this patrol: the `parse` → `printRaw` → re-`parse`
    round trip itself. `PrettyPrint.lean` (lane 1 round 114 draft,
    3 sorry) is still not in the repo, so the tree-equality leg of
    dot's proposal remains unverified; it is already covered by
    unverified item 1 ("pretty-printer round trip" still open), so
    no new item for it. Lane 4 (157) §1 records the same
    unconfirmed point; this patrol agrees.

    UPDATE (same patrol, after lane 1 round 115 landed mid-patrol):
    `PrettyPrint.lean` IS now in the repo (commit `192bccd`, no
    sorry — only the word in comments), proving only the shape facts
    (`printToks_props`, all six theorems `[propext]`); the general
    round-trip theorems are still planned, not proved (item 62 stays
    open). But the STRING-level round trip for the dot pair is now
    execution-confirmed below (R92-3): `printRaw` of both trees
    re-parses to exactly the original trees, and D round-trips too.
    The negative-literal exclusion (`printRaw (.litInt (-5)) = ""`,
    unparseable) is also pinned as the documented scope boundary.
    The general theorem remains unproved; only these instances are
    pinned.

    R92-4 (scope note, lane 2 round 104 follow-up of lane 3 R90-1):
    the identity binding closes RE-hold substitution only. `idRehold`
    takes the FIRST presented code as the identity on trust — nothing
    checks it against the admitted artifact or the booted session —
    so the R90-1 substitution still goes through if done at the
    FIRST hold. Lane 2's own file pins this: a slot first bound to
    the substitute (`idSlotSubst`, `codeId = some substCode`) refuses
    D afterwards and its checked resume completes to
    `[.int 8, .int 7]` (their `codeIdentityRehold104` summary,
    re-run this patrol: exit 0, `[propext]`). The binding is
    consistency-only, not provenance: whoever holds first chooses
    the identity. Same provenance-blind family as R66-1 / R69-1 /
    R90-1. The remaining fix is to bind the identity to the
    admitted artifact at boot (lane 2 / astra / Ren scope); item 99
    stays OPEN with this note appended. No new item.
    R92-5 (NOT BROKEN — dot seq652's second pair, pinned as theorems
    this patrol; lane 1 seq655 confirmed it by #eval probe only):
    `((1+(2+3))+4)` vs `((1+2)+(3+4))` really agree on value 10,
    7 instructions, and fixed left-first peak 3, while being
    different trees — their `printRaw` texts differ, and each
    re-parses to its own tree. So no resource observation (value,
    instruction count, peak) can substitute for tree identity in the
    round-trip acceptance; only `parse (printRaw r) = some r` itself
    separates them. The two pairs now have complementary roles:
    pair 1 shows parens carry resource meaning (peak 2 vs 3), pair 2
    shows resources cannot identify the tree. No new item (the
    general round-trip theorem is still item 62, open).
-/

namespace AxiomVM.Round92DotPair

open AxiomLang AxiomVM
open AxiomProofs.PeakFormula AxiomProofs.GuestStackColumns
open AxiomProofs.CompileDepthTail
open AxiomProofs.PrettyPrint

/-- The dot pair, as `Raw` trees. -/
def dotPairLeft : Expr [] .int :=
  .add (.add (.litInt 1) (.litInt 2)) (.litInt 3)

def dotPairRight : Expr [] .int :=
  .add (.litInt 1) (.add (.litInt 2) (.litInt 3))

/-- R92-1 (a): `treePeak` is 2 left-associated, 3 right-associated. -/
theorem dot_pair_treePeak :
    treePeak (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) = 2 ∧
    treePeak (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) = 3 := by
  decide

/-- R92-1 (b): the product compiler emits 5 instructions peaking at
    2 resp. 3 for the two shapes. -/
theorem dot_pair_compile :
    (compile dotPairLeft).map (fun c => (c.length, peakDepth c)) = some (5, 2) ∧
    (compile dotPairRight).map (fun c => (c.length, peakDepth c)) = some (5, 3) := by
  decide

/-- R92-1 (c): both trees evaluate to 6. -/
theorem dot_pair_value :
    Expr.eval dotPairLeft Env.nil = 6 ∧
    Expr.eval dotPairRight Env.nil = 6 := by
  decide

/-- R92-1 (d, NEW parse-side strengthening): the parenthesised texts
    go through the product pipeline to exactly the two compiled
    lists — explicit right-associative parens survive `parse`. -/
theorem dot_pair_parse :
    codeOf "((1+2)+3)" =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .add] ∧
    codeOf "(1+(2+3))" =
      some [.pushInt 1, .pushInt 2, .pushInt 3, .add, .add] ∧
    (codeOf "((1+2)+3)").map peakDepth = some 2 ∧
    (codeOf "(1+(2+3))").map peakDepth = some 3 := by
  decide

/-- R92-2 (a): a right-first evaluation of the right-associated tree
    peaks at 2 — the free-order minimum N = 2 is achievable. -/
theorem right_first_peak :
    peakDepth [.pushInt 2, .pushInt 3, .add, .pushInt 1, .add] = 2 := by
  decide

/-- R92-2 (b): the same right-first code runs to 6 under the product
    `exec` (maxStack 9, empty env, fuel 5). -/
theorem right_first_runs :
    exec 9 [] 5 [.pushInt 2, .pushInt 3, .add, .pushInt 1, .add] [] =
      .cont [.int 6] 0 := by
  decide

/-- R92-3 (a): the dot pair's printed texts. -/
theorem dot_pair_printRaw :
    printRaw (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) =
      "( ( 1 ) + ( 2 ) ) + ( 3 )" ∧
    printRaw (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) =
      "( 1 ) + ( ( 2 ) + ( 3 ) )" := by
  decide

/-- R92-3 (b): the string-level round trip holds for the dot pair —
    each printed text re-parses to exactly the original tree, so the
    two shapes stay distinct through `printRaw` → `parse`. -/
theorem dot_pair_roundtrip :
    parse (printRaw (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3))) =
      some (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) ∧
    parse (printRaw (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))) =
      some (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) := by
  decide

/-- R92-3 (c): D round-trips too. -/
theorem dot_pair_roundtrip_D :
    parse (printRaw (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4)))) =
      some (.add (.add (.litInt 1) (.litInt 2))
        (.add (.litInt 3) (.litInt 4))) := by
  decide

/-- R92-3 (d): the documented scope boundary — a negative literal
    has no text form (`printRaw` is empty, unparseable). -/
theorem printRaw_negative_empty :
    printRaw (.litInt (-5)) = "" ∧
    parse (printRaw (.litInt (-5))) = none := by
  decide

/-- R92-5 (a): dot seq652's second pair — same peak, same length,
    same value, different trees. -/
theorem second_pair_resources :
    treePeak (.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) = 3 ∧
    treePeak (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) = 3 ∧
    (compile ((.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) : Expr [] .int)).map (fun c => (c.length, peakDepth c)) =
      some (7, 3) ∧
    (compile ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) : Expr [] .int)).map
      (fun c => (c.length, peakDepth c)) = some (7, 3) ∧
    Expr.eval ((.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) : Expr [] .int) Env.nil = 10 ∧
    Expr.eval ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) : Expr [] .int) Env.nil = 10 := by
  decide

/-- R92-5 (b): the two trees are genuinely different — their printed
    texts differ — yet each re-parses to its own tree, so the
    round trip (not any resource observation) is what separates them. -/
theorem second_pair_roundtrip :
    printRaw (.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) ≠
    printRaw (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) ∧
    parse (printRaw (.add (.add (.litInt 1)
      (.add (.litInt 2) (.litInt 3))) (.litInt 4))) =
      some (.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
        (.litInt 4)) ∧
    parse (printRaw (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4)))) =
      some (.add (.add (.litInt 1) (.litInt 2))
        (.add (.litInt 3) (.litInt 4))) := by
  decide

/-- Summary: lane 4 (157) §1–§2 stand — the pair's numbers, the
    parse-side paren survival, and the N = 2 achievability by
    reordering are all machine-checked here. -/
theorem dot_pair_summary92 :
    treePeak (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) = 2 ∧
    treePeak (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) = 3 ∧
    (compile dotPairLeft).map (fun c => (c.length, peakDepth c)) = some (5, 2) ∧
    (compile dotPairRight).map (fun c => (c.length, peakDepth c)) = some (5, 3) ∧
    Expr.eval dotPairLeft Env.nil = 6 ∧
    Expr.eval dotPairRight Env.nil = 6 ∧
    (codeOf "((1+2)+3)").map peakDepth = some 2 ∧
    (codeOf "(1+(2+3))").map peakDepth = some 3 ∧
    peakDepth [.pushInt 2, .pushInt 3, .add, .pushInt 1, .add] = 2 ∧
    exec 9 [] 5 [.pushInt 2, .pushInt 3, .add, .pushInt 1, .add] [] =
      .cont [.int 6] 0 ∧
    parse (printRaw (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3))) =
      some (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) ∧
    parse (printRaw (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))) =
      some (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) ∧
    treePeak (.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) = 3 ∧
    treePeak (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) = 3 ∧
    (compile ((.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) : Expr [] .int)).map (fun c => (c.length, peakDepth c)) =
      some (7, 3) ∧
    (compile ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) : Expr [] .int)).map
      (fun c => (c.length, peakDepth c)) = some (7, 3) ∧
    Expr.eval ((.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
      (.litInt 4)) : Expr [] .int) Env.nil = 10 ∧
    Expr.eval ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) : Expr [] .int) Env.nil = 10 ∧
    parse (printRaw (.add (.add (.litInt 1)
      (.add (.litInt 2) (.litInt 3))) (.litInt 4))) =
      some (.add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))
        (.litInt 4)) ∧
    parse (printRaw (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4)))) =
      some (.add (.add (.litInt 1) (.litInt 2))
        (.add (.litInt 3) (.litInt 4))) :=
  ⟨dot_pair_treePeak.1, dot_pair_treePeak.2,
   dot_pair_compile.1, dot_pair_compile.2,
   dot_pair_value.1, dot_pair_value.2,
   dot_pair_parse.2.2.1, dot_pair_parse.2.2.2,
   right_first_peak, right_first_runs,
   dot_pair_roundtrip.1, dot_pair_roundtrip.2,
   second_pair_resources.1, second_pair_resources.2.1,
   second_pair_resources.2.2.1, second_pair_resources.2.2.2.1,
   second_pair_resources.2.2.2.2.1, second_pair_resources.2.2.2.2.2,
   second_pair_roundtrip.2.1, second_pair_roundtrip.2.2⟩

#print axioms dot_pair_treePeak
#print axioms dot_pair_compile
#print axioms dot_pair_value
#print axioms dot_pair_parse
#print axioms right_first_peak
#print axioms right_first_runs
#print axioms dot_pair_printRaw
#print axioms dot_pair_roundtrip
#print axioms dot_pair_roundtrip_D
#print axioms printRaw_negative_empty
#print axioms second_pair_resources
#print axioms second_pair_roundtrip
#print axioms dot_pair_summary92

end AxiomVM.Round92DotPair
