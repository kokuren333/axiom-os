import AxiomVM.Kernel

/-! Lane 3 round 61 adversarial: spawn #91 depth + raw-grant
    bypass (astra seq397 (iv); lane 2 round 60, ef98527,
    executed with Lean 4.36.0; base 40de177).

    Lane 2 round 60 (ef98527, shared first as instructed) adds
    the #91 second-level delegation condition to `spawn`: a
    `delegate c` in the child requires the parent to hold
    `delegate (delegate c)`, and a missing right rejects the
    whole request. This file independently executes the four
    cases astra seq397 asks for (holds / short / mixed / normal
    + no child on refusal) and adds two new ones:

    (A) Depth: the rule is checked per delegate entry, so it
        recurses one level per nesting. A child wanting
        `delegate (delegate (.send 0))` needs the parent to hold
        the TRIPLE delegate; holding only the double delegate
        rejects. The depth behaviour is the rule applied
        uniformly, not a special case -- executed below.
    (B) Refusal leaves no child: a rejected spawn returns
        `none` (no state at all), and a successful spawn grows
        `ready` by exactly one. Executed below.
    (C) NEW -- raw `grantCap` bypasses #91 outside `dispatch`.
        A source holding only `.delegate (.send 0)` (no double
        delegate) CANNOT spawn a child with `.delegate (.send 0)`
        (spawn = none), but CAN grant `.delegate (.send 0)` to a
        resident process through raw `grantCap` (some), and the
        recipient then holds the delegate bit
        (`grantCap_target_mem`). The public layer is consistent:
        `dispatch (.grant ...)` routes to `grantDelegated` and
        refuses (none). But `grantCap` is itself an inventoried
        public-path entry (`PublicPathTableCheck.lean:26`,
        `Kernel.lean:2697`), reachable by name like `sendMsg`
        (cf. R60-3/R60-4: the same raw-vs-public split). The #91
        rule is enforced in `spawn` and in `dispatch`, not in
        the raw grant entry -- a host calling `grantCap` directly
        can mint a second-level delegation the parent never held.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel

/-- (A) Triple-delegate depth: holding the double delegate is
    NOT enough to pass a double delegate to a child; holding
    the triple delegate is. -/
example :
    let pDouble : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.spawn, .delegate (.delegate (.send 0))], maxStack := 4 }
    let pTriple : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [.spawn, .delegate (.delegate (.send 0)),
          .delegate (.delegate (.delegate (.send 0)))], maxStack := 4 }
    let childDouble : Process :=
      { pid := 5, code := [], env := [], stack := [],
        caps := [.delegate (.delegate (.send 0))], maxStack := 4 }
    let st : KernelState :=
      { ready := [pDouble, pTriple], finished := [], trapped := [],
        boxes := [], maxProcesses := 8, maxCode := 16, maxEnv := 16,
        maxStackLimit := 4 }
    (spawn pDouble childDouble st).isNone = true
      ∧ (spawn pTriple childDouble st).isSome = true := by
  decide

/-- (B) A successful spawn grows `ready` by exactly one child. -/
example :
    let pTriple : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [.spawn, .delegate (.delegate (.send 0)),
          .delegate (.delegate (.delegate (.send 0)))], maxStack := 4 }
    let childDouble : Process :=
      { pid := 5, code := [], env := [], stack := [],
        caps := [.delegate (.delegate (.send 0))], maxStack := 4 }
    let st : KernelState :=
      { ready := [pTriple], finished := [], trapped := [],
        boxes := [], maxProcesses := 8, maxCode := 16, maxEnv := 16,
        maxStackLimit := 4 }
    (spawn pTriple childDouble st).map (fun s => s.ready.length) = some 2 := by
  decide

/-- (B) Refusal returns no state at all: no child, no side
    effect to observe. The four-way shape of lane 2 round 60,
    re-executed from the lane-3 side. -/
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

/-- (C) NEW -- the same single-delegate holder that spawn
    refuses CAN grant the delegate bit through raw `grantCap`,
    while the public `dispatch` layer refuses. -/
example :
    let src : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn, .delegate (.send 0)], maxStack := 4 }
    let dst : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 4 }
    let childDel : Process :=
      { pid := 5, code := [], env := [], stack := [],
        caps := [.delegate (.send 0)], maxStack := 4 }
    let st : KernelState :=
      { ready := [src, dst], finished := [], trapped := [],
        boxes := [], maxProcesses := 8, maxCode := 16, maxEnv := 16,
        maxStackLimit := 4 }
    (spawn src childDel st).isNone = true
      ∧ (grantCap st 1 2 (.delegate (.send 0))).isSome = true
      ∧ (dispatch st (.grant 1 2 (.delegate (.send 0)))).isNone = true := by
  decide

/-- (C) The raw grant really lands: the recipient holds the
    delegate bit afterwards, which spawn would never have let
    the source pass on. -/
theorem grantCap_bypasses_91 {st st' : KernelState}
    (h : grantCap st 1 2 (.delegate (.send 0)) = some st')
    {q : Process} (hq : q ∈ st'.ready) (hpid : q.pid = 2) :
    Cap.delegate (.send 0) ∈ q.caps :=
  grantCap_target_mem h hq hpid
