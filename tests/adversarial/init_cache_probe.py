#!/usr/bin/env python3
"""Lane 3 round 46 (R46-1): verify-driver cache key ignores files read by
an imported module's `initialize`.

Chain (both halves executed 2026-12-12, Lean 4.36.0):
  (a) `initialize` in an imported module runs arbitrary IO at import /
      elaboration time of the importing file (marker-file proof in a
      scratch package; see spec/ANTITHESIS.md section XIII). The token
      scan does not forbid `initialize`, and the ELAB_EXEC_RE blanket
      does not trigger when the seed file itself has no #eval/run_cmd/elab.
  (b) This probe shows the real driver's job_key is identical before
      and after an external file's content changes, so a cached pass can
      go stale: the key covers the imported module's source+olean hashes,
      never the external file the initializer reads.

Exit 0 = staleness reproduced (key unchanged across external change).
Exit 1 = key changed (external file covered) or driver changed shape.
"""
import pathlib
import sys

root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "scripts"))
import verify_driver as d  # noqa: E402

seed = [root / "tests" / "adversarial" / "Adversarial.lean"]
ext = pathlib.Path("/tmp/lane3-r46-external.txt")
ext.write_text("ALLOW\n")
k1 = d.job_key("test", seed)
ext.write_text("DENY\n")
k2 = d.job_key("test", seed)
print("key before external change:", k1)
print("key after  external change:", k2)
if k1 is not None and k1 == k2:
    print("STALENESS REPRODUCED: cache key ignores the external file")
    sys.exit(0)
print("not reproduced (key differs or driver changed shape)")
sys.exit(1)
