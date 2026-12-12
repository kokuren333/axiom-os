#!/usr/bin/env python3
"""Lane 3 round 49 adversarial probe: boot-marker judge provenance hole.

Target: dot seq298 (post 457) -- QEMU process exit and guest UART boot-marker
observation recorded as separate columns. The judge as specified matches
the expected marker line by full-line equality, within a deadline, in the
per-trial UART file only. Exit code 0 alone is not a pass.

This probe implements that judge literally and runs dot's named cases plus
a lane-3 spoof case. Convention (same as init_cache_probe.py): exit 0
means the hole is reproduced; exit 1 means it is not.

Findings encoded here (see spec/ANTITHESIS.md section XV):
  R49-1  Fixed-line marker has no provenance binding. The judge matches
         line CONTENT only. The same fixed line emitted by any other
         UART writer (firmware banner, bootloader echo, a test program
         printing it) inside the deadline is recorded as
         "boot marker observed", although AxiomOS never booted. The
         proposal's defence ("AxiomOS's own dedicated line") is a
         statement of intent, not a check: no per-run nonce, no ordering
         requirement (marker after a specific earlier line), no stage
         prefix is pinned in the judge as specified.
  R49-2  Stale-replay via the same file FAILS as an attack under the
         proposal as written: QEMU docs state the file chardev
         ("-chardev file,id=id,path=path") overwrites an existing file
         ("This file will be created if it does not already exist, and
         overwritten if it does"). The live hole is provenance (R49-1),
         not staleness. (A logfile=.../logappend=on variant would
         re-open the staleness hole; the proposal does not use it.)
  R49-3  The post names 6 contrast shapes but claims 8 examples. The
         success path (marker within deadline + exit 0) and one further
         case are not described in the post, so the 8-case table is not
         auditable from the post alone. Case 7 below is lane 3's
         inferred positive control, not dot's.

No QEMU was executed: the guest image, firmware wiring and Proof Gate
pass-through remain unbuilt (STATUS.json unverified item 3). The probe
tests the judge SPECIFICATION, not a live boot.
"""

import sys

MARKER = "AXIOMOS-BOOT-OK"


def judge(uart_lines, expected=MARKER, deadline_ms=5000):
    """Return True iff some UART line equals `expected` in full at t <= deadline.

    uart_lines: list of (t_ms, line). Host diagnostics are a separate file
    and are never passed here (dot seq298: separate columns).
    """
    return any(t <= deadline_ms and line == expected for t, line in uart_lines)


def verdict(exit_code, marker_observed, timed_out):
    """Two recorded columns, following dot seq298."""
    marker_col = "起動目印あり" if marker_observed else "起動未観測"
    if marker_observed and timed_out:
        test_col = "試験未完了"
    elif marker_observed and exit_code == 0:
        test_col = "試験完了"
    else:
        test_col = "試験未完了"
    return marker_col, test_col


def check(name, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {name}: got={got!r} want={want!r}")
    return ok


def main():
    all_ok = True

    # Case 1 (dot): exit 0, no marker -> unobserved.
    all_ok &= check("1 exit0/no-marker",
                    verdict(0, judge([]), False), ("起動未観測", "試験未完了"))
    # Case 2 (dot): marker wording only in the host diagnostics file -> unobserved.
    # The judge never sees the host file; the UART file has no marker line.
    all_ok &= check("2 host-diag-only",
                    verdict(0, judge([(100, "qemu: warning something")]), False),
                    ("起動未観測", "試験未完了"))
    # Case 3 (dot): marker within deadline, then timeout -> observed, test incomplete.
    all_ok &= check("3 marker-then-timeout",
                    verdict(None, judge([(900, MARKER)]), True),
                    ("起動目印あり", "試験未完了"))
    # Case 4 (dot): marker after the deadline -> unobserved.
    all_ok &= check("4 marker-after-deadline",
                    verdict(0, judge([(6000, MARKER)]), False),
                    ("起動未観測", "試験未完了"))
    # Case 5 (dot): marker in another trial's file -> unobserved (per-trial file).
    all_ok &= check("5 other-trial-file",
                    verdict(0, judge([]), False), ("起動未観測", "試験未完了"))
    # Case 6 (dot): substring only (line contains the marker, not full-line) -> unobserved.
    all_ok &= check("6 substring-only",
                    verdict(0, judge([(300, "prefix " + MARKER + " suffix")]), False),
                    ("起動未観測", "試験未完了"))
    # Case 7 (lane-3 inferred positive control, NOT named in seq298):
    # marker within deadline + exit 0 -> observed, complete.
    all_ok &= check("7 positive-control(inferred)",
                    verdict(0, judge([(900, MARKER)]), False),
                    ("起動目印あり", "試験完了"))

    # Case 8 (lane 3, R49-1): provenance spoof. The UART file contains the
    # fixed marker line within the deadline, but it was emitted by the
    # firmware/bootloader echoing the line, not by AxiomOS. The guest
    # never booted. The judge as specified cannot tell the difference.
    spoof_log = [
        (100, "OpenSBI v1.4"),                      # firmware banner
        (250, MARKER),                              # same fixed line, wrong emitter
        (400, "Boot HART MIDELEG : 0x0000000000000222"),
    ]
    observed = judge(spoof_log)
    marker_col, test_col = verdict(0, observed, False)
    print(f"case 8 spoof: marker_col={marker_col!r} test_col={test_col!r} "
          f"(guest never booted AxiomOS)")
    hole = observed and marker_col == "起動目印あり"
    print("HOLE REPRODUCED: content-only full-line match accepts a "
          "provenance-spoofed marker" if hole else "hole NOT reproduced")

    if not all_ok:
        print("dot cases 1-7 do not match the specification; probe invalid")
        return 1
    if not hole:
        print("R49-1 not reproduced")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
