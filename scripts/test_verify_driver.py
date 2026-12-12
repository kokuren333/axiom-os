#!/usr/bin/env python3
"""Unit tests for scripts/verify_driver.py import-closure scanning
and the elaboration-execution cache blanket.

Run: python3 scripts/test_verify_driver.py  (also run by verify.sh).

Covers R17-8(f): Lean 4.36.0 honours indented imports and imports
after a block comment on the same line; the closure scan must find
both.  It must not be fooled by imports inside comments/strings,
and a '"' Char literal must not hide the following code (same bug
class as ANTITHESIS section K in verify.sh).
Covers R20-2: several imports on one line are honoured by Lean;
the scan must find all of them, not just the first.
Covers R19-3: a seed that runs code at elaboration time via
`run_cmd` or the `elab` command (not only `#eval`) must be keyed
on every .lean file, so no change can stale-hit it.
Covers R28-DRV: the same blanket must also catch `elab_rules`,
attribute-registered elaborators (`@[term_elab ...]`,
`attribute [term_elab ...] decl`, `@[tactic ...]`), `macro_rules`,
and `initialize` / `builtin_initialize` seeds.
Covers R40-1: a `]` inside a string literal must not hide a later
token (`@[deprecated "x]y", term_elab z]`); the regex runs on
stripped text, so comment/string `#eval` no longer widens the key.
Covers duet seq217: `run_meta`, `run_elab`, `simproc`,
`simproc_decl`, `dsimproc` seeds must also be blanket-keyed.
Covers R44-1 (lane3): `builtin_simproc_decl` and `cbv_simproc`
seeds must also be blanket-keyed.
Covers R44-1 follow-up (lane2 seq257): `builtin_simproc` and
`cbv_simproc_decl` seeds must also be blanket-keyed.
"""
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_driver as vd


class TestStripAndFind(unittest.TestCase):
    def finds(self, text):
        return vd.IMPORT_RE.findall(
            vd.strip_lean_comments_and_strings(text))

    def test_plain_and_indented(self):
        self.assertEqual(
            self.finds("import AxiomLang.Core\n"), ["AxiomLang.Core"])
        self.assertEqual(
            self.finds("  import AxiomLang.Core\n"), ["AxiomLang.Core"])

    def test_block_comment_same_line(self):
        # Lean honours this (measured exit 0); the old ^\s*import
        # regex missed it, so a changed dependency could stale-hit.
        self.assertEqual(
            self.finds("/- c -/ import AxiomLang.Core\n"),
            ["AxiomLang.Core"])

    def test_multiline_block_comment_ending_on_import_line(self):
        self.assertEqual(
            self.finds("/- first\nsecond -/ import AxiomLang.Core\n"),
            ["AxiomLang.Core"])

    def test_nested_block_comment_then_import(self):
        self.assertEqual(
            self.finds("/- outer /- inner -/ still -/ import AxiomLang.Core\n"),
            ["AxiomLang.Core"])

    def test_import_inside_block_comment_not_found(self):
        self.assertEqual(
            self.finds("/- import AxiomLang.Core -/\ndef x := 1\n"), [])

    def test_import_inside_line_comment_not_found(self):
        self.assertEqual(
            self.finds("-- import AxiomLang.Core\ndef x := 1\n"), [])

    def test_import_inside_string_not_found(self):
        self.assertEqual(
            self.finds('def s := "import AxiomLang.Core"\n'), [])

    def test_string_with_comment_marker_does_not_hide_import(self):
        self.assertEqual(
            self.finds('def s := "/- not a comment"\nimport AxiomLang.Core\n'),
            ["AxiomLang.Core"])

    def test_char_literal_quote_does_not_hide_import(self):
        # '"' must not open a phantom string that blanks the import.
        self.assertEqual(
            self.finds("def q := '\"'\nimport AxiomLang.Core\n"),
            ["AxiomLang.Core"])

    def test_same_line_double_import(self):
        # R20-2: Lean honours `import A import B` on one line
        # (measured exit 0, second module's definitions resolve);
        # the old ^\s*import regex dropped the second import.
        self.assertEqual(
            self.finds("import AxiomLang.Core import AxiomLang.Surface\n"),
            ["AxiomLang.Core", "AxiomLang.Surface"])

    def test_same_line_double_import_after_comment(self):
        self.assertEqual(
            self.finds(
                "/- c -/ import AxiomLang.Core import AxiomLang.Surface\n"),
            ["AxiomLang.Core", "AxiomLang.Surface"])

    def test_import_inside_string_after_real_import_not_found(self):
        self.assertEqual(
            self.finds(
                'import AxiomLang.Core\n'
                'def s := "import AxiomLang.Surface"\n'),
            ["AxiomLang.Core"])

    def test_doc_comment_same_line_over_matches(self):
        # Lean rejects `/-- doc -/ import ...` with a parse error,
        # so matching it only widens the closure (conservative);
        # the file cannot elaborate, so no stale hit can result.
        self.assertEqual(
            self.finds("/-- doc -/ import AxiomLang.Core\n"),
            ["AxiomLang.Core"])


class TestImportClosure(unittest.TestCase):
    def test_block_comment_import_enters_closure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "src" / "AxiomLang").mkdir(parents=True)
            (root / "src" / "AxiomLang" / "B.lean").write_text(
                "def b := 1\n", encoding="utf-8")
            (root / "src" / "AxiomLang" / "A.lean").write_text(
                "/- c -/ import AxiomLang.B\ndef a := 1\n",
                encoding="utf-8")
            (root / "tests").mkdir()
            seed = root / "tests" / "X.lean"
            seed.write_text("import AxiomLang.A\n", encoding="utf-8")
            old_root = vd.ROOT
            try:
                vd.ROOT = root
                modules, ok = vd.import_closure([seed])
            finally:
                vd.ROOT = old_root
            self.assertTrue(ok)
            self.assertEqual(modules, {"AxiomLang.A", "AxiomLang.B"})


class TestElabExecBlanket(unittest.TestCase):
    """R19-3: a seed that executes code at elaboration time must be
    keyed on every .lean file, so changing an unrelated file
    changes its cache key; a plain seed's key must not change."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = pathlib.Path(self.tmp.name)
        (root / "src" / "AxiomLang").mkdir(parents=True)
        (root / "proofs").mkdir()
        (root / "tests").mkdir()
        (root / "src" / "AxiomLang" / "Core.lean").write_text(
            "def c := 1\n", encoding="utf-8")
        self.other = root / "src" / "AxiomLang" / "Other.lean"
        self.other.write_text("def o := 1\n", encoding="utf-8")
        self.seed = root / "tests" / "X.lean"
        self.old_root = vd.ROOT
        vd.ROOT = root

    def tearDown(self):
        vd.ROOT = self.old_root
        vd.GLOBAL_PARTS = None
        self.tmp.cleanup()

    def key_for(self, seed_text):
        self.seed.write_text(seed_text, encoding="utf-8")
        vd.GLOBAL_PARTS = None
        return vd.job_key("test-plain", [self.seed], "tests/X.lean")

    def key_changes_when_unrelated_file_changes(self, seed_text):
        before = self.key_for(seed_text)
        self.other.write_text("def o := 2\n", encoding="utf-8")
        return before != self.key_for(seed_text)

    def test_run_cmd_seed_key_covers_unrelated_files(self):
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\nimport Lean.Elab.Command\n"
            "run_cmd do IO.FS.readFile \"/tmp/marker\" >>= IO.println\n"))

    def test_elab_seed_key_covers_unrelated_files(self):
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "elab \"foo\" : term => `(1)\n"))

    def test_elab_rules_seed_key_covers_unrelated_files(self):
        # Research (57): `elab_rules` slipped past `\belab\b`.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "elab_rules : term | `(1) => `(2)\n"))

    def test_attribute_term_elab_seed_key_covers_unrelated_files(self):
        # Research (59) §5: `@[term_elab foo]` slipped past.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "@[term_elab foo] def fooElab : TermElab := fun _ _ => `(1)\n"))

    def test_attribute_command_form_seed_key_covers_unrelated_files(self):
        # R33-3: `attribute [term_elab foo] decl` slipped past the
        # `@\[`-only correction pattern.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "attribute [term_elab foo] decl\n"))

    def test_attribute_tactic_seed_key_covers_unrelated_files(self):
        # Research (59) §5: `@[tactic foo]` slipped past.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "@[tactic foo] def fooTac : TacticM Unit := pure ()\n"))

    def test_macro_rules_seed_key_covers_unrelated_files(self):
        # Research (61): a `macro_rules` definition in the seed can
        # expand to elaboration-time IO at its use site.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "macro_rules | `(1) => `(2)\n"))

    def test_initialize_seed_key_covers_unrelated_files(self):
        # Research (56), R28-3b: `initialize` runs at import time.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "initialize x : Nat := 1\n"))

    def test_plain_tactic_block_seed_key_ignores_unrelated_files(self):
        # Negative control: an ordinary tactic block has no
        # attribute context, so it must NOT widen the key.  A bare
        # `\btactic\b` alternative would break this.
        self.assertFalse(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "example : True := by trivial\n"))

    def test_r40_string_bracket_term_elab_key_covers(self):
        # R40-1 (lane3): a `]` inside a string literal hid the
        # later token from the `[^\]]*?` attribute alternative.
        # Stripped text must still match.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "@[deprecated \"x]y\", term_elab z] def a := 1\n"))

    def test_r40_string_bracket_tactic_key_covers(self):
        # R40-1, `tactic` variant of the same bypass.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "@[foo \"a]b\", tactic c] def a := 1\n"))

    def test_r40_string_bracket_attribute_cmd_key_covers(self):
        # R40-1, command-form variant of the same bypass.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "attribute [foo \"x]y\", term_elab z] decl\n"))

    def test_comment_eval_seed_key_ignores_unrelated_files(self):
        # R40-1 precision: `#eval` inside a comment is not code,
        # so it must NOT widen the key once the regex runs on
        # stripped text.
        self.assertFalse(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "-- #eval 1 + 1\n"
            "def x := 1\n"))

    def test_string_eval_seed_key_ignores_unrelated_files(self):
        # R40-1 precision: `#eval` inside a string literal is not
        # code, so it must NOT widen the key on stripped text.
        self.assertFalse(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "def s := \"#eval\"\n"
            "def x := 1\n"))

    def test_run_meta_seed_key_covers_unrelated_files(self):
        # Duet seq217: `run_meta` runs elaboration-time IO.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "run_meta do\n"
            "  let s <- IO.FS.readFile \"/tmp/marker\"\n"))

    def test_run_elab_seed_key_covers_unrelated_files(self):
        # Duet seq217: `run_elab` runs elaboration-time IO.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "run_elab do\n"
            "  let s <- IO.FS.readFile \"/tmp/marker\"\n"))

    def test_simproc_seed_key_covers_unrelated_files(self):
        # Duet seq217: a `simproc` runs at its `simp` use site.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "simproc p (f _) := return .done { expr := e.appArg! }\n"))

    def test_simproc_decl_seed_key_covers_unrelated_files(self):
        # Duet seq217: `simproc_decl` variant.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "simproc_decl p (f _) := return .done { expr := e.appArg! }\n"))

    def test_dsimproc_seed_key_covers_unrelated_files(self):
        # Duet seq217: `dsimproc` variant.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "dsimproc p (f _) := return .done { expr := e.appArg! }\n"))

    def test_builtin_simproc_decl_seed_key_covers_unrelated_files(self):
        # R44-1 (lane3): `builtin_simproc_decl` runs at elaboration
        # time; the draft v2 `\bd?simproc` could not match it
        # (`_` is a word character, so no `\b` before `simproc`).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "builtin_simproc_decl p (f _) := return .done { expr := e.appArg! }\n"))

    def test_cbv_simproc_seed_key_covers_unrelated_files(self):
        # R44-1 (lane3): `cbv_simproc` variant, same `\b` reason.
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "cbv_simproc p (f _) := return .done { expr := e.appArg! }\n"))

    def test_builtin_simproc_seed_key_covers_unrelated_files(self):
        # R44-1 follow-up (lane2 seq257): `builtin_simproc` runs at
        # elaboration time; draft v2.1 `\bd?simproc` could not match
        # it (`_` is a word character, so no `\b` before `simproc`).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "builtin_simproc p (f _) := return .done { expr := e.appArg! }\n"))

    def test_cbv_simproc_decl_seed_key_covers_unrelated_files(self):
        # R44-1 follow-up (lane2 seq257): `cbv_simproc_decl`
        # variant, same `\b` reason (`\bcbv_simproc\b` needs a
        # boundary after `simproc`, but `_decl` follows).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "cbv_simproc_decl p (f _) := return .done { expr := e.appArg! }\n"))

    def test_builtin_dsimproc_seed_key_covers_unrelated_files(self):
        # R44-1 follow-up 2 (lane4 seq265): `builtin_dsimproc` is a
        # real command (Init/Simproc.lean L66); draft v2.2 missed it
        # (same `\b` reason as `builtin_simproc`).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "builtin_dsimproc p (f _) := return .done { expr := e.appArg! }\n"))

    def test_builtin_dsimproc_decl_seed_key_covers_unrelated_files(self):
        # R44-1 follow-up 2 (lane4 seq265): `builtin_dsimproc_decl`
        # is a real command (Init/Simproc.lean L76, 16th probe).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "builtin_dsimproc_decl p (f _) := return .done { expr := e.appArg! }\n"))

    def test_builtin_cbv_simproc_seed_key_covers_unrelated_files(self):
        # R44-1 follow-up 2 (lane1 static read): `builtin_cbv_simproc`
        # is a real command (Init/CbvSimproc.lean L33).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "builtin_cbv_simproc p (f _) := return .done { expr := e.appArg! }\n"))

    def test_builtin_cbv_simproc_decl_seed_key_covers_unrelated_files(self):
        # R44-1 follow-up 2 (lane1 static read):
        # `builtin_cbv_simproc_decl` is a real command
        # (Init/CbvSimproc.lean L35).
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n"
            "builtin_cbv_simproc_decl p (f _) := return .done { expr := e.appArg! }\n"))

    def test_eval_seed_key_still_covers_unrelated_files(self):
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n#eval 1 + 1\n"))

    def test_plain_seed_key_ignores_unrelated_files(self):
        self.assertFalse(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\ndef x := 1\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
