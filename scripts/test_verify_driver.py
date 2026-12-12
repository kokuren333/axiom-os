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

    def test_eval_seed_key_still_covers_unrelated_files(self):
        self.assertTrue(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\n#eval 1 + 1\n"))

    def test_plain_seed_key_ignores_unrelated_files(self):
        self.assertFalse(self.key_changes_when_unrelated_file_changes(
            "import AxiomLang.Core\ndef x := 1\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
