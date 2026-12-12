#!/usr/bin/env python3
"""Unit tests for scripts/verify_driver.py import-closure scanning.

Run: python3 scripts/test_verify_driver.py  (also run by verify.sh).

Covers R17-8(f): Lean 4.36.0 honours indented imports and imports
after a block comment on the same line; the closure scan must find
both.  It must not be fooled by imports inside comments/strings,
and a '"' Char literal must not hide the following code (same bug
class as ANTITHESIS section K in verify.sh).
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


if __name__ == "__main__":
    unittest.main(verbosity=2)
