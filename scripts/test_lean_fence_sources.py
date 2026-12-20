"""Regression checks for the Lean fence's Git and exported-tree source selection."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from lean_sorry_fence_audit import ROOT, audit_all, lean_sources
from lean_source import mask_noncode


class NativeBoundaryTests(unittest.TestCase):
    def test_mixed_prime_evidence_is_computer_assisted(self):
        from lean_sorry_fence_audit import NATIVE_SOURCES, PRIME_STUDY
        import shutil

        scratch = ROOT / ".tmp"
        scratch.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=scratch) as tmp:
            root = Path(tmp)
            study = root / PRIME_STUDY
            study.mkdir(parents=True)
            for name in (*NATIVE_SOURCES, "axioms.txt"):
                shutil.copyfile(ROOT / PRIME_STUDY / name, study / name)
            with patch("lean_sorry_fence_audit.ROOT", root):
                result = audit_all()
                self.assertEqual(result["violations"], [])
                self.assertEqual(result["total_native_decides"], 4)
                self.assertEqual(result["computer_assisted_files"], 5)
                self.assertEqual(result["proved_files"], 0)
                proof = study / "Check13.lean"
                original = proof.read_bytes()
                for suffix in (b"\nexample : True := by native_decide\n",
                               b"\nexample : True := by sorry\n",
                               b"\nexample : True := by trivial\n"):
                    with self.subTest(suffix=suffix):
                        proof.write_bytes(original + suffix)
                        self.assertTrue(audit_all()["violations"])
                proof.write_bytes(original)
                extra = root / "Outside.lean"
                for source in ("import Check17", "public import AllPrime",
                               "import /- separator -/ «Check23»",
                               "example : True := by native_decide"):
                    with self.subTest(source=source):
                        extra.write_text(source, encoding="utf-8")
                        self.assertTrue(audit_all()["violations"])
                extra.write_text("-- import Check13", encoding="utf-8")
                self.assertEqual(audit_all()["violations"], [])
                proof.unlink()
                self.assertTrue(audit_all()["violations"])

    def test_native_receipt_cannot_hide_a_dependency(self):
        from lean_sorry_fence_audit import PRIME_STUDY, native_receipt_errors

        receipt = (ROOT / PRIME_STUDY / "axioms.txt").read_text(encoding="utf-8")
        self.assertEqual(native_receipt_errors(receipt), [])
        for original, changed in (("tested17._native.native_decide.ax_1_1", "propext"),
                                  ("upper23", "upper19"),
                                  ("mixedThreshold", "unrelated"),
                                  ("Quot.sound", "Quot.sound, Extra.axiom")):
            with self.subTest(changed=changed):
                self.assertTrue(native_receipt_errors(receipt.replace(original, changed, 1)))
        self.assertTrue(native_receipt_errors(receipt + "\nerror: did not compile"))


class SourceSelectionTests(unittest.TestCase):
    def test_lexer_keeps_offsets_and_ignores_nested_comments_and_literals(self):
        text = (
            '/- outer /- nested -/ axiom fake : False -/\n'
            '#check "sorry -- /- \\"admit\\""\n'
            '#check r##"admit "# -- /- native_decide"##\n'
            "def quote : Char := '\"' -- /- sorry\n"
            'theorem remaining : True := by sorry\n'
        )
        masked = mask_noncode(text)
        self.assertEqual(len(masked), len(text))
        self.assertEqual(masked.splitlines()[0].strip(), "")
        self.assertEqual(masked.index("sorry"), text.rindex("sorry"))
        self.assertEqual(masked.count("sorry"), 1)
        for token in ("admit", "native_decide", "axiom"):
            self.assertNotIn(token, masked)

    def test_interpolation_keeps_proof_terms(self):
        text = r'''#check s!"literal sorry \{ { ({ n := (by sorry : Nat) }).n }"'''
        masked = mask_noncode(text)
        self.assertEqual(masked.count("sorry"), 1)
        self.assertEqual(masked.index("sorry"), text.rindex("sorry"))

    def test_fence_counts_real_declarations_including_after_comment_markers_in_strings(self):
        scratch = ROOT / ".tmp"
        scratch.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=scratch) as tmp:
            root = Path(tmp)
            (root / "Mixed.lean").write_text(
                '/- outer /- nested -/\n theorem fake : True := by sorry -/\n'
                'def text := "/- sorry"\n'
                'theorem real : True := by sorry\n',
                encoding="utf-8",
            )
            with patch("lean_sorry_fence_audit.ROOT", root):
                result = audit_all()
            self.assertEqual((result["proved_theorems"], result["proved_sorries"]), (1, 1))
    def test_worktree_includes_sources_and_respects_ignore_rules(self):
        scratch = ROOT / ".tmp"
        scratch.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=scratch) as tmp:
            root = Path(tmp)
            # Keep temporary test files out of the caller's worktree and index.
            git_env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
            git_env.update(GIT_DIR=str(root / ".git"), GIT_WORK_TREE=str(root))
            subprocess.run(["git", "init", "-q"], cwd=root, env=git_env, check=True)
            (root / ".gitignore").write_text(".tmp/\nignored/\n", encoding="utf-8")
            for path in (".tmp/replay.lean", "ignored/cache.lean", "ignored/tracked.lean",
                         "active/café draft.lean", "active/gone.lean"):
                source = root / path
                source.parent.mkdir(exist_ok=True)
                source.write_text("example : True := by sorry\n", encoding="utf-8")
            subprocess.run(["git", "add", "-f", "ignored/tracked.lean", "active/gone.lean"],
                           cwd=root, env=git_env, check=True)
            (root / "active/gone.lean").unlink()
            with patch("lean_sorry_fence_audit.ROOT", root), patch.dict(os.environ, git_env, clear=True):
                result = audit_all()
            self.assertEqual({row["path"] for row in result["files"]},
                             {"active/café draft.lean", "ignored/tracked.lean"})
            self.assertEqual(result["proved_sorries"], 2)
            self.assertEqual(len(result["violations"]), 2)

    def test_exported_source_tree_skips_local_caches(self):
        scratch = ROOT / ".tmp"
        scratch.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=scratch) as tmp:
            root = Path(tmp)
            for folder in ("src", ".tmp", ".cache", ".lake"):
                (root / folder).mkdir()
                (root / folder / "example.lean").write_text("", encoding="utf-8")
            self.assertEqual(list(lean_sources(root)), [root / "src/example.lean"])


if __name__ == "__main__":
    unittest.main()
