"""Regression checks for the Lean fence's Git and exported-tree source selection."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from lean_sorry_fence_audit import ROOT, audit_all, lean_sources
from lean_source import mask_noncode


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
