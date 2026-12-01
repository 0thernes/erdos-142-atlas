"""Exercise the Grok admission scan using controlled Git indexes."""
import contextlib
import io
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
main = runpy.run_path(str(ROOT / "grok-dossier/tools/no_sorry_gate.py"))["main"]


class GrokScan(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        isolated = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        isolated.update(GIT_DIR=str(self.root / ".git"), GIT_WORK_TREE=str(self.root))
        env = patch.dict(os.environ, isolated, clear=True)
        env.start()
        self.addCleanup(env.stop)

    def track(self, path, source):
        dest = self.root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(source, encoding="utf-8")
        subprocess.run(["git", "add", "--", path], cwd=self.root, check=True, capture_output=True)

    def scan(self, code):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            self.assertEqual(main(self.root), code)
        self.assertEqual("NO_SORRY_OK" in out.getvalue(), code == 0)
        return out.getvalue() + err.getvalue()

    def init(self):
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True, capture_output=True)

    def test_git_failure_is_an_error(self):
        self.assertIn("Unable to enumerate", self.scan(2))

    def test_empty_and_fixture_only_indexes_are_errors(self):
        self.init()
        self.assertIn("No tracked", self.scan(2))
        self.track("grok-dossier/lean-core/TamperMustFail.lean", "example : False := by sorry")
        self.assertIn("No tracked", self.scan(2))

    def test_nul_delimited_paths_and_admission(self):
        self.init()
        name = "grok-dossier/proofs/a proof with spaces.lean"
        self.track(name, "-- sorry\nexample : True := by trivial")
        self.assertIn("1 Grok Lean", self.scan(0))
        self.track(name, "example : True := by\n  sorry")
        self.assertIn(name + ":2: sorry", self.scan(1))
        (self.root / name).unlink()
        self.assertIn("Unable to read", self.scan(2))

    def test_other_files_cannot_borrow_the_fixture_name(self):
        self.init()
        self.track("grok-dossier/proofs/TamperMustFail.lean", "example : True := by admit")
        self.assertIn(":1: admit", self.scan(1))

    def test_multiline_strings_and_nested_comments_preserve_diagnostic_line(self):
        self.init()
        name = "grok-dossier/proofs/Markers.lean"
        self.track(name, '/- outer /- nested -/ sorry -/\n'
                         'def msg := "first\nsecond -- /- admit"\n'
                         'def raw := r#"first " native_decide"#\n'
                         '\naxiom actual : False\n')
        self.assertIn(name + ":6: axiom", self.scan(1))
