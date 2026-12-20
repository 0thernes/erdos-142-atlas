"""Check release hashes across committed, staged and unstaged states."""
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class FrontDoorTests(unittest.TestCase):
    """Mutate only copies. A missing source or omitted condition must never pass."""

    def setUp(self):
        from unittest.mock import patch
        source = Path(__file__).resolve().parents[2]
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.readme = self.root / "README.md"
        with patch.object(sys, "path", [str(source / "scripts")] + sys.path):
            import check_front_door
            import lean_source  # load the lexer from the same scripts directory
        self.check = check_front_door
        paths = ["README.md", "VERSION", "CITATION.cff", "papers/suite/README.md",
                 "papers/suite/generated/facts.json", "lab/capset_world_record/CapSetTransfer.lean"]
        for file in paths:
            target = self.root / file
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(source / file, target)
        (self.root / "lean").mkdir()
        for file in (source / "lean").glob("Verify*Axioms.lean"):
            shutil.copyfile(file, self.root / "lean" / file.name)

    def test_independent_editions(self):
        self.assertEqual([], self.check.edition_violations(self.root))
        self.readme.write_text(self.readme.read_text(encoding="utf-8").replace(
            "Paper series (v", "Paper series (v999."), encoding="utf-8")
        self.assertTrue(self.check.edition_violations(self.root))

    def test_missing_summary(self):
        from unittest.mock import patch
        with patch.object(self.check, "FRONT_DOORS", ["absent.md"]):
            errors = self.check.violations({}, self.root)
            self.assertIn(("absent.md", "R0"), [row[:2] for row in errors])

    def test_conditional_growth(self):
        self.assertEqual([], self.check.scope_violations(self.root))
        text = self.readme.read_text(encoding="utf-8")
        for old, new in [("LuRecursiveCapSetStep", "other"), ("Python", "unspecified"),
                         (r"\ge 2.2297163214", "> 2.2297163214")]:
            with self.subTest(old=old):
                self.readme.write_text(text.replace(old, new), encoding="utf-8")
                self.assertIn("R8", [r[1] for r in self.check.scope_violations(self.root)])

    def test_lean_command_counts_ignore_comments(self):
        driver = self.root / "lean/VerifyFiniteAxioms.lean"
        with driver.open("a", encoding="utf-8") as f:
            f.write("\n/-\n#print axioms CommentOnly\n-/\n")
        self.assertEqual([], self.check.scope_violations(self.root))
        with driver.open("a", encoding="utf-8") as f:
            f.write("#print axioms Nat.add_comm\n")
        self.assertIn("R9", [r[1] for r in self.check.scope_violations(self.root)])


class ReleaseManifestTests(unittest.TestCase):
    def test_staged_snapshot_and_read_only_verification(self):
        source = Path(__file__).resolve().parents[2] / "scripts" / "make_manifest.py"
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            script = repo / "scripts" / source.name
            script.parent.mkdir()
            shutil.copyfile(source, script)

            def run(*command, check=True):
                env = {**os.environ, "GIT_DIR": str(repo / ".git"), "GIT_WORK_TREE": str(repo)}
                env.pop("GIT_INDEX_FILE", None)
                return subprocess.run(command, cwd=repo, env=env, capture_output=True, text=True, check=check)

            def commit(message):
                run("git", "-c", "user.name=Atlas test", "-c", "user.email=test@example.org",
                    "-c", "commit.gpgSign=false", "-c", "core.hooksPath=.git/no-hooks",
                    "commit", "-qm", message)

            def manifest(*args, check=True):
                return run(sys.executable, "-B", str(script), *args, check=check)

            run("git", "init", "-q")
            (repo / "VERSION").write_bytes(b"1\n")
            payload = repo / "observations.bin"
            payload.write_bytes(b"original")
            binary = bytes(range(256)) * 4097
            for name in ("large.bin", "copy.bin"):
                (repo / name).write_bytes(binary)
            (repo / "empty.bin").touch()
            run("git", "add", "--", "VERSION", payload.name, "large.bin", "copy.bin", "empty.bin")
            commit("Initial observations")
            manifest()
            lines = (repo / "MANIFEST.sha256").read_text().splitlines()
            for name in ("large.bin", "copy.bin"):
                self.assertIn(f"{hashlib.sha256(binary).hexdigest()}  {name}", lines)
            self.assertIn(f"{hashlib.sha256(b'').hexdigest()}  empty.bin", lines)
            run("git", "add", "--", "MANIFEST.sha256", "RELEASE_MANIFEST.sha256")
            commit("Initial manifests")
            manifest("--check")

            payload.write_bytes(b"staged")
            run("git", "add", "--", payload.name)
            payload.write_bytes(b"later working copy")
            self.assertNotEqual(manifest("--staged", "--check", check=False).returncode, 0)
            manifest("--staged")
            digest = hashlib.sha256(b"staged").hexdigest()
            self.assertIn(f"{digest}  {payload.name}", (repo / "MANIFEST.sha256").read_text())
            # Writing the files leaves the staged manifests untouched.
            self.assertNotEqual(manifest("--staged", "--check", check=False).returncode, 0)
            run("git", "add", "--", "MANIFEST.sha256", "RELEASE_MANIFEST.sha256")
            manifest("--staged", "--check")
            commit("Observation and both manifests")
            manifest("--check")
            self.assertEqual(payload.read_bytes(), b"later working copy")
