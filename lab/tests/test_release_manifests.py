"""Check release hashes across committed, staged and unstaged states."""
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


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
