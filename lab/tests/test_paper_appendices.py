"""Exercise the revision printed in published papers independently of build metadata."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class PaperAppendixTests(unittest.TestCase):
    def test_declarations_override_stale_facts_and_reject_mixed_editions(self):
        verifier = Path(__file__).resolve().parents[2] / "papers/suite/tools/verify_appendices.py"
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            suite = repo / "papers/suite"
            tool_dir = suite / "tools"
            tool_dir.mkdir(parents=True)
            shutil.copyfile(verifier, tool_dir / verifier.name)
            (tool_dir / "appendix.py").write_text(
                "ITEMS = {p: [('Evidence', ['value.bin'])] for p in ('p1', 'p2', 'p4', 'p5')}\n")
            env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
            env.update(GIT_DIR=str(repo / ".git"), GIT_WORK_TREE=str(repo))

            def run(*command, check=True):
                return subprocess.run(command, cwd=repo, env=env, text=True, capture_output=True, check=check)

            def commit(content):
                (repo / "value.bin").write_bytes(content)
                run("git", "add", "value.bin")
                run("git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                    "-c", "commit.gpgSign=false", "commit", "-qm", "evidence")
                return run("git", "rev-parse", "HEAD").stdout.strip()

            def check(*args):
                return run(sys.executable, "-B", str(tool_dir / verifier.name), *args, check=False)

            run("git", "init", "-q")
            old, later = commit(b"published"), commit(b"new build")
            (suite / "generated").mkdir()
            (suite / "generated/facts.json").write_text(json.dumps({"facts": {"commit": later}}))
            appendix = ("# Appendix A. Artifact digests\n\n- `value.bin`  \n  `"
                        + hashlib.sha256(b"published").hexdigest() + "`\n")
            volumes = {}
            for i in range(1, 6):
                paper = f"p{i}"
                volumes[paper] = suite / f"E142-P{i}-Example.md"
                if i != 3:
                    src = suite / paper / "src"
                    src.mkdir(parents=True)
                    (src / "90_appendix.md").write_text(appendix)
                volumes[paper].write_text(
                    (f"build commit `{old[:7]}`.\n" if i in (2, 3, 4) else "") +
                    (f"Earlier source commit `{later}`.\n" if i == 1 else "") +
                    (appendix if i != 3 else "Navigator\n"))

            result = check()
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("4/4 artifact digests match", result.stdout)
            published = volumes["p2"].read_text()
            volumes["p2"].write_text(published.replace("`value.bin`  \n", "`value.bin`\\\n"))
            self.assertEqual(check().returncode, 0)
            volumes["p2"].write_text(published.replace("`value.bin`  \n", "`value.bin` extra\n"))
            self.assertIn("malformed digest", check().stderr)
            volumes["p2"].write_text(published)
            negative = check("--source-ref", later)
            self.assertEqual(negative.returncode, 1)
            self.assertIn("0/4 artifact digests match", negative.stdout)

            modern = appendix.replace("digests\n", f"digests\nGit blob bytes at source commit `{old}`.\n")
            volumes["p1"].write_text(modern)
            source = suite / "p1/src/90_appendix.md"
            source.write_text(modern)
            self.assertEqual(check().returncode, 0)
            source.write_text(modern.replace(old, later))
            mixed = check("--source-ref", old)
            self.assertEqual(mixed.returncode, 1)
            self.assertIn("Conflicting publication source commits", mixed.stderr)
            self.assertIn("p1 source appendix", mixed.stderr)
            source.write_text(modern)
            volumes["p3"].write_text(f"build commit `{later}`")
            self.assertIn("Conflicting publication source commits", check().stderr)
