"""Cross-platform controls for version, file hygiene and dependency checks."""

import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parent.parent
GIT = shutil.which("git")
PWSH = shutil.which("pwsh")
WINPS = shutil.which("powershell.exe") if os.name == "nt" else None
BASH = shutil.which("bash")
if os.name == "nt" and GIT:
    # The Windows system bash may launch WSL. The tests use Git for Windows.
    git_bash = Path(GIT).resolve().parents[1] / "bin" / "bash.exe"
    BASH = str(git_bash) if git_bash.is_file() else None


class HygieneTests(unittest.TestCase):
    def check_engine(self, engine):
        scratch = ROOT / ".tmp"
        scratch.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=scratch, prefix="checklist-controls-") as tmp:
            work = Path(tmp)
            repo = work / "fixture"
            repo.mkdir()
            # The scanners also launch Git. A caller may have selected a
            # different worktree, index or object directory in its environment.
            env = {key: value for key, value in os.environ.items() if not key.upper().startswith("GIT_")}
            env.update(GIT_DIR=(repo / ".git").as_posix(), GIT_WORK_TREE=repo.as_posix(),
                       TEMP=tmp, TMP=tmp, TMPDIR=tmp)
            if engine == "bash" and os.name == "nt":
                env["TMPDIR"] = "/" + work.drive[0].lower() + work.as_posix()[2:]
            subprocess.run([GIT, "init", "-q"], cwd=repo, env=env, check=True)
            result = work / "report.json"
            if engine == "bash":
                cmd = [BASH, "scripts/audit-repo.sh", repo.as_posix(), "--quiet", "--json", result.as_posix()]
                if os.name == "nt":
                    # The shell recognizes rooted POSIX paths in its own argument parser.
                    cmd[2] = "/" + repo.drive[0].lower() + repo.as_posix()[2:]
                    cmd[-1] = "/" + result.drive[0].lower() + result.as_posix()[2:]
            else:
                shell = WINPS if engine == "windows-powershell" else PWSH
                cmd = [shell, "-NoProfile", "-File", "scripts/Audit-Repo.ps1", "-Quiet",
                       "-Path", str(repo), "-Json", str(result)]
            name = repo / "étude sur Erdos.txt"
            token = "AK" + "IA" + "X" * 16

            workflow = repo / ".github" / "workflows" / "matrix.yml"
            workflow.parent.mkdir(parents=True)

            def verify(expected, detail, version_result, lock_result, runner, runner_result):
                workflow.write_text(f"jobs:\n  check:\n    runs-on: {runner}\n", encoding="utf-8")
                result.unlink(missing_ok=True)
                proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, check=True)
                raw = result.read_bytes()
                self.assertNotIn(token.encode(), proc.stdout + proc.stderr + raw)
                rows = json.loads(raw)["items"]
                row, = [r for r in rows if r["id"] == "A24"]
                self.assertEqual(row["result"], expected)
                self.assertIn(detail, row["detail"])
                results = {r["id"]: r["result"] for r in rows}
                self.assertEqual(results["A08"], version_result)
                self.assertEqual(results["B02"], lock_result)
                self.assertEqual(results["A25"], runner_result)

            name.write_text("K" + token + "L", encoding="utf-8")
            (repo / "sample.bin").write_bytes(b"\0" + token.encode())
            (repo / "VERSION").write_text("1.2.3\n", encoding="utf-8")
            (repo / "CHANGELOG.md").write_text("## 1.2.30\n", encoding="utf-8")
            (repo / "CITATION.cff").write_text("version: 1.2.30\n", encoding="utf-8")
            (repo / "requirements.txt").write_text("model\n", encoding="utf-8")
            verify("pass", "no big files", "fail", "fail", "ubuntu-24.04", "fail")
            name.write_text('key="' + token + '"', encoding="utf-8")
            (repo / "CHANGELOG.md").write_text("## [v1.2.3] - 2026-01-01\n", encoding="utf-8")
            (repo / "requirements.lock").write_text("model==1.0\n", encoding="utf-8")
            verify("fail", "possible secret", "fail", "partial", "windows-2025", "pass")
            with name.open("wb") as out:
                out.truncate(5 * 1024 * 1024 + 1)
            (repo / "CITATION.cff").write_text("version: '1.2.3'\n", encoding="utf-8")
            (repo / ".python-version").write_text("3.12\n", encoding="utf-8")
            verify("fail", "file over 5 MB", "pass", "pass", "macos-15", "pass")

    @unittest.skipUnless(GIT and PWSH, "git and pwsh are required")
    def test_powershell(self):
        self.check_engine("powershell")

    @unittest.skipUnless(GIT and WINPS, "Windows PowerShell is required")
    def test_windows_powershell(self):
        self.check_engine("windows-powershell")

    @unittest.skipUnless(GIT and BASH, "git and bash are required")
    def test_bash(self):
        self.check_engine("bash")


if __name__ == "__main__":
    unittest.main()
