"""Exercise the Mathlib CI receipt parser with its actual source manifest."""
from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
CI = ROOT / "grok-dossier" / "lean-ci"
BASH = shutil.which("bash")
if os.name == "nt" and (git := shutil.which("git")):
    git_bash = Path(git).resolve().parents[1] / "bin" / "bash.exe"
    if git_bash.exists():
        BASH = str(git_bash)


@unittest.skipUnless(BASH, "Bash is required for the Lean receipt checker")
class MathlibReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = subprocess.check_output(
            [BASH, "run_all.sh", "--list"], cwd=CI, text=True,
        ).splitlines()
        cls.good = []
        for path in cls.sources:
            fields = "rc=0 errors=0 sorry_warnings=0 sorryAx_theorems=0"
            if path.endswith("/TamperMustFail.lean"):
                fields = "rc=1 errors=1 sorry_warnings=0 sorryAx_theorems=0 tamper=type-mismatch"
            elif path.endswith("/FV142Variants.lean"):
                fields = "rc=0 errors=0 sorry_warnings=7 sorryAx_theorems=1"
            cls.good.append(f"RESULT {path} {fields}")

    def run_check(self, lines):
        return subprocess.run(
            [BASH, "expect.sh"], cwd=CI, input="\n".join(lines) + "\n",
            capture_output=True, text=True, timeout=20,
        )

    def test_complete_manifest(self):
        self.assertEqual(len(set(self.sources)), len(self.sources))
        self.assertIn("grok-dossier/lean-ci/proofs/GrokFixedIndex.lean", self.sources)
        self.assertIn("docs/research/HistoricalFindings.lean", self.sources)
        # Local high-memory table theorems are kernel-checked off CI.
        # Per-n slices peaked at 7.22 GiB (n=16) through 11.14 GiB (n=24) on
        # 1 Dec 2026, US Pacific; n=16..24 together peaked at 12.0 GiB. None
        # is under the ~5 GiB CI target (Mathlib load already ~7 GiB).
        local_highmem = {
            "grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable.lean",
            *[
                "grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable%d.lean" % n
                for n in range(16, 25)
            ],
        }
        proof_sources = {p.relative_to(ROOT).as_posix() for p in (CI / "proofs").glob("*.lean")}
        wave_proofs = {p for p in self.sources if p.startswith("grok-dossier/lean-ci/proofs/")}
        self.assertEqual(proof_sources - local_highmem, wave_proofs)
        for path in local_highmem:
            self.assertTrue((ROOT / path).is_file(), path)
            self.assertNotIn(path, self.sources)
        self.assertTrue(all((ROOT / path).is_file() for path in self.sources))
        result = self.run_check(["informational output", *reversed(self.good)])
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_incomplete_and_malformed_receipts(self):
        valid = self.good
        target = next(r for r in valid if r.startswith("RESULT grok-dossier/lean-ci/proofs/"))
        tamper = next(r for r in valid if "/TamperMustFail.lean " in r)
        bridge = next(r for r in valid if "/FV142BridgeA.lean " in r)

        def replace(row, new):
            return [new if r == row else r for r in valid]

        cases = {
            "empty": ([], "missing source"),
            "partial run": (valid[:-1], "missing source"),
            "duplicate row": (valid + [target], "duplicate source"),
            "unexpected row": (valid + [target.replace(target.split()[1], "unlisted.lean")], "unexpected source"),
            "truncated row": (replace(target, target.rsplit(" ", 1)[0]), "malformed fields"),
            "bad count": (replace(target, target.replace("errors=0", "errors=0x")), "malformed fields"),
            "failed compile": (replace(target, target.replace("rc=0", "rc=1")), "compilation failed"),
            "hidden axiom": (replace(target, target.replace("sorryAx_theorems=0", "sorryAx_theorems=1")), "unproved declaration"),
            "admitted bridge": (replace(bridge, bridge.replace("sorry_warnings=0", "sorry_warnings=1")), "unproved declaration"),
            "bridge using admitted proof": (replace(bridge, bridge.replace("sorryAx_theorems=0", "sorryAx_theorems=1")), "unproved declaration"),
            "accepted tamper": (replace(tamper, tamper.replace("rc=1", "rc=0")), "false-equivalence type mismatch"),
            "infrastructure failure": (replace(tamper, tamper.replace("tamper=type-mismatch", "tamper=unexpected")), "false-equivalence type mismatch"),
        }
        for case, (receipt, message) in cases.items():
            with self.subTest(case=case):
                result = self.run_check(receipt)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)


if __name__ == "__main__":
    unittest.main()
