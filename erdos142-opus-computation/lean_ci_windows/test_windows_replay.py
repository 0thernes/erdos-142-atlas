"""Windows integration checks using small processes and a core-only Lean fixture."""
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


HERE = Path(__file__).resolve().parent
SMALL = ["-MinGB", ".15", "-MaxGB", ".40", "-HeadroomGB", "1.5"]


@unittest.skipUnless(sys.platform == "win32", "Windows Job Objects")
class WindowsReplay(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(prefix="atlas replay ")
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def run_script(self, script, *args, wait_minutes=10):
        # A shared host can queue the fixture for the Mathlib mutex and then a
        # memory reservation. Bound the whole invocation, including compilation.
        timeout_seconds = 2 * 60 * wait_minutes + 120
        return subprocess.run(["pwsh", "-NoProfile", "-File", HERE / script, *args,
                               "-WaitMinutes", str(wait_minutes)],
                              capture_output=True, encoding="utf-8", errors="replace",
                              timeout=timeout_seconds)

    def test_tree_cap_arguments_and_status(self):
        argv, log = self.tmp / "args.txt", self.tmp / "test.log"
        # A grandchild requests 448 MiB from a tree limited to 409.6 MiB.
        # The oversized request fails before that much memory is consumed.
        grandchild = "import sys\ntry: bytearray(448<<20)\nexcept MemoryError: sys.exit(7)"
        program = ("import json,subprocess,sys; print(json.dumps(sys.argv[1:]),flush=True); "
                   "sys.exit(subprocess.call([sys.executable,'-c'," + repr(grandchild) + "]))")
        args = ["one two", "--option", "", 'a"b', "trailing slash\\", "λ"]
        argv.write_text("\n".join(["-c", program, *args]) + "\n", encoding="utf-8")
        result = self.run_script("run_capped.ps1", "-Exe", sys.executable, "-ArgsFile", argv,
                                 "-LogFile", log, *SMALL)
        self.assertEqual(result.returncode, 7, result.stdout + result.stderr)
        self.assertEqual(json.loads(log.read_bytes()), args)

    def test_no_slot_runs_no_command(self):
        output = self.tmp / "skipped.log"
        result = self.run_script("run_capped.ps1", "-Exe", sys.executable, "-LogFile", output,
                                 "-MinGB", "65536", "-MaxGB", "65536", wait_minutes=0)
        self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
        self.assertFalse(output.exists())

    def test_two_reservations_release(self):
        script = self.tmp / "slots.ps1"
        script.write_text("""
param($Common, $Scratch)
$ErrorActionPreference = 'Stop'
. $Common
$script:SlotDirectory = $Scratch
function Get-FreeCommitGB { return 10.0 }
$first = Enter-CappedSlot -MaxGB 4 -MinGB 3 -HeadroomGB 3 -WaitMinutes 0
$second = Enter-CappedSlot -MaxGB 4 -MinGB 3 -HeadroomGB 3 -WaitMinutes 0
if ($first.CapGB -ne 4 -or $second.CapGB -ne 3) { throw 'Incorrect reservations' }
if (Enter-CappedSlot -MaxGB 1 -MinGB 1 -HeadroomGB 1 -WaitMinutes 0) { throw 'Third slot granted' }
Exit-CappedSlot $first
$third = Enter-CappedSlot -MaxGB 4 -MinGB 3 -HeadroomGB 3 -WaitMinutes 0
if ($third.CapGB -ne 4) { throw 'Released slot unavailable' }
Exit-CappedSlot $second
Exit-CappedSlot $third
""", encoding="utf-8")
        subprocess.run(["pwsh", "-NoProfile", "-File", script, HERE / "capped_common.ps1", self.tmp / "slots"],
                       check=True, timeout=30)

    def test_current_repository_manifest(self):
        root = HERE.parents[1]
        script = (root / "grok-dossier/lean-ci/run_all.sh").read_text(encoding="utf-8")
        waves = dict(re.findall(r'^(WAVE[0-9]+)="([^"]*)"$', script, re.M))
        order = re.search(r'^FILES="([^"]*)"$', script, re.M)[1].split()
        expected = [path for ref in order for path in waves[ref.removeprefix("$")].split()]
        result = self.run_script("lean_ci_replay.ps1", "-Root", root, "-ListSources",
                                 "-Work", self.tmp / "unused")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.splitlines(), expected)
        self.assertFalse((self.tmp / "unused").exists())

    def test_reject_inconsistent_manifest_before_lock_or_cleanup(self):
        ci = self.tmp / "grok-dossier/lean-ci"
        ci.mkdir(parents=True)
        cases = [
            ('WAVE1="A.lean"\nWAVE3="B.lean"', '$WAVE1 $WAVE3'),
            ('WAVE1="A.lean"\nWAVE2="B.lean"', '$WAVE1'),
            ('WAVE1="A.lean"\nWAVE2="B.lean"', '$WAVE2 $WAVE1'),
            ('WAVE1="../A.lean"', '$WAVE1'),
            ('WAVE1="A.lean sub/A.lean"', '$WAVE1'),
        ]
        for waves, refs in cases:
            with self.subTest(waves=waves, refs=refs):
                (ci / "run_all.sh").write_text(f'{waves}\nFILES="{refs}"\n')
                result = self.run_script("lean_ci_replay.ps1", "-Root", self.tmp, "-ListSources")
                self.assertNotEqual(result.returncode, 0)

    def test_two_entry_points_and_failed_receipt(self):
        ci = self.tmp / "grok-dossier/lean-ci"
        ci.mkdir(parents=True)
        pin = (HERE.parents[1] / "grok-dossier/lean-ci/lean-toolchain").read_bytes()
        (ci / "lean-toolchain").write_bytes(pin)
        (ci / "lakefile.toml").write_text(
            'name = "fixture"\n[[lean_lib]]\nname = "FormalConjecturesForMathlib"\n')
        prereq = ci / "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
        prereq.parent.mkdir(parents=True)
        prereq.write_text("example : True := trivial\n")
        sources = ["A.lean", "B.lean", "C.lean", "erdos142-opus-computation/lean_drafts/FV142BridgeA.lean"]
        for rel, source in zip(sources, ["def a : Nat := 1", "import A\nexample : a = 1 := rfl",
                                        "example : True := trivial", "example : True := trivial"]):
            path = self.tmp / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source + "\n")
        sources.append("Fifth.lean")
        (self.tmp / sources[-1]).write_text("import B\nexample : a = 1 := rfl\n")
        (ci / "run_all.sh").write_text(
            "".join(f'WAVE{i}="{name}"\n' for i, name in enumerate(sources, 1))
            + 'FILES="$WAVE1 $WAVE2 $WAVE3 $WAVE4 $WAVE5"\n')
        work = self.tmp / "work [literal]"
        skipped = self.run_script("lean_ci_replay.ps1", "-Root", self.tmp, "-Work", work,
                                  "-MinGB", "65536", "-MaxGB", "65536", "-MemoryWaitMinutes", "0")
        self.assertNotEqual(skipped.returncode, 0)
        self.assertTrue((work / "version.log").is_file(), skipped.stdout + skipped.stderr)
        self.assertIn("skipped-low-memory", (work / "version.log").read_text())
        self.assertFalse((work / "results.txt").exists())
        lean_cap = ["-MinGB", ".8", "-MaxGB", "1.25", "-HeadroomGB", "1.5"]
        args = ["-Root", self.tmp, "-Work", work, *lean_cap]
        replay = self.run_script("lean_ci_replay.ps1", *args)
        prebuild = work / "prebuild.log"
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr +
                         (prebuild.read_text(encoding="utf-8") if prebuild.exists() else ""))
        self.assertIn("Verified 5 Lean compilation receipts", (work / "expect.txt").read_text())
        self.assertIn("RESULT Fifth.lean rc=0", (work / "results.txt").read_text())
        elab = self.run_script("lean_elab.ps1", "-Folder", self.tmp, "-EnvFile", work / "ENV.txt",
                               "-Files", "A.lean,B.lean", *lean_cap)
        self.assertEqual(elab.returncode, 0, elab.stdout + elab.stderr)
        self.assertIn("RESULT B rc=0 errors=0", elab.stdout)
        (self.tmp / sources[3]).write_text("theorem deliberatelyUnproved : True := by sorry\n")
        bad = self.run_script("lean_ci_replay.ps1", *args)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("unproved declaration", (work / "expect.txt").read_text())


if __name__ == "__main__":
    unittest.main()
