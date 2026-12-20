"""Replay both conclusions from source, in a private directory with no cached builds."""
from pathlib import Path
from hashlib import sha256
import os
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
exe = os.environ.get("LEAN_EXE") or shutil.which("lean")
if not exe:
    raise SystemExit("Lean 4.35.0 required. Set LEAN_EXE or put lean on PATH.")
version = subprocess.check_output([exe, "--version"], encoding="utf8").strip()
print(version, flush=True)
if not re.search(r"version 4\.35\.0[ ,]", version):
    raise SystemExit("Expected Lean 4.35.0")
modules = {
    "Uniform": 3, "Burst": 2, "Cuts": 2, "Guard": 0, "History": 1,
    "Record": 1, "State": 2, "Shift": 4, "Smooth": 1, "Select": 1,
    "Pair": 1, "Walk": 3, "Barrier": 1, "StrictQuarter": 1, "Audit": 1,
}
if {p.stem for p in root.glob("*.lean")} != set(modules):
    raise SystemExit("The source inventory differs from this replay plan.")
seen = {"Std"}
with tempfile.TemporaryDirectory(dir=root) as tmp:
    env = dict(os.environ, LEAN_PATH=tmp, TEMP=tmp, TMP=tmp, TMPDIR=tmp)
    for mod, count in modules.items():
        src = root / (mod + ".lean")
        data = src.read_bytes()
        if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|run_tac)\b", data):
            raise SystemExit("Unexpected trust extension in " + mod)
        if not set(re.findall(r"^import (\w+)$", data.decode().replace("\r", ""), re.M)) <= seen:
            raise SystemExit("Unexpected module dependency in " + mod)
        print(src.name, sha256(data).hexdigest(), flush=True)
        (Path(tmp) / src.name).write_bytes(data)
        proc = subprocess.run([exe, "-j1", "-DwarningAsError=true", "-o", mod + ".olean", src.name],
                              cwd=tmp, env=env, encoding="utf8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        reports = re.findall(r"depends on axioms: \[(.*?)\]", proc.stdout)
        if len(reports) != count or any(set(row.split(", ")) -
                {"propext", "Classical.choice", "Quot.sound"} for row in reports):
            raise SystemExit("Unexpected dependency report for " + mod)
        seen.add(mod)
print(f"PASS. {len(modules)} fresh modules and {sum(modules.values())} axiom reports.")
