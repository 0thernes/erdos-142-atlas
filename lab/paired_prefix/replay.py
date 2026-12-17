"""Check the standalone standard-library proof suite from an empty directory."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
lean = os.getenv("LEAN_EXE") or shutil.which("lean")
if not lean:
    raise SystemExit("Put Lean 4.35.0 on PATH or set LEAN_EXE")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.35.0," not in version and "version 4.35.0 " not in version:
    raise SystemExit("Expected Lean 4.35.0")
modules = {"Uniform": 3, "Burst": 2, "Cuts": 2, "Infinite": 4, "Limits": 3}
with tempfile.TemporaryDirectory(dir=root) as tmp:
    env = dict(os.environ, TMP=tmp, TEMP=tmp, TMPDIR=tmp, LEAN_PATH=tmp)
    for name, expected in modules.items():
        source = root / (name + ".lean")
        data = source.read_bytes()
        if re.search(rb"\b(sorry|admit|axiom|native_decide)\b", data):
            raise SystemExit("Unexpected placeholder or trust extension")
        print(source.name, hashlib.sha256(data).hexdigest(), flush=True)
        shutil.copyfile(source, Path(tmp) / source.name)
        run = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-o",
                              name + ".olean", source.name], cwd=tmp, env=env,
                             encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        reports = re.findall(r"depends on axioms: \[(.*?)\]", run.stdout)
        if len(reports) != expected or any(set(row.split(", ")) -
                {"propext", "Classical.choice", "Quot.sound"} for row in reports):
            raise SystemExit("Unexpected axiom report")
print("PASS. Five clean modules and 14 verified axiom reports.")
