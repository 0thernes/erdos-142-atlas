from pathlib import Path
import shutil, subprocess, tempfile, os, re, hashlib

root = Path(__file__).resolve().parent
lean = shutil.which("lean")
if not lean:
    raise SystemExit("Lean 4.35.0 required")
print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
with tempfile.TemporaryDirectory(dir=root) as scratch:
    work = Path(scratch)
    for name, expected in [("Gap", 2), ("Window", 4), ("Threshold", 3)]:
        src = root / (name + ".lean")
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src.read_text(encoding="utf8")):
            raise SystemExit("Unexpected placeholder or trust extension")
        print(src.name, hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
        shutil.copy2(src, work / src.name)
        run = subprocess.run([lean, "-DwarningAsError=true", "-o", name+".olean", src.name],
            cwd=work, env=dict(os.environ, LEAN_PATH=str(work)), text=True,
            encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        reports = re.findall(r"depends on axioms: \[(.*?)\]", run.stdout)
        if len(reports) != expected or any(set(row.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for row in reports):
            raise SystemExit("Unexpected axiom report")
print("PASS. Three fresh modules and nine axiom reports.")
