from pathlib import Path
import subprocess,sys,json,hashlib
P=Path(__file__).resolve().parent
for l in (P/"SHA256SUMS").read_text(encoding="ascii").splitlines():
    h,n=l.split("  ",1);f=P/n
    if f.resolve().parent!=P or not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest()!=h:
        raise SystemExit("manifest mismatch: "+n)
names=["primary-controls.py","independent-controls.py"]
result={n:json.loads(subprocess.check_output([sys.executable,"-B",str(P/n)],cwd=P)) for n in names}
expected=json.loads((P/"portable-result.json").read_text(encoding="utf-8"))
if result!=expected:raise SystemExit("portable result mismatch")
print("Manifest and both portable finite results PASS. Analytic probabilistic scope; no Lean or enormous witness enumeration.")
