from pathlib import Path
import subprocess,sys,argparse,json,hashlib
P=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
ap=argparse.ArgumentParser()
ap.add_argument("--source-repo",type=Path)
a=ap.parse_args()
for line in (P/"SHA256SUMS").read_text(encoding="ascii").splitlines():
    h,n=line.split("  ",1); f=P/n
    if f.resolve().parent!=P or not f.is_file() or sha(f.read_bytes())!=h:
        raise SystemExit("manifest mismatch: "+n)
names=["counterexample-controls.py","support-controls.py","independent-controls.py"]
result={}
for n in names:
    result[n]=json.loads(subprocess.check_output([sys.executable,"-B",str(P/n)],cwd=P))
expected=json.loads((P/"portable-result.json").read_text(encoding="utf-8"))
if result!=expected:raise SystemExit("portable result mismatch")
if a.source_repo:
    pins=json.loads((P/"source-pins.json").read_text(encoding="utf-8-sig"))
    for name,x in pins["files"].items():
        b=subprocess.check_output(["git","-C",str(a.source_repo),"show",pins["commit"]+":"+name])
        if sha(b)!=x["sha256"]:raise SystemExit("source pin mismatch: "+name)
    print("Source blobs: 4 exact. Not a Lean rebuild.")
else:
    print("Source blobs: pinned metadata only (use --source-repo for byte check).")
print("Manifest and all independent portable finite outputs: PASS. Analytic scope unchanged.")
