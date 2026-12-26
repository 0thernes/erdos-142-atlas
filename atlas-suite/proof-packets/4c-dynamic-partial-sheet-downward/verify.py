from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
for line in (P/"MANIFEST.sha256").read_text().splitlines():
 digest,name=line.split("  ",1)
 assert hashlib.sha256((P/name).read_bytes()).hexdigest()==digest,name
for stem in ("polygon","support"):
 got=json.loads(subprocess.check_output([sys.executable,"-B",str(P/(stem+"-check.py"))]))
 expected=json.loads((P/(stem+"-receipt.json")).read_text())
 assert got==expected,stem
print("PASS: exact polygon and independent affine-support certificates; same-history negative AP caught. Finite geometry only.")
