from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
for line in (P/"MANIFEST.sha256").read_text().splitlines():
 h,n=line.split("  ",1);assert hashlib.sha256((P/n).read_bytes()).hexdigest()==h,n
for key in ("primary","fixed-level","independent"):
 got=json.loads(subprocess.check_output([sys.executable,"-B",str(P/(key+"-check.py"))]))
 assert got==json.loads((P/(key+"-receipt.json")).read_text()),key
print("PASS: three exact portable controls and receipts; scoped local mathematical barriers only.")
