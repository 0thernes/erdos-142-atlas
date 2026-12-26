from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
for row in (P/'MANIFEST.sha256').read_text().splitlines():
 h,n=row.split('  ');assert hashlib.sha256((P/n).read_bytes()).hexdigest()==h
for script,receipt in [('verify-primary.py','primary-receipt.json'),('verify-independent.py','independent-receipt.json')]:
 assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/script)]))==json.loads((P/receipt).read_bytes()),script
 print('PASS',script)
