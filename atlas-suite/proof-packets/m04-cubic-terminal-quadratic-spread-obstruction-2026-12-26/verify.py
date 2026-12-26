from pathlib import Path
import json,subprocess,sys
P=Path(__file__).resolve().parent
for script,receipt,args in [
 ('verify-terminal-primary.py','terminal-primary-receipt.json',[]),
 ('verify-terminal-review.py','terminal-review-receipt.json',['--compare']),
 ('verify-terminal-addendum-independent.py','terminal-addendum-review-receipt.json',[]),
 ('verify-obstruction-primary.py','obstruction-primary-receipt.json',['--compare']),
 ('verify-obstruction-review.py','obstruction-review-receipt.json',[])]:
 x=json.loads(subprocess.check_output([sys.executable,'-B',str(P/script),*args]))
 assert x==json.loads((P/receipt).read_bytes()),script
 print('PASS',script)
print('All portable exact controls match historical receipts; source pin replay is historical, not a new Lean verification.')
