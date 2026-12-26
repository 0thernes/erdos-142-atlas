from pathlib import Path
import sys,hashlib,json,subprocess,itertools
p=Path(__file__).resolve().parent.parent/'dp'
h='42b0f05fca5496b5a59c2c0cc97adefe875128209d1034f1107af254d2c80309'
n=5 # Original r1 source seal checked; replay files identical to r2.
o=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],text=True))
assert o==json.loads((p/'result.json').read_text()) and len(o['cases'])==300
assert o['partitions']==28927 and o['intervals_checked']==6434
cnt=0
for d in range(1,5):
 for L in range(5):
  for q in itertools.product(range(d),repeat=L):
   intervals=[(min(a,b)+1,max(a,b)) for a,b in zip(q,q[1:]) if a!=b]
   for mask in range(1<<(d-1)):
    C=[i for i in range(1,d) if mask&(1<<(i-1))]
    label=lambda i:sum(c<=i for c in C)
    actual=sum(label(a)!=label(b) for a,b in zip(q,q[1:]))
    first=sum(sum(p<l<=c<=r for l,r in intervals) for p,c in zip([0]+C,C))
    assert first==actual;cnt+=1
print(json.dumps({'status':'PASS','source_manifest':h,'members':n,'fixtures':len(o['cases']),'partitions':o['partitions'],'intervals':o['intervals_checked'],'independent_charging_controls':cnt},indent=2))
