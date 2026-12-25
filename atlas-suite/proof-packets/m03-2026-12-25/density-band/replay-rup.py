from pysat.solvers import Minisat22
from pysat.card import CardEnc,EncType
from pathlib import Path
import json,time,hashlib
n=57; top=n
# Independently reconstruct literal AP edges by start/step rather than step/start
C=[[-(a+1),-(a+d+1),-(a+2*d+1),-(a+3*d+1)] for a in range(n) for d in range(1,(n-1-a)//3+1)]
assert len(C)==513
C.sort(key=lambda f:(-f[1]+f[0],-f[0]))
C.append([1]);e=CardEnc.atleast(list(range(1,n+1)),bound=29,encoding=EncType.seqcounter,top_id=top);C+=e.clauses;top=e.nv
for m,b in [(15,10),(20,12),(26,15),(29,17)]:
 for s in range(n-m+1):
  e=CardEnc.atmost(list(range(s+1,s+m+1)),bound=b,encoding=EncType.seqcounter,top_id=top); C+=e.clauses;top=e.nv
raw=Path('upper57.cnf').read_text().splitlines()
assert raw[0]==f'p cnf {top} {len(C)}'
assert len(raw)==len(C)+1
assert all(list(map(int,l.split()))==cl+[0] for l,cl in zip(raw[1:],C))
steps=deletions=0;start=time.monotonic()
with Minisat22(bootstrap_with=C) as S:
 for line in Path('upper57.drup').open(encoding='ascii'):
  d=line.strip().startswith('d '); lits=line.split()[1:] if d else line.split();cl=list(map(int,lits))
  assert cl and cl[-1]==0 and all(0<abs(x)<=top for x in cl[:-1])
  if d:deletions+=1;continue
  cl=cl[:-1];ok,_=S.propagate(assumptions=[-v for v in cl])
  assert not ok,(steps,cl)
  steps+=1
  S.add_clause(cl)
  if steps%25000==0:print(steps,'time',round(time.monotonic()-start,1),flush=True)
  if not cl: assert line.strip()=='0';break
 else:raise AssertionError('no empty clause')
 assert all(not l.strip() for l in [])
result={'result':'UNSAT via independent reverse-unit-propagation replay','rup_additions':steps,'ignored_deletions':deletions,'variables':top,'clauses':len(C),'ap_edges':513,'scope':'literal AP clauses, cardinality at least 29, minimum translation, and verified caps 15/20/26/29','seconds':time.monotonic()-start}
Path('rup-receipt.json').write_text(json.dumps(result,indent=2))
print(result,flush=True)
