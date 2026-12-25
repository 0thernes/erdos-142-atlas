from pysat.solvers import Glucose3
from pysat.card import CardEnc,EncType
from pathlib import Path
import time, json
n=57; top=57
C=[[-(a+1),-(a+d+1),-(a+2*d+1),-(a+3*d+1)] for d in range(1,19) for a in range(n-3*d)]
C.append([1]) # nonempty set translates by its minimum; proof also covers original interval
enc=CardEnc.atleast(list(range(1,n+1)),bound=29,encoding=EncType.seqcounter,top_id=top)
C+=enc.clauses;top=enc.nv
caps={15:10,20:12,26:15,29:17}
for m,b in caps.items():
 for s in range(n-m+1):
  enc=CardEnc.atmost(list(range(s+1,s+m+1)),bound=b,encoding=EncType.seqcounter,top_id=top)
  C+=enc.clauses;top=enc.nv
print('CNF',top,len(C),flush=True)
t=time.time()
with Glucose3(bootstrap_with=C,with_proof=True) as S:
 S.conf_budget(500000)
 sat=S.solve_limited()
 print('sat',sat,'elapsed',time.time()-t,'stats',S.accum_stats(),flush=True)
 if sat is False:
  proof=S.get_proof()
  if not proof or proof[-1].strip()!='0':proof=(proof or [])+['0']
  Path('upper57.drup').write_text('\n'.join(proof)+'\n',encoding='ascii')
  Path('upper57.cnf').write_text(f'p cnf {top} {len(C)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in C)+'\n')
  print('proof saved',len(proof),flush=True)
