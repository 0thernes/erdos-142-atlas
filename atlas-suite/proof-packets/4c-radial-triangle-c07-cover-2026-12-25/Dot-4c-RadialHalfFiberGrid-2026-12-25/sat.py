import json
from pathlib import Path
from search import generate
from pysat.solvers import Glucose4
from pysat.card import CardEnc,EncType
def run(q,n,target,budget):
 pts,verts,bad=generate(q,n);N=len(verts);M=len(pts)
 ix={z:i for i,z in enumerate(pts)}
 clauses=[[-i-1,N+ix[x]+1] for i,(x,e) in enumerate(verts)]
 clauses += [[-l-1,-r-1,-N-k-1] if l!=r else [-l-1,-N-k-1] for l,r,k in bad]
 clauses += CardEnc.atleast(lits=list(range(1,N+1)),bound=target,top_id=N+M,encoding=EncType.seqcounter).clauses
 with Glucose4(bootstrap_with=clauses,with_proof=True) as s:
  s.conf_budget(budget);res=s.solve_limited(expect_interrupt=True)
  rec={'q':q,'n':n,'target':target,'status':res,'clauses':len(clauses),'conf_budget':budget}
  if res is False:
   proof=s.get_proof();name=f'q{q}-n{n}-target{target}'
   p=Path(__file__).parent
   (p/(name+'.cnf')).write_text(f'p cnf {max(abs(x) for c in clauses for x in c)} {len(clauses)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in clauses)+'\n')
   (p/(name+'.drup')).write_text('\n'.join(proof)+'\n');rec['proof_rows']=len(proof)
  if res:
   chosen={x-1 for x in s.get_model() if 1<=x<=N};Y={ix[verts[i][0]] for i in chosen}
   assert len(chosen)>=target and not any(l in chosen and r in chosen and k in Y for l,r,k in bad)
   rec['selected_cells']=[verts[i] for i in sorted(chosen)]
  return rec
if __name__=='__main__':
 out=[]
 for q,n,target,budget in [(3,2,10,100000),(4,2,17,100000),(5,2,34,20000),(6,2,49,20000),(3,3,43,10000)]:
  rec=run(q,n,target,budget);out.append(rec);print(json.dumps(rec),flush=True)
  Path(__file__).with_name('sat-result.json').write_text(json.dumps(out,indent=2)+'\n')
