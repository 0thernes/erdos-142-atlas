from pathlib import Path
from pysat.solvers import Glucose4
import json
p=Path(__file__).parent;out=[]
for cnf in sorted(p.glob('*.cnf')):
 clauses=[list(map(int,l.split()))[:-1] for l in cnf.read_text().splitlines() if l and l[0] not in 'pc']
 add=delete=0;empty=False
 with Glucose4(bootstrap_with=clauses) as s:
  for line in cnf.with_suffix('.drup').read_text().splitlines():
   if line.startswith('d '):delete+=1;continue
   c=list(map(int,line.split()))[:-1]
   if not c:empty=True
   ok,_=s.propagate(assumptions=[-x for x in c])
   assert not ok,(cnf.name,add,c)
   s.add_clause(c);add+=1
 assert empty
 out.append({'cnf':cnf.name,'RUP_additions':add,'ignored_deletions':delete,'status':'PASS'})
print(json.dumps(out));(p/'rup-result.json').write_text(json.dumps(out,indent=2)+'\n')
