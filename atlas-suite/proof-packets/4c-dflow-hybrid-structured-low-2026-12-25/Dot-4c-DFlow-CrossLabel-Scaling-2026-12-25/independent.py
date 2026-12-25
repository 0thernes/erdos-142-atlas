from pathlib import Path
from fractions import Fraction
import json,math
f=Path(__file__).with_name('result.json');data=json.loads(f.read_text())
W65=[0,1,7,8,17,18,21,22,31,32,38,39,51,53]
W91=[0,5,9,12,14,20,30,33,34,37,39,47,49,53,83,88,90]
bench={60:(65,W65),112:(195,[x+65*y for x in W65 for y in (0,1)]),256:(273,[x+91*y for x in W91 for y in (0,1)])}
checks=0;best={};variants=0
for c in data['cases']:
    p=c['p'];D=c['D'];P=p*p
    rr=[]
    rr.append(('asymmetric',c['asymmetric']['occupied']))
    for r in c['rows']:
        rr.append((f'C{r["C"]}-whole-label',r['occupied']))
        rr.append((f'C{r["C"]}-vertex-cover',r['vertex_cover']['occupied']))
    for label,Y in rr:
        Q=set(Y);assert len(Q)==len(Y) and all(0<=x<P for x in Q)
        assert not any((x+j)%P in Q and (x+2*j)%P in Q for x in Q for j in range(1,D+1))
        checks+=len(Q)*D;variants+=1
        if p not in best or len(Q)>best[p]['count']:
            best[p]=dict(D=D,count=len(Q),period=P,variant=label,kind=c['B_kind'],b=c['b'],density=str(Fraction(len(Q),P)),finite_loss=math.log2(P/len(Q))/math.sqrt(math.log2(D)))
for p,row in best.items():
    D=row['D'];P,Q=bench[D];Q=set(Q)
    assert not any((x+j)%P in Q and (x+2*j)%P in Q for x in Q for j in range(1,D+1))
    row['independent_benchmark']=dict(period=P,count=len(Q),density=str(Fraction(len(Q),P)))
    assert Fraction(row['count'],row['period'])<Fraction(len(Q),P)
    checks+=len(Q)*D
out=dict(status='PASS',independently_verified_variants=variants,endpoint_oriented_step_checks=checks,best=best)
Path(__file__).with_name('independent-result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
