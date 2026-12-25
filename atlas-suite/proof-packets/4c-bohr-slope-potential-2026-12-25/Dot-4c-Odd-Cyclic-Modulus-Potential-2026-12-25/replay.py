from math import gcd
from fractions import Fraction
from pathlib import Path
import json
def require(x,msg):
    if not x: raise RuntimeError(msg)
def pairmasks(q,c):
    return [[(1<<((y-h)%q))|(1<<((y+h)%q)) for h in range(1,(q+1)//2)
        if (2*c*h)%q] for y in range(q)]
def peel(mask,pairs):
    seq=[]
    while mask:
        previous=mask
        for y,plist in enumerate(pairs):
            if mask>>y&1 and all(mask&z!=z for z in plist):
                seq.append(y);mask^=1<<y;break
        if previous==mask:return None
    return seq
def test_score(q,c,vertices,score):
    A=set(vertices)
    for y in A:
        for h in range(q):
            x,z=(y-h)%q,(y+h)%q
            if x not in A or z not in A:continue
            w=Fraction((2*c*h)%q,q)
            w=min(w,1-w)**2
            D=score[x]+score[z]-2*score[y]
            require(D>=0,'negative defect')
            if w:require(D>=8*w,'strict quotient witness gap')
results=[];N=0; accepted=0
for q in range(3,16,2):
    for c in range(q):
        pairs=pairmasks(q,c);best=-1;bestmask=None;accept=0;reject=0
        upper=(q+gcd(q,c))//2
        for mask in range(1<<q):
            seq=peel(mask,pairs);N+=1
            if seq is not None:
                accept+=1; size=mask.bit_count()
                require(size<=upper,'maximum upper')
                if size>best:best=size;bestmask=mask
                # Check explicit constructive strict potential certificate for every accepted set:
                # order ranks earlier = larger 3-power, hence positive weighted edge gap.
                ranks={v:i for i,v in enumerate(seq)}
                for y in seq:
                    for z in pairs[y]:
                        if mask&z!=z:continue
                        require(any(ranks[x]<ranks[y] for x in seq if z>>x&1),'peel certificate')
            else:reject+=1
        require(best==upper,'attainment')
        g=gcd(q,c);m=q//g; vertices=[x for x in range(q) if x%m<=(m-1)//2]
        require(len(vertices)==upper,'quotient witness cardinality')
        test_score(q,c,vertices,{x:(x%m)**2 for x in vertices})
        require(peel((1<<q)-1,pairs) is not None if c==0 else peel((1<<q)-1,pairs) is None,'full-group negative control')
        results.append(dict(q=q,c=c,gcd=g,exact=best,accepted=accept,rejected=reject,quotient_witness=vertices))
        accepted+=accept
# A nontrivial proper subgroup can be strictly larger than the coprime ceiling.
require(next(r for r in results if (r['q'],r['c'])==(9,3))['exact']==6,'q9 c3')
require(next(r for r in results if (r['q'],r['c'])==(9,1))['exact']==5,'q9 c1')
# Exact obstruction showing zero-cost constraints cannot be omitted:
badset={0,1,2,3,6}
badmask=sum(1<<v for v in badset)
require(peel(badmask,pairmasks(9,3)) is not None,'zero-cost relaxation countermodel')
cycle=[(6,0,3),(0,1,2),(1,2,3),(0,3,6),(2,6,1)]
coefs=[0]*9; pos=0
for x,y,z in cycle:
    require({x,y,z}<=badset and (x+z-2*y)%9==0,'balanced AP')
    coefs[x]+=1;coefs[y]-=2;coefs[z]+=1
    pos+=((3*(x-z))%9!=0)
require(coefs==[0]*9 and pos==3,'exact balanced weighted cycle')
out=dict(zero_cost_counterexample={'q':9,'c':3,'vertices':sorted(badset),'AP_cycle':cycle,'positive_cost_APs':pos,'balance':coefs},total_subsets=N,relaxation_accepted=accepted,relaxation_rejected=N-accepted,parameter_classes=len(results),scope='Exact exhaustive peeling checks for odd q=3..15 all c residues; positive-cost relaxation certificate for every accepted set (exact strict feasibility only when gcd(q,c)=1); full cyclic quotient-witness gap with κ=8. General theorem is analytic, not claimed end-to-end Lean.',results=results)
Path(__file__).with_name('replay.json').write_bytes((json.dumps(out,indent=2)+'\n').encode())
print({k:v for k,v in out.items() if k!='results'})
