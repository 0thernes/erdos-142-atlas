from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

def require(x):
    if not x: raise RuntimeError('verification failed')
def aps(n):
    return [(a,a+r,a+2*r) for r in range(1,(n-1)//2+1) for a in range(n-2*r)]
for n in range(1,257):
    require(len(aps(n))==(n-1)**2//4)

rows=[]
for p in (5,7,11):
    n=p-1
    A=aps(n)
    # Signed, nonmonotone scores intentionally have positive and negative defects.
    B=set(range(p-1)); H={x:((2*x+1)%p,(x*x+1)%p) for x in B}
    for width in (1,2,3):
        for dims in (1,2):
            tau=0; signs=set()
            for y,h in product(B,range(p)):
                x,z=(y-h)%p,(y+h)%p
                if x not in B or z not in B:continue
                diff=tuple(H[x][i]+H[z][i]-2*H[y][i] for i in range(dims))
                signs.update((v>0)-(v<0) for v in diff)
                tau+=all(abs(v)<=2*width for v in diff)
            T=F(tau,len(B)*p); mu=F(len(B),p)
            kept_total=ap_total=0; best=0; best_same=0
            for theta,xi in product(range(p),repeat=2):
                q=lambda i:(theta*i+xi)%p
                kept={i for i in range(n) if q(i) in B}; kept_total+=len(kept)
                layer=lambda i:tuple(H[q(i)][j]//width for j in range(dims))
                bad=[(a,b,c) for a,b,c in A if {a,b,c}<=kept and layer(a)==layer(b)==layer(c)]
                ap_total+=len(bad); kept-={a for a,b,c in bad}
                layers={}
                for i in kept:layers.setdefault(layer(i),set()).add(i)
                for group in layers.values():require(not any(set(e)<=group for e in A))
                best=max(best,len(kept));best_same=max(best_same,max(map(len,layers.values()),default=0))
            require(F(kept_total,p*p)==n*mu)
            require(F(ap_total,p*p)<=len(A)*mu*T)
            L=((p-1)//width+1)**dims
            rhs=n*mu*max(F(0),1-F(len(A),n)*T)/L
            require(best_same>=rhs)
            require(-1 in signs and 1 in signs)
            rows.append({'prime':p,'N':n,'score_dimensions':dims,'width':width,'T':str(T),'layer_rhs':str(rhs),'actual_best_clean_layer':best_same})
result={'AP_count_cases':256,'signed_finite_group_cases':len(rows),'scope':'Only exact finite analogue controls; not proof of continuous torus claim or new bound. Prime p>N, all AP steps invertible.','cases':rows}
Path(__file__).with_name('exact-controls.json').write_text(json.dumps(result,indent=2)+chr(10))
print(len(rows),'exact signed-grid checks; 256 AP count checks')
