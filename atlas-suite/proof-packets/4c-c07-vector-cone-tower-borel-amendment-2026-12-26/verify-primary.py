from fractions import Fraction as F
from itertools import combinations
from bisect import bisect_right
import json,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
raw=json.loads((root/'certificate.json').read_bytes())
assert len(raw['f'])==len(raw['p_nodes'])==raw['N'] and all(0<=i<=raw['f_scale'] for i in raw['f'])
assert all(i>=0 for i in raw['p_nodes'])
L,R,A,u,p=map(F,raw['parameters']);N=raw['N'];dx=(R-L)/(N-1)
xs=[L+i*dx for i in range(N)];f=[F(a,raw['f_scale']) for a in raw['f']]
C=[F(0)]
for a,b in zip(f,f[1:]):C.append(C[-1]+(a+b)*dx/2)
def ev(P,x):return P[0]*x+P[1]
def scale(P,k):return tuple(z*k for z in P)
def add(P,Q):return tuple(a+b for a,b in zip(P,Q))
def prim_poly(y,x):
    mid=ev(y,x);assert L<=mid<=R,(mid,x,y)
    i=max(0,min(N-2,bisect_right(xs,mid)-1))
    a,b=y[0],y[1]-xs[i];s=(f[i+1]-f[i])/(2*dx)
    return (C[i]+f[i]*b+s*b*b, f[i]*a+2*s*a*b, s*a*a)
def sub(P,Q):return tuple(a-b for a,b in zip(P,Q))
def score(i,x):return f[i]+(f[i+1]-f[i])*(x-xs[i])/dx
def roots_for(P,Q,a,b):
    if P[0]==Q[0]:return []
    x=(Q[1]-P[1])/(P[0]-Q[0]);return [x] if a<x<b else []
lam=F(raw['lambda']);mut=F(580519,1000000)
fail=[];checks=0;outer=0;zero=0;positive=[];mutation=0
for i in range(N-1):
    if f[i]==0 and f[i+1]==0:continue
    a,b=xs[i],xs[i+1];off0=F(raw['p_nodes'][i],raw['p_offset_scale']);off1=F(raw['p_nodes'][i+1],raw['p_offset_scale']);m=(off1-off0)/dx;pa=(p+m,off0-m*a)
    lo=[pa,(F(0),-F(1,10)),(-A/2,(L+F(1,3))/2)]
    hi=[add(pa,(F(0),F(1,2))),(u,F(1,2)),(F(0),F(9,10)),(-A/2,(R+F(1,3))/2)]
    h0=[add(pa,(F(0),F(1,2))),(F(0),-F(1,10)),(-A/2,(-R+F(8,3))/4)]
    h1=[add(pa,(F(0),F(3,4))),(u,F(1,2)),(F(0),F(9,10)),(-A/2,(-L+F(8,3))/4)]
    cuts={a,b}
    for G in (lo+hi,h0+h1):
        for P,Q in combinations(G,2):cuts.update(roots_for(P,Q,a,b))
    cs=sorted(cuts)
    for aa,bb in zip(cs,cs[1:]):
        mid=(aa+bb)/2
        l0=max(lo,key=lambda P:ev(P,mid));l1=min(hi,key=lambda P:ev(P,mid))
        k0=max(h0,key=lambda P:ev(P,mid));k1=min(h1,key=lambda P:ev(P,mid))
        pair=[]
        if ev(l0,mid)<ev(l1,mid):
            pair.append((add((A,-F(1,3)),scale(l0,2)),add((A,-F(1,3)),scale(l1,2)),F(1,2)))
        if ev(k0,mid)<ev(k1,mid):
            pair.append((add((-2*A,F(8,3)),scale(k1,-4)),add((-2*A,F(8,3)),scale(k0,-4)),F(1,4)))
        subcuts={aa,bb}
        for P,Q,k in pair:
            for y in (P,Q):
                if not y[0]:continue
                x1,x2=sorted([ev(y,aa),ev(y,bb)])
                for z in xs[bisect_right(xs,x1):bisect_right(xs,x2)]:
                    r=(z-y[1])/y[0]
                    if aa<r<bb:subcuts.add(r)
        ss=sorted(subcuts)
        for l,r in zip(ss,ss[1:]):
            m=(l+r)/2;Fpoly=(f[i]-(f[i+1]-f[i])*xs[i]/dx,(f[i+1]-f[i])/dx,F(0))
            poly=scale(Fpoly,-lam)
            for P,Q,k in pair:poly=add(poly,scale(sub(prim_poly(Q,m),prim_poly(P,m)),k))
            pts=[l,r]
            if poly[2]>0:
                t=-poly[1]/(2*poly[2])
                if l<t<r:pts.append(t)
            vals=[sum(c*x**j for j,c in enumerate(poly)) for x in pts]
            v=min(vals);checks+=1
            assert v>=0,(i,l,r,v)
            if v==0:zero+=1
            else:positive.append(v)
            bad=add(poly,scale(Fpoly,lam-mut))
            badpts=[l,r]
            if bad[2]>0:
                t=-bad[1]/(2*bad[2])
                if l<t<r:badpts.append(t)
            if min(sum(c*x**j for j,c in enumerate(bad)) for x in badpts)<0:mutation+=1
    outer+=1

root_index=max(0,min(N-2,bisect_right(xs,F(0))-1))
root_f=score(root_index,F(0));assert root_f>0
assert mutation>0 and lam<F(580518528116805469013,10**21)
print(json.dumps({'rate':str(lam),'root_f':str(root_f),'positive_cells':outer,'exact_quadratic_subintervals':checks,'zero_minima':zero,'min_positive_margin':str(min(positive)),'mutation_rate':'580519/1000000','mutation_rejected_subintervals':mutation,'proof_scope':'scalar member of vector/cone state family, exact subeigenfunction, weaker than incumbent'},sort_keys=True))
