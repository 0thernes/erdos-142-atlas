from fractions import Fraction as F
from functools import lru_cache
import itertools as it,json
from pathlib import Path
# Independent checker: optimize in endpoint mean s and half-difference h, not polygon vertices/edges.
@lru_cache(None)
def min2(M,i,j,k,T,mx,ox,my,oy,mz,oz):
    lo=max(F(i+k,2), F(2*j+T,2));hi=min(F(i+k+2,2),F(2*j+T+2,2))
    assert lo<hi
    # X=s+h, Z=s-h. Lower and upper h affine bounds.
    lows=[(-1,F(i)),(1,-F(k+1))]
    ups=[(-1,F(i+1)),(1,-F(k))]
    # Unconstrained minimizer in h: derivative 2 mx(mx(s+h)-M ox) -2 mz(mz(s-h)-M oz)=0
    den=mx*mx+mz*mz
    opt=(F(mz*mz-mx*mx,den),F(mx*M*ox-mz*M*oz,den))
    lines=lows+ups+[opt];knots={lo,hi}
    for (a,b),(c,e) in it.combinations(lines,2):
        if a!=c:
            s=(e-b)/(a-c)
            if lo<s<hi:knots.add(s)
    def ev(l,s):return l[0]*s+l[1]
    def f(s,h):return (mx*(s+h)-M*ox)**2+(mz*(s-h)-M*oz)**2-2*(my*(s-F(T,2))-M*oy)**2
    vals=[]
    K=sorted(knots)
    for p,q in zip(K,K[1:]):
        s=(p+q)/2
        L=max(lows,key=lambda a:ev(a,s));U=min(ups,key=lambda a:ev(a,s))
        assert ev(L,s)<=ev(U,s)
        H=L if ev(opt,s)<ev(L,s) else U if ev(opt,s)>ev(U,s) else opt
        # quadratic in t in [0,1] where s=p+t(q-p); recover coefficients by three samples
        f0=f(p,ev(H,p));f1=f(q,ev(H,q));fm=f(s,ev(H,s))
        A=2*(f0+f1-2*fm);B=f1-f0-A
        vals.extend((f0,f1))
        if A>0:
            t=-B/(2*A)
            if 0<t<1:vals.append(f0+B*t+A*t*t)
    return min(vals)
def chart(M,i,j):
    m=1 if i<M//2 else 2
    o=0 if j<M//2 else 1
    return m,o
def inside(M,i,j):
    x0=F(i,M);x1=F(i+1,M);m,o=chart(M,i,j)
    v0=F(m*j,M)-o;v1=F(m*(j+1),M)-o
    if m==1:
        return x1<=F(1,2) and max(abs(v0),abs(v1))<=(F(5,24)+F(7,12)*x0)/2
    H=min(F(1,2),F(7,12)*(2-2*x1))
    return x0>=F(1,2) and x1<=F(3,4) and F(1,2)-H/2<=v0<=v1<=F(1,2)+H/2
def shifts(M,i,j,k,t):
    return [t+n*M for n in (-2,-1,0,1,2) if abs(i+k-2*j-t-n*M)<2]
def verify(rec,offsets=None):
    M=rec['M'];T=tuple(rec['T']);rho=F(rec['rho'])
    A=offsets if offsets is not None else [(i,j,g,F(0)) for g in (0,1) for i,j in rec['selected'+str(g)]]
    if offsets is not None:A=offsets
    assert all(inside(M,i,j) for i,j,g,c in A)
    phys={( (i+g*T[0])%M,(j+g*T[1])%M) for i,j,g,c in A}
    assert len(phys)==len(A)
    checks=0;minimum=None
    for i,u,g,cx in A:
        mx,ox=chart(M,i,u)
        for k,w,h,cz in A:
            mz,oz=chart(M,k,w)
            target=(0,0) if g==h else T
            for j,v,e,cy in A:
                tx=shifts(M,i,j,k,target[0]);tv=shifts(M,u,v,w,target[1])
                if not tx or not tv:continue
                my,oy=chart(M,j,v)
                R=min(min2(M,i,j,k,t,1,0,1,0,1,0) for t in tx)+rho*min(min2(M,u,v,w,t,mx,ox,my,oy,mz,oz) for t in tv)
                R=R/(M*M)+cx+cz-2*cy
                assert R>=0,(M,(i,u,g),(j,v,e),(k,w,h),R)
                minimum=R if minimum is None else min(R,minimum)
                checks+=1
    return dict(M=M,T=T,cells=len(A),area=str(F(len(A),M*M)),triples=checks,min_defect=str(minimum))
if __name__=='__main__':
    W=json.loads(Path('witnesses.json').read_text())
    R1=verify(W['copied'])
    best2=W['offset'];C=best2['cells'];n=len(C);A=[(C[i%n][0],C[i%n][1],i//n,F(best2['potential'][i])) for i in best2['S']]
    R2=verify(best2,A)
    S=W['strict'];M=S['M'];T=S['t'];C=S['selected'];n=len(C)
    assert all(inside(M,i,j) for i,j in C)
    for (i,u),(k,w),(j,v) in it.product(C,repeat=3):
        assert not(shifts(M,i,j,k,T[0]) and shifts(M,u,v,w,T[1]))
    R3=dict(M=M,T=T,retained=n,doubled_area=str(F(2*n,M*M)),triples=n**3)
    print(json.dumps(dict(copied_height=R1,cell_offset=R2,strict_shift=R3,status='PASS')))
