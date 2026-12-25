"""Exact replay: parameterized block trades, actual finite flow, connectivity gates."""
from collections import Counter,defaultdict
from itertools import chain
import json
from pathlib import Path

def val(B,w):return sum(d*B**i for i,d in enumerate(w))

def blocks(B,w,even):
    C=lambda d:d%2==0 and B<4*d<3*B
    T=lambda d:0<=d<B and d%2==1
    out=[];run=[]
    for d in w:
        assert 0<=d<B
        if T(d):
            run.append(d)
            if even and len(run)==2:
                out.append(tuple(run));run=[]
        else:
            assert C(d)
            if even:assert not run;out.append((d,))
            else:out.append(tuple(run+[d]));run=[]
    assert not run
    return Counter(out)

def verify(B,W,even,swapped=True,check_block=True):
    X,Y,Z=W
    assert X!=Z and len(X)==len(Y)==len(Z)
    assert val(B,X)+val(B,Z)==2*val(B,Y)
    c=0;carried=False
    for x,y,z in zip(*W):
        d=x+z-2*y+c
        assert d%B==0
        c=d//B;assert abs(c)<=1;carried|=c!=0
    assert c==0 and carried
    H=[blocks(B,w,even) for w in W]
    if not check_block:return len(X)
    if swapped:assert H[0]==H[1]==H[2]
    else:
        K=set().union(*H)
        assert all(H[0][k]+H[2][k]==2*H[1][k] for k in K)
    return len(X)

def isolated(k):
    B=20+36*k;a=6+10*k;b=10+18*k;h=14+26*k;z=12+22*k;t=19+34*k;v=1+2*k
    P=[((a,b,b),(t,h,z),(z,t,h)),((b,b,a),(v,a,a),(z,v,a)),
       ((t,h,a),(b,b,a),(v,a,a))]
    W=tuple(tuple(chain.from_iterable(p[i] for p in P)) for i in range(3))
    return B,W

def evenrun(k):
    B=20+44*k;a=8+18*k;b=10+22*k;c=6+14*k;u=13+30*k;t=19+42*k
    return B,((a,a,t,u,c),(t,u,c,b,a),(b,t,u,c,b))

def swap(W):
    X,Y,Z=W;return X+Z,Y+Y,Z+X

def edge_hist(B,T,w):
    s=0;H=Counter()
    C=lambda d: d%2==0 and B<4*d<3*B
    for d in w:
        a=d%2;assert a or C(d)
        e=2*s+a;assert T[e]>=0
        H[e,d]+=1;s=T[e]
    assert s==0;return H

def finite_flow():
    f=json.loads(Path('even-run-small-32.json').read_text())
    B,T,V,A=f['B'],f['T'],f['states'],f['flow'];root=V.index([0,0,0,0])
    F=Counter();W=Counter();adj=defaultdict(set);used=set();carry=False
    for e,m in A:
        p,q,ex,ey,ez,x,y,z=e
        assert m>0 and isinstance(m,int)
        sx,sy,sz,c=V[p];tx,ty,tz,d=V[q]
        assert (2*sx+x%2,2*sy+y%2,2*sz+z%2)==(ex,ey,ez)
        assert (T[ex],T[ey],T[ez])==(tx,ty,tz)
        assert x+z-2*y+c==B*d
        for v in (x,y,z):assert 0<=v<B and (v%2==1 or B<4*v<3*B)
        F[p]+=m;F[q]-=m;W[ex,x]+=m;W[ez,z]+=m;W[ey,y]-=2*m
        adj[p].add(q);used|={p,q};carry|=d!=0
    assert carry and all(v==0 for v in F.values()) and all(v==0 for v in W.values())
    R={root};Q=[root]
    for p in Q:
        for q in adj[p]:
            if q not in R:R.add(q);Q.append(q)
    assert R==used
    X,Y,Z=map(tuple,f['words'])
    verify(B,(X,Y,Z),True,check_block=False)
    H=[edge_hist(B,T,w) for w in (X,Y,Z)]
    assert H[0]==H[1]==H[2]
    return len(A),len(X)

def connectivity_controls():
    # Four edges: root loop +1, secondary loop -1, connectors cost (0,1).
    # Any nonnegative weight-zero circulation must use no connectors.
    # Demonstrate why a disconnected zero-balanced flow is not a witness.
    W=[(1,0),(-1,0),(0,1),(0,1)]
    f=[1,1,0,0]
    assert all(sum(x*y[i] for x,y in zip(f,W))==0 for i in range(2))
    y=(0,1)
    assert all(sum(a*b for a,b in zip(y,w))>=0 for w in W)
    assert all(sum(a*b for a,b in zip(y,W[i]))>0 for i in (2,3))
    # Restrict to root SCC -> one positive-weight loop, not balanced.
    assert W[0][0]>0
    # Zero-cost connectors give a genuine root Euler path r,s,s,r,r.
    W[2]=W[3]=(0,0);f=[1,1,1,1]
    assert all(sum(x*y[i] for x,y in zip(f,W))==0 for i in range(2))
    return 2

if __name__=='__main__':
    n=0;edges=0
    for k in list(range(1001))+[10**6,10**12]:
        for gen,even,T in ((isolated,False,[0,1,0,2,0,-1]),(evenrun,True,[0,1,-1,0])):
            B,W=gen(k);verify(B,W,even,False);V=swap(W);n+=verify(B,V,even)
            H=[edge_hist(B,T,w) for w in V];assert H[0]==H[1]==H[2];edges+=1
    E,L=finite_flow()
    assert 3**16>2**25
    print(json.dumps(dict(parametric_family_instances=edges,parametric_word_length_sum=n,
                          finite_flow_support_edges=E,finite_flow_equal_hist_length=L,
                          connectivity_negative_positive=connectivity_controls(),
                          exact_rate_comparison=1),indent=2))
