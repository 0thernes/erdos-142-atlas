from itertools import product
from collections import defaultdict
import json
def dg(x,B,d):return [(x//B**i)%B for i in range(d)]
def enc(a,B):return sum(v*B**i for i,v in enumerate(a))
def carry(delta,B):
    c=[0]
    for a in delta:
        assert (a+c[-1])%B==0
        c.append((a+c[-1])//B)
    assert c[-1]==0 and all(abs(a)<=1 for a in c)
    return c
def aps(S):
    return [(x,y,2*y-x) for x in S for y in S if x<y and 2*y-x in S]
n=0;apcheck=0;shells=0;incidence=[]
for q,L,d in [(2,3,4),(4,2,3),(6,2,3),(4,3,3),(6,1,4),(8,2,2)]:
    B=q*L;m=q//2
    P={x for x in range(B**d) if all((t//L)%2==0 for t in dg(x,B,d))}
    assert len(P)==(B//2)**d
    def v(x):
        a,u=zip(*(divmod(t,L) for t in dg(x,B,d)))
        V=[q*t+(a[i-1] if i else 0) for i,t in enumerate(u)]
        assert q*x==enc(V,B)+a[-1]*B**d
        return tuple(V)
    groups=defaultdict(set)
    for x in P:
        groups[sum(t*t for t in v(x))].add(x);n+=1
    for X,Y,Z in aps(P):
        ds=[x+z-2*y for x,y,z in zip(dg(X,B,d),dg(Y,B,d),dg(Z,B,d))]
        c=carry(ds,B)
        aa=[t//L for t in dg(X,B,d)];bb=[t//L for t in dg(Y,B,d)];cc=[t//L for t in dg(Z,B,d)]
        e=[0]+[q*c[i+1]-aa[i]-cc[i]+2*bb[i] for i in range(d)]
        assert all(a==0 for a in e)
        assert all(x+z==2*y for x,y,z in zip(v(X),v(Y),v(Z)))
        apcheck+=1
    for S in groups.values():
        fibers=defaultdict(set)
        for x in S:fibers[v(x)].add(x)
        assert all(len(F)==m for F in fibers.values())
        T=aps(S)
        assert all(v(x)==v(y)==v(z) for x,y,z in T)
        assert len(T)==len(fibers)*((m-1)**2//4)
        A={x for x in S if dg(x,B,d)[-1]//L==0}
        assert len(A)==len(fibers) and not aps(A)
        shells+=1
    S=max(groups.values(),key=len)
    incidence.append([q,L,d,len(S),len(aps(S))])
B=8;q=4;L=2
X=[0,0,4,1];Y=[4,0,0,1];Z=[0,1,4,0]
assert all(t//L%2==0 for t in X+Y+Z)
for k in range(1,8):
    x,y,z=X*k,Y*k,Z*k
    assert enc(x,B)+enc(z,B)==2*enc(y,B)
    assert carry([a+c-2*b for a,b,c in zip(x,y,z)],B).count(-1)==k
print(json.dumps(dict(word_shuffle_controls=n,all_original_AP_checks=apcheck,all_score_shell_checks=shells,largest_shell_incidence=incidence,repeated_negative_carry_controls=7,status='PASS')))
