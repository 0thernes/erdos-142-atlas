from itertools import product,combinations
from collections import defaultdict
import json
def digits(x,B,d):return [(x//B**i)%B for i in range(d)]
def carry(x,y,z,B,d):
    c=[0]
    for a,b,e in zip(digits(x,B,d),digits(y,B,d),digits(z,B,d)):
        t=a+e-2*b+c[-1]
        assert t%B==0
        c.append(t//B)
    assert c[-1]==0 and all(abs(k)<=1 for k in c)
    return c
def triples(S):
    for y in S:
        for x in S:
            z=2*y-x
            if x<y and z in S:yield x,y,z
n=0
for B,d in [(2,4),(3,4),(4,3),(5,3)]:
    for x,y,z in triples(set(range(B**d))):
        c=carry(x,y,z,B,d)
        delta=[a+e-2*b for a,b,e in zip(digits(x,B,d),digits(y,B,d),digits(z,B,d))]
        assert sum(delta)==(B-1)*sum(c)
        assert delta==[B*c[i+1]-c[i] for i in range(d)]
        n+=1
B=5;d=4;q=7;Q=101;s=1
# Any proper AP in this concrete parent has <=1 negative internal carry:
# restrict two of its four digits to singleton zero. This is only a finite control.
S={x for x in range(B**d) if digits(x,B,d)[0]==0 and digits(x,B,d)[2]==0}
assert all(carry(*t,B,d).count(-1)<=s for t in triples(S))
C=[]
for v in product((-1,0,1),repeat=d-1):
    if 0<sum(i!=0 for i in v)<=2*s:
        c=(0,)+v+(0,)
        C.append(tuple(B*c[i+1]-c[i] for i in range(d)))
assert len(C)==18
# place value weights, mod 101; exact fallback finite search if needed
weights=next(w for w in product(range(1,8),repeat=d) if all(sum(a*b for a,b in zip(w,v))%Q for v in C))
def largest(S,f):
    cls=defaultdict(set)
    for x in S:cls[f(x)].add(x)
    return max(cls.values(),key=len)
A=largest(S,lambda x:sum(digits(x,B,d))%q)
A=largest(A,lambda x:sum(a*b for a,b in zip(weights,digits(x,B,d)))%Q)
A=largest(A,lambda x:sum(a*a for a in digits(x,B,d)))
assert not list(triples(A))
# A nontrivial dirty block repeated: 0,3,6 in radix 5, d=2 has a negative carry.
c=carry(0,3,6,5,2)
assert c.count(-1)==1
for r in range(1,7):
    g=sum(5**(2*i) for i in range(r))
    assert carry(0,3*g,6*g,5,2*r).count(-1)==r
print(json.dumps(dict(midpoint_recurrence_checks=n,sparse_vectors=len(C),weights=weights,parent=len(S),witness=len(A),repeat_controls=6,status='PASS')))
