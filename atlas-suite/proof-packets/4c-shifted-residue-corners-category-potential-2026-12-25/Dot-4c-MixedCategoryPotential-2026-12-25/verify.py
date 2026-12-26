from itertools import product,combinations
from random import Random
from collections import Counter
import json
rng=Random(8471)
def witness(q,r,L,ls,c,cc):
    B=q*L
    (i,u),(j,v),(k,w)=ls
    for x in range(i*L+u,(i+1)*L,r):
        for y in range(j*L+v,(j+1)*L,r):
            z=2*y-x+B*cc-c
            if z in range(k*L+w,(k+1)*L,r):return x,y,z
    return None
checks=0;repeat=0
for q,r in product(range(2,7),range(1,5)):
    alphabet=list(product(range(q),range(r)));n=q*r;L=4*r;B=q*L
    if n<=12:
        cases=[set(A) for k in range(n//2+1,n+1) for A in combinations(alphabet,k)]
    else:
        cases=[set(rng.sample(alphabet,rng.randrange(n//2+1,n+1))) for _ in range(100)]
    for E in cases:
        lo,hi=next((x,y) for x,y in product(E,repeat=2) if x[1]==y[1] and x[0]<y[0] and abs(2*(y[0]-x[0])-q)<=1)
        A,C=next((x,y) for x,y in product(E,repeat=2) if x[0]==y[0] and (y[1]-x[1]-1)%r==0)
        triples=((lo,hi,lo),(A,A,C),(hi,lo,hi),(C,C,A))
        assert Counter(t[0] for t in triples)==Counter(t[1] for t in triples)==Counter(t[2] for t in triples)
        carr=(0,-1,0,1,0);vals=[]
        for i,t in enumerate(triples):
            w=witness(q,r,L,t,carr[i],carr[i+1]);assert w is not None
            vals.append(w)
        X,Y,Z=[sum(t[k]*B**i for i,t in enumerate(vals)) for k in range(3)]
        assert X+Z==2*Y and X!=Z
        checks+=1
        if checks%100==0:
            g=sum(B**(4*j) for j in range(5));assert g*X+g*Z==2*g*Y
            repeat+=1
print(json.dumps(dict(majority_alphabet_controls=checks,repeated_gadget_controls=repeat,status='PASS')))
