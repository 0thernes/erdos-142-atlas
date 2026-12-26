from itertools import product
from collections import Counter
import json
gadget=0;pad=0;tail=0
for B in range(4,34,2):
    for w in range(B//2,B):
        for a in range(B-w):
            L=a;H=a+B//2;A=a;C=a+1
            X=[L,A,H,C];Y=[H,A,L,C];Z=[L,C,H,A]
            carr=[0,-1,0,1,0]
            assert Counter(X)==Counter(Y)==Counter(Z)
            assert all(x+z-2*y==B*carr[i+1]-carr[i] for i,(x,y,z) in enumerate(zip(X,Y,Z)))
            enc=lambda x:sum(v*B**i for i,v in enumerate(x))
            assert enc(X)+enc(Z)==2*enc(Y) and enc(X)!=enc(Z)
            assert sum((v-a)**2 for v in X)==B*B//4+1
            gadget+=1
for w in range(2,31):
    sq={}
    for z in product(range(w+1),repeat=2):
        sq.setdefault(sum(v*v for v in z),z)
    for R in range(6*w*w+1):
        t,R0=divmod(R,w*w)
        z=next(sq[u]+sq[R0-u] for u in sq if R0-u in sq)
        assert sum(v*v for v in z)+t*w*w==R and max(z)<=w
        assert t+4<=10
        pad+=1
for w in (4,8,12):
    from fractions import Fraction as Q
    for x in product(range(w+1),repeat=4):
        theta=Q(1,4);S=sum(v*v for v in x)
        j=sum(v>=theta*w for v in x)
        assert j*theta*theta*w*w<=S
        j=sum(v<=(1-theta)*w for v in x)
        assert j*theta*w*w<=4*w*w-S
        tail+=1
print(json.dumps(dict(actual_digit_gadgets=gadget,exact_padding_controls=pad,tail_controls=tail,status='PASS')))
