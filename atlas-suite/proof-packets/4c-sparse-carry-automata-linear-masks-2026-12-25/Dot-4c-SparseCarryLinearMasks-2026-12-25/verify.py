from itertools import product
from fractions import Fraction as Q
import json
n=0; equal=0
for B in range(7,22):
    h=B//2; d=4
    for mod in (2,3,5,7):
        coeff=[1,3,2,4]
        phi=lambda v:sum(a*b for a,b in zip(coeff,v))%mod
        def D(b):
            b=b+(0,)
            return [(2*h-B)*b[i]+(b[i-1] if i else 0) for i in range(d)]
        for u in range(h):
            for b,bp in product(product((0,1),repeat=d-1),repeat=2):
                X=[u+h*i for i in b]+[h];Y=[u+h*i for i in bp]+[h]
                if min(X+Y)<2 or max(X+Y)>B-3:continue
                Z=[x+v-w for x,v,w in zip(X,D(bp),D(b))]
                carry=[0]+[a-e for a,e in zip(b,bp)]+[0]
                assert all(x+z-2*y==B*carry[i+1]-carry[i] for i,(x,y,z) in enumerate(zip(X,Y,Z)))
                assert all(0<=z<B for z in Z)
                assert (phi(Z)==phi(X))==(phi(D(b))==phi(D(bp)))
                if phi(D(b))==phi(D(bp)):equal+=1
                n+=1
trim=0
for B in range(6,90):
    for R in range(1,10):
        for lo in range(B):
            for hi in (B-1,min(B-1,lo+6*R),min(B-1,lo+7*R+1)):
                H=(hi-lo+1)//R
                if H<=5:continue
                for r in range(R):
                    original=[x for x in range(lo,hi+1) if x%R==r]
                    retained=[x for x in original if lo+2<=x<=hi-2 and not(B%2 and x==B-1)]
                    assert Q(len(retained),len(original))>=1-Q(5,H)
                    trim+=1
print(json.dumps(dict(label_completion=n,matching_labels=equal,residue_trim=trim,status='PASS')))
