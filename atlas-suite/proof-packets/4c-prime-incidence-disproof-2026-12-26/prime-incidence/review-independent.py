from collections import Counter
from itertools import product
from random import Random
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
cert=json.loads(Path('verified.json').read_text());rng=Random(142)
def valid(w,B):
    k=3*B//4
    return all(0<=x<B and (x<k if i==0 or w[i-1]%2==0 else x>=B-k)for i,x in enumerate(w)) and w[-1]%2==0
def count(P,H,m):
    freq=Counter(g*g%P for g in range(1,H+1));a=[0]*P;a[0]=1
    # cyclic convolution independently via residue frequency and slice rotation.
    for i in range(m):
        b=[0]*P
        for t,f in freq.items():
            shift=a[-t:]+a[:-t] if t else a
            for j,v in enumerate(shift):b[j]+=f*v
        a=b
    assert sum(a)==H**m
    return a[0]
blocks=0
for row in cert['congruence_controls']:
 P=row['prime'];B=16*P;H=row['H'];g=row['sample'];m=len(g)
 assert count(P,H,m)==row['congruence_solutions']
 for _ in range(4):
    y=[2*rng.randrange((9*P+1)//2,(9*P+P//8)//2+1)for _ in g]
    order=list(range(m));rng.shuffle(order);gg=[g[i]for i in order];yy=[y[i]for i in order]
    A=sum(x*x for x in g);D=sum(x*z for x,z in zip(y,g));assert A%P==0 and A==sum(x*x for x in gg) and D==sum(x*z for x,z in zip(yy,gg))
    delta=2*A//P;a=2*((P+1)//2);b=a+B//2;d=4*P
    X=(a+delta,b,b+1,d);Y=(b+delta,a,b+1,d);Z=(a+delta,b+1,b,d)
    words=[X+tuple(v+4*x for v,x in zip(y,g))+tuple(v-4*x for v,x in zip(yy,gg)),
           Y+tuple(y+yy),
           Z+tuple(v-4*x for v,x in zip(y,g))+tuple(v+4*x for v,x in zip(yy,gg))]
    assert all(valid(w,B)for w in words)
    vals=[sum(x*B**i for i,x in enumerate(w))for w in words]
    assert len(set(vals))==3 and vals[0]+vals[2]==2*vals[1]
    assert len({sum(x*x for x in w)for w in words})==1
    # Recover every parameter from actual digit triple independently.
    X,Y,Z=words;assert Y[1]==a and Y[0]-(Y[1]+B//2)==delta and Y[3]==d
    assert tuple((X[i+4]-Y[i+4])//4 for i in range(m))==tuple(g)
    assert tuple((Y[i+4+m]-X[i+4+m])//4 for i in range(m))==tuple(gg)
    blocks+=1
# Actual state-parent exact expected square mean for various divisible8 bases.
means=0
for B in range(8,257,8):
 k=3*B//4;bot=F(sum(x*x for x in range(k)),k);top=F(sum(x*x for x in range(B-k,B)),k)
 assert (bot+top)/2==F(5*B*B,16)-F(B,2)+F(1,6)
 means+=1
print(json.dumps(dict(independent_congruence_counts=5,actual_injective_blocks=blocks,mean_checks=means,status='PASS')))
