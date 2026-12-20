"""Exact independent feasibility tests on the continuous half-open intervals."""
from itertools import product
from fractions import Fraction
from collections import Counter
if not __debug__:
    raise RuntimeError('Run without -O')

def classify(bands,period):
    assert all(0<=a<b<=period and (2*b<=period or 2*a>=period) for a,b in bands)
    table=Counter()
    failures=[]
    scanned=0
    # Work in original units. Even steps larger than a half-turn are covered.
    for r in product(range(len(bands)),repeat=5):
        p=[int(2*bands[j][0]>=period) for j in r]
        for carries in product(range(2),repeat=4):
            scanned+=1
            k=[0]
            for c in carries:k.append(k[-1]+c)
            l=[bands[j][0]+period*t for j,t in zip(r,k)]
            u=[bands[j][1]+period*t for j,t in zip(r,k)]
            lo=max([Fraction(0)]+[Fraction(l[j]-u[i],j-i) for j in range(1,5) for i in range(j)])
            hi=min([Fraction(period)]+[Fraction(u[j]-l[i],j-i) for j in range(1,5) for i in range(j)])
            if lo>=hi:continue
            B=(lo+hi)/2
            A=max(x-i*B for i,x in enumerate(l))
            assert all(x<=A+i*B<y for i,(x,y) in enumerate(zip(l,u)))
            W=[2*t+d for t,d in zip(k,p)]
            lift=all(x+z==2*y for x,y,z in zip(W,W[1:],W[2:]))
            cost=p[0]+p[4]-2*p[2]
            table[cost,lift]+=1
            if cost<0 or cost==0 and not lift:failures.append((r,A,B,cost))
    return table,failures,scanned
if __name__=='__main__':
    table,bad,scanned=classify([(0,30),(32,36),(57,61)],63)
    assert not bad,bad
    assert scanned==3888 and table==Counter({(0,True):10,(1,False):12,(2,False):2})
    print('38/63',sorted(table.items()),'PASS',scanned,'band-and-wrap assignments')
    # one high-bit weight is weaker than both of the older histogram constraints
    table,bad,scanned=classify([(18,39),(40,42),(54,82)],84)
    assert scanned==3888 and bad and any(case[-1]<0 for case in bad)
    print('17/28 single-weight comparison',sorted(table.items()),bad[:2])
