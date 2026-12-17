"""Small exact checks independent of proof construction. Python 3.10 or newer."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import json

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

@lru_cache(None)
def exact(k,n):
    # Each k-AP needs at least one omitted point. Branch on one unhit AP.
    lines=tuple(sum(1<<(x+i*d) for i in range(k))
        for d in range(1,n//(k-1)+1) for x in range(n-(k-1)*d))
    @lru_cache(None)
    def omit(rest):
        if not rest:return 0
        line=rest[0]
        best=n
        while line:
            bit=line & -line
            line ^= bit
            best=min(best,1+omit(tuple(y for y in rest if not y&bit)))
        return best
    return n-omit(lines)

def main():
    tests=0
    rows=0
    for k in range(4,25):
        h=k//2
        if not any(prime(p) for p in range(h+1,2*h+1)):
            raise AssertionError(k)
        b=2-Fraction(1,h-1)
        if k>=9 and b<=2-Fraction(2,k-5):
            raise AssertionError(('earlier',k))
        v=(k+1)//2
        if (exact(k,v),exact(k,2*v))!=(v,2*v-1):
            raise AssertionError(('endpoint',k))
        for n in range(1,13):
            c=Fraction(exact(k,2*n),exact(k,n))
            if c<b:raise AssertionError(('basic',k,n))
            rows+=1
            for p in range(2,2*h):
                if not prime(p):continue
                a=2*h-1-p
                for t in range(1,1+(p//a if a else p)):
                    m=t*(2*h-2)-1
                    if c<Fraction(2*m,m+t):
                        raise AssertionError(('refine',k,n,p,t))
                    tests+=1
    print(json.dumps(dict(exact_pairs=rows,endpoint_pairs=21,refinements=tests,
                          k_range=[4,24],n_range=[1,12]),sort_keys=True))
if __name__=='__main__':main()
