"""Independent enumeration of the last two ranks on n=p(p-1)-1. Stdlib."""
from itertools import combinations_with_replacement as comb

def check(p):
    L=p-1
    n=L*p-1
    def mask(s):
        return sum(1<<(x-1) for x in s)
    family=[mask(range(x,x+d*p,d)) for d in range(2,L+1) for x in range(1,n-(p-1)*d+1)]
    def hit(S): return all(S & e for e in family)
    grid=mask(range(p,n+1,p))
    assert hit(grid)
    expect={grid|(1<<(x-1)) for x in range(1,n+1) if x%p}
    expect.update(mask(range(a,n+1,p)) for a in range(1,p))
    got=set()
    rows=0
    # All compositions into p positive gaps <= p, total L*p. The nonincreasing
    # offsets are equivalent to all such compositions after removing sentinels.
    for t in comb(range(p+1),L):
        if t[-1]==0 or t[0]==p or (t[0]==0 and t[-1]==p and not any(0<z<p for z in t)):continue
        rows+=1
        H=mask(i*p+x for i,x in enumerate(reversed(t)))
        if hit(H): got.add(H)
    if got!=expect or len(got)!=n+1: raise AssertionError((p,len(got),len(got^expect)))
    print(f"p={p}, n={n}, candidates={rows}, size-{L} hitting sets={len(got)}, exact family matches")
if __name__=='__main__':
    for p in (7,11,13): check(p)
