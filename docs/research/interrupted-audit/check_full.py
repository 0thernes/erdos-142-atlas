"""Exact algebra checks for the five rows in FullLimit and the lower vector."""
from collections import defaultdict
from itertools import combinations, product
from fractions import Fraction as F

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def slack(a, b, c, u, v, kind):
    # Expand the inequality before applying any progression relations.
    z = defaultdict(int)
    for t,q in [((),2),((a,),-1),((b,),-1),((c,),-1)]:
        for x,y in product((0,1),repeat=2):
            if not (x or kind & 2) or not (y or kind & 1):
                continue
            sites = t + (u,)*x + (v,)*y
            sign = (-1)**(int(bool(kind&2))*x + (kind&1)*y)
            z[tuple(sorted(set(sites)))] += q*sign
    return z

A = [(0,5,10,6,9,3),(0,3,6,6,9,1),(5,7,9,5,6,1),(6,8,10,9,10,2)]
B = [(0,3,6,2,4,3)]
def compress(rows):
    poly = defaultdict(int)
    for q,args in rows:
        a,b,c,u,v,k = args
        require(a < b < c and b-a == c-b and u < v and 0 <= k <= 3, args)
        for sites,m in slack(*args).items():
            poly[sites] += m*q
    return {s:m for s,m in poly.items() if m and not (len(s)==3 and sum(s)==3*s[1])}

def target():
    return {():18,(0,):-9,(2,):-2,(3,):-1,(4,):-2,(6,):-9,(9,):-16,
            (0,9):8,(6,9):8,(3,6):-8,(5,7):-8,(8,10):-8,(2,3):1,(3,4):1,
            (0,2):1,(2,4):2,(4,6):1,(0,4):1,(2,6):1}

def finite():
    rows=[(8,r) for r in A]+[(1,r) for r in B]
    actual=compress(rows)
    require(actual==target(), actual)
    by_gap=defaultdict(int)
    for sites,m in actual.items():
        if len(sites)==2:
            by_gap[sites[1]-sites[0]] += m
    require(dict(by_gap)=={1:2,2:-12,3:0,4:2,9:8}, by_gap)
    # When the summation drops 10d sites, the negative terms each cost at
    # most 10d. Positive terms only shrink.
    require(sum(-m for m in actual.values() if m<0)*10 == 630, "boundary error")
    for i in range(len(rows)):
        require(compress(rows[:i]+rows[i+1:])!=target(), "omitted row accepted")
    print("5 lifted rows, exactly 18 surviving monomials, 5 deletion controls rejected")
    print("pair coefficients by gap",sorted(by_gap.items()))
    require((63-actual[()])*10 == 450,"constant term")
    print("sum of negative coefficients -63, boundary cost 450d after translation count")
    # Every equality pattern of a triple versus a pair occurs on five labels.
    def evaluate(poly,moment):
        return sum(m*moment(len(s)) for s,m in poly.items())
    checks=0
    for abc in combinations(range(5),3):
        for uv in combinations(range(5),2):
            for k in range(4):
                x=evaluate(slack(*abc,*uv,k),[13,6,2,0].__getitem__)
                require(x>=0,(abc,uv,k,x))
                checks+=1
    for n in range(4):
        from math import comb
        z=sum((-1)**i*comb(n,i)*[13,6,2,0][3-n+i] for i in range(n+1))
        require(z>=0,("atom",n,z))
    require(evaluate(slack(0,3,6,2,4,3),[12,6,2,0].__getitem__)<0,"denominator tamper")
    print(checks,"lower lift checks, all 4 local atom classes, altered denominator rejected")

def paths():
    # Expand each level directly. The pair coefficients left over must be
    # supported on the initial point and the last distribution only.
    for L in range(1,31):
        start=2**L
        mass={start: F(1)}
        coeff=defaultdict(F)
        error=F(0)
        for j in range(L):
            nxt=defaultdict(F)
            for p,w in mass.items():
                require(p%2==0,(L,j,p))
                d=p//2
                error+=450*d*w
                coeff[p]-=12*w
                for m,c in ((1,2),(4,2),(9,8)):
                    nxt[m*d]+=w*c/12
                    coeff[m*d]+=w*c
            mass=nxt
        coeff[start]+=12
        require(sum(mass.values())==1 and all(w>=0 for w in mass.values()),L)
        require(all(v==12*mass.get(k,0) for k,v in coeff.items()),L)
        require(error==F(2700,29)*(F(41,6)**L-2**L),L)
        require(error!=F(2700,29)*(F(40,6)**L-2**L),"changed ratio")
    print("30 weighted walks checked, including endpoint distributions and exact costs")
    # This explicit numerical corollary can be checked without logarithms.
    for L in (9,10,17):
        E=F(2700,29)*(F(41,6)**L-2**L)
        n=1+int(E/(F(3,2)*L-12)) if L>8 else None
        if n is not None:
            require(2*(18*L*n+12*n+E)<39*L*n,n)
            require(2*(18*L*(n-1)+12*(n-1)+E)>=39*L*(n-1),n)
            print("strictly below half from",n,"for L =",L)

if __name__=="__main__":
    finite()
    paths()
