from pathlib import Path
from fractions import Fraction
from math import isqrt,gcd,prod,log
from itertools import product,combinations
import hashlib,json
P=Path(__file__).parent
src=P.parent.parent/"4c-value-coupling-2026-12-25"/"Dot-4c-Complete-Histogram-2026-12-25"/"shells.json"
raw=src.read_bytes();D=json.loads(raw)
B=D["base"]; k=D["block_width"]; M=B**k
S={int(i):v for i,v in D["shells"].items()}; A=sorted(sum(S.values(),[]))
assert len(A)==len(set(A))==25877
def digs(x,base,width):
    a=[]
    for _ in range(width):x,r=divmod(x,base);a.append(r)
    assert x==0
    return a
for score,vals in S.items():
    assert score%2==1
    for x in vals:
        assert 0<=x<M and x%2==1 and sum(y*y for y in digs(x,B,k))==score
assert gcd(*(x*x-A[0]**2 for x in A))==8
def q(x):return (x*x-1)//8
def stats(V):
    N=len(V); mu=Fraction(sum(map(q,V)),N)
    var=Fraction(sum(q(x)**2 for x in V),N)-mu**2
    s=isqrt(var.numerator//var.denominator)
    if s*s<var:s+=1
    assert var<=s*s
    return dict(N=N,mean=str(mu),variance=str(var),ceil_sigma=s)
stat={str(i):stats(v) for i,v in sorted(S.items())}
stat["union"]=stats(A)
s=stat["union"]["ceil_sigma"]
def ceilroot(n):return isqrt(n-1)+1
# Lower bound for one exact score class: 3/4 probability mass in a
# 4*s*ceilroot(n) wide interval and at most that plus 1 integer scores.
def lb(N,n,s):
    return Fraction(3*N**n,4*(4*s*ceilroot(n)+1))
cross=next(n for n in range(1,100) if lb(len(A),n,s)>max(map(len,S.values()))**n)
assert all(lb(len(A),n,s)<=max(map(len,S.values()))**n for n in range(1,cross))
# Independent tiny exhaustive same-parity cyclic word checks, even-radix
# negative control; exact arithmetic, no extrapolation.
checks=0
for base in (3,5,7,9):
    for parity in (0,1):
        D0=list(range(parity,base,2))
        for n in (1,2,3):
            X=[(sum(x*base**i for i,x in enumerate(w)),w) for w in product(D0,repeat=n)]
            by=dict(X)
            for x,wx in X:
                for y,wy in X:
                    z=(2*y-x)%(base**n)
                    if z in by:
                        wz=by[z]
                        assert all(a+c==2*b for a,b,c in zip(wx,wy,wz))
                        if sum(a*a for a in wx)==sum(b*b for b in wy)==sum(c*c for c in wz):
                            assert x==y==z
                    checks+=1
# even base example: same parity, odd-power modular midpoints may carry.
assert (0+0-2*2)%4==0
# independent natural Hill normalization, exact count all odd-score tags
matrix=P.parent/"Dot-4c-Hill112-Lift-2026-12-25"/"hill112.matrix"
mr=matrix.read_bytes();rows=[tuple(map(int,w)) for w in mr.decode("utf8").splitlines()]
C={tuple((a*col[-1])%3 for a in col[:-1]) for col in zip(*rows)}
assert len(C)==112 and all(tuple((-x-y)%3 for x,y in zip(a,b)) not in C for a in C for b in C if a!=b)
imb=sum((-1)**sum(t) for t in C)
# For B=3m with m odd: per residue class parity difference +/-1;
# all six digit parity differences multiply to (-1)^sum(tag).
hill=[]
for base in (3,9,15,21,27,33,99,999):
    m=base//3
    exact=(112*m**6-imb)//2
    counts={r:[sum(x%2==p for x in range(r,base,3)) for p in (0,1)] for r in range(3)}
    check=0
    for t in C:
        for paritypattern in product((0,1),repeat=6):
            if sum(paritypattern)%2:check+=prod(counts[r][p] for r,p in zip(t,paritypattern))
    assert check==exact
    hill.append(dict(base=base,odd_count=exact))
out=dict(shell_sha256=hashlib.sha256(raw).hexdigest(),hill_matrix_sha256=hashlib.sha256(mr).hexdigest(),M=M,
         odd_values=len(A),score_parity_checks=len(A),stats=stat,
         first_concentration_crossing_n=cross,cyclic_pair_checks=checks,
         hill_even_minus_odd_tag_imbalance=imb,hill_counts=hill,
         exponent=log(len(A))/log(M),pure_exponent=log(max(map(len,S.values())))/log(M),
         all_odd_exponent=log((M-1)//2)/log(M))
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
print(json.dumps(out,indent=2))
