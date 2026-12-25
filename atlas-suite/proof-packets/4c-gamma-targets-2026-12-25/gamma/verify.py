from collections import Counter
from itertools import combinations_with_replacement, product
import json, math
from decimal import Decimal, localcontext
from pathlib import Path

# Exact two-square control on the nonnegative quadrant (0 permitted).
M=192
T=2*(M-1)**2
tau=[0]*(T+1)
for d in range(1,T+1):
    for n in range(d,T+1,d):
        tau[n]+=1
sq_counts=Counter(a*a+b*b for a in range(M) for b in range(M))
assert sq_counts[0]==1
assert all(count<=4*tau[n] for n,count in sq_counts.items() if n)
# All ordered integral representations, checked independently via signed enumeration.
r2=Counter(a*a+b*b for a in range(-math.isqrt(T),math.isqrt(T)+1)
                    for b in range(-math.isqrt(T),math.isqrt(T)+1)
                    if a*a+b*b<=T)
assert r2[0]==1
assert all(r2[n]<=4*tau[n] for n in range(1,T+1))
# Reconstruct exact r2(n)=4 sum_{d|n} chi_4(d) by independent divisor sieve.
chi=[0]*(T+1)
for d in range(1,T+1,2):
    v=1 if d%4==1 else -1
    for n in range(d,T+1,d):
        chi[n]+=v
assert all(r2[n]==4*chi[n] for n in range(1,T+1))

def shell_counts(widths):
    c=Counter({0:1})
    for m in widths:
        nc=Counter()
        for s,v in c.items():
            for i in range(m):
                nc[s+i*i]+=v
        c=nc
    return c

families=shells=total_points=checks=0
for d in range(2,6):
    for w in combinations_with_replacement(range(2,10),d):
        full=shell_counts(w)
        P=math.prod(w)
        assert sum(full.values())==P
        m1,m2=w[-1],w[-2]
        fiber=max(shell_counts((m1,m2)).values())
        assert all(v*m1*m2<=fiber*P for v in full.values())
        assert all(v*m1<=P for v in full.values())
        # Apply universal 4 tau bound over the pair residue range.
        cap=max([1]+[4*tau[n] for n in range(1,(m1-1)**2+(m2-1)**2+1)])
        assert fiber<=cap
        assert all(v*m1*m2<=cap*P for v in full.values())
        families+=1;shells+=len(full);checks+=3*len(full);total_points+=P

# Explicit heterogeneous mixed-radix, all embeddings (top unguarded),
# 3AP-freeness via exhaustive endpoints.
grid_families=ap_pair_checks=encoded_points=0
for d in (2,3,4):
    for widths in product(range(2,5),repeat=d):
        bases=[2*m-1 for m in widths[:-1]]+[widths[-1]]
        stride=[math.prod(bases[:i]) for i in range(d)]
        buckets={}
        for x in product(*(range(m) for m in widths)):
            s=sum(v*v for v in x)
            value=sum(a*b for a,b in zip(x,stride))
            buckets.setdefault(s,set()).add(value)
        assert sum(map(len,buckets.values()))==math.prod(widths)
        assert all(0<=v<math.prod(bases) for z in buckets.values() for v in z)
        for z in buckets.values():
            points=sorted(z)
            for i,a in enumerate(points):
                for c in points[i+1:]:
                    ap_pair_checks+=1
                    assert (a+c)%2 or (a+c)//2 not in z
        grid_families+=1;encoded_points+=math.prod(widths)

with localcontext() as ctx:
    ctx.prec=70
    ln2=Decimal(2).ln()
    rows=[]
    for k in [2,4,8,16,32,64,128,256]:
        m=2**k; d=2*k; b=2*m-1
        H=Decimal(d)*Decimal(b).ln()
        # A largest shell is at least m^d/[d(m-1)^2+1] by pigeonhole.
        Lbound=Decimal(d)*(Decimal(b).ln()-Decimal(m).ln())+Decimal(d*(m-1)**2+1).ln()
        rows.append({"d":d,"log2_m":k,"upper_bound_normalized_binary_loss":str(Lbound/(H*ln2).sqrt())})
    natural=(Decimal(8)*ln2).sqrt()
    binary=Decimal(8).sqrt()

out={"two_square_exact_positive_n_checked":T,
     "r2_formula_exact_checks":T,"nonnegative_pair_width":M,
     "mixed_shell_width_families":families,"nonempty_shells":shells,"total_grid_points":total_points,"fiber_checks":checks,
     "mixed_radix_explicit_grids":grid_families,"encoded_grid_points":encoded_points,"ap_endpoint_checks":ap_pair_checks,
     "sharp_natural_coefficient":str(natural),"sharp_binary_coefficient":str(binary),
     "pigeonhole_upper_loss_bounds":rows,"scope":"analytic mixed-width single ordinary integer Euclidean shell, not a global 4c lower bound; exact finite controls do not prove the limit",
     "proof_receipt":"See README.md and paper.tex."}
Path("result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps(out,indent=2))
