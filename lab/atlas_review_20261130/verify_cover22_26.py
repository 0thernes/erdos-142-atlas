"""Check exact fractional covers for the specified full linear SA round-two blocks.
Run python verify_cover22_26.py. Use --generate to rebuild with SciPy and SymPy.
All coordinates start at zero. For each triple (k,a,d) the block is a+d*[0,k-1].
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

COST = {1: Q(1), 3: Q(2), 10: Q(137,27), 12: Q(6083753,1000000),
        16: Q(8000009,1000000), 17: Q(20715833,2500000), 18: Q(43538257,5000000),
        19: Q(22829073,2500000), 20: Q(1198211,125000)}
file = Path(__file__).with_name("cover22_26.json")


def blocks(n):
    return [(k, a, d) for k in COST for d in (range(1, 2) if k==1 else range(1,(n-1)//(k-1)+1))
            for a in range(n-(k-1)*d)]


def sites(k,a,d):
    return range(a, a+k*d, d)


def generate(n):
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix
    domain = blocks(n)
    A = np.array([[int(i in sites(*block)) for block in domain] for i in range(n)])
    c = np.array([float(COST[k]) for k,a,d in domain])
    lp = linprog(c,A_ub=-A,b_ub=-np.ones(n),bounds=(0,None),method="highs-ds")
    if not lp.success:
        raise ValueError(lp.message)
    primal = [[*b,str(Q(float(w)).limit_denominator(1000000))] for b,w in zip(domain,lp.x) if w>1e-8]
    dual = -lp.ineqlin.marginals
    active = np.where(abs(c-A.T@dual)<1e-9)[0]
    equations = [(A[:,j].tolist(), COST[domain[j][0]]) for j in active]
    for i,y in enumerate(dual):
        if abs(y)<1e-9: equations.append(([int(i==j) for j in range(n)],Q(0)))
    M = Matrix([row for row,b in equations])
    indices = list(M.T.rref()[1])
    assert len(indices)==n
    values = M[indices,:].inv()*Matrix([equations[i][1] for i in indices])
    return {"n":n,"cover":primal,"dual":[str(y) for y in values],
            "upper":str(sum(Q(w)*COST[k] for k,a,d,w in primal))}


def verify(row):
    n=row["n"]
    covers=[Q(0)]*n
    cost=Q(0)
    domain=set(blocks(n))
    for k,a,d,s in row["cover"]:
        w=Q(s)
        assert (k,a,d) in domain and w>0
        for x in sites(k,a,d): covers[x]+=w
        cost+=w*COST[k]
    assert min(covers)>=1 and cost==Q(row["upper"])
    dual=list(map(Q,row["dual"]))
    assert len(dual)==n and min(dual)>=0
    for k,a,d in domain: assert sum(dual[i] for i in sites(k,a,d))<=COST[k]
    assert sum(dual)==cost
    print(n,cost,float(cost),f"strictly_below_half={2*cost<n}",f"positive_blocks={len(row['cover'])}")


if __name__=="__main__":
    if "--no-16" in sys.argv:
        COST.pop(16)
        restricted = file.with_name("cover26_no16.json")
        if "--generate" in sys.argv:
            row = generate(26)
            verify(row)
            restricted.write_text(json.dumps(row,separators=(",",":"))+"\n",encoding="utf8")
        else:
            row = json.loads(restricted.read_text(encoding="utf8"))
            assert row["n"] == 26
            verify(row)
        sys.exit(0)
    if "--generate" in sys.argv:
        data=[generate(n) for n in range(22,27)]
        for row in data: verify(row)
        file.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf8")
    else:
        data=json.loads(file.read_text(encoding="utf8"))
        assert [r["n"] for r in data]==list(range(22,27))
        for row in data: verify(row)
