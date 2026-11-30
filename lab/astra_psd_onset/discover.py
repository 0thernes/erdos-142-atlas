"""Rediscover the seven rational upper certificates with SciPy's HiGHS LP solver."""

from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import argparse
import json

from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from verify import check_upper, model, require
from generate import exact_dual


def discover(n):
    variables,rows = model(n)
    t = round(F(4*n,7))
    rows["moment"] = ({v:2*t-1 if len(v)==1 else -2 for v in variables},t*t)
    names = [k for k in rows if k[0] not in "lu"]
    matrix = csr_matrix([[rows[name][0].get(v,0) for v in variables] for name in names])
    result = linprog([-int(len(v)==1) for v in variables], A_ub=matrix,
                     b_ub=[rows[name][1] for name in names], bounds=(0,1), method="highs")
    require(result.success, f"HiGHS failed at N={n}")
    weights = Counter({k:-float(value) for k,value in zip(names,result.ineqlin.marginals)
                       if value < -1e-9})
    for i,(lo,hi) in enumerate(zip(result.lower.marginals,result.upper.marginals)):
        if lo>1e-9: weights[f"l{i}"] += float(lo)
        if hi< -1e-9: weights[f"u{i}"] -= float(hi)
    denominator,terms = exact_dual(variables,rows,weights)
    alpha = F(dict(terms)["moment"],denominator)
    bound = sum(F(num,denominator)*rows[k][1] for k,num in terms)
    record = {"n":n,"t":t,"dual":[denominator,terms],"tangent_upper":str(bound),
              "slope":str(2*t-1/alpha),"intercept":str(bound/alpha-t*t)}
    check_upper(record)
    print(n,bound)
    return record


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,help="write a separate reconstruction")
    out = parser.parse_args().out
    entries = [discover(n) for n in range(15,22)]
    if out:
        out.write_bytes(("["+",\n".join(json.dumps(e,separators=(",",":")) for e in entries)
                         +"]\n").encode("ascii"))
