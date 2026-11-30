"""Check finite Sherali–Adams block certificates in exact rational arithmetic."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def model(n):
    """Code -> (integer coefficient map, RHS); variables are singleton/pair tuples."""
    sites = range(n)
    variables = [(i,) for i in sites] + list(combinations(sites, 2))
    rows = {}

    def add(code, terms, rhs):
        coeff = Counter()
        for variable, weight in terms:
            coeff[variable] += weight
        rows[code] = ({v:w for v,w in coeff.items() if w}, rhs)

    for k,v in enumerate(variables):
        add(f"l{k}", [(v,-1)], 0)
        add(f"u{k}", [(v,1)], 1)
    for i,j in combinations(sites,2):
        pair = (i,j)
        add(f"p{i},{j}i", [(pair,1),((i,),-1)], 0)
        add(f"p{i},{j}j", [(pair,1),((j,),-1)], 0)
        add(f"p{i},{j}c", [((i,),1),((j,),1),(pair,-1)], 1)
    for step in range(1,(n-1)//2+1):
        for start in range(n-2*step):
            edge = range(start,start+2*step+1,step)
            name = f"{start},{step}"
            singles = [((i,),1) for i in edge]
            add("e"+name,singles,2)
            for j in sites:
                # x_i x_j with Boolean diagonal x_j^2 = x_j.
                products = [((j,) if i==j else tuple(sorted((i,j))),1) for i in edge]
                add(f"x{name},{j}", products+[((j,),-2)],0)
                add(f"c{name},{j}", singles+[((j,),2)]+[(v,-1) for v,_ in products],2)
    return variables, rows


def verify(block):
    n = block["n"]
    variables, rows = model(n)
    target = F(block["objective"])
    if block["primal"] == "uniform":
        values = {v:F(4 if len(v)==1 else 2,7) for v in variables}
    else:
        denominator, numerators = block["primal"]
        require(denominator>0 and len(numerators)==len(variables), "invalid primal vector")
        values = dict(zip(variables,[F(v,denominator) for v in numerators]))
    for code,(terms,rhs) in rows.items():
        require(sum(values[v]*a for v,a in terms.items())<=rhs, f"N={n} infeasible at {code}")
    require(sum(values[(i,)] for i in range(n))==target, f"N={n} primal objective mismatch")

    denom, weights = block["dual"]
    require(denom>0 and len({r for r,_ in weights})==len(weights), "invalid dual support")
    net = Counter()
    total = F(0)
    for code,num in weights:
        require(isinstance(num,int) and num>0, "nonpositive or nonintegral stored numerator")
        terms,rhs = rows[code]
        weight = F(num,denom)
        for v,a in terms.items():
            net[v] += weight*a
        total += weight*rhs
    require(all(net[v]==int(len(v)==1) for v in variables), f"N={n} dual column mismatch")
    require(total==target, f"N={n} dual objective mismatch")
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE/"certificates.json")
    data = json.loads(parser.parse_args().record.read_text(encoding="ascii"))
    blocks = data["blocks"]
    require([b["n"] for b in blocks]==list(range(3,18)), "block coverage differs")
    result = {b["n"]:verify(b) for b in blocks}
    require(all(result[n]==F(4*n,7) for n in (7,9,*range(11,18))), "induction bases disagree")
    print("Verified 15 feasible primal vectors and 15 nonnegative exact dual sums.")
    print(" ".join(f"{n}:{val}" for n,val in result.items()))


if __name__ == "__main__":
    main()
