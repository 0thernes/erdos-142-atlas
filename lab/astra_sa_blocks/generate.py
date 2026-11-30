"""Discover exact certificates with HiGHS using the symbolic or optional Neon model."""

import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
import importlib.util
import json
from math import lcm
from pathlib import Path
from unittest.mock import patch

from check import HERE, model, require, verify


SOURCE = HERE.parents[1]/"neon4-dossier"/"lab"/"probe_wave3_full_sa2.py"


def common(values):
    d = lcm(*(v.denominator for v in values))
    return d, [int(v*d) for v in values]


def bind_rows(n, data, variables, rows):
    # Match full coefficient multisets without relying on a shared enumeration order.
    def key(terms, rhs):
        return tuple(sorted(terms.items())), rhs
    canonical = {}
    independent = []
    for code,(terms,rhs) in rows.items():
        if code[0] in "lu":
            continue
        signature = key(terms,rhs)
        canonical.setdefault(signature, code)
        independent.append(signature)
    matrix = data["A_ub"].tocsr()
    require(data["bounds"] == [(0.0,1.0)]*len(variables), "unexpected box bounds")
    lookup, original = [], []
    for i,rhs in enumerate(data["b_ub"]):
        entries = range(matrix.indptr[i],matrix.indptr[i+1])
        terms = {variables[matrix.indices[j]]:int(matrix.data[j]) for j in entries if matrix.data[j]}
        require(all(matrix.data[j]==int(matrix.data[j]) for j in entries) and rhs==int(rhs),
                "source constraint is not integral")
        signature = key(terms,int(rhs))
        lookup.append(canonical[signature])
        original.append(signature)
    require(Counter(original)==Counter(independent), f"N={n} independent/source row mismatch")
    return lookup


def exact_dual(variables, rows, weights):
    support = list(weights)
    def exact_identity(guess):
        sums = Counter()
        for code,w in zip(support,guess):
            for v,a in rows[code][0].items():
                sums[v] += a*w
        return all(sums[v]==int(len(v)==1) for v in variables)
    # Small blocks often recover as short rationals directly.
    guess = [F(weights[code]).limit_denominator(1000000) for code in support]
    if not exact_identity(guess):
        # The supported dual basis can have a common denominator too large
        # for componentwise rounding. Solve its column identities exactly.
        import sympy as sp
        matrix = sp.Matrix([[rows[c][0].get(v,0) for c in support] for v in variables])
        rhs = sp.Matrix([int(len(v)==1) for v in variables])
        sol, free = matrix.gauss_jordan_solve(rhs)
        require(not list(free), "unexpected nonbasic support, rerun the discovery LP")
        guess = [F(int(x.p),int(x.q)) for x in sol]
    require(exact_identity(guess) and all(v>0 for v in guess), "dual reconstruction failed")
    d,nums = common(guess)
    return [d, sorted(zip(support,nums))]


def solve_neon(neon,n,var,rows):
    saved = {}
    original = neon.linprog
    def solve(c,**kwargs):
        require(list(c)==[-1.0]*n+[0.0]*(len(var)-n), "objective mismatch")
        result = original(c,**kwargs)
        require(result.success, "HiGHS failed")
        saved.update(kwargs)
        saved["result"]=result
        return result
    with patch.object(neon,"linprog",solve):
        neon.solve_full_sa2(n)
    return bind_rows(n,saved,var,rows), saved["result"]


def solve_symbolic(n, variables, rows):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    # Pass simple box inequalities as bounds, keeping their own dual marginals.
    names = [name for name in rows if name[0] not in "lu"]
    columns = {variable:i for i,variable in enumerate(variables)}
    row_indices, col_indices, coefficients, rhs = [], [], [], []
    for i,name in enumerate(names):
        terms,bound = rows[name]
        for variable,coefficient in terms.items():
            row_indices.append(i)
            col_indices.append(columns[variable])
            coefficients.append(coefficient)
        rhs.append(bound)
    matrix = coo_matrix((coefficients,(row_indices,col_indices)),
                        shape=(len(names),len(variables))).tocsc()
    objective = [-1]*n + [0]*(len(variables)-n)
    result = linprog(objective,A_ub=matrix,b_ub=rhs,bounds=(0,1),method="highs")
    require(result.success, f"N={n} symbolic HiGHS solve failed: {result.message}")
    return names,result


def block(neon,n):
    var,rows = model(n)
    if neon is None:
        lookup,result = solve_symbolic(n,var,rows)
    else:
        lookup,result = solve_neon(neon,n,var,rows)
    weights = Counter()
    for code,marginal in zip(lookup,result.ineqlin.marginals):
        if marginal < -1e-9:
            weights[code] -= float(marginal)
    for k,(lo,hi) in enumerate(zip(result.lower.marginals,result.upper.marginals)):
        if lo>1e-9:
            weights[f"l{k}"] += float(lo)
        if hi< -1e-9:
            weights[f"u{k}"] -= float(hi)
    dual = exact_dual(var,rows,weights)
    objective = sum(F(num,dual[0])*rows[code][1] for code,num in dual[1])
    primal = "uniform" if objective==F(4*n,7) else common([F(x).limit_denominator(100000)
                                                         for x in result.x])
    answer = {"n":n,"objective":str(objective),"primal":primal,"dual":dual}
    verify(answer)
    print(f"N={n:2} objective={objective}, {len(dual[1])} nonzero dual entries",flush=True)
    return answer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--symbolic", action="store_true", help="use the in-package LP even if Neon is installed")
    parser.add_argument("--out", type=Path, help="write certificates here (default: verify in memory)")
    args = parser.parse_args()
    neon = None
    if SOURCE.is_file() and not args.symbolic:
        spec = importlib.util.spec_from_file_location("wave3",SOURCE)
        neon = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(neon)
        origin,key = SOURCE,"source_sha256_lf"
        print("Using the optional Neon coefficient matrix and checking its full row multiset.")
    else:
        origin,key = HERE/"check.py","symbolic_model_sha256_lf"
        print("Building the coefficient matrix from the in-package symbolic inequalities.")
    digest = hashlib.sha256(origin.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
    blocks = [block(neon,n) for n in range(3,18)]
    # One complete JSON block per line keeps the evidence compact and diffable.
    if args.out is not None:
        lines = ["{" + json.dumps(key) + ":" + json.dumps(digest) + ',"blocks":[']
        lines += [json.dumps(b,separators=(",",":"))+("," if i+1<len(blocks) else "")
                  for i,b in enumerate(blocks)]
        args.out.write_bytes(("\n".join(lines)+"\n]}\n").encode("ascii"))
