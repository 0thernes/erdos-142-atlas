from fractions import Fraction
from itertools import combinations
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

verifier_path, n_arg, destination = sys.argv[1:]
n = int(n_arg)
spec = spec_from_file_location("reference_verifier", verifier_path)
verifier = module_from_spec(spec)
spec.loader.exec_module(verifier)
pairs = list(combinations(range(n), 2))
triples = list(combinations(range(n), 3))
aps = [t for t in triples if verifier.is_3ap(t, n)]
cols = [(i,) for i in range(n)] + pairs + [t for t in triples if t not in aps]
col_ids = {s: i for i, s in enumerate(cols)}
tags = ([["atom", t, mask] for t in triples for mask in range(8)]
        + [["ap0", t] for t in aps]
        + [["ap2", t, pair, kind] for t in aps for pair in pairs for kind in range(4)])
indices, elements, indptr, rhs = [], [], [0], []
for tag in tags:
    poly = verifier.expand_tag_ge_zero(tag, n)
    for term, coeff in poly.items():
        if term in col_ids:
            indices.append(col_ids[term])
            elements.append(-coeff)
    indptr.append(len(indices))
    rhs.append(poly.get((), 0))
A = csr_matrix((elements, indices, indptr), shape=(len(tags), len(cols)))
objective = [-1 if len(term) == 1 else 0 for term in cols]
result = linprog(objective, A_ub=A, b_ub=rhs, bounds=(0, 1), method="highs")
if not result.success:
    raise RuntimeError(result.message)
# The LP proposes the support. All assertions are checked again with integer arithmetic.
from math import lcm
duals = [Fraction(float(-x)).limit_denominator(10000) for x in result.ineqlin.marginals]
denominator = lcm(*(x.denominator for x in duals))
weights = [int(x * denominator) for x in duals]
if denominator > 1000000000:
    denominator = 1000000
    weights = [int(round(float(-x) * denominator)) for x in result.ineqlin.marginals]
terms = [{"tag": tag, "w": w} for tag, w in zip(tags, weights) if w > 0]
acc, rhs_num = {}, 0
for item in terms:
    w = item["w"]
    poly = verifier.expand_tag_ge_zero(item["tag"], n)
    rhs_num += w * poly.get((), 0)
    for term, coefficient in poly.items():
        acc[term] = acc.get(term, 0) - w * coefficient
slack = sum(max(0, (denominator if len(s) == 1 else 0) - acc.get(s, 0)) for s in cols)
upper = Fraction(rhs_num + slack, denominator)
cert = {"n": n, "denominator": denominator, "terms": terms, "rhs_numerator": rhs_num,
        "slack_numerator": slack, "upper_numerator": upper.numerator, "upper_denominator": upper.denominator}
path = Path(destination)
path.write_text(json.dumps(cert, separators=(",", ":")) + "\n", encoding="utf-8")
print(verifier.verify_cert(path))

