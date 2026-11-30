from fractions import Fraction
from itertools import combinations
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import argparse
import json

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

parser = argparse.ArgumentParser(description="Propose an integer dual for a finite SA_R2 interval.")
parser.add_argument("verifier_path")
parser.add_argument("n", type=int)
parser.add_argument("destination", type=Path)
parser.add_argument("--shifted", nargs="+", type=Path, metavar="CERT",
                    help="Use translations and reflections of supplied row supports as candidate rows.")
args = parser.parse_args()
verifier_path, n, destination = args.verifier_path, args.n, args.destination
spec = spec_from_file_location("reference_verifier", verifier_path)
verifier = module_from_spec(spec)
spec.loader.exec_module(verifier)
pairs = list(combinations(range(n), 2))
triples = list(combinations(range(n), 3))
aps = [t for t in triples if verifier.is_3ap(t, n)]
cols = [(i,) for i in range(n)] + pairs + [t for t in triples if t not in aps]
col_ids = {s: i for i, s in enumerate(cols)}
def embedded_tags(tag, width):
    """Include each interval copy and its reflection, preserving literal polarity."""
    for shift in range(n - width + 1):
        for reflected in (False, True):
            def sites(indices):
                return tuple(sorted(shift + (width-1-i if reflected else i) for i in indices))
            kind = tag[0]
            triple = sites(tag[1])
            if kind == "ap0":
                yield (kind, triple)
            elif kind == "atom":
                mask = tag[2]
                if reflected:
                    mask = ((mask & 1) << 2) | (mask & 2) | ((mask & 4) >> 2)
                yield (kind, triple, mask)
            elif kind == "ap2":
                polarity = (0, 2, 1, 3)[tag[3]] if reflected else tag[3]
                yield (kind, triple, sites(tag[2]), polarity)
            else:
                raise ValueError(f"Unsupported tag {tag!r}")


if args.shifted:
    support = set()
    for seed in args.shifted:
        cert = json.loads(seed.read_bytes())
        width = cert["n"]
        if not 1 <= width <= n:
            raise ValueError(f"{seed} has incompatible interval length {width}")
        for term in cert["terms"]:
            support.update(embedded_tags(term["tag"], width))
    tags = sorted(support)
else:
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

