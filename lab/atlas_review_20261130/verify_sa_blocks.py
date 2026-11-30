"""Verify published and additional duals using Python's standard library."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("atlas", type=Path, help="root of an Erdos 142 atlas checkout")
args = parser.parse_args()
here = Path(__file__).resolve().parent
lab = args.atlas / "neon4-dossier" / "lab"
spec = spec_from_file_location("verify_sa_round2_certs", lab / "verify_sa_round2_certs.py")
verifier = module_from_spec(spec)
spec.loader.exec_module(verifier)
upper = {1: Fraction(1), 3: Fraction(2)}
for n in (10, 12, 16, 17, 18, 19, 20):
    path = (here / f"sa_N{n}.json" if n in (10, 12, 20)
            else lab / "results" / f"sa_round2_cert_N{n}.json")
    receipt = verifier.verify_cert(path)
    assert receipt["n"] == n
    upper[n] = Fraction(receipt["upper"])
    print("block", n, upper[n], "terms", receipt["active_terms"])
assert upper[20] == Fraction(1198211, 125000)

# Every site lies in three of the five affine restrictions.
cover = [range(0, 21, 10), range(10), range(11, 21), range(20), range(1, 21)]
assert all(sum(i in block for block in cover) == 3 for i in range(21))
upper21 = sum(upper[len(block)] for block in cover) / 3
assert upper21 < Fraction(21, 2)
print("n=21 affine-cover bound", upper21)

best = [(Fraction(0), ())]
for n in range(1, 44):
    best.append(min((best[n-k][0] + v, best[n-k][1] + (k,)) for k, v in upper.items() if k <= n))
for n in range(27, 44):
    bound, blocks = best[n]
    margin = Fraction(n, 2) - bound
    assert margin > 0
    print(f"n={n} blocks={'+'.join(map(str,blocks))} margin={margin}")
least = min((Fraction(n, 2) - best[n][0], n) for n in range(27, 44))
assert least == (Fraction(9422509, 67500000), 27)
assert upper[17] < Fraction(17, 2)
print("For n >= 44 subtract 17. Subadditivity proves every n >= 27.")
print("Limiting density upper bound", upper[20] / 20)

