"""Check the extra duals and tile intervals. Requires only Python's standard library."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("atlas", type=Path, help="root of an Erdős 142 atlas checkout")
args = parser.parse_args()
here = Path(__file__).resolve().parent
lab = args.atlas / "neon4-dossier" / "lab"
spec = spec_from_file_location("verify_sa_round2_certs", lab / "verify_sa_round2_certs.py")
verifier = module_from_spec(spec)
spec.loader.exec_module(verifier)
upper = {1: Fraction(1), 3: Fraction(2)}
for n in (10, 12, 16, 17, 18, 19):
    path = here / f"sa_N{n}.json" if n < 16 else lab / "results" / f"sa_round2_cert_N{n}.json"
    receipt = verifier.verify_cert(path)
    assert receipt["n"] == n
    upper[n] = Fraction(receipt["upper"])
    print("block", n, upper[n], "terms", receipt["active_terms"])
best = [(Fraction(0), ())]
for n in range(1, 50):
    best.append(min((best[n-k][0] + v, best[n-k][1] + (k,)) for k, v in upper.items() if k <= n))
for n in (*range(27, 32), *range(33, 50)):
    bound, blocks = best[n]
    margin = Fraction(n, 2) - bound
    assert margin > 0
    print(f"n={n} blocks={'+'.join(map(str,blocks))} margin={margin}")
least = min((Fraction(n, 2) - best[n][0], n) for n in range(33, 50))
assert least == (Fraction(624213, 5000000), 42)
assert upper[17] < Fraction(17, 2)
print("For n >= 50 subtract 17. Subadditivity and the strict base rows prove every n >= 33.")

