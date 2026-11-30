"""Check a degree-four Boolean moment upper bound using integer arithmetic."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def check(path):
    certificate = json.loads(path.read_text(encoding="ascii"))
    n, scale, factors = (certificate[key] for key in ("n", "scale", "factors"))
    if type(n) is not int or type(scale) is not int or n < 3 or scale <= 0:
        raise ValueError("invalid problem dimension or scale")
    sites = range(n)
    rows = [()] + [(i,) for i in sites] + list(combinations(sites, 2))
    if len(rows) != len(factors) or not factors[0] or any(
        len(row) != len(factors[0]) or any(type(x) is not int for x in row) for row in factors
    ):
        raise ValueError("invalid Gram factors")
    coefficients = defaultdict(int)
    for i, left in enumerate(rows):
        for j in range(i, len(rows)):
            support = tuple(sorted(set(left) | set(rows[j])))
            if any(x+z == 2*y for x, y, z in combinations(support, 3)):
                continue
            gram_entry = sum(x*y for x, y in zip(factors[i], factors[j]))
            coefficients[support] += gram_entry if i == j else 2*gram_entry
    denominator = scale**2
    constant = coefficients.pop(())
    for i in sites:
        coefficients[(i,)] += denominator
    residual = sum(abs(value) for value in coefficients.values())
    upper = Fraction(constant + residual, denominator)
    print(f"N={n} order=2 dimension={len(rows)} Gram_columns={len(factors[0])}")
    print(f"constant_numerator={constant} residual_numerator={residual} denominator={denominator}")
    print(f"upper={upper} upper_per_site={upper/n}")
    if n == 17:
        # Restrict either of two explicit progression-free sets to each prefix.
        sources = [{1, 2, 4, 5, 10, 11, 13, 14}, {1, 2, 4, 8, 9}]
        for source in sources:
            if any(x+z == 2*y for x, y, z in combinations(sorted(source), 3)):
                raise ValueError("invalid lower witness")
        for length in range(1, 17):
            if 2 * max(sum(x <= length for x in source) for source in sources) < length:
                raise ValueError("missing prefix witness at half density")
        print("integer witnesses reach half on each N=1..16 and eight on N=17")
    return upper


def check_threshold():
    directory = Path(__file__).parent
    upper17 = check(directory / "block.json")
    upper19 = check(directory / "block19.json")
    upper23 = check(directory / "block23.json")
    upper = {17: upper17, 18: upper19, 19: upper19}
    upper.update({n: upper23 for n in range(20, 24)})
    for r in range(1, 11):
        upper[23+r] = upper23 + 2*(r//3) + r%3
    margins = {n: Fraction(n, 2) - value for n, value in upper.items()}
    if min(margins.values()) <= 0:
        raise ValueError("failure in contiguous strict interval")
    print(f"strict N=17..33; smallest certified margin={min(margins.values())}; "
          "add 17 for every larger N")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).with_name("block.json"))
    parser.add_argument("--require-below-half", action="store_true")
    parser.add_argument("--check-threshold", action="store_true")
    args = parser.parse_args()
    if args.check_threshold:
        check_threshold()
    else:
        bound = check(args.certificate)
        if args.require_below_half and 2*bound >= json.loads(args.certificate.read_text())["n"]:
            raise SystemExit("certificate does not beat one half")
