"""Certified fixed-cardinality minima for three-term AP step sets."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REFERENCE = ROOT / "erdos142-opus-computation/cross_model_audit/results_constraint_cores_independent.json"
sys.path.insert(0, str(ROOT / "erdos142-codex-computation"))
from finite_range import check, compute, word_avoids


OUTPUT = HERE / "census.json"
AMBIENTS = (8, 9)
MAX_STEP = max(AMBIENTS)


def steps(mask):
    return tuple(d for d in range(1, MAX_STEP + 1) if mask & (1 << (d - 1)))


def mask_of(family):
    return sum(1 << (d - 1) for d in family)


def density(word):
    return Fraction(word.count("1"), len(word))


def seed_lower_bounds():
    # Keep one dense word per maximal family on which it is feasible. These
    # bounds are merely suggestions. Every emitted witness is checked.
    best = {}
    for period in range(1, 17):
        full = (1 << period) - 1
        for bits in range(1, full + 1, 2):
            positions = bin(bits).count("1")
            if positions * 5 < period * 2:
                continue
            allowed = 0
            for d in range(1, MAX_STEP + 1):
                j, k = d % period, (2*d) % period
                first = ((bits >> j) | (bits << (period - j))) & full
                second = ((bits >> k) | (bits << (period - k))) & full
                if bits & first & second == 0:
                    allowed |= 1 << (d - 1)
            old = best.get(allowed)
            if old is None or positions*old[1] > old[0]*period:
                best[allowed] = (positions, period, format(bits, f"0{period}b"))
    return {
        mask: max((row[2] for allowed, row in best.items() if mask & allowed == mask), key=density)
        for mask in range(1 << MAX_STEP)
    }


def transfers(family, base):
    # beta(S) <= beta(B) when S contains a dilate of B.
    maximum = max(family)
    return any(
        all(t*d in family for d in base)
        for t in range(1, maximum // max(base) + 1)
    )


def classes(ambient):
    for size in range(ambient + 1):
        yield size, [m for m in range(1 << ambient) if len(steps(m)) == size]


def generate():
    lower = seed_lower_bounds()
    certificates = {}
    groups = []
    for ambient in AMBIENTS:
        for size, masks in classes(ambient):
            if size == 0:
                groups.append({"ambient": ambient, "size": 0, "minimum": "1", "minimizers": [0]})
                continue
            while True:
                value = min(density(lower[m]) for m in masks)
                candidates = [m for m in masks if density(lower[m]) == value]
                winners = []
                for mask in candidates:
                    family = steps(mask)
                    if any(Fraction(c["density"]) == value and transfers(family, steps(b))
                           for b, c in certificates.items()):
                        winners.append(mask)
                        continue
                    divisor = reduce(gcd, family)
                    base = tuple(d // divisor for d in family)
                    index = mask_of(base)
                    if index not in certificates:
                        certificates[index] = compute(3, max(base), base)
                    cert = certificates[index]
                    exact = Fraction(cert["density"])
                    if exact < value:
                        raise ValueError("upper certificate below lower witness")
                    if exact == value:
                        winners.append(mask)
                    else:
                        lower[mask] = "".join(b*divisor for b in cert["periodic_word"])
                if winners:
                    groups.append({"ambient": ambient, "size": size, "minimum": str(value),
                                   "minimizers": winners})
                    break
            print(ambient, size, value, len(winners), flush=True)
    return {
        "mask_convention": "bit d-1 denotes positive step d",
        "groups": groups,
        "lower_witness_by_mask": [lower[m] for m in range(1 << MAX_STEP)],
        "upper_certificates": [{"basis_mask": b, "proof": c} for b, c in sorted(certificates.items())],
    }


def verify(data):
    lower = data["lower_witness_by_mask"]
    if len(lower) != 1 << MAX_STEP:
        raise ValueError("missing lower witnesses")
    for mask, word in enumerate(lower):
        if not word or set(word) - {"0", "1"} or not word_avoids(word, 3, steps(mask)):
            raise ValueError(f"invalid lower witness for {steps(mask)}")
    bounds = {}
    for item in data["upper_certificates"]:
        basis = steps(item["basis_mask"])
        cert = item["proof"]
        if not basis or cert["k"] != 3 or cert["cutoff"] != max(basis) or basis in bounds:
            raise ValueError("invalid upper bound basis")
        check(cert, basis)
        bounds[basis] = Fraction(cert["density"])
    expected_groups = [(ambient, size) for ambient in AMBIENTS for size, _ in classes(ambient)]
    if [(g["ambient"], g["size"]) for g in data["groups"]] != expected_groups:
        raise ValueError("unexpected census groups")
    reference = json.loads(REFERENCE.read_text(encoding="utf-8"))
    prior = {mask_of(row["steps"]): Fraction(row["density"]) for row in reference["rows"]}
    if set(prior) != set(range(256)):
        raise ValueError("incomplete historical comparison")
    for group in data["groups"]:
        ambient, size = group["ambient"], group["size"]
        masks = [m for m in range(1 << ambient) if len(steps(m)) == size]
        target = Fraction(group["minimum"])
        selected = group["minimizers"]
        if not selected or sorted(set(selected)) != selected or not set(selected) <= set(masks):
            raise ValueError("invalid minimizer list")
        for m in masks:
            feasible = density(lower[m])
            if m not in selected:
                if feasible <= target:
                    raise ValueError("missing strict lower bound for excluded family")
            elif feasible != target or (m != 0 and not any(
                    bound == target and transfers(steps(m), base) for base, bound in bounds.items())):
                raise ValueError("insufficient equality certificate")
        if ambient == 8:
            if target != min(prior[m] for m in masks) or selected != [m for m in masks if prior[m] == target]:
                raise ValueError("disagreement with Opus's prior exact [8] census")
    print(f"Verified {len(data['groups'])} groups, {len(lower)} periodic words, "
          f"and {len(bounds)} upper certificates.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("generate", "verify"))
    arg = parser.parse_args()
    if arg.operation == "generate":
        data = generate()
        verify(data)
        OUTPUT.write_bytes((json.dumps(data, indent=2) + "\n").encode("utf-8"))
    else:
        verify(json.loads(OUTPUT.read_text(encoding="utf-8")))
    print("census.json SHA-256", hashlib.sha256(OUTPUT.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
