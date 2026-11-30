"""Which subsets of steps {1,...,8} already force the 3-AP density 4/9?"""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from finite_range import check, compute, word_avoids


TARGET = Fraction(4, 9)
STEPS = tuple(range(1, 9))
ALL = (1 << len(STEPS)) - 1
RESULTS = Path(__file__).with_name("constraint_cores.json")


def decode(mask):
    return tuple(d for d in STEPS if mask & (1 << (d - 1)))


def encode(steps):
    return sum(1 << (d - 1) for d in steps)


def rotate(mask, period, distance):
    distance %= period
    return ((mask >> distance) | (mask << (period - distance))) & ((1 << period) - 1)


def short_counterexamples():
    words = {}
    for period in range(1, 15):
        # A nonempty periodic witness can be rotated to have bit 0 occupied.
        for mask in range(1, 1 << period, 2):
            if 9 * bin(mask).count("1") <= 4 * period:
                continue
            allowed = 0
            for d in STEPS:
                if not mask & rotate(mask, period, d) & rotate(mask, period, 2 * d):
                    allowed |= 1 << (d - 1)
            if allowed not in words:
                words[allowed] = format(mask, f"0{period}b")
    return words


def subset(small, large):
    return small & large == small


def generate():
    words = short_counterexamples()
    winning = {}
    losing = {}
    for mask in sorted(range(ALL + 1), key=lambda s: (bin(s).count("1"), s)):
        if any(subset(s, mask) for s in winning):
            continue
        witness = next((word for s, word in words.items() if subset(mask, s)), None)
        if witness is not None:
            losing[mask] = witness
            continue
        steps = decode(mask)
        cert = compute(3, max(steps), steps)
        ratio = Fraction(cert["density"])
        if ratio == TARGET:
            winning[mask] = cert
        elif ratio > TARGET:
            words[mask] = losing[mask] = cert["periodic_word"]
        else:
            raise ValueError("density below the feasible full-family witness")
    return {
        "full_family_periodic_word": compute(3, 8)["periodic_word"],
        "minimal_upper_bound_families": [
            {"steps": list(decode(mask)), "certificate": cert} for mask, cert in winning.items()
        ],
        "maximal_higher_density_families": [
            {"steps": list(decode(mask)), "periodic_word": word} for mask, word in losing.items()
            if not any(mask != other and subset(mask, other) for other in losing)
        ],
    }


def verify(data):
    full_word = data["full_family_periodic_word"]
    if not word_avoids(full_word, 3, STEPS) or Fraction(full_word.count("1"), len(full_word)) != TARGET:
        raise ValueError("full family fails its lower witness")
    upper = []
    lower = []
    for row in data["minimal_upper_bound_families"]:
        steps, cert = tuple(row["steps"]), row["certificate"]
        if cert["k"] != 3 or cert["cutoff"] != max(steps) or Fraction(cert["density"]) != TARGET:
            raise ValueError("incorrect upper-bound range or target")
        check(cert, steps)
        upper.append(encode(steps))
    for row in data["maximal_higher_density_families"]:
        steps, word = tuple(row["steps"]), row["periodic_word"]
        if not word_avoids(word, 3, steps) or Fraction(word.count("1"), len(word)) <= TARGET:
            raise ValueError("invalid higher-density witness")
        lower.append(encode(steps))
    for family in (upper, lower):
        if len(set(family)) != len(family) or any(subset(s, t) for s in family for t in family if s != t):
            raise ValueError("frontier contains duplicate or comparable sets")
    count = 0
    for mask in range(ALL + 1):
        is_winning = any(subset(s, mask) for s in upper)
        is_losing = any(subset(mask, s) for s in lower)
        if is_winning == is_losing:
            raise ValueError(f"ambiguous or missing classification for {decode(mask)}")
        count += is_winning
    print(f"Verified {count} target-density families and {ALL+1-count} higher-density families.")
    print(f"Minimal sufficient families: {[decode(s) for s in upper]}")
    print(f"Maximal insufficient families: {[decode(s) for s in lower]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("generate", "verify"))
    options = parser.parse_args()
    if options.operation == "generate":
        data = generate()
        verify(data)
        RESULTS.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    else:
        verify(json.loads(RESULTS.read_text(encoding="utf-8")))


if __name__ == "__main__":
    main()
