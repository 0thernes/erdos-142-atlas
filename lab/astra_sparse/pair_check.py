"""Cross-check the general two-step density formula against independent evidence."""

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from math import gcd

from census import HERE, REFERENCE
from finite_range import check, compute


OUTPUT = HERE / "pair_certificates.json"


def normalized(a, b):
    factor = gcd(a, b)
    return a // factor, b // factor


def formula(a, b):
    a, b = normalized(a, b)
    if a % 3 and b % 3:
        return Fraction(2, 3)
    v, u = (a, b) if a % 3 == 0 else (b, a)
    if u % 3 == 2:
        return Fraction((2*(u+v)) // 3, u+v)
    return Fraction(2*(u+2*v-1), 3*(u+2*v))


def extra_bases():
    return sorted({normalized(a,b) for a,b in itertools.combinations(range(1,11),2)
                   if max(normalized(a,b)) > 8 and (a % 3 == 0 or b % 3 == 0)})


def verify(records):
    prior = {
        tuple(row["steps"]): Fraction(row["density"])
        for row in json.loads(REFERENCE.read_text(encoding="utf-8"))["rows"]
        if len(row["steps"]) == 2
    }
    if len(prior) != 28 or [tuple(row["steps"]) for row in records] != extra_bases():
        raise ValueError("unexpected input coverage")
    expanded = {}
    for row in records:
        family = tuple(row["steps"])
        proof = row["proof"]
        if proof["k"] != 3 or proof["cutoff"] != max(family):
            raise ValueError("unexpected proof range")
        check(proof, family)
        expanded[family] = Fraction(proof["density"])
    prior_count = 0
    for a, b in itertools.combinations(range(1,11),2):
        base = normalized(a,b)
        if (a,b) in prior:
            measured = prior[a,b]
            prior_count += 1
        elif base in prior:
            measured = prior[base]
        elif base in expanded:
            measured = expanded[base]
        else:
            # For two nonzero residues modulo 3, integers not congruent
            # to zero avoid either step. Each single step bounds beta by 2/3.
            if any(v % 3 == 0 for v in base):
                raise ValueError("missing nontrivial certificate")
            measured = Fraction(2,3)
        if formula(a,b) != measured:
            raise ValueError(f"formula disagrees for {(a,b)}")
    print(f"All 45 pairs in [10] agree. Matched {prior_count} prior exact values "
          f"and verified {len(expanded)} additional primitive two-step graphs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("generate", "verify"))
    arg = parser.parse_args()
    if arg.operation == "generate":
        records = []
        for pair in extra_bases():
            proof = compute(3, max(pair), pair)
            print(pair, proof["density"], flush=True)
            records.append({"steps": list(pair), "proof": proof})
        verify(records)
        OUTPUT.write_bytes((json.dumps(records, indent=2) + "\n").encode("utf-8"))
    else:
        verify(json.loads(OUTPUT.read_text(encoding="utf-8")))
    print("pair_certificates.json SHA-256", hashlib.sha256(OUTPUT.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
