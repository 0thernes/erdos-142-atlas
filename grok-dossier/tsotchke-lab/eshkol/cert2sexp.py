#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure re-serialisation of a Neon round-2 SA certificate (JSON) into s-expressions for Eshkol.
No arithmetic is done here: every integer is copied verbatim."""
import json
from pathlib import Path
import sys


def integers(values):
    if any(type(x) is not int for x in values):
        raise ValueError("certificate coordinates and coefficients must be integers")
    return [str(x) for x in values]


def convert(cert, out):
    header = integers([cert["n"], cert["denominator"], cert.get("rhs_numerator", 0),
                       cert.get("slack_numerator", 0), cert.get("upper_numerator", 0),
                       cert.get("upper_denominator", 1)])
    print("(" + " ".join(header) + ")", file=out)
    for term in cert["terms"]:
        weight, = integers([term["w"]])
        if term["w"] <= 0:
            raise ValueError("multipliers must be positive")
        kind, triple, *extra = term["tag"]
        if len(triple) != 3:
            raise ValueError(f"invalid triple in {kind}")
        if kind == "atom":
            mask, = extra
            arguments = [*triple, mask]
        elif kind == "ap0" and not extra:
            arguments = triple
        elif kind == "ap2":
            pair, factor = extra
            u, v = pair
            arguments = [*triple, u, v, factor]
        else:
            raise ValueError(f"invalid certificate tag: {kind}")
        print("(" + " ".join([weight, kind, *integers(arguments)]) + ")", file=out)


if __name__ == "__main__":
    source, target = map(Path, sys.argv[1:])
    with target.open("w", encoding="ascii", newline="\n") as stream:
        convert(json.loads(source.read_bytes()), stream)
