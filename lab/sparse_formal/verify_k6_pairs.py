"""Replay the k=6 primitive-pair lower and upper density certificates."""

import base64
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path
import zlib


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_word(row):
    a, b = row["a"], row["b"]
    period = row["period"]
    kind = row["kind"]
    require(type(period) is int and period > 0, f"invalid period at {(a, b)}")
    if kind == "arc":
        t, length = row["multiplier"], row["vacant_length"]
        require(gcd(t, period) == 1 and 0 < length < period, "invalid modular arc")
        holes = {x for x in range(period) if t * x % period < length}
    else:
        require(kind in ("word", "tie"), f"unknown certificate kind {kind}")
        holes = set(row["vacancies"])
        require(holes and all(0 <= x < period for x in holes), "invalid vacancies")
    for d in (a, b):
        for x in range(period):
            if all((x + i * d) % period not in holes for i in range(6)):
                raise ValueError(f"occupied 6-AP for {(a, b)} at start {x}, step {d}")
    density = Fraction(period - len(holes), period)
    target = Fraction(4, 5)
    require(density == target if kind == "tie" else density > target,
            f"wrong witness density {density} at {(a, b)}")


def check_upper(a, b, certificate):
    # States record the past 5*b bits, most recent bit at offset zero.
    count = 1 << (5 * b)
    mask = count - 1
    heights = zlib.decompress(base64.b64decode(certificate["data"], validate=True))
    require(len(heights) == certificate["states"] == count, "wrong potential size")
    require(hashlib.sha256(heights).hexdigest() == certificate["sha256"],
            "wrong potential digest")
    require(max(heights) == certificate["maximum"], "wrong potential maximum")
    blocked_a = sum(1 << (i * a - 1) for i in range(1, 6))
    blocked_b = sum(1 << (i * b - 1) for i in range(1, 6))
    edges = count
    for state, height in enumerate(heights):
        after_zero = (state << 1) & mask
        if heights[after_zero] < height - 4:
            raise ValueError(f"invalid zero-edge potential at state {state}")
        if state & blocked_a == blocked_a or state & blocked_b == blocked_b:
            continue
        edges += 1
        if heights[after_zero | 1] < height + 1:
            raise ValueError(f"invalid one-edge potential at state {state}")
    return count, edges


def main():
    path = Path(__file__).with_name("k6_pair_certificates.json")
    certificates = json.loads(path.read_text(encoding="utf-8"))
    require(certificates["k"] == 6 and certificates["maximum_step"] == 24,
            "wrong length or cutoff")
    expected = {(a, b) for b in range(2, 25)
                for a in range(1, b) if gcd(a, b) == 1}
    seen = set()
    ties = set()
    kinds = Counter()
    for row in certificates["pairs"]:
        pair = row["a"], row["b"]
        require(pair in expected and pair not in seen, f"unexpected pair {pair}")
        seen.add(pair)
        check_word(row)
        kinds[row["kind"]] += 1
        if row["kind"] == "tie":
            ties.add(pair)
    require(seen == expected, "one or more primitive pairs lack witnesses")
    require(ties == {(1, 2), (1, 3), (1, 4)}, "unexpected minimizers")
    print(f"{len(seen)} primitive pairs: {dict(sorted(kinds.items()))}")
    for a, b in sorted(ties):
        states, edges = check_upper(a, b, certificates["upper_potentials"][str(b)])
        print(f"{{{a},{b}}}: upper bound 4/5, {states} states, {edges} checked edges")


if __name__ == "__main__":
    main()
