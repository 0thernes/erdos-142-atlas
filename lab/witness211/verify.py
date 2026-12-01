"""Verify arXiv:2606.04016v1's 43-site witness in the one-based interval [1,211]."""
import hashlib
import json
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE_SHA256 = "41377c0db2e50f2d7753434ac472e82d831d093013562a477fffb068f117eb28"


def verify(sites):
    if len(sites) != 43 or any(type(i) is not int or not 1 <= i <= 211 for i in sites):
        raise ValueError("expected 43 integer sites inside the interval")
    occupied = set(sites)
    if len(occupied) != 43:
        raise ValueError("repeated site")
    candidates = 0
    for d in range(1, 106):
        for a in range(1, 212 - 2*d):
            candidates += 1
            if a in occupied and a+d in occupied and a+2*d in occupied:
                raise ValueError(f"forbidden progression: {a}, {a+d}, {a+2*d}")
    triples = 0
    for x, y, z in combinations(sorted(occupied), 3):
        triples += 1
        if x + z == 2*y:
            raise ValueError(f"forbidden midpoint: {x}, {y}, {z}")
    return candidates, triples


if __name__ == "__main__":
    raw = (HERE / "N212_K43_witness.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("archived arXiv file differs from the source digest")
    doc = json.loads(raw)
    if (doc["found_at_N"], doc["N"], doc["target"]) != (211, 212, 43):
        raise ValueError("unexpected source parameters")
    intervals, supports = verify(doc["A"])
    print(f"N=211 sites=43 interval_triples={intervals} occupied_triples={supports} violations=0")
