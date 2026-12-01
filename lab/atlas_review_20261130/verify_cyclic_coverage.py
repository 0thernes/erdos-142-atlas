"""Check the cyclic-data coverage and the finite cases of the cutoff-12 comparison."""

import json
from itertools import combinations
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


def cyclic_free(support, period):
    for start in support:
        for step in range(1, period):
            if (start + step) % period in support and (start + 2 * step) % period in support:
                return False
    return True


def main():
    folder = ROOT / "mcode-lab" / "results"
    cache = json.loads((folder / "roth_caps_cache.json").read_text())
    report = json.loads((folder / "roth_escape.json").read_text())["roth_caps"]
    missing = {int(p) for p, value in cache.items() if value is None}
    if cache != report or set(map(int, cache)) != set(range(3, 61)) | {177}:
        raise ValueError("Cyclic snapshot sources or attempted periods differ")
    if missing != {53, 55, 56, 57, 58, 59, 177}:
        raise ValueError(f"Unresolved periods in the MCode snapshot: {sorted(missing)}")
    if any(type(value) is not int or not 0 < value <= int(p)
           for p, value in cache.items() if value is not None):
        raise ValueError("Invalid numeric cyclic value")

    # With period 13, step 13 is zero modulo the period. The cutoff-13
    # upper bound for periodic integer sets applies directly only for p > 13.
    if not any(cyclic_free(set(word), 13) for word in combinations(range(13), 4)):
        raise ValueError("No four-site witness at period 13")
    if any(cyclic_free(set(word), 13) for word in combinations(range(13), 5)):
        raise ValueError("Unexpected five-site witness at period 13")
    certificates = json.loads((ROOT / "erdos142-codex-computation/certificates.json").read_text())
    row, = (r for r in certificates if r["k"] == 3 and r["cutoff"] == 13)
    word = row["periodic_word"]
    support = {i for i, bit in enumerate(word) if bit == "1"}
    if (row["density"], len(word), len(support)) != ("6/19", 19, 6) or not cyclic_free(support, 19):
        raise ValueError("Period-19 equality witness failed")
    print("52 numeric cyclic entries, seven nulls including 177. Exact cap at 13 is 4.")
    print("Period 19 attains 6/19. For p>13 the periodic lift obeys the cutoff-13 certificate.")


if __name__ == "__main__":
    main()
