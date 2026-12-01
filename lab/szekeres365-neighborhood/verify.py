"""Replay a radius-four search around the ternary 64-set on the integer interval [1,365]."""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, gcd
from pathlib import Path
import re


LENGTH = 365
RADIUS = 4
DATABASE_SHA = "639c2fd9d3fe015bb2952cabb45d00271269ab24ae8a820a06716e712db7ab0e"
RECORD = re.compile(r"([am])\((\d+)\)\s*<?=\s*(\d+)\s+([^()]+)(?:\(.*)?")


def ap_free(sites):
    occupied = set(sites)
    return all(2 * b - a not in occupied for a, b in combinations(sorted(occupied), 2))


def small_covers(edges, remaining, mask=0):
    """Branch on the endpoints of an uncovered edge; every cover extends a returned mask."""
    if not edges:
        yield mask
    elif remaining:
        for site in edges[0]:
            other_edges = [edge for edge in edges if site not in edge]
            yield from small_covers(other_edges, remaining - 1, mask | (1 << site))


def neighborhood():
    base = sorted(1 + sum(digit * 3**i for i, digit in enumerate(digits))
                  for digits in product(range(2), repeat=6))
    if len(set(base)) != 64 or min(base) != 1 or max(base) != LENGTH or not ap_free(base):
        raise ValueError("Invalid ternary control")
    indexed_pairs = list(combinations(enumerate(base), 2))
    # Bit x indexes the external integer x; bit i in a deletion mask indexes base[i].
    eligible = defaultdict(int)
    for x in sorted(set(range(1, LENGTH + 1)) - set(base)):
        edges = [(i, j) for (i, a), (j, b) in indexed_pairs
                 if 2*x == a+b or x == 2*b-a or x == 2*a-b]
        for cover in set(small_covers(edges, RADIUS)):
            available = [i for i in range(len(base)) if not (cover >> i) & 1]
            for extra_count in range(RADIUS - cover.bit_count() + 1):
                for extra in combinations(available, extra_count):
                    deleted = cover | sum(1 << i for i in extra)
                    eligible[deleted] |= 1 << x

    histograms = [Counter() for _ in range(RADIUS + 1)]
    tested = 0
    for deleted, candidates in eligible.items():
        k = deleted.bit_count()
        histograms[k][candidates.bit_count()] += 1
        if candidates.bit_count() <= k:
            continue
        retained = [x for i, x in enumerate(base) if not (deleted >> i) & 1]
        outside = [x for x in range(1, LENGTH + 1) if (candidates >> x) & 1]
        for added in combinations(outside, k + 1):
            tested += 1
            witness = sorted(retained + list(added))
            if ap_free(witness):
                raise ValueError(f"Found a 65-site witness: {witness}")

    for k, counts in enumerate(histograms):
        counts[0] = comb(len(base), k) - sum(counts.values())
    return {
        "base_size": len(base),
        "interval_triples": sum(LENGTH - 2*d for d in range(1, (LENGTH - 1)//2 + 1)),
        "deletion_masks": sum(sum(counts.values()) for counts in histograms),
        "eligible_outsiders_by_deletion_count": [dict(sorted(h.items())) for h in histograms],
        "complete_65_site_candidates_checked": tested,
        "65_site_solutions_retaining_at_least_60_control_sites": 0,
    }


def archive_scan(path):
    data = path.read_bytes()
    if sha256(data).hexdigest() != DATABASE_SHA:
        raise ValueError("The database differs from the cited source snapshot")
    counts = Counter()
    unit_transforms = 0
    best = {"size": 0}

    def scan_windows(sites, source):
        nonlocal best
        for i, left in enumerate(sites):
            end = bisect_right(sites, left + LENGTH - 1, i)
            if end - i <= best["size"]:
                continue
            witness = [v - left + 1 for v in sites[i:end]]
            if not ap_free(witness):
                raise ValueError(f"Invalid 365-window from {source}")
            best = {"size": len(witness), "source": source, "witness": witness}

    for line_number, line in enumerate(data.decode("latin-1").splitlines(), 1):
        if not line.strip():
            continue
        match = RECORD.fullmatch(line.strip())
        if not match:
            raise ValueError(f"Unrecognized database record on line {line_number}")
        kind, n, span, body = match.groups()
        n, span = int(n), int(span)
        sites = sorted(map(int, re.findall(r"\d+", body)))
        if n != len(sites) or n != len(set(sites)):
            raise ValueError(f"Invalid record size on line {line_number}")
        counts[kind] += 1
        source = {"line": line_number, "kind": kind, "cardinality": n, "span_or_modulus": span}
        if kind == "a":
            if sites[0] != 1 or sites[-1] != span or not ap_free(sites):
                raise ValueError(f"Invalid interval witness on line {line_number}")
            scan_windows(sites, source)
        else:
            occupied = set(sites)
            if sites[0] < 0 or sites[-1] >= span or any(
                    (2*y - x) % span in occupied for x in sites for y in sites if x != y):
                raise ValueError(f"Invalid cyclic witness on line {line_number}")
            # At modulus >=183 every possible positive step in a length-365
            # interval is smaller than the modulus. Three consecutive copies
            # cover every window starting in the first copy.
            if 183 <= span <= 800:
                for unit in range(1, span):
                    if gcd(unit, span) != 1:
                        continue
                    unit_transforms += 1
                    word = sorted(x * unit % span for x in sites)
                    lifted = word + [x + span for x in word] + [x + 2*span for x in word]
                    scan_windows(lifted, {**source, "unit": unit})
    return {"sha256": DATABASE_SHA, "integer_records": counts["a"], "modular_records": counts["m"],
            "unit_transforms": unit_transforms, "best_checked_window": best}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--database", type=Path, help="optionally replay Wróblewski's DATABASE.TXT")
    args = parser.parse_args()
    result = {"neighborhood": neighborhood()}
    if args.database is not None:
        result["archive"] = archive_scan(args.database)
    print(json.dumps(result, indent=2))
