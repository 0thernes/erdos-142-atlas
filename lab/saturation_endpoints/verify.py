"""Independent P6 exhaustion by deleting single sites from admissible supersets."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ASTRA = ROOT / "lab/astra_saturation4.json"
NEON = ROOT / "neon4-dossier/lab/results/saturation_s4_1_44.jsonl"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def maximal_masks(n, k):
    # A progression introduced by appending the largest site ends at that site.
    prefixes = [
        [sum(1 << (last - i*d) for i in range(1, k))
         for d in range(1, last // (k-1) + 1)]
        for last in range(n)
    ]
    size = 1 << n
    free = bytearray(size)
    free[0] = 1
    maximal = bytearray(size)
    for mask in range(size):
        if mask:
            last = mask.bit_length() - 1
            prefix = mask ^ (1 << last)
            free[mask] = free[prefix] and not any(prefix & edge == edge for edge in prefixes[last])
        if free[mask]:
            maximal[mask] = 1
            bits = mask
            while bits:
                bit = bits & -bits
                maximal[mask ^ bit] = 0
                bits ^= bit
    return (mask for mask in range(size) if maximal[mask])


def verify_cover(n, sites):
    available = {2*u-v for u in sites for v in sites}
    require(all(x in available for x in range(n)), f"endpoint coverage at n={n}, S={sites}")
    for parity in (0, 1):
        slots = len(range(parity, n, 2))
        ends = sum(v % 2 == parity for v in sites)
        require(slots <= len(sites)*ends, f"parity={parity} did not cover {slots} sites")
    if len(sites) % 2:
        require(n <= len(sites)*(len(sites)-1)+1, "odd-cardinality bound")


def literal_free(sites, edges):
    return all(not edge <= sites for edge in edges)


def verify_witness(n, one_based):
    sites = {v-1 for v in one_based}
    domain = set(range(n))
    require(len(sites) == len(one_based) and sites <= domain, f"invalid witness at n={n}")
    edges = [{a+i*d for i in range(4)} for d in range(1, (n-1)//3+1)
             for a in range(n-3*d)]
    require(literal_free(sites, edges), f"witness contains a full progression at n={n}")
    require(all(not literal_free(sites | {x}, edges) for x in domain - sites),
            f"witness admits another point at n={n}")
    verify_cover(n, sites)


def main():
    astra = json.loads(ASTRA.read_bytes())
    neon = [json.loads(line) for line in NEON.read_bytes().splitlines()]
    require([r['n'] for r in astra] == list(range(1, 21)), "Astra input coverage")
    require([r['n'] for r in neon] == list(range(1, 45)), "Neon input coverage")
    totals = {}
    for k, limit in ((4, 20), (5, 12), (6, 12)):
        total = 0
        for n in range(1, limit + 1):
            counts = [0] * (n+1)
            for mask in maximal_masks(n, k):
                sites = [v for v in range(n) if mask & (1 << v)]
                verify_cover(n, sites)
                counts[len(sites)] += 1
            total += sum(counts)
            if k == 4:
                minimum = next(i for i in range(n+1) if counts[i])
                row = astra[n-1]
                require((minimum, counts[minimum]) == (row['minimum'], row['minimizers']),
                        f"Astra census discrepancy at n={n}")
                require(minimum == len(row['witness']) == neon[n-1]['s4'],
                        f"minimum size disagreement at n={n}")
                verify_witness(n, row['witness'])
        totals[k] = total
    for row in neon:
        require(row['s4'] == len(row['witness']), f"witness size at n={row['n']}")
        verify_witness(row['n'], row['witness'])
    require(5 in maximal_masks(3, 3) and 1 not in {2*u-v for u in (0, 2) for v in (0, 2)},
            "three-term negative control")
    print(json.dumps({
        "maximal_sets_checked": totals,
        "maximum_interval_lengths": {4: 20, 5: 12, 6: 12},
        "astra_matched_minima_and_multiplicities": len(astra),
        "neon_witnesses_checked": len(neon),
        "k3_endpoint_counterexample": True,
        "input_sha256": {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                         for path in (ASTRA, NEON)},
    }, indent=2))


if __name__ == "__main__":
    main()

