"""Independently count crossing triples and their minimum deletion costs."""
from collections import Counter
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORDS = ("0000000000000011011000011011", "0000010001100010000010100101")


def occupied(phase, position):
    return WORDS[phase//28][(phase+position)%28] == "1"


def minimum_deletions(triples):
    # The memo key names the surviving triples. Deleting one of any live
    # triple's three sites is necessary and suffices to cover that branch.
    incidence = {}
    for i, edge in enumerate(triples):
        for site in edge:
            incidence[site] = incidence.get(site, 0) | 1 << i

    @lru_cache(maxsize=None)
    def optimum(live):
        if not live:
            return 0
        edge = triples[(live & -live).bit_length()-1]
        return 1 + min(optimum(live & ~incidence[x]) for x in edge)

    return optimum((1 << len(triples))-1)


def census():
    summary, cells = {}, []
    templates = [(x, x+d, x+2*d) for d in range(1,28) for x in range(-2*d,0)]
    for a, b in itertools.product(range(2), repeat=2):
        counts, costs = Counter(), Counter()
        subgroup = "AB"[a] + "AB"[b]
        for p, q in itertools.product(range(28), repeat=2):
            left, right = a*28+p, b*28+q
            crossings = [edge for edge in templates if all(
                occupied(left if x < 0 else right, x) for x in edge)]
            counts[len(crossings)] += 1
            if a != b:
                costs[minimum_deletions(crossings)] += 1
            cells.append((left, right, len(crossings)))
        summary[subgroup] = {"triples":dict(sorted(counts.items())),
                             "minimum_deletions":dict(sorted(costs.items()))}
    rows = [",".join(str(c[2]) for c in group)
            for _, group in itertools.groupby(sorted(cells), key=lambda c:c[0])]
    raw = ("\n".join(rows)+"\n").encode("ascii")
    if raw != (HERE/"seams.csv").read_bytes().replace(b"\r\n",b"\n"):
        raise ValueError("recorded native count matrix disagrees")
    return {"period":28, "cutoff":27, "crossing_templates":len(templates),
            "matrix_sha256_lf":hashlib.sha256(raw).hexdigest(), "families":summary}


if __name__ == "__main__":
    result = json.dumps(census(),indent=2)+"\n"
    if result != (HERE/"summary.json").read_text(encoding="ascii"):
        raise ValueError("deletion or triple histogram disagrees")
    print("All 3,136 native matrix cells agree; both 784-pair cross-family deletion histograms agree.")
