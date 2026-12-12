"""Independent integer audit of the data in IntervalEightLower.lean (no packages)."""
import json
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise ValueError(message)


def free(mask):
    return not any(mask & e == e for e in EDGES)


EDGES = [sum(1 << (a + i*d) for i in range(3))
         for a in range(8) for d in range(1, 4) if a+2*d < 8]


def audit(y, factor):
    basis = [s for s in range(256) if bin(s).count("1") <= 2]
    require(len(basis) == len(factor) == 37, "wrong dimension")
    require(y[0] == 50000 and sum(y[1 << i] for i in range(8)) == 200152, "objective")
    require(all(free(k) and 0 < v <= y[0] for k, v in y.items()), "bad support")
    margins = []
    for i, u in enumerate(basis):
        require(len(factor[i]) == i + 1, "triangular factor")
        residual = []
        for j, v in enumerate(basis):
            dot = sum(a*b for a, b in zip(factor[i], factor[j]))
            residual.append(10**12 * y.get(u | v, 0) - dot)
        diagonal = residual.pop(i)
        margins.append(diagonal - sum(map(abs, residual)))
    require(min(margins) > 0, "diagonal dominance")
    return min(margins)


def main():
    src = Path(__file__).with_name("IntervalEightLower.lean").read_text(encoding="utf8")
    pairs = re.findall(r"\.node (\d+) (\d+)", src)
    y = {int(k): int(v) for k, v in pairs}
    require(len(y) == len(pairs), "duplicate tree key")
    factor, _ = json.JSONDecoder().raw_decode(src.split("def Q : List (List Int) := ", 1)[1])
    margin = audit(y, factor)
    require(margin == 27788768512, "unexpected minimum")
    sizes = [max(bin(m).count("1") for m in range(2**n) if free(m)) for n in range(9)]
    require(sizes == [0, 1, 2, 2, 3, 4, 4, 4, 4], "wrong maxima")
    for s in range(5):
        require(96*(4-s) == (4-s)**2*((2*s*s-5*s)**2+(2*s-3)**2+7*s*s+15),
                "wrong cubic-square identity")
    for altered, gram in [(y, [[10**12]] + factor[1:]), ({**y, 7: 1}, factor)]:
        try:
            audit(altered, gram)
        except ValueError:
            continue
        raise RuntimeError("accepted corrupted interval data")
    print("I8: 200152/50000, minimum row margin", margin, "and two mutations rejected.")


if __name__ == "__main__":
    main()
