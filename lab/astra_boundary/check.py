"""Count the smallest transversals of interval progressions without using the parity formula."""

from itertools import combinations
import json
from pathlib import Path


def exact(n, k):
    edges = [sum(1 << (a + j*d) for j in range(k))
             for d in range(1, (n-1)//(k-1) + 1) for a in range(n - (k-1)*d)]
    for size in range(3):
        count = 0
        for holes in combinations(range(n), size):
            mask = sum(1 << h for h in holes)
            count += all(mask & edge for edge in edges)
        if count:
            return n-size, count
    raise AssertionError((n, k))


def formula(n, k):
    if n < k:
        return n, 1
    if n <= 2*k-2:
        return n-1, 2*k-n
    if n == 2*k-1:
        if k % 2:
            return n-1, 1
        m = k//2
        return n-2, 3*m*(m+1)//2
    if n == 2*k:
        return n-2, ((k+1)//2)**2
    raise ValueError("expected n <= 2k")


def main():
    checked = 0
    for k in range(3, 51):
        for n in range(1, 2*k+1):
            assert exact(n, k) == formula(n, k), (n, k)
            checked += 1
    data = Path(__file__).resolve().parents[1] / "out" / "experiments.json"
    recorded = 0
    for row in json.loads(data.read_text(encoding="utf-8"))["e1_opposite_regime"]:
        for key, value in row.items():
            if key.startswith("k="):
                k = int(key[2:])
                if row["N"] <= 2*k:
                    assert formula(row["N"], k)[0] == value
                    recorded += 1
    print(f"{checked} interval/length pairs agree in optimum and multiplicity")
    print(f"{recorded} stored E1 values agree, including r4(7)=5 and r6(11)=9")


if __name__ == "__main__":
    main()
