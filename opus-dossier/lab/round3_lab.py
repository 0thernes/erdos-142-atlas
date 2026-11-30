"""Round-3 lab (exact integer checks on OEIS b-files).

T1  product (digit) inequality   r_k((2M-1)N) >= r_k(M) r_k(N)       (all k >= 3)
T2  gapped superadditivity      r_k(N + M + max(N,M) - 1) >= r_k(N) + r_k(M)
T3  pointwise ratio window      for lam = 2..8: min/max over N of r(lam N)/r(N)
    vs the proven window [ r_k(floor((lam+1)/2)) , lam ]  (DOSSIER_ROUND3 Theorem P1)
Run:  uv run --no-project python round3_lab.py
"""
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FILES = {3: "b003002.txt", 4: "b003003.txt", 5: "b003004.txt", 6: "b003005.txt"}


def load(name):
    t = {0: 0}
    for line in (DATA / name).read_text(encoding="utf-8").split("\n"):
        line = line.strip()
        if line and not line.startswith("#"):
            n, a = line.split()[:2]
            t[int(n)] = int(a)
    return t


def main():
    out = {}
    for k, f in FILES.items():
        r = load(f)
        top = max(r)
        t1 = [(M, N) for M in range(1, top + 1) for N in range(1, top + 1)
              if (2 * M - 1) * N <= top and r[(2 * M - 1) * N] < r[M] * r[N]]
        t1_tight = sum(1 for M in range(2, top + 1) for N in range(2, top + 1)
                       if (2 * M - 1) * N <= top and r[(2 * M - 1) * N] == r[M] * r[N])
        t2 = [(N, M) for N in range(1, top + 1) for M in range(1, N + 1)
              if N + M + max(N, M) - 1 <= top and r[N + M + max(N, M) - 1] < r[N] + r[M]]
        t3 = {}
        for lam in range(2, 9):
            qs = [Fraction(r[lam * N], r[N]) for N in range(1, top // lam + 1) if r[N]]
            t3[lam] = {"min": float(min(qs)), "max": float(max(qs)),
                       "proven_lower": r[(lam + 1) // 2] if lam >= 3 else 1,
                       "proven_upper": lam}
        out[k] = {"N_max": top, "T1_violations": t1[:5], "T1_tight_cases": t1_tight,
                  "T2_violations": t2[:5], "T3": t3}
    (HERE / "round3_results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
