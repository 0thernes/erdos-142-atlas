"""Exact prefix sequences R_{k,D}(n) and r_k-only sandwich bounds for delta_k(D).

Run with  py -3.12 -I sandwich_and_prefix.py ...  (it reads downloaded OEIS
b-files; -I keeps the data directory off sys.path; this script's own folder is
added explicitly so that independent_density.py can be imported).

For every Codex certificate (k, D, p/q, C):
  * R_{k,D}(n) = max ones in an n-letter word with no k-AP of step <= D, computed
    by max-plus dynamic programming over the independently built window graph,
    started from the all-zero history, until the max-normalised state vector
    repeats (G_t = G_s + c  =>  rigorous eventual periodicity).
  * checks R_{k,D}(n) == r_k(n) (OEIS) for every n <= L = (k-1)D+1,
  * the exact optimal additive constant C* = sup_n (q R(n) - p n) versus the
    Codex constant C = max h - h(zero) (validity requires C* <= C),
  * the Raff-Zeilberger quasi-linear form R(n+P) = R(n) + (p/q)P: minimal period
    and transient,
  * r_k-only sandwich bounds (see audit section 7):
        U1 = r(L)/L,  U2 = min_{n<=L} r(n)/n                       (Fekete)
        Lpad = max_m r(m)/(m+D)                                      (padding)
        Lcyc = max_{N<=D} r(N)/max(2N-1, D+1)                        (cyclic embedding)
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np  # noqa: E402

from independent_density import build  # noqa: E402

NEG = -(10 ** 9)


def load_bfile(path):
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0].lstrip("-").isdigit():
            out[int(parts[0])] = int(parts[1])
    out.setdefault(0, 0)
    return out


def prefix_sequence(k, D, max_steps=200000):
    verts, index, succ0, succ1 = build(k, D)
    n = len(verts)
    W = (k - 1) * D
    top = W - 1
    # predecessors: u -> v with bit b ; bit of v is its newest position
    pred = np.full((n, 2), n, dtype=np.int64)  # n = sentinel slot
    cnt = np.zeros(n, dtype=np.int64)
    for u in range(n):
        for v in (succ0[u], succ1[u]):
            if v >= 0:
                pred[v, cnt[v]] = u
                cnt[v] += 1
    w = np.array([(s >> top) & 1 for s in verts], dtype=np.int64)
    G = np.full(n + 1, NEG, dtype=np.int64)
    G[index[0]] = 0
    R = [0]
    seen = {}
    step = 0
    while True:
        Gv = G[:n]
        mx = int(Gv.max())
        norm = np.where(Gv > NEG // 2, Gv - mx, NEG).astype(np.int64)
        key = norm.tobytes()
        if key in seen:
            return R, seen[key], step
        seen[key] = step
        if step >= max_steps:
            raise RuntimeError("no repeat")
        newG = np.maximum(G[pred[:, 0]], G[pred[:, 1]]) + w
        newG = np.where(newG > NEG // 2, newG, NEG)
        G = np.concatenate([newG, np.array([NEG], dtype=np.int64)])
        step += 1
        R.append(int(newG.max()))


def minimal_quasi_period(R, s, t, p, q):
    """Smallest P with R(n+P) = R(n) + P*p/q for all n >= n0, using the proven
    repeat (period t-s from s on); returns (P, minimal n0)."""
    per = t - s
    # extend R by the proven periodicity to have plenty of terms
    c = R[t] - R[s]
    ext = list(R)
    while len(ext) < t + 4 * per + 10:
        nidx = len(ext)
        ext.append(ext[nidx - per] + c)
    for P in range(1, per + 1):
        if per % P or (P * p) % q:
            continue
        inc = P * p // q
        # find minimal n0 such that ext[n+P]-ext[n]==inc for all n0 <= n < len-P
        bad = [n for n in range(len(ext) - P) if ext[n + P] - ext[n] != inc]
        n0 = (max(bad) + 1) if bad else 0
        if n0 <= s + per:  # property holds on a full proven period beyond s
            return P, n0
    return per, s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--codex", type=Path, required=True)
    ap.add_argument("--oeis", type=Path, required=True, help="folder with b003002.txt etc.")
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    rk = {3: load_bfile(args.oeis / "b003002.txt"),
          4: load_bfile(args.oeis / "b003003.txt"),
          5: load_bfile(args.oeis / "b003004.txt")}
    certs = json.loads(args.codex.read_text(encoding="utf-8"))
    rows = []
    for c in certs:
        k, D = c["k"], c["cutoff"]
        delta = Fraction(c["density"])
        p, q = delta.numerator, delta.denominator
        C = c["prefix_excess_numerator"]
        r = rk[k]
        L = (k - 1) * D + 1
        R, s, t = prefix_sequence(k, D)
        cshift = R[t] - R[s]
        rate = Fraction(cshift, t - s)
        Cstar = max(q * R[n] - p * n for n in range(len(R)))
        argC = [n for n in range(len(R)) if q * R[n] - p * n == Cstar]
        P, n0 = minimal_quasi_period(R, s, t, p, q)
        agree_L = all(R[n] == r[n] for n in range(1, L + 1))
        U1 = Fraction(r[L], L)
        U2, argU2 = min((Fraction(r[n], n), n) for n in range(1, L + 1))
        Nmax = max(r)
        Lpad, argpad = max((Fraction(r[m], m + D), m) for m in range(1, Nmax + 1))
        cyc = [(Fraction(r[N], max(2 * N - 1, D + 1)), N) for N in range(1, D + 1)]
        Lcyc, argcyc = max(cyc) if cyc else (Fraction(0), None)
        Lbest = max(Lpad, Lcyc)
        row = {
            "k": k, "D": D, "L": L, "delta": str(delta),
            "repeat_s": s, "repeat_t": t, "rate_from_prefix_dp": str(rate),
            "rate_matches_delta": rate == delta,
            "R_equals_OEIS_r_for_all_n_le_L": agree_L,
            "R_first_terms": R[: min(len(R), L + 25)],
            "C_codex": C, "C_star_exact_optimal": Cstar, "C_star_attained_at_n": argC[:5],
            "codex_constant_valid": Cstar <= C,
            "quasi_period": P, "quasi_transient_n0": n0,
            "U1_r(L)/L": str(U1), "U2_min_r(n)/n_n<=L": str(U2), "U2_at_n": argU2,
            "Lpad_max_r(m)/(m+D)": str(Lpad), "Lpad_at_m": argpad,
            "Lcyc_max_r(N)/max(2N-1,D+1)": str(Lcyc), "Lcyc_at_N": argcyc,
            "sandwich_holds": Lbest <= delta <= U2 <= U1,
            "U2_is_exact": U2 == delta, "Lbest_is_exact": Lbest == delta,
            "U2_strictly_better_than_U1": U2 < U1,
            "Lcyc_strictly_better_than_Lpad": Lcyc > Lpad,
            "ratio_U2_over_Lbest": str(U2 / Lbest),
        }
        rows.append(row)
        print(json.dumps({kk: row[kk] for kk in row if kk != "R_first_terms"}), flush=True)
    # transfer inequalities r_k(N)/N vs delta (consequences of the sandwich)
    dens = {(c["k"], c["cutoff"]): Fraction(c["density"]) for c in certs}
    transfer = []
    for (k, D), d in sorted(dens.items()):
        r = rk[k]
        for N in range(2, (k - 1) * D + 2):
            Dn = -(-(N - 1) // (k - 1))  # ceil((N-1)/(k-1))
            if Dn != D:
                continue
            lo, hi = d, (1 + Fraction(D, N)) * d
            val = Fraction(r[N], N)
            transfer.append({"k": k, "N": N, "D_N": D, "lower_ok": lo <= val,
                             "upper_ok": val <= hi})
    out = {"rows": rows,
           "transfer_checks": len(transfer),
           "transfer_all_ok": all(t["lower_ok"] and t["upper_ok"] for t in transfer)}
    args.out.write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    print("transfer checks:", len(transfer), "all ok:", out["transfer_all_ok"])


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    main()
