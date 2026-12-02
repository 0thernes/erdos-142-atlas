"""Generate and cross-check compact exact integer Lasserre-2 Gram certificates for Lean 4.

Uses deterministic over-relaxed trace-regularized ADMM (pure NumPy) to find low-rank
dual PSD Gram matrices for small N (e.g. N = 8, N = 10), rounds to exact integer factors,
verifies exact agreement between the `check.py` support-union loop and the closed-form
triangular support coefficients (`coeff0`..`coeff4`) used in `lean/Lasserre2Cert.lean`,
and prints Lean-ready balanced binary tree literals.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys
import numpy as np


def build_l2(n: int):
    rows = [()] + [(i,) for i in range(n)] + list(combinations(range(n), 2))
    dim = len(rows)
    supp_to_pairs = {}
    for i in range(dim):
        for j in range(i, dim):
            s = tuple(sorted(set(rows[i]) | set(rows[j])))
            if len(s) >= 3 and any(x + z == 2 * y for x, y, z in combinations(s, 3)):
                continue
            supp_to_pairs.setdefault(s, []).append((i, j))
    supp_ids = np.full((dim, dim), -1, dtype=np.int32)
    targets = []
    counts = []
    sid = 0
    for s, pairs in supp_to_pairs.items():
        if len(s) == 0:
            continue
        cnt = 0
        for i, j in pairs:
            supp_ids[i, j] = sid
            supp_ids[j, i] = sid
            cnt += 1 if i == j else 2
        targets.append(-1.0 if len(s) == 1 else 0.0)
        counts.append(cnt)
        sid += 1
    return rows, dim, supp_ids, np.array(targets), np.array(counts, dtype=np.float64), sid


def solve_l2_admm(n: int, max_iters: int = 18000, rho: float = 1.0,
                  trace_eps: float = 1e-4, alpha: float = 1.7, tol: float = 1e-9):
    rows, dim, supp_ids, targets, counts, sid = build_l2(n)
    flat_sids = supp_ids.ravel()
    valid_mask = flat_sids >= 0
    valid_sids = flat_sids[valid_mask]
    X = np.eye(dim)
    U = np.zeros((dim, dim))
    eye = np.eye(dim)
    for it in range(1, max_iters + 1):
        Z = X - U
        Z[0, 0] -= 1.0 / rho
        if trace_eps > 0.0:
            Z -= (trace_eps / rho) * eye
        cur = np.bincount(valid_sids, weights=Z.ravel()[valid_mask], minlength=sid)
        delta = (targets - cur) / counts
        Z.ravel()[valid_mask] += delta[valid_sids]
        Z_hat = alpha * Z + (1.0 - alpha) * X
        M = 0.5 * (Z_hat + U + (Z_hat + U).T)
        eigvals, eigvecs = np.linalg.eigh(M)
        pos = eigvals > 0.0
        X = (eigvecs[:, pos] * eigvals[pos]) @ eigvecs[:, pos].T
        U = U + Z_hat - X
        if it % 2000 == 0 or it == max_iters:
            curX = np.bincount(valid_sids, weights=X.ravel()[valid_mask], minlength=sid)
            res = float(np.sum(np.abs(curX - targets)))
            if res < tol:
                break
    return rows, X


def check_py_exact(n: int, factors_by_row: dict, scale: int):
    """Exact replica of lab/astra_lasserre2/check.py."""
    rows = [()] + [(i,) for i in range(n)] + list(combinations(range(n), 2))
    coefficients = {}
    for i, left in enumerate(rows):
        for j in range(i, len(rows)):
            support = tuple(sorted(set(left) | set(rows[j])))
            if len(support) >= 3 and any(x + z == 2 * y for x, y, z in combinations(support, 3)):
                continue
            g = sum(x * y for x, y in zip(factors_by_row[left], factors_by_row[rows[j]]))
            coefficients[support] = coefficients.get(support, 0) + (g if i == j else 2 * g)
    denom = scale * scale
    const = coefficients.pop(())
    for i in range(n):
        coefficients[(i,)] = coefficients.get((i,), 0) + denom
    res = sum(abs(v) for v in coefficients.values())
    return const, res, denom, Fraction(const + res, denom)


def check_triangular_exact(n: int, factors_by_row: dict, scale: int):
    """Exact replica of lean/Lasserre2Cert.lean's coeff0..coeff4 triangular checker."""
    def gram(r1, r2):
        return sum(x * y for x, y in zip(factors_by_row[r1], factors_by_row[r2]))

    denom = scale * scale
    c0 = gram((), ())
    res = 0
    for a in range(n):
        c1 = 2 * gram((), (a,)) + gram((a,), (a,))
        res += abs(c1 + denom)
    for b in range(n):
        for a in range(b):
            c2 = (2 * gram((), (a, b)) + 2 * gram((a,), (b,))
                  + 2 * gram((a,), (a, b)) + 2 * gram((b,), (a, b))
                  + gram((a, b), (a, b)))
            res += abs(c2)
    for c in range(n):
        for b in range(c):
            for a in range(b):
                if a + c == 2 * b:
                    continue
                c3 = 2 * (gram((a,), (b, c)) + gram((b,), (a, c)) + gram((c,), (a, b))
                          + gram((a, b), (a, c)) + gram((a, b), (b, c)) + gram((a, c), (b, c)))
                res += abs(c3)
    for d in range(n):
        for c in range(d):
            for b in range(c):
                for a in range(b):
                    if a + c == 2 * b or a + d == 2 * b or a + d == 2 * c or b + d == 2 * c:
                        continue
                    c4 = 2 * (gram((a, b), (c, d)) + gram((a, c), (b, d)) + gram((a, d), (b, c)))
                    res += abs(c4)
    return c0, res, denom, Fraction(c0 + res, denom)


def row_idx_triangular(n: int, row: tuple) -> int:
    if len(row) == 0:
        return 0
    if len(row) == 1:
        return 1 + row[0]
    a, b = row
    return 1 + n + (b * (b - 1)) // 2 + a


def build_bintree_lean(items: list[list[int]]) -> str:
    """Format a list of integer rows as a balanced BinTree literal in Lean."""
    def rec(lo: int, hi: int) -> str:
        if lo + 1 == hi:
            row_str = "[" + ", ".join(str(x) for x in items[lo]) + "]"
            return f"(.leaf {row_str})"
        mid = (lo + hi) // 2
        return f"(.node {mid - lo} {rec(lo, mid)} {rec(mid, hi)})"
    return rec(0, len(items))


def generate_cert(n: int, scale: int, eig_cut: float, max_iters: int, trace_eps: float):
    rows, X = solve_l2_admm(n, max_iters=max_iters, trace_eps=trace_eps)
    eigvals, eigvecs = np.linalg.eigh(X)
    pos = eigvals > eig_cut
    F_float = eigvecs[:, pos] * np.sqrt(eigvals[pos])
    F_int = np.rint(F_float * scale).astype(int)
    factors_by_row = {row: [int(x) for x in F_int[i]] for i, row in enumerate(rows)}

    c0_a, res_a, den_a, ub_a = check_py_exact(n, factors_by_row, scale)
    c0_b, res_b, den_b, ub_b = check_triangular_exact(n, factors_by_row, scale)
    assert (c0_a, res_a, den_a, ub_a) == (c0_b, res_b, den_b, ub_b), (
        f"Mismatch: check.py={(c0_a, res_a, den_a)} vs triangular={(c0_b, res_b, den_b)}"
    )

    dim = len(rows)
    tri_rows = [None] * dim
    for row, vec in factors_by_row.items():
        idx = row_idx_triangular(n, row)
        assert tri_rows[idx] is None
        tri_rows[idx] = vec
    assert all(v is not None for v in tri_rows)
    return {
        "n": n,
        "dim": dim,
        "cols": int(np.sum(pos)),
        "scale": scale,
        "const": c0_a,
        "residual": res_a,
        "denom": den_a,
        "upper": ub_a,
        "tri_rows": tri_rows,
        "lex_factors": [[int(x) for x in row] for row in F_int],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", action="store_true",
                        help="Print Lean BinTree definitions for N=8 and N=10.")
    parser.add_argument("--save-json-dir", type=Path, default=None,
                        help="Optional directory to save check.py-compatible JSONs for cross-checking.")
    args = parser.parse_args()

    configs = [
        (8, 10000, 1e-3, 15000, 1e-4),
        (10, 10000, 1e-3, 15000, 1e-4),
    ]
    for n, scale, cut, iters, teps in configs:
        cert = generate_cert(n, scale, cut, iters, teps)
        ub = cert["upper"]
        print(
            f"N={n} dim={cert['dim']} cols={cert['cols']} scale={scale} "
            f"const={cert['const']} residual={cert['residual']} denom={cert['denom']} "
            f"upper={ub} ({float(ub):.8f})",
            file=sys.stderr if args.emit_lean else sys.stdout,
        )
        if args.save_json_dir is not None:
            out_path = args.save_json_dir / f"block{n}.json"
            out_path.write_text(
                json.dumps({"n": n, "scale": scale, "factors": cert["lex_factors"]},
                           separators=(",", ":")) + "\n",
                encoding="ascii",
            )
        if args.emit_lean:
            print(f"-- N={n}: upper = {ub.numerator}/{ub.denominator} ({float(ub):.8f})")
            print(f"private def certTree_{n} : BinTree (List Int) :=")
            print(f"  {build_bintree_lean(cert['tri_rows'])}\n")


if __name__ == "__main__":
    main()
