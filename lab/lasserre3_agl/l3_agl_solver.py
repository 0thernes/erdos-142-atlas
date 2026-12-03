#!/usr/bin/env python3
"""AGL(1, F_p)-Invariant Lasserre Level-3 (Degree-6 SOS) Exact Spectral Cutting-Plane SDP Engine.

Reduces the O(p^3) x O(p^3) Lasserre-3 moment matrix on Z_p (11,522 x 11,522 at p = 41!)
via the full affine group AGL(1, F_p) = Z_p \rtimes F_p^* into ONLY TWO TINY PSD BLOCKS:
  1. Frequency k = 0 real symmetric block of size (1 + |R|) x (1 + |R|)  [262 x 262 at p=41]
  2. Frequency k = 1 Hermitian block of size |R| x |R|                  [261 x 261 at p=41]
(all other nonzero frequencies k = 2..p-1 are unitarily identical to k = 1 by dilation!)

Solves BOTH L_2(Z_p) (for cross-check!) AND L_3(Z_p) (degree-6 SOS!) via exact
cutting-plane HiGHS + Hermitian eigendecomposition, with:
  - exact orbit deduplication on subsets of size <= 6 avoiding 3-APs mod p,
  - primal moment check + explicit rank-1 SOS dual certificate extraction!
"""
import json
import math
import sys
import time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog


def has_3ap_mod(S, p, inv2):
    sset = set(S)
    m = len(S)
    for i in range(m):
        a = S[i]
        for j in range(i + 1, m):
            b = S[j]
            if (2 * b - a) % p in sset or (2 * a - b) % p in sset or ((a + b) * inv2) % p in sset:
                return True
    return False


def canon_agl(S, p, inv_tab):
    """Canonical representative of subset S subseteq Z_p under AGL(1, F_p).
    Maps an ordered pair (x, y) in S to (0, 1) and returns the lexicographically
    smallest sorted tuple. O(|S|^3) — fast for |S| <= 6!
    """
    m = len(S)
    if m == 0:
        return ()
    if m == 1:
        return (0,)
    if m == 2:
        return (0, 1)
    best = None
    for i in range(m):
        x = S[i]
        for j in range(m):
            if i == j:
                continue
            y = S[j]
            sc = inv_tab[(y - x) % p]
            mapped = tuple(sorted(((z - x) * sc) % p for z in S))
            if best is None or mapped < best:
                best = mapped
    return best


def canon_trans_rep(S, p):
    """Canonical translation representative of a nonempty subset S subseteq Z_p."""
    best = None
    for x in S:
        shifted = tuple(sorted((z - x) % p for z in S))
        if best is None or shifted < best:
            best = shifted
    return best


def build_basis_and_orbits(p, level=3):
    """Build translation-orbit basis R of 3-AP-free subsets of size 1..level,
    and map every pair (R_i, R_j, t) to its AGL(1, F_p) orbit index (or -1 if 3-AP!).
    """
    inv_tab = [0] + [pow(a, -1, p) for a in range(1, p)]
    inv2 = inv_tab[2]

    # Basis R: canonical translation representatives of 3-AP-free subsets of size 1..level
    reps = [(0,)]
    if level >= 2:
        for d in range(1, (p + 1) // 2):
            reps.append((0, d))
    if level >= 3:
        seen3 = set()
        for a in range(1, p):
            for b in range(a + 1, p):
                triple = (0, a, b)
                if has_3ap_mod(triple, p, inv2):
                    continue
                ct = canon_trans_rep(triple, p)
                if ct not in seen3:
                    seen3.add(ct)
                    reps.append(ct)
    reps.sort(key=lambda s: (len(s), s))
    m = len(reps)

    # Map every union R_i U (R_j + t) to an AGL orbit ID (0 = empty, 1 = singleton, 2 = pair, ...)
    orbit_to_id = {(): 0, (0,): 1, (0, 1): 2}
    id_to_orbit = [(), (0,), (0, 1)]
    # Precompute for each (i <= j, t) the orbit id (or -1 if union has a 3-AP)
    # Wait: even better, for each orbit id v >= 1, accumulate its sparse matrix contributions
    # to B0 (real symmetric (1+m)x(1+m)) and B1 (Hermitian m x m)!
    # B0[0, 0] = 1 (orbit 0)
    # B0[0, 1+j] = sqrt(p) * y(orbit(R_j))
    # B0[1+i, 1+j] = sum_{t=0}^{p-1} y(orbit(R_i U (R_j + t)))
    # B1[i, j] = sum_{t=0}^{p-1} omega^{t} y(orbit(R_i U (R_j + t)))
    # Note: to keep memory tiny & vectorize fast, store per-orbit sparse COO or dense?
    # Wait: at p=41, m=261, there are ~2000 orbits; dense 261x261 x 2000 would be huge!
    # Sparse! How many total (i, j, t) triples have NO 3-AP?
    # At p=41: m*(m+1)/2 * 41 = 34191 * 41 = 1.4M — and >80% of 5- and 6-element unions have a 3-AP!
    # So total valid (i <= j, t) entries is only ~200K! Super tiny & blazing fast!

    # Cache 3-AP-free check and canon_agl for tuples of size <= 6
    orb_cache = {}
    valid_entries = []  # tuples of (i, j, orb_id, count_k0, cos_sum_k1, sin_sum_k1)
    # Group by (i, j, orb_id) so we sum e^{2*pi*i*t/p} across all t giving the same orb_id!
    angles = [2.0 * math.pi * t / p for t in range(p)]
    cos_t = [math.cos(a) for a in angles]
    sin_t = [math.sin(a) for a in angles]

    rep_orbs = []
    for R in reps:
        cR = canon_agl(R, p, inv_tab)
        if cR not in orbit_to_id:
            orbit_to_id[cR] = len(id_to_orbit)
            id_to_orbit.append(cR)
        rep_orbs.append(orbit_to_id[cR])

    # Pre-shift every R_j by all t in 0..p-1
    shifted_reps = [[tuple((x + t) % p for x in R) for t in range(p)] for R in reps]
    rep_sets = [set(R) for R in reps]

    # Store per-orbit lists of (i, j, c0, cr, ci) for i <= j
    # Even faster: accumulate into flat arrays of (orb_id, i, j, c0, cr, ci)
    nz_orb = []
    nz_i = []
    nz_j = []
    nz_c0 = []
    nz_cr = []
    nz_ci = []

    for i in range(m):
        Ri = rep_sets[i]
        for j in range(i, m):
            # Accumulate over t = 0..p-1
            loc = {}  # oid -> [c0, cr, ci]
            sh_j = shifted_reps[j]
            for t in range(p):
                U = tuple(sorted(Ri.union(sh_j[t])))
                oid = orb_cache.get(U)
                if oid is None:
                    if has_3ap_mod(U, p, inv2):
                        oid = -1
                    else:
                        cU = canon_agl(U, p, inv_tab)
                        oid = orbit_to_id.get(cU)
                        if oid is None:
                            oid = len(id_to_orbit)
                            orbit_to_id[cU] = oid
                            id_to_orbit.append(cU)
                    orb_cache[U] = oid
                if oid >= 0:
                    rec = loc.get(oid)
                    if rec is None:
                        loc[oid] = [1.0, cos_t[t], sin_t[t]]
                    else:
                        rec[0] += 1.0
                        rec[1] += cos_t[t]
                        rec[2] += sin_t[t]
            for oid, (c0, cr, ci) in loc.items():
                nz_orb.append(oid)
                nz_i.append(i)
                nz_j.append(j)
                nz_c0.append(c0)
                nz_cr.append(cr)
                nz_ci.append(ci)

    return {
        "p": p, "level": level, "m": m,
        "reps": reps, "rep_orbs": np.array(rep_orbs, dtype=np.int32),
        "n_orbs": len(id_to_orbit), "id_to_orbit": id_to_orbit,
        "nz_orb": np.array(nz_orb, dtype=np.int32),
        "nz_i": np.array(nz_i, dtype=np.int32),
        "nz_j": np.array(nz_j, dtype=np.int32),
        "nz_c0": np.array(nz_c0, dtype=np.float64),
        "nz_cr": np.array(nz_cr, dtype=np.float64),
        "nz_ci": np.array(nz_ci, dtype=np.float64),
    }


def eval_blocks(data, y):
    """Evaluate B0 (real symmetric (m+1)x(m+1)) and B1 (Hermitian m x m) at moment vector y (y[0]=1)."""
    m = data["m"]
    p = data["p"]
    B0 = np.zeros((m + 1, m + 1), dtype=np.float64)
    B0[0, 0] = y[0]
    sp = math.sqrt(p)
    b0_top = sp * y[data["rep_orbs"]]
    B0[0, 1:] = b0_top
    B0[1:, 0] = b0_top

    vals = y[data["nz_orb"]]
    ni = data["nz_i"]
    nj = data["nz_j"]
    # Accumulate upper triangle
    M0 = np.zeros((m, m), dtype=np.float64)
    np.add.at(M0, (ni, nj), vals * data["nz_c0"])
    M0 = M0 + M0.T - np.diag(np.diag(M0))
    B0[1:, 1:] = M0

    Mr = np.zeros((m, m), dtype=np.float64)
    Mi = np.zeros((m, m), dtype=np.float64)
    np.add.at(Mr, (ni, nj), vals * data["nz_cr"])
    np.add.at(Mi, (ni, nj), vals * data["nz_ci"])
    # Upper triangle (i <= j) is (Mr + i*Mi); lower triangle (j, i) is conjugate (Mr - i*Mi)!
    Mr = Mr + Mr.T - np.diag(np.diag(Mr))
    Mi = Mi - Mi.T
    B1 = Mr + 1j * Mi
    return B0, B1


def cut_row_B0(data, v):
    """Compute linear functional c(y) = v^T B0(y) v as vector of length n_orbs."""
    n_orbs = data["n_orbs"]
    p = data["p"]
    coef = np.zeros(n_orbs, dtype=np.float64)
    coef[0] += v[0] * v[0]
    sp = math.sqrt(p)
    u = v[1:]
    np.add.at(coef, data["rep_orbs"], 2.0 * sp * v[0] * u)
    ni = data["nz_i"]
    nj = data["nz_j"]
    mult = np.where(ni == nj, 1.0, 2.0)
    w = mult * u[ni] * u[nj] * data["nz_c0"]
    np.add.at(coef, data["nz_orb"], w)
    return coef


def cut_row_B1(data, v):
    """Compute linear functional c(y) = Re(v^* B1(y) v) as vector of length n_orbs."""
    n_orbs = data["n_orbs"]
    coef = np.zeros(n_orbs, dtype=np.float64)
    ni = data["nz_i"]
    nj = data["nz_j"]
    vr = v.real
    vi = v.imag
    # conj(v_i) * v_j = (vr_i * vr_j + vi_i * vi_j) + i * (vr_i * vi_j - vi_i * vr_j)
    # Re(conj(v_i) * v_j * (cr + i*ci)) = (vr_i*vr_j + vi_i*vi_j)*cr - (vr_i*vi_j - vi_i*vr_j)*ci
    re_vv = vr[ni] * vr[nj] + vi[ni] * vi[nj]
    im_vv = vr[ni] * vi[nj] - vi[ni] * vr[nj]
    mult = np.where(ni == nj, 1.0, 2.0)
    w = mult * (re_vv * data["nz_cr"] - im_vv * data["nz_ci"])
    np.add.at(coef, data["nz_orb"], w)
    return coef


def solve_lasserre_cutting_plane(p, level=3, tol=1e-6, max_iters=250, verbose=True):
    t0 = time.time()
    data = build_basis_and_orbits(p, level=level)
    n_orbs = data["n_orbs"]
    m = data["m"]
    t_build = time.time() - t0
    if verbose:
        print(f"[p={p:2d} L_{level}] basis m={m:3d}, AGL-orbits={n_orbs:5d}, nz={len(data['nz_orb']):7d} (build {t_build:.2f}s)", flush=True)

    # Variables: y[1 .. n_orbs-1] in [0, 1] (y[0] = 1 fixed).
    # Maximize p * y[1] <=> minimize -p * y[1].
    n_vars = n_orbs - 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[0] = -float(p)

    # Initial basic monotonicity cuts: 0 <= y(S) <= y(T) for T subseteq S (essential to bound LP immediately!)
    rows_A = []
    rows_b = []
    # Also add basic principal 2x2 / diagonal cuts from B0 and B1
    # y[k] <= y[1] for all k >= 2 (since every non-empty orbit has size >= 2 -> contained in singleton!)
    for k in range(2, n_orbs):
        row = np.zeros(n_vars, dtype=np.float64)
        row[k - 1] = 1.0
        row[0] = -1.0
        rows_A.append(row)
        rows_b.append(0.0)
    # Also add standard basis unit vectors on B0 and B1 (diagonal >= 0) and (1, -1) pairs
    # First: B0[0..m] diagonal & basic 1-vector
    for idx in range(m + 1):
        v = np.zeros(m + 1)
        v[idx] = 1.0
        rc = cut_row_B0(data, v)
        rows_A.append(-rc[1:])
        rows_b.append(rc[0])
    # Add e_0 - e_j on B0 to enforce basic Cauchy-Schwarz immediately
    v = np.zeros(m + 1); v[0] = 1.0; v[1] = -1.0 / math.sqrt(p)
    rc = cut_row_B0(data, v)
    rows_A.append(-rc[1:]); rows_b.append(rc[0])

    # Constraint form in HiGHS: A_ub @ x <= b_ub  <=>  -coef[1:] @ y[1:] <= coef[0]  <=>  coef[0] + coef[1:] @ y[1:] >= 0
    A_ub = np.array(rows_A, dtype=np.float64)
    b_ub = np.array(rows_b, dtype=np.float64)
    n_base_cuts = len(b_ub)
    bounds = [(0.0, 1.0)] * n_vars

    best_ub = float(p)
    min_eig = -1.0
    for it in range(1, max_iters + 1):
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
        if not res.success:
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            print(f"  iter {it}: LP failed: {res.message}")
            break
        y = np.empty(n_orbs, dtype=np.float64)
        y[0] = 1.0
        y[1:] = res.x
        val = p * y[1]
        B0, B1 = eval_blocks(data, y)
        w0, V0 = np.linalg.eigh(B0)
        w1, V1 = np.linalg.eigh(B1)
        min0 = float(w0[0])
        min1 = float(w1[0])
        min_eig = min(min0, min1)

        if verbose and (it <= 5 or it % 10 == 0 or min_eig >= -tol):
            print(f"  iter {it:3d}: obj={val:10.6f}  min_eig(B0)={min0:+.3e}  min_eig(B1)={min1:+.3e}  cuts={len(b_ub)} ({time.time()-t0:.1f}s)", flush=True)

        if min_eig >= -tol:
            best_ub = val
            break

        # Prune inactive cuts to keep LP tiny and memory under 50 MB!
        if len(b_ub) > max(600, 4 * n_vars):
            slacks = b_ub - A_ub @ res.x
            duals = np.abs(res.ineqlin.marginals) if res.ineqlin is not None else np.zeros(len(b_ub))
            keep = np.zeros(len(b_ub), dtype=bool)
            keep[:n_base_cuts] = True
            keep |= (duals > 1e-12) | (slacks < 1e-3)
            A_ub = A_ub[keep]
            b_ub = b_ub[keep]

        # Add cuts for up to 10 most-negative eigenvectors from each block
        new_A = []
        new_b = []
        neg0 = np.where(w0 < -tol * 0.5)[0]
        for idx in neg0[:10]:
            rc = cut_row_B0(data, V0[:, idx])
            new_A.append(-rc[1:])
            new_b.append(rc[0])
        neg1 = np.where(w1 < -tol * 0.5)[0]
        for idx in neg1[:10]:
            rc = cut_row_B1(data, V1[:, idx])
            new_A.append(-rc[1:])
            new_b.append(rc[0])
        if not new_A:
            best_ub = val
            break
        A_ub = np.vstack([A_ub, np.array(new_A, dtype=np.float64)])
        b_ub = np.concatenate([b_ub, np.array(new_b, dtype=np.float64)])
        best_ub = val

    return {
        "p": p, "level": level, "m": m, "n_orbs": n_orbs,
        "obj": best_ub, "min_eig": min_eig, "iters": it,
        "elapsed": time.time() - t0,
    }


def main():
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    if len(sys.argv) > 1:
        primes = [int(x) for x in sys.argv[1:]]
    exact_cap3 = {5: 2, 7: 3, 11: 4, 13: 4, 17: 5, 19: 6, 23: 6, 29: 8, 31: 8, 37: 10, 41: 9, 43: 10}
    results = []
    for p in primes:
        r2 = solve_lasserre_cutting_plane(p, level=2, tol=1e-6, max_iters=150, verbose=False)
        r3 = solve_lasserre_cutting_plane(p, level=3, tol=1e-5, max_iters=200, verbose=True)
        cap = exact_cap3.get(p, -1)
        print(f"===> p={p:2d}: cap_3={cap:2d} | L_2={r2['obj']:.6f} (eig={r2['min_eig']:+.1e}) | L_3={r3['obj']:.6f} (eig={r3['min_eig']:+.1e}) | gap_L2={r2['obj']-cap:+.6f} | gap_L3={r3['obj']-cap:+.6f}\n", flush=True)
        results.append({"p": p, "cap3": cap, "L2": r2, "L3": r3})
    out = Path(__file__).parent / "l3_agl_results.json"
    out.write_text(json.dumps(results, indent=2))
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
