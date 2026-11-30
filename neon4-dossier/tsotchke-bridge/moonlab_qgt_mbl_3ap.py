#!/usr/bin/env python3
"""TS-4: Tsotchke Moonlab / QGTL / MBL Quantum Spin-Glass Probe of the 3-AP Hypergraph H_3(N).

Directly tests and quantifies three Tsotchke quantum-physics observables on Erdős #142's exact
3-AP hypergraph Hamiltonian H_3AP(N, lam) = -sum_i n_i + lam * sum_{3-AP (a,b,c)} n_a n_b n_c:
  1. Half-chain Von Neumann entanglement entropy S_vN(N/2) and exact Schmidt rank chi(N/2) of the
     uniform extremizer ground-state superposition |Psi_ext(N)> = |E_3(N)|^{-1/2} sum_{A in E_3(N)} |A>
     for N = 3..28 (auditing Google AI L3194-3195's fabricated "volume-law / MPS impossibility" claim!).
  2. Moonlab QGTL Fubini-Study fidelity susceptibility g_ss(s) = <d_s psi|(1 - |psi><psi|)|d_s psi>
     (matching mirrors/moonlab/src/algorithms/quantum_geometry/qgt.h) and exact adiabatic spectral gap
     Delta(s) = E_1(s) - E_0(s) along H(s) = -(1-s) sum X_i + s H_3AP(N, lam) for N = 3..12.
  3. Moonlab MBL consecutive level-spacing ratio <r> (Pal-Huse 2010; matching mirrors/moonlab/
     src/algorithms/mbl/mbl.h: Poisson 0.3863 vs GOE 0.5307) in the parity/reflection-resolved middle
     spectrum of H(s = 0.5) for N = 6..11 (testing whether the deterministic 3-AP spin glass is
     ergodic/GOE or MBL/Poisson!).
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import numpy as np
from scipy.sparse import diags, csr_matrix
from scipy.sparse.linalg import eigsh

OUT_DIR = Path(__file__).resolve().parent / "results"


def all_extremizers(n: int) -> tuple[int, list[int]]:
    """Exact branch-and-bound enumeration of ALL maximum 3-AP-free subsets of {0..n-1}."""
    pair_block = [[0] * n for _ in range(n)]
    for d in range(1, (n + 1) // 2):
        for a in range(n - 2 * d):
            b, c = a + d, a + 2 * d
            pair_block[a][b] |= 1 << c
            pair_block[b][a] |= 1 << c
            pair_block[a][c] |= 1 << b
            pair_block[c][a] |= 1 << b
            pair_block[b][c] |= 1 << a
            pair_block[c][b] |= 1 << a

    best_sz = [0]
    best_sets: list[int] = []
    chosen_list: list[int] = []

    def dfs(avail: int, chosen: int, sz: int):
        rem = avail.bit_count()
        if sz + rem < best_sz[0]:
            return
        if avail == 0:
            if sz > best_sz[0]:
                best_sz[0] = sz
                best_sets.clear()
                best_sets.append(chosen)
            elif sz == best_sz[0]:
                best_sets.append(chosen)
            return
        lsb = avail & -avail
        x = lsb.bit_length() - 1
        rest = avail ^ lsb
        # Branch 1: include x
        forb = 0
        for y in chosen_list:
            forb |= pair_block[x][y]
        chosen_list.append(x)
        dfs(rest & ~forb, chosen | lsb, sz + 1)
        chosen_list.pop()
        # Branch 2: exclude x
        dfs(rest, chosen, sz)

    dfs((1 << n) - 1, 0, 0)
    return best_sz[0], best_sets


def extremizer_entanglement(n: int) -> dict:
    r3, sets = all_extremizers(n)
    half = n // 2
    left_mask = (1 << half) - 1
    left_ids: dict[int, int] = {}
    right_ids: dict[int, int] = {}
    coords = []
    for m in sets:
        l = m & left_mask
        r = m >> half
        if l not in left_ids:
            left_ids[l] = len(left_ids)
        if r not in right_ids:
            right_ids[r] = len(right_ids)
        coords.append((left_ids[l], right_ids[r]))

    M = np.zeros((len(left_ids), len(right_ids)), dtype=np.float64)
    amp = 1.0 / math.sqrt(len(sets))
    for i, j in coords:
        M[i, j] += amp
    svals = np.linalg.svd(M, compute_uv=False)
    probs = svals[svals > 1e-12] ** 2
    s_vn_bits = float(-np.sum(probs * np.log2(probs)))
    s_max_page = float(half)  # max possible bits across half cut = floor(N/2)
    return {
        "N": n,
        "r3": r3,
        "deg": len(sets),
        "log2_deg": round(math.log2(len(sets)), 6),
        "schmidt_rank": int(len(probs)),
        "S_vN_bits": round(s_vn_bits, 6),
        "S_over_halfN": round(s_vn_bits / half, 6) if half > 0 else 0.0,
        "S_over_log2_deg": round(s_vn_bits / math.log2(len(sets)), 6) if len(sets) > 1 else 0.0,
    }


def build_h3ap_diag(n: int, lam: float = 3.0) -> np.ndarray:
    dim = 1 << n
    states = np.arange(dim, dtype=np.uint32)
    # Count ones (popcount)
    ones = np.zeros(dim, dtype=np.float64)
    for i in range(n):
        ones += (states >> i) & 1
    ap_pen = np.zeros(dim, dtype=np.float64)
    for d in range(1, (n + 1) // 2):
        for a in range(n - 2 * d):
            b, c = a + d, a + 2 * d
            ap_pen += ((states >> a) & 1) & ((states >> b) & 1) & ((states >> c) & 1)
    return -ones + lam * ap_pen


def build_transverse_x(n: int) -> csr_matrix:
    dim = 1 << n
    rows = []
    cols = []
    states = np.arange(dim, dtype=np.int32)
    for i in range(n):
        rows.append(states)
        cols.append(states ^ (1 << i))
    r_all = np.concatenate(rows)
    c_all = np.concatenate(cols)
    data = np.ones(len(r_all), dtype=np.float64)
    return csr_matrix((data, (r_all, c_all)), shape=(dim, dim))


def adiabatic_qgt_probe(n: int, lam: float = 3.0, n_grid: int = 41) -> dict:
    h_diag = build_h3ap_diag(n, lam)
    h_x = build_transverse_x(n)
    dim = 1 << n
    s_grid = np.linspace(0.05, 0.95, n_grid)
    ds = float(s_grid[1] - s_grid[0])

    min_gap = 1e9
    s_min_gap = 0.0
    max_g_ss = 0.0
    s_max_g = 0.0
    max_svn_adiab = 0.0
    s_max_svn = 0.0
    prev_psi = None

    half = n // 2
    dim_l = 1 << half
    dim_r = 1 << (n - half)

    for idx, s in enumerate(s_grid):
        H = -(1.0 - s) * h_x + diags(s * h_diag, 0, format="csr")
        if dim <= 64:
            vals, vecs = np.linalg.eigh(H.toarray())
            e0, e1 = float(vals[0]), float(vals[1])
            psi = vecs[:, 0]
        else:
            vals, vecs = eigsh(H, k=2, which="SA", tol=1e-10)
            order = np.argsort(vals)
            e0, e1 = float(vals[order[0]]), float(vals[order[1]])
            psi = vecs[:, order[0]]

        gap = e1 - e0
        if gap < min_gap:
            min_gap = gap
            s_min_gap = float(s)

        # Entanglement entropy of adiabatic ground state
        sv = np.linalg.svd(psi.reshape(dim_l, dim_r), compute_uv=False)
        pr = sv[sv > 1e-12] ** 2
        svn = float(-np.sum(pr * np.log2(pr)))
        if svn > max_svn_adiab:
            max_svn_adiab = svn
            s_max_svn = float(s)

        # Gauge-invariant Fubini-Study metric g_ss = 2 * (1 - |<psi(s)|psi(s+ds)>|) / ds^2
        if prev_psi is not None:
            ov = min(1.0, abs(float(np.dot(prev_psi, psi))))
            g_ss = 2.0 * (1.0 - ov) / (ds * ds)
            if g_ss > max_g_ss:
                max_g_ss = g_ss
                s_max_g = float(s - 0.5 * ds)
        prev_psi = psi

    return {
        "N": n,
        "dim": dim,
        "min_gap": round(min_gap, 6),
        "s_at_min_gap": round(s_min_gap, 4),
        "max_FubiniStudy_g_ss": round(max_g_ss, 4),
        "s_at_max_g_ss": round(s_max_g, 4),
        "max_adiabatic_S_vN_bits": round(max_svn_adiab, 6),
        "s_at_max_S_vN": round(s_max_svn, 4),
    }


def mbl_level_statistics(n: int, lam: float = 3.0, s: float = 0.5) -> dict:
    """Exact Pal-Huse consecutive level-spacing ratio <r> in the reflection-even sector of H(s)."""
    h_diag = build_h3ap_diag(n, lam)
    h_x = build_transverse_x(n)
    dim = 1 << n
    # Spatial reflection i <-> n-1-i commutes with H_3AP(N) and sum X_i!
    # Restrict to reflection-even subspace so trivial parity symmetry doesn't cause fake Poisson!
    rev_map = np.zeros(dim, dtype=np.int32)
    for st in range(dim):
        r = 0
        for i in range(n):
            if (st >> i) & 1:
                r |= 1 << (n - 1 - i)
        rev_map[st] = r

    basis = []
    for st in range(dim):
        r = int(rev_map[st])
        if st <= r:
            basis.append((st, r))
    m = len(basis)
    # Build reflection-even basis matrix V (dim x m)
    V = np.zeros((dim, m), dtype=np.float64)
    for col, (st, r) in enumerate(basis):
        if st == r:
            V[st, col] = 1.0
        else:
            V[st, col] = 1.0 / math.sqrt(2.0)
            V[r, col] = 1.0 / math.sqrt(2.0)

    H = (-(1.0 - s) * h_x + diags(s * h_diag, 0, format="csr")).toarray()
    H_even = V.T @ H @ V
    evals = np.linalg.eigvalsh(H_even)
    # Middle 60% of spectrum (avoid edge states)
    lo = int(0.2 * m)
    hi = int(0.8 * m)
    mid = evals[lo:hi]
    diffs = np.diff(mid)
    diffs = diffs[diffs > 1e-12]
    ratios = np.minimum(diffs[:-1], diffs[1:]) / np.maximum(diffs[:-1], diffs[1:])
    mean_r = float(np.mean(ratios))
    regime = "GOE/ergodic (~0.531)" if mean_r > 0.48 else ("Poisson/MBL (~0.386)" if mean_r < 0.43 else "intermediate")
    return {
        "N": n,
        "even_sector_dim": m,
        "n_spacings": int(len(ratios)),
        "mean_r": round(mean_r, 5),
        "regime": regime,
    }


def main():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("=== PART 1: Extremizer Ground-State Entanglement S_vN(N/2) (N=4..28) ===")
    ent_rows = []
    for n in range(4, 29):
        row = extremizer_entanglement(n)
        ent_rows.append(row)
        print(
            f"N={n:2d} | r3={row['r3']:2d} | deg={row['deg']:4d} | chi={row['schmidt_rank']:3d} | "
            f"S_vN={row['S_vN_bits']:.4f} bits | S/(N/2)={row['S_over_halfN']:.4f}"
        )

    print("\n=== PART 2: Adiabatic QGTL Fubini-Study Susceptibility & Spectral Gap (N=4..12) ===")
    qgt_rows = []
    for n in range(4, 13):
        row = adiabatic_qgt_probe(n)
        qgt_rows.append(row)
        print(
            f"N={n:2d} | dim={row['dim']:4d} | min_gap={row['min_gap']:.5f} @ s={row['s_at_min_gap']:.3f} | "
            f"max_g_ss={row['max_FubiniStudy_g_ss']:8.2f} @ s={row['s_at_max_g_ss']:.3f} | "
            f"max_S_vN={row['max_adiabatic_S_vN_bits']:.4f} bits"
        )

    print("\n=== PART 3: Moonlab MBL Level-Spacing Ratio <r> in Reflection-Even Sector (N=6..11) ===")
    mbl_rows = []
    for n in range(6, 12):
        row = mbl_level_statistics(n)
        mbl_rows.append(row)
        print(
            f"N={n:2d} | even_dim={row['even_sector_dim']:4d} | <r>={row['mean_r']:.5f} | {row['regime']}"
        )

    out = {
        "extremizer_entanglement": ent_rows,
        "adiabatic_qgt": qgt_rows,
        "mbl_level_statistics": mbl_rows,
    }
    out_path = OUT_DIR / "moonlab_qgt_mbl_3ap.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
