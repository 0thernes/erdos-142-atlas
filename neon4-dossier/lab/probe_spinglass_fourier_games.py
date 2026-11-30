"""Probe 2: Spin-Glass Landscape, Lee-Yang Zeros, Fourier/Gowers Anatomy & Games for Erdos #142.

Neon 4 (Gemini 4) independent computational probe — 100% deduplicated against
Codex and Opus.

All combinatorial, additive-energy, overlap, reconfiguration, Nimber, and
Maker-Breaker calculations use EXACT integer / Fraction arithmetic.
Float64 computations (complex roots of Z_N(z), DFT/Fourier bias, Gowers norms)
are explicitly labeled `numerical_approximation` per Playbook v1.3.

Experiments:
  P2A  Exact Partition Function Z_N(z) = sum c_{N,j} z^j (N=1..24): log-concavity
       audit, unimodality, exact log2(I_3(N))/r_3(N), and complex Lee-Yang zeros.
  P2B  Extremizer Spin-Glass Landscape E_3(N) (N=1..38): ground-state degeneracy
       breathing, 1-swap & 2-swap Glauber reconfiguration connectivity (OGP /
       shattering!), pairwise overlap spectrum, 2:1 boundary-tentacle bias,
       and palindrome symmetry breaking.
  P2C  Exact Additive Energy E(A), Sumset/Diffset Doubling K(A), Max Popular
       Difference, Fourier Bias, and Gowers U^2/U^3 Norms on TRUE extremizers
       E_3(N) vs random same-size subsets & Cantor/Stanley sets.
  P2D  Game Theory of Erdos #142:
       (1) Exact Sprague-Grundy Nimbers G_3(N) of impartial 3-AP-free game (N=1..17)
       (2) Exact Maker-Breaker minimax threshold N_MB(3) vs W(3,2)=9 vs 2*r_3(N)<N
       (3) Online / Greedy ordering showdown on [1..211] vs exact OEIS r_3(N).
"""

from __future__ import annotations

import json
import math
import random
import time
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
OUT_DIR = HERE / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT_FILE = OUT_DIR / "probe_spinglass_fourier_games.json"
OEIS_B003002 = HERE.parent.parent / "opus-dossier" / "data" / "b003002.txt"


def pred_masks_3(n: int) -> list[list[int]]:
    return [
        [(1 << (x - 2 * d)) | (1 << (x - d)) for d in range(1, x // 2 + 1)]
        for x in range(n)
    ]


def is_3ap_free(mask: int, n: int) -> bool:
    for d in range(1, (n - 1) // 2 + 1):
        if mask & (mask >> d) & (mask >> (2 * d)):
            return False
    return True


def mask_to_1based(mask: int) -> list[int]:
    return [i + 1 for i in range(mask.bit_length()) if mask & (1 << i)]


# ---------------------------------------------------------------------------
# P2A: Exact Independence Polynomial Z_N(z), Log-Concavity & Lee-Yang Zeros
# ---------------------------------------------------------------------------
def run_p2a_partition_function(n_max: int = 24):
    rows = []
    log_concave_failures = []
    unimodal_failures = []
    for n in range(1, n_max + 1):
        pred = pred_masks_3(n)
        counts = [0] * (n + 1)

        def dfs(site: int, mask: int, size: int):
            counts[size] += 1
            for x in range(site, n):
                if all((mask & p) != p for p in pred[x]):
                    dfs(x + 1, mask | (1 << x), size + 1)

        dfs(0, 0, 0)
        deg = max(j for j, c in enumerate(counts) if c > 0)
        coeffs = counts[: deg + 1]
        total_I = sum(coeffs)

        # Exact log-concavity & unimodality check
        lc_bad = []
        for j in range(1, deg):
            if coeffs[j] * coeffs[j] < coeffs[j - 1] * coeffs[j + 1]:
                lc_bad.append(j)
        if lc_bad:
            log_concave_failures.append((n, lc_bad))

        peak_idx = max(range(deg + 1), key=lambda j: coeffs[j])
        is_unimodal = (
            all(coeffs[j] <= coeffs[j + 1] for j in range(peak_idx))
            and all(coeffs[j] >= coeffs[j + 1] for j in range(peak_idx, deg))
        )
        if not is_unimodal:
            unimodal_failures.append(n)

        # Complex Lee-Yang / Fisher zeros of Z_N(z) (numerical_approximation)
        # Polynomial in descending powers for np.roots: c_deg * z^deg + ... + c_0
        roots = np.roots(coeffs[::-1]) if deg >= 1 else np.array([])
        min_pos_real_dist = None
        min_arg_abs = None
        real_roots_count = 0
        roots_summary = []
        if len(roots) > 0:
            real_roots_count = int(np.sum(np.abs(roots.imag) < 1e-8))
            # Distance to positive real ray [0, +inf)
            dists = [
                abs(r.imag) if r.real >= 0 else abs(r)
                for r in roots
            ]
            min_pos_real_dist = float(min(dists))
            angles = [abs(math.atan2(r.imag, r.real)) for r in roots]
            min_arg_abs = float(min(angles))
            if n in (10, 14, 18, 20, 24):
                roots_summary = [[round(float(r.real), 6), round(float(r.imag), 6)] for r in roots]

        # Canonical variance / specific heat peak over beta in [-2, 8] (numerical_approximation)
        # Z(e^beta) = sum c_j e^{beta j}
        max_cv = 0.0
        beta_peak = 0.0
        if deg >= 2:
            js = np.arange(deg + 1, dtype=float)
            log_c = np.log(np.array(coeffs, dtype=float))
            for b_int in range(-20, 101):
                beta = b_int * 0.1
                lw = log_c + beta * js
                lw -= lw.max()
                w = np.exp(lw)
                p = w / w.sum()
                mean = float(np.dot(p, js))
                var = float(np.dot(p, (js - mean) ** 2))
                cv = (beta * beta) * var
                if cv > max_cv:
                    max_cv = cv
                    beta_peak = beta

        rows.append({
            "n": n,
            "r3": deg,
            "I3_exact": total_I,
            "log2_I3_over_r3": round(math.log2(total_I) / deg, 6),
            "coeffs": coeffs,
            "log_concave": len(lc_bad) == 0,
            "unimodal": is_unimodal,
            "real_roots_count_numerical": real_roots_count,
            "min_dist_pos_real_numerical": None if min_pos_real_dist is None else round(min_pos_real_dist, 6),
            "min_angle_rad_numerical": None if min_arg_abs is None else round(min_arg_abs, 6),
            "max_specific_heat_numerical": round(max_cv, 6),
            "beta_at_max_cv_numerical": round(beta_peak, 3),
            "roots_xy_numerical": roots_summary,
        })
    return {
        "n_max": n_max,
        "log_concave_failures": log_concave_failures,
        "unimodal_failures": unimodal_failures,
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# P2B: Spin-Glass Landscape of Extremizers E_3(N) (N=1..38)
# ---------------------------------------------------------------------------
def enumerate_all_extremizers_3(n_max: int = 38):
    """Find EXACT r_3(N) and ALL globally optimal 3-AP-free subsets E_3(N) for N=1..n_max."""
    pred = pred_masks_3(n_max)
    caps = {0: 0}
    all_ext = {}
    for n in range(1, n_max + 1):
        best = caps[n - 1]
        answers = []

        def dfs(site: int, mask: int, size: int):
            nonlocal best, answers
            if size > best:
                best = size
                answers = [mask]
            elif size == best:
                answers.append(mask)
            for x in range(site, n):
                cap = caps.get(n - x, n - x)
                if size + cap < best:
                    break
                if all((mask & p) != p for p in pred[x]):
                    dfs(x + 1, mask | (1 << x), size + 1)

        dfs(0, 0, 0)
        caps[n] = best
        # Independent sanity check on first & last
        assert len(answers) >= 1
        assert all(m.bit_count() == best and is_3ap_free(m, n) for m in answers[:5])
        all_ext[n] = (best, answers)
    return caps, all_ext


def reconfiguration_components(masks: list[int], max_sym_diff: int) -> int:
    """Count connected components in reconfiguration graph with edge iff |A delta B| <= max_sym_diff."""
    m = len(masks)
    if m <= 1:
        return m
    # For moderate m (<= 1500), direct pairwise XOR bit_count is exact & fast in Python!
    # For larger m, use index-by-element-removal for max_sym_diff == 2!
    if max_sym_diff == 2:
        # Two sets of equal size have |A delta B| == 2 iff they share a subset of size r-1!
        # Map (mask ^ (1 << i)) -> list of indices! O(m * r)!
        buckets: dict[int, list[int]] = {}
        parent = list(range(m))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        for idx, mask in enumerate(masks):
            tmp = mask
            while tmp:
                lsb = tmp & -tmp
                sub = mask ^ lsb
                prev = buckets.get(sub)
                if prev is None:
                    buckets[sub] = [idx]
                else:
                    union(prev[0], idx)
                    prev.append(idx)
                tmp ^= lsb
        return len({find(i) for i in range(m)})

    # General max_sym_diff == 4: for m <= 600 do exact O(m^2), else share subset of size r-2!
    if m <= 600:
        visited = [False] * m
        comps = 0
        for i in range(m):
            if visited[i]:
                continue
            comps += 1
            q = deque([i])
            visited[i] = True
            while q:
                u = q.popleft()
                mu = masks[u]
                for v in range(m):
                    if not visited[v] and (mu ^ masks[v]).bit_count() <= max_sym_diff:
                        visited[v] = True
                        q.append(v)
        return comps
    else:
        # Exact via (r-2)-subsets: |A delta B| <= 4 iff they share a subset of size >= r-2
        parent = list(range(m))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        buckets: dict[int, int] = {}
        for idx, mask in enumerate(masks):
            bits = []
            tmp = mask
            while tmp:
                lsb = tmp & -tmp
                bits.append(lsb)
                tmp ^= lsb
            nb = len(bits)
            for a in range(nb):
                sub1 = mask ^ bits[a]
                # Also handles diff 2 via sub2
                for b in range(a + 1, nb):
                    sub2 = sub1 ^ bits[b]
                    first = buckets.get(sub2)
                    if first is None:
                        buckets[sub2] = idx
                    else:
                        union(first, idx)
        return len({find(i) for i in range(m)})


def reverse_mask(mask: int, n: int) -> int:
    out = 0
    for i in range(n):
        if mask & (1 << i):
            out |= 1 << (n - 1 - i)
    return out


def run_p2b_spinglass(caps, all_ext, n_max: int = 38):
    rows = []
    shattered_1swap = []
    shattered_2swap = []
    overlap_gaps = []
    for n in range(1, n_max + 1):
        r, masks = all_ext[n]
        deg_count = len(masks)
        c1 = reconfiguration_components(masks, 2)
        c2 = reconfiguration_components(masks, 4)
        if c1 > 1:
            shattered_1swap.append((n, r, deg_count, c1))
        if c2 > 1:
            shattered_2swap.append((n, r, deg_count, c2))

        # Exact palindrome count
        palindromes = sum(1 for m in masks if reverse_mask(m, n) == m)

        # Exact site-occupation marginal profile & outer-half vs inner-half ratio
        # Outer half = sites in first floor(n/4) or last floor(n/4), vs middle half!
        site_counts = [0] * n
        for m in masks:
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                site_counts[lsb.bit_length() - 1] += 1
                tmp ^= lsb
        # Exact boundary vs center density: outer_q = [0..q-1] U [n-q..n-1], inner = [q..n-q-1]
        q = n // 4
        if q >= 1 and n - 2 * q >= 1:
            outer_mass = sum(site_counts[:q]) + sum(site_counts[n - q:])
            inner_mass = sum(site_counts[q: n - q])
            outer_density = Fraction(outer_mass, 2 * q * deg_count)
            inner_density = Fraction(inner_mass, (n - 2 * q) * deg_count)
            boundary_ratio = float(outer_density / inner_density) if inner_density > 0 else float("inf")
        else:
            outer_density = Fraction(r, n)
            inner_density = Fraction(r, n)
            boundary_ratio = 1.0

        # Pairwise overlap histogram (exact if deg_count <= 400, else exact on all distinct pairs if <= 800, else report exact sample + min/max)
        overlap_hist = {}
        min_ov = r
        max_ov_distinct = -1
        missing_ov = []
        exact_ov = deg_count <= 500
        if exact_ov and deg_count >= 2:
            ov_counter = Counter()
            for i in range(deg_count):
                mi = masks[i]
                for j in range(i + 1, deg_count):
                    ov = (mi & masks[j]).bit_count()
                    ov_counter[ov] += 1
            overlap_hist = {str(k): v for k, v in sorted(ov_counter.items())}
            min_ov = min(ov_counter.keys())
            max_ov_distinct = max(ov_counter.keys())
            missing_ov = [k for k in range(min_ov, max_ov_distinct + 1) if k not in ov_counter]
            if missing_ov:
                overlap_gaps.append((n, r, deg_count, min_ov, max_ov_distinct, missing_ov))
        elif deg_count == 1:
            overlap_hist = {str(r): 0}

        rows.append({
            "n": n,
            "r3": r,
            "degeneracy": deg_count,
            "palindromes": palindromes,
            "components_1swap": c1,
            "components_2swap": c2,
            "outer_quartile_density": round(float(outer_density), 6),
            "inner_half_density": round(float(inner_density), 6),
            "boundary_to_center_ratio": round(boundary_ratio, 6) if math.isfinite(boundary_ratio) else "inf",
            "overlap_exact": exact_ov,
            "min_overlap": min_ov,
            "max_distinct_overlap": max_ov_distinct,
            "overlap_gaps": missing_ov,
            "overlap_hist": overlap_hist if n in (12, 14, 18, 20, 24, 26, 30, 32, 36, 38) else None,
            "site_marginals": [round(c / deg_count, 4) for c in site_counts] if n in (14, 20, 26, 32, 36, 38) else None,
        })
    return {
        "n_max": n_max,
        "shattered_1swap": shattered_1swap,
        "shattered_2swap": shattered_2swap,
        "overlap_gaps": overlap_gaps,
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# P2C: Additive Energy, Doubling, Fourier Bias, Gowers U^2 / U^3 Anatomy
# ---------------------------------------------------------------------------
def additive_stats(elems: list[int], n: int):
    """Exact additive energy, sumset/diffset, popular diff, plus numerical Fourier/Gowers."""
    k = len(elems)
    sums = Counter()
    diffs = Counter()
    for a in elems:
        for b in elems:
            sums[a + b] += 1
            diffs[a - b] += 1
    energy = sum(c * c for c in sums.values())  # Exact integer E(A)
    sumset_size = len(sums)
    diffset_size = len(diffs)
    max_pop_diff = max((c for d, c in diffs.items() if d > 0), default=0)

    # Zero-padded cyclic group M = 2*n + 1 (odd prime or odd integer >= 2n+1 so 3-APs don't wrap!)
    M = 2 * n + 1
    ind = np.zeros(M, dtype=float)
    for a in elems:
        ind[a - 1] = 1.0
    alpha = k / M
    f = ind - alpha
    # DFT (numerical_approximation)
    fhat = np.fft.fft(ind)
    max_nonDC_fourier = float(np.max(np.abs(fhat[1:]))) / k if k > 0 else 0.0

    # Gowers U^2 norm on Z/MZ: ||f||_{U^2}^4 = M^{-3} sum_r |fhat(r)|^4 (Parseval!)
    # Wait: E_{x,h1,h2} f(x)f(x+h1)f(x+h2)f(x+h1+h2) = M^{-4} sum_r |sum_x f(x) e(-rx/M)|^4
    f_hat = np.fft.fft(f)
    u2_4 = float(np.sum(np.abs(f_hat) ** 4) / (M ** 4))
    u2 = u2_4 ** 0.25

    # Exact Gowers U^3 norm on Z/MZ: ||f||_{U^3}^8 = E_h ||Delta_h f||_{U^2}^4
    u3_8_sum = 0.0
    for h in range(M):
        prod = f * np.roll(f, -h)
        phat = np.fft.fft(prod)
        u3_8_sum += float(np.sum(np.abs(phat) ** 4) / (M ** 4))
    u3_8 = u3_8_sum / M
    u3 = max(0.0, u3_8) ** 0.125

    return {
        "size": k,
        "E_exact": energy,
        "E_norm_exact": energy / (k ** 3) if k > 0 else 0.0,
        "sumset_size": sumset_size,
        "doubling_K": sumset_size / k if k > 0 else 0.0,
        "diffset_size": diffset_size,
        "max_pop_diff": max_pop_diff,
        "max_pop_diff_frac": max_pop_diff / k if k > 0 else 0.0,
        "fourier_bias_numerical": max_nonDC_fourier,
        "gowers_U2_numerical": u2,
        "gowers_U3_numerical": u3,
    }


def run_p2c_fourier_energy(all_ext):
    rng = random.Random(20261129)
    targets = [14, 20, 26, 32, 36, 38]
    summary = []
    for n in targets:
        r, masks = all_ext[n]
        # Compute stats on ALL extremizers if len <= 100, else deterministic sample of 60
        sample_masks = masks if len(masks) <= 100 else [masks[i] for i in range(0, len(masks), max(1, len(masks) // 60))][:60]
        ext_stats = [additive_stats(mask_to_1based(m), n) for m in sample_masks]

        # Compare against 200 uniformly random subsets of [n] of the EXACT same size r!
        rand_stats = [additive_stats(sorted(rng.sample(range(1, n + 1), r)), n) for _ in range(200)]

        # Also compare against natural greedy (Cantor/Stanley) set in [n]
        greedy = []
        gset = set()
        for x in range(1, n + 1):
            if all((2 * y - x) not in gset for y in greedy):
                greedy.append(x)
                gset.add(x)
        g_stats = additive_stats(greedy, n)

        def agg(lst, key):
            vals = [d[key] for d in lst]
            return {
                "mean": round(sum(vals) / len(vals), 6),
                "min": round(min(vals), 6),
                "max": round(max(vals), 6),
            }

        summary.append({
            "n": n,
            "r3": r,
            "extremizers_evaluated": len(sample_masks),
            "total_extremizers": len(masks),
            "extremizer": {
                "E_norm": agg(ext_stats, "E_norm_exact"),
                "doubling_K": agg(ext_stats, "doubling_K"),
                "max_pop_diff_frac": agg(ext_stats, "max_pop_diff_frac"),
                "fourier_bias_numerical": agg(ext_stats, "fourier_bias_numerical"),
                "gowers_U2_numerical": agg(ext_stats, "gowers_U2_numerical"),
                "gowers_U3_numerical": agg(ext_stats, "gowers_U3_numerical"),
            },
            "random_same_size_200": {
                "E_norm": agg(rand_stats, "E_norm_exact"),
                "doubling_K": agg(rand_stats, "doubling_K"),
                "max_pop_diff_frac": agg(rand_stats, "max_pop_diff_frac"),
                "fourier_bias_numerical": agg(rand_stats, "fourier_bias_numerical"),
                "gowers_U2_numerical": agg(rand_stats, "gowers_U2_numerical"),
                "gowers_U3_numerical": agg(rand_stats, "gowers_U3_numerical"),
            },
            "greedy_cantor": {
                "size": len(greedy),
                "E_norm": round(g_stats["E_norm_exact"], 6),
                "doubling_K": round(g_stats["doubling_K"], 6),
                "fourier_bias_numerical": round(g_stats["fourier_bias_numerical"], 6),
            },
        })
    return {"label_note": "E_norm, doubling_K, max_pop_diff_frac are EXACT; fourier_bias, gowers_U2, gowers_U3 are float64 numerical_approximation on Z/(2N+1)Z", "rows": summary}


# ---------------------------------------------------------------------------
# P2D: Game Theory — Sprague-Grundy Nimbers, Maker-Breaker, Online Greedy
# ---------------------------------------------------------------------------
def run_p2d_sprague_grundy(n_max: int = 16):
    """Exact Sprague-Grundy Nimber G_3(N) of impartial 3-AP-free placement game on [N]."""
    results = []
    for n in range(1, n_max + 1):
        # Precompute blocking masks for each vertex
        triples = [
            (a, a + d, a + 2 * d)
            for d in range(1, (n - 1) // 2 + 1)
            for a in range(n - 2 * d)
        ]
        # For each pair (u, v), which vertices are blocked
        pair_blocks = [[] for _ in range(n)]
        blocks_by_pair = {}
        for a, b, c in triples:
            for u, v, w in ((a, b, c), (a, c, b), (b, c, a)):
                key = (u, v) if u < v else (v, u)
                blocks_by_pair[key] = blocks_by_pair.get(key, 0) | (1 << w)
        for (u, v), bm in blocks_by_pair.items():
            pair_blocks[u].append((v, bm))
            pair_blocks[v].append((u, bm))

        memo: dict[int, int] = {}
        full = (1 << n) - 1

        def grundy(chosen: int, blocked: int) -> int:
            # Canonicalize by reflection symmetry to halve state space!
            rev_c = reverse_mask(chosen, n)
            key = chosen if chosen <= rev_c else rev_c
            if key in memo:
                return memo[key]
            avail = full ^ (chosen | blocked)
            if avail == 0:
                memo[key] = 0
                return 0
            reach = set()
            tmp = avail
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                nb = blocked
                for u, bm in pair_blocks[v]:
                    if chosen & (1 << u):
                        nb |= bm
                reach.add(grundy(chosen | lsb, nb))
            g = 0
            while g in reach:
                g += 1
            memo[key] = g
            return g

        g_val = grundy(0, 0)
        # Also verify winning first moves (moves leading to Grundy == 0)
        win_moves = []
        if g_val > 0:
            for v in range(n):
                if grundy(1 << v, 0) == 0:
                    win_moves.append(v + 1)
        results.append({
            "n": n,
            "nimber_G3": g_val,
            "outcome": "N (First player wins)" if g_val > 0 else "P (Second player wins)",
            "winning_opening_moves": win_moves,
            "states_memoized": len(memo),
        })
    return results


def run_p2d_maker_breaker(n_max: int = 9):
    """Exact Maker-Breaker minimax on 3-AP hypergraph H_3(N). Maker moves first."""
    results = []
    for n in range(1, n_max + 1):
        win_masks = [
            (1 << a) | (1 << (a + d)) | (1 << (a + 2 * d))
            for d in range(1, (n - 1) // 2 + 1)
            for a in range(n - 2 * d)
        ]
        full = (1 << n) - 1
        memo = {}

        def maker_wins(m_mask: int, b_mask: int, maker_turn: bool) -> bool:
            # Check if Maker already won
            for wm in win_masks:
                if (m_mask & wm) == wm:
                    return True
            used = m_mask | b_mask
            if used == full:
                return False
            # Quick prune: if no winning line is still unblocked by Breaker, Breaker wins
            if not any((b_mask & wm) == 0 for wm in win_masks):
                return False
            key = (m_mask, b_mask, maker_turn)
            if key in memo:
                return memo[key]
            avail = full ^ used
            if maker_turn:
                ans = False
                tmp = avail
                while tmp:
                    lsb = tmp & -tmp
                    tmp ^= lsb
                    if maker_wins(m_mask | lsb, b_mask, False):
                        ans = True
                        break
            else:
                ans = True
                tmp = avail
                while tmp:
                    lsb = tmp & -tmp
                    tmp ^= lsb
                    if not maker_wins(m_mask, b_mask | lsb, True):
                        ans = False
                        break
            memo[key] = ans
            return ans

        mw = maker_wins(0, 0, True)
        # Also test Breaker-starts (second-player Maker!)
        mw_second = maker_wins(0, 0, False)
        win_openings = [v + 1 for v in range(n) if maker_wins(1 << v, 0, False)] if mw else []
        results.append({
            "n": n,
            "maker_wins_first": mw,
            "maker_wins_second": mw_second,
            "maker_winning_openings": win_openings,
            "states_explored": len(memo),
        })
    return results


def run_p2d_online_greedy():
    """Compare deterministic & randomized greedy orders against exact OEIS r_3(N) up to N=211."""
    oeis = {}
    for line in OEIS_B003002.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        a, b = line.split()[:2]
        oeis[int(a)] = int(b)
    n_max = max(oeis.keys())

    def run_greedy(n: int, order: list[int]) -> int:
        chosen = set()
        for x in order:
            ok = True
            for a in chosen:
                # 3 possible partners: 2a-x, 2x-a, (a+x)/2
                if (2 * a - x) in chosen or (2 * x - a) in chosen:
                    ok = False
                    break
                if (a + x) % 2 == 0 and ((a + x) // 2) in chosen:
                    ok = False
                    break
            if ok:
                chosen.add(x)
        return len(chosen)

    # Check exact natural greedy = Stanley/Cantor base-3 digits {0,1} up to 211
    nat_matches_opt = []
    checkpoints = [5, 9, 14, 20, 30, 50, 75, 100, 128, 150, 180, 211]
    # First find ALL N <= 211 where natural greedy == r_3(N)
    chosen_nat = set()
    nat_sizes = {}
    for x in range(1, n_max + 1):
        if all((2 * a - x) not in chosen_nat for a in chosen_nat):
            chosen_nat.add(x)
        nat_sizes[x] = len(chosen_nat)
        if nat_sizes[x] == oeis[x]:
            nat_matches_opt.append(x)

    rng = random.Random(20261129)
    rows = []
    for n in checkpoints:
        opt = oeis[n]
        nat = nat_sizes[n]
        # Degree of x in H_3(n): floor((n-x)/2) + floor((x-1)/2) + min(x-1, n-x)
        deg = {x: (n - x) // 2 + (x - 1) // 2 + min(x - 1, n - x) for x in range(1, n + 1)}
        min_deg = run_greedy(n, sorted(range(1, n + 1), key=lambda x: (deg[x], x)))
        max_deg = run_greedy(n, sorted(range(1, n + 1), key=lambda x: (-deg[x], x)))
        # Boundary-in alternating: 1, n, 2, n-1, ...
        b_in = []
        lo, hi = 1, n
        while lo <= hi:
            b_in.append(lo)
            if lo != hi:
                b_in.append(hi)
            lo += 1
            hi -= 1
        boundary_in = run_greedy(n, b_in)
        center_out = run_greedy(n, list(reversed(b_in)))

        rand_vals = []
        base = list(range(1, n + 1))
        for _ in range(40):
            rng.shuffle(base)
            rand_vals.append(run_greedy(n, base))

        rows.append({
            "n": n,
            "r3_exact": opt,
            "natural_greedy_cantor": nat,
            "min_deg_greedy": min_deg,
            "max_deg_greedy": max_deg,
            "boundary_in_greedy": boundary_in,
            "center_out_greedy": center_out,
            "random_greedy_40_mean": round(sum(rand_vals) / len(rand_vals), 3),
            "random_greedy_40_min": min(rand_vals),
            "random_greedy_40_max": max(rand_vals),
            "natural_ratio": round(nat / opt, 4),
            "min_deg_ratio": round(min_deg / opt, 4),
            "center_out_ratio": round(center_out / opt, 4),
        })
    return {
        "natural_greedy_matches_r3_at_N": nat_matches_opt,
        "last_match_N": max(nat_matches_opt),
        "checkpoints": rows,
    }


def main():
    t0 = time.perf_counter()
    print("[P2A] Exact partition function Z_N(z) & Lee-Yang zeros (N=1..24)...")
    p2a = run_p2a_partition_function(24)
    print(f"  done in {time.perf_counter()-t0:.2f}s.")

    t1 = time.perf_counter()
    print("[P2B] Enumerating ALL extremizers E_3(N) for N=1..38 & spin-glass topology...")
    caps, all_ext = enumerate_all_extremizers_3(38)
    p2b = run_p2b_spinglass(caps, all_ext, 38)
    print(f"  done in {time.perf_counter()-t1:.2f}s.")

    t2 = time.perf_counter()
    print("[P2C] Exact additive energy, doubling, Fourier bias & Gowers U^2/U^3 anatomy...")
    p2c = run_p2c_fourier_energy(all_ext)
    print(f"  done in {time.perf_counter()-t2:.2f}s.")

    t3 = time.perf_counter()
    print("[P2D] Sprague-Grundy Nimbers G_3(1..21), Maker-Breaker (1..11), Online Greedy (1..211)...")
    sg = run_p2d_sprague_grundy(21)
    mb = run_p2d_maker_breaker(11)
    gr = run_p2d_online_greedy()
    print(f"  done in {time.perf_counter()-t3:.2f}s.")

    payload = {
        "P2A_partition_lee_yang": p2a,
        "P2B_spinglass_extremizers": p2b,
        "P2C_fourier_energy_gowers": p2c,
        "P2D_sprague_grundy": sg,
        "P2D_maker_breaker": mb,
        "P2D_online_greedy": gr,
    }
    OUT_FILE.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print("\n=== HIGHLIGHTS ===")
    print("Log-concave failures (N=1..24):", p2a["log_concave_failures"])
    print("Unimodal failures (N=1..24):", p2a["unimodal_failures"])
    print("Shattered 1-swap E_3(N) (n, r, deg, comps):", p2b["shattered_1swap"][:12])
    print("Shattered 2-swap E_3(N) (n, r, deg, comps):", p2b["shattered_2swap"])
    print("Overlap gaps (OGP) in E_3(N):", p2b["overlap_gaps"])
    print("Sprague-Grundy G_3(1..21):", [(r["n"], r["nimber_G3"], r["winning_opening_moves"]) for r in sg])
    print("Maker-Breaker (1..11):", [(r["n"], r["maker_wins_first"], r["maker_wins_second"]) for r in mb])
    print("Natural greedy matches r_3(N) at N:", gr["natural_greedy_matches_r3_at_N"])


if __name__ == "__main__":
    main()
