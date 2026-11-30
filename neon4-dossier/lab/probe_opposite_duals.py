"""Probe 1: Opposite, Saturated, Distorted, and Dual Universes of Erdos #142.

Neon 4 (Gemini 4) independent computational probe — corecursively deduplicated
against Codex (half_extension, finite_range, constraint_cores) and Opus (E1-E9).

All combinatorial counts are EXACT integer / Fraction arithmetic.
The affine-cut LP (Probe 1D) solves with scipy HiGHS and then projects/verifies
dual upper bounds using exact Fraction arithmetic (zero unverified float claims).

Experiments:
  P1A  Opposite Erdos #142: exact minimum maximal 3-AP-free sets s_3(N) (saturation),
       full spectrum of inclusion-maximal 3-AP-free set sizes (checking for holes!),
       and exact s_4(N) saturation numbers.
  P1B  Distorted Cyclic Geometry: exact r_3(Z/NZ) under Def A (d != 0, antipodal
       wraparound bug for even N) vs Def B (3 distinct elements) vs interval r_3([N]).
  P1C  Ruzsa Genus "One-Flip" Phase Diagram: exact max subset sizes in [N] avoiding
       Schur (x+y=z), 3-GP-int (a,ar,ar^2), 3-GP-rat (ac=b^2), 3-AP (x+z=2y),
       Asym-3 (x+2z=3y), and Sidon (a+b=c+d).
  P1D  Affine-L-Cut LP Hierarchy: exact rationalized dual upper bounds LP_L(N)
       for L in {3, 4, 5, 9, 14} vs true r_3(N) (Varnavides dual packing gap).
"""

from __future__ import annotations

import json
import math
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_DIR = HERE / "results"
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT_FILE = OUT_DIR / "probe_opposite_duals.json"


# ---------------------------------------------------------------------------
# Helpers: 3-AP and general 3-term relation bitmasks on {0, ..., n-1}
# ---------------------------------------------------------------------------
def ap_triples_interval(n: int) -> list[tuple[int, int, int]]:
    triples = []
    for d in range(1, (n - 1) // 2 + 1):
        for a in range(n - 2 * d):
            triples.append((a, a + d, a + 2 * d))
    return triples


def ap4_quads_interval(n: int) -> list[tuple[int, int, int, int]]:
    quads = []
    for d in range(1, (n - 1) // 3 + 1):
        for a in range(n - 3 * d):
            quads.append((a, a + d, a + 2 * d, a + 3 * d))
    return quads


def build_partner_masks_3(n: int, triples: list[tuple[int, int, int]]):
    """For each vertex v in 0..n-1, return list of 2-bit masks of pairs completing a triple with v."""
    partners = [[] for _ in range(n)]
    pred = [[] for _ in range(n)]
    for a, b, c in triples:
        # sorted a < b < c (or distinct)
        s = sorted((a, b, c))
        x, y, z = s
        if x == y or y == z:
            continue
        partners[x].append((1 << y) | (1 << z))
        partners[y].append((1 << x) | (1 << z))
        partners[z].append((1 << x) | (1 << y))
        pred[z].append((1 << x) | (1 << y))
    return partners, pred


def is_maximal_3ap_free(mask: int, n: int, partners: list[list[int]]) -> bool:
    for v in range(n):
        if not (mask & (1 << v)):
            if not any((mask & p) == p for p in partners[v]):
                return False
    return True


def mask_to_1based(mask: int) -> list[int]:
    return [i + 1 for i in range(mask.bit_length()) if mask & (1 << i)]


# ---------------------------------------------------------------------------
# P1A: Saturation number s_3(N), full maximal-set spectrum, and s_4(N)
# ---------------------------------------------------------------------------
def exact_maximal_spectrum_3(n: int):
    """Enumerate ALL inclusion-maximal 3-AP-free subsets of [n] exactly."""
    triples = ap_triples_interval(n)
    partners, pred = build_partner_masks_3(n, triples)
    # Build incident masks for every vertex v: pairs of vertices that block v
    # Also track blocked[v] via direct partner check during DFS.
    # Optimization: when we skip vertex x, x MUST eventually be blocked by the final set!
    # For x to be blocked later, there must remain at least one pair {u,w} in partners[x]
    # contained in (current_mask | remaining_sites).
    full_mask = (1 << n) - 1
    size_counts = Counter()
    min_size = n + 1
    max_size = -1
    min_witness = 0
    max_witness = 0
    min_witnesses_count = 0

    # Precompute for each vertex v its list of partners as tuples for fast pruning
    # Actually simple integer bitmask check is blazing fast in Python up to n=26!
    def dfs(site: int, chosen: int, skipped_unblocked: list[int], size: int):
        nonlocal min_size, max_size, min_witness, max_witness, min_witnesses_count
        if site == n:
            if all(any((chosen & p) == p for p in partners[u]) for u in skipped_unblocked):
                size_counts[size] += 1
                if size < min_size:
                    min_size = size
                    min_witness = chosen
                    min_witnesses_count = 1
                elif size == min_size:
                    min_witnesses_count += 1
                if size > max_size:
                    max_size = size
                    max_witness = chosen
            return

        rem_all = chosen | (full_mask ^ ((1 << site) - 1))
        # Check if any skipped_unblocked vertex can no longer ever be blocked
        still_unblocked = []
        for u in skipped_unblocked:
            # Is u already blocked by chosen?
            if any((chosen & p) == p for p in partners[u]):
                continue
            # Can u still be blocked by chosen | future?
            if not any((rem_all & p) == p for p in partners[u]):
                return
            still_unblocked.append(u)

        # Branch 1: include site (if legal)
        can_add = all((chosen & p) != p for p in pred[site])
        if can_add:
            dfs(site + 1, chosen | (1 << site), still_unblocked, size + 1)

        # Branch 2: skip site
        # Only need to add site to unblocked if not already blocked by chosen
        if any((chosen & p) == p for p in partners[site]):
            dfs(site + 1, chosen, still_unblocked, size)
        else:
            # Check if site can still be blocked by future (chosen | {site+1..n-1})
            rem_after = chosen | (full_mask ^ ((1 << (site + 1)) - 1))
            if any((rem_after & p) == p for p in partners[site]):
                dfs(site + 1, chosen, still_unblocked + [site], size)

    dfs(0, 0, [], 0)
    sizes_present = sorted(size_counts.keys())
    holes = [s for s in range(min_size, max_size + 1) if s not in size_counts]
    # Theoretical bound check: 2N <= 3*s^2 - s
    theo_lb = math.ceil((1 + math.sqrt(1 + 24 * n)) / 6)
    assert min_size >= theo_lb, f"Saturation bound violated at n={n}: {min_size} < {theo_lb}"
    assert is_maximal_3ap_free(min_witness, n, partners)
    return {
        "n": n,
        "s3": min_size,
        "r3": max_size,
        "theoretical_lb_ceil": theo_lb,
        "slack_above_lb": min_size - theo_lb,
        "total_maximal_sets": sum(size_counts.values()),
        "min_maximal_count": min_witnesses_count,
        "spectrum_counts": {str(k): v for k, v in sorted(size_counts.items())},
        "spectrum_holes": holes,
        "min_witness": mask_to_1based(min_witness),
        "max_witness": mask_to_1based(max_witness),
    }


def exact_s3_branch_and_bound(n: int) -> tuple[int, list[int]]:
    """Find EXACT minimum size of an inclusion-maximal 3-AP-free set in [n] via B&B."""
    triples = ap_triples_interval(n)
    partners, pred = build_partner_masks_3(n, triples)
    full_mask = (1 << n) - 1

    # Greedy upper bound seed: start from small maximal set (center-first greedy tends to be small!)
    def greedy_maximal(order):
        m = 0
        for v in order:
            if all((m & p) != p for p in partners[v]):
                m |= (1 << v)
        assert is_maximal_3ap_free(m, n, partners)
        return m

    center = (n - 1) / 2.0
    orders = [
        sorted(range(n), key=lambda x: abs(x - center)),
        list(range(n)),
        list(range(n - 1, -1, -1)),
        sorted(range(n), key=lambda x: -len(partners[x])),
    ]
    best_mask = min((greedy_maximal(o) for o in orders), key=int.bit_count)
    best = best_mask.bit_count()

    # Exact counting lower bound for remaining unblocked elements:
    # If current size is s and we will add t more elements, total size is s+t.
    # We need total elements blocked >= n - (s+t), and also any element already chosen
    # blocks at most ... standard global LB: 2n <= 3*(s+t)^2 - (s+t).
    # Stronger local bound: count how many currently unblocked vertices exist!
    # Actually we can do even better: branch on the unblocked vertex with FEWEST blocking pairs,
    # OR standard DFS with best-bound pruning on size!
    # Wait: let's branch on the unblocked vertex (minimum-remaining-values heuristic) —
    # standard exact hitting-set / minimum-independent-dominating-set solver!
    # A set A is maximal 3-AP-free iff A is 3-AP-free AND every v not in A has some pair in partners[v] subset A.
    # Let's branch by picking an undecided/unblocked vertex v: either v in A, OR one of partners[v] is in A!
    # Wait: that branching rule is EXPONENTIALLY faster for finding SMALL maximal sets!
    # Let's prove correctness of the MRV branching rule:
    # State = (chosen_mask, forbidden_mask).
    # Invariant: chosen_mask is 3-AP-free, chosen_mask & forbidden_mask == 0.
    # Any vertex v in chosen_mask is already satisfied.
    # Any vertex v not in chosen_mask is "blocked" if exists p in partners[v] with (chosen_mask & p) == p.
    # Note: if v is blocked, v CANNOT be added to chosen_mask (doing so creates a 3-AP!), so v is implicitly forbidden!
    # Every vertex v NOT in chosen_mask and NOT blocked must either:
    #   (a) be added to chosen_mask (only possible if v not in forbidden_mask), OR
    #   (b) have at least one pair {u, w} in partners[v] with {u, w} disjoint from forbidden_mask
    #       both added to chosen_mask (provided chosen_mask | {u, w} stays 3-AP-free!).
    # Wait: let's also remember that adding a vertex w to chosen_mask automatically forbids any x
    # that completes a 3-AP with w and some element of chosen_mask!
    # Even simpler: maintain (chosen, avail) where avail is bitmask of vertices NOT in chosen,
    # NOT forbidden, and NOT blocked by chosen.

    # Precompute for each pair (u, v) which vertices x are blocked by {u, v}
    blocks_by_pair = {}
    for a, b, c in triples:
        for u, v, w in ((a, b, c), (a, c, b), (b, c, a)):
            key = (u, v) if u < v else (v, u)
            blocks_by_pair[key] = blocks_by_pair.get(key, 0) | (1 << w)

    # Precompute adjacency: for vertex u, list of (v, blocked_mask) for all v != u
    pair_blocks = [[] for _ in range(n)]
    for (u, v), bmask in blocks_by_pair.items():
        pair_blocks[u].append((v, bmask))
        pair_blocks[v].append((u, bmask))

    def add_vertex(chosen: int, blocked: int, v: int) -> tuple[int, int] | None:
        if blocked & (1 << v):
            return None
        new_blocked = blocked
        # Any existing u in chosen combines with v to block new vertices
        for u, bmask in pair_blocks[v]:
            if chosen & (1 << u):
                new_blocked |= bmask
        new_chosen = chosen | (1 << v)
        if new_chosen & new_blocked:
            return None
        return new_chosen, new_blocked

    # Precompute partner pairs as (u, w) tuples
    partner_pairs = [[] for _ in range(n)]
    for a, b, c in triples:
        partner_pairs[a].append((b, c))
        partner_pairs[b].append((a, c))
        partner_pairs[c].append((a, b))

    def search(chosen: int, blocked: int, forbidden: int):
        nonlocal best, best_mask
        s = chosen.bit_count()
        if s >= best:
            return
        # Unsatisfied vertices: not in chosen and not in blocked
        unsat = full_mask ^ (chosen | blocked)
        if unsat == 0:
            best = s
            best_mask = chosen
            return

        # Lower bound: how many more vertices k must we add to cover all `unsat`?
        # Each newly added vertex can combine with existing `s` vertices (at most 3*s new blocked?)
        # Actually exact safe LB: any final set of size t has t + 3*t*(t-1)/2 >= n!
        # Even tighter: if we add `add` vertices, each new pair among (chosen + new) NOT already in chosen
        # is at most (s*add + add*(add-1)/2) pairs, and each pair blocks at most 3 vertices (actually <= 3).
        # Plus the `add` vertices themselves are in chosen.
        # So `unsat_cnt <= add + 3 * (s * add + add * (add - 1) // 2)`.
        unsat_cnt = unsat.bit_count()
        max_add = best - 1 - s
        if max_add <= 0:
            return
        if max_add + 3 * (s * max_add + max_add * (max_add - 1) // 2) < unsat_cnt:
            return

        # Pick an unsatisfied vertex v with minimum branching factor!
        best_v = -1
        best_options = None
        best_deg = 10**9

        tmp = unsat
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            opts = []
            # Option 0: include v itself (if not forbidden)
            if not (forbidden & (1 << v)):
                opts.append((v,))
            # Options from partners: pair (u, w) both available (each either in chosen, or not blocked & not forbidden)
            for u, w in partner_pairs[v]:
                u_in = bool(chosen & (1 << u))
                w_in = bool(chosen & (1 << w))
                if u_in and w_in:
                    # Should already be in blocked, skip
                    continue
                if u_in:
                    if not ((blocked | forbidden) & (1 << w)):
                        opts.append((w,))
                elif w_in:
                    if not ((blocked | forbidden) & (1 << u)):
                        opts.append((u,))
                else:
                    if s + 2 < best and not ((blocked | forbidden) & ((1 << u) | (1 << w))):
                        opts.append((u, w))
            if len(opts) == 0:
                return  # dead end!
            if len(opts) < best_deg:
                best_deg = len(opts)
                best_v = v
                best_options = opts
                if best_deg == 1:
                    break

        # Order 1-element options before 2-element options
        best_options.sort(key=len)
        cur_forb = forbidden
        for opt in best_options:
            if len(opt) == 1:
                x = opt[0]
                if not (cur_forb & (1 << x)):
                    res = add_vertex(chosen, blocked, x)
                    if res is not None:
                        search(res[0], res[1], cur_forb)
                    # In subsequent branches, x is forbidden so we never re-explore sets containing x
                    cur_forb |= (1 << x)
            else:
                u, w = opt
                if not (cur_forb & ((1 << u) | (1 << w))):
                    res1 = add_vertex(chosen, blocked, u)
                    if res1 is not None:
                        res2 = add_vertex(res1[0], res1[1], w)
                        if res2 is not None:
                            search(res2[0], res2[1], cur_forb)
                    # Note: cannot forbid both u and w simultaneously (could take u without w);
                    # no forbidden update needed for 2-element options (still exact, tiny overhead).

    search(0, 0, 0)
    assert is_maximal_3ap_free(best_mask, n, partners)
    return best, mask_to_1based(best_mask)


def exact_s4_branch_and_bound(n: int) -> tuple[int, list[int]]:
    """Exact minimum maximal 4-AP-free set in [n] via complete maximal DFS with B&B."""
    quads = ap4_quads_interval(n)
    partners = [[] for _ in range(n)]
    pred = [[] for _ in range(n)]
    for a, b, c, d in quads:
        partners[a].append((1 << b) | (1 << c) | (1 << d))
        partners[b].append((1 << a) | (1 << c) | (1 << d))
        partners[c].append((1 << a) | (1 << b) | (1 << d))
        partners[d].append((1 << a) | (1 << b) | (1 << c))
        pred[d].append((1 << a) | (1 << b) | (1 << c))
    full_mask = (1 << n) - 1

    # Greedy seed
    best_mask = 0
    for v in sorted(range(n), key=lambda x: -len(partners[x])):
        if all((best_mask & p) != p for p in partners[v]):
            best_mask |= (1 << v)
    best = best_mask.bit_count()

    def dfs(site: int, chosen: int, unblocked: list[int], size: int):
        nonlocal best, best_mask
        if size >= best:
            return
        if site == n:
            if all(any((chosen & p) == p for p in partners[u]) for u in unblocked):
                best = size
                best_mask = chosen
            return
        rem_all = chosen | (full_mask ^ ((1 << site) - 1))
        still = []
        for u in unblocked:
            if any((chosen & p) == p for p in partners[u]):
                continue
            if not any((rem_all & p) == p for p in partners[u]):
                return
            still.append(u)
        # Try skipping FIRST to find small sets faster
        if any((chosen & p) == p for p in partners[site]):
            dfs(site + 1, chosen, still, size)
        else:
            rem_after = chosen | (full_mask ^ ((1 << (site + 1)) - 1))
            if any((rem_after & p) == p for p in partners[site]):
                dfs(site + 1, chosen, still + [site], size)
        if size + 1 < best and all((chosen & p) != p for p in pred[site]):
            dfs(site + 1, chosen | (1 << site), still, size + 1)

    dfs(0, 0, [], 0)
    # Verify maximality
    for v in range(n):
        if not (best_mask & (1 << v)):
            assert any((best_mask & p) == p for p in partners[v])
    for a, b, c, d in quads:
        m = (1 << a) | (1 << b) | (1 << c) | (1 << d)
        assert (best_mask & m) != m
    return best, mask_to_1based(best_mask)


# ---------------------------------------------------------------------------
# Generic exact max independent set in 3-uniform / 2+3-uniform hypergraph
# ---------------------------------------------------------------------------
def exact_max_indep_hypergraph(n: int, forbidden_edges: list[int], caps_hint: dict[int, int] | None = None):
    """Exact max subset of {0..n-1} containing no edge in forbidden_edges (each edge is a bitmask)."""
    # Group edges by their highest bit
    by_top = [[] for _ in range(n)]
    for e in set(forbidden_edges):
        if e == 0:
            return 0, []
        top = e.bit_length() - 1
        by_top[top].append(e ^ (1 << top))

    best = 0
    best_mask = 0

    def dfs(site: int, mask: int, size: int):
        nonlocal best, best_mask
        if size > best:
            best = size
            best_mask = mask
        rem = n - site
        cap = caps_hint[rem] if (caps_hint and rem in caps_hint) else rem
        if size + cap <= best:
            return
        for x in range(site, n):
            r = n - x
            c = caps_hint[r] if (caps_hint and r in caps_hint) else r
            if size + c <= best:
                break
            if all((mask & p) != p for p in by_top[x]):
                dfs(x + 1, mask | (1 << x), size + 1)

    dfs(0, 0, 0)
    return best, mask_to_1based(best_mask)


def run_p1b_cyclic(n_max: int = 34):
    """Exact comparison of r_3([N]) vs cyclic Z/NZ under Def A (d != 0) and Def B (3 distinct)."""
    rows = []
    caps_int = {0: 0}
    for n in range(1, n_max + 1):
        # Interval 3-AP
        int_edges = [
            (1 << a) | (1 << (a + d)) | (1 << (a + 2 * d))
            for d in range(1, (n - 1) // 2 + 1)
            for a in range(n - 2 * d)
        ]
        r_int, w_int = exact_max_indep_hypergraph(n, int_edges, caps_int)
        caps_int[n] = r_int

        # Cyclic Def B: distinct {a, (a+d)%n, (a+2d)%n} of size 3
        cyc_b_edges = []
        cyc_a_edges = []
        for a in range(n):
            for d in range(1, n):
                b = (a + d) % n
                c = (a + 2 * d) % n
                m = (1 << a) | (1 << b) | (1 << c)
                cyc_a_edges.append(m)
                if len({a, b, c}) == 3:
                    cyc_b_edges.append(m)
        # Note: cyclic is translation-invariant AND every interval edge is a cyclic edge,
        # so interval caps_int is a valid upper bound on any suffix too!
        # Wait: even better, for cyclic we can fix 0 in A by symmetry (for n >= 1)!
        # Let's verify without symmetry breaking up to n=24 and with symmetry (fix 0) for larger n!
        def exact_cyc(edges):
            # Since cyclic is vertex-transitive, any nonempty optimal set can be shifted to contain 0!
            # Remove 0 from edges containing 0 to get edges on {1..n-1}? Easier: force bit 0 = 1!
            by_top = [[] for _ in range(n)]
            for e in set(edges):
                if e == 0:
                    return 0, []
                top = e.bit_length() - 1
                by_top[top].append(e ^ (1 << top))
            # Check if {0} itself is valid (if not, e.g., n=1 and edge={0}, handle)
            if any(p == 0 for p in by_top[0]):
                return 0, []
            best = 1
            best_m = 1

            def dfs(site: int, mask: int, size: int):
                nonlocal best, best_m
                if size > best:
                    best = size
                    best_m = mask
                for x in range(site, n):
                    # Valid suffix bound: interval [x..n-1] has no interval 3-APs inside it!
                    if size + caps_int[n - x] <= best:
                        break
                    if all((mask & p) != p for p in by_top[x]):
                        dfs(x + 1, mask | (1 << x), size + 1)

            dfs(1, 1, 1)
            return best, mask_to_1based(best_m)

        r_cyc_a, w_cyc_a = exact_cyc(cyc_a_edges)
        r_cyc_b, w_cyc_b = exact_cyc(cyc_b_edges)
        if n <= 16:
            # Independent brute-force check without symmetry breaking!
            chk_a, _ = exact_max_indep_hypergraph(n, cyc_a_edges, caps_int)
            chk_b, _ = exact_max_indep_hypergraph(n, cyc_b_edges, caps_int)
            assert chk_a == r_cyc_a and chk_b == r_cyc_b
        rows.append({
            "n": n,
            "r3_interval": r_int,
            "r3_cyclic_defA_d_neq_0": r_cyc_a,
            "r3_cyclic_defB_distinct3": r_cyc_b,
            "defA_vs_defB_gap": r_cyc_b - r_cyc_a,
            "interval_vs_cycB_gap": r_int - r_cyc_b,
            "witness_cycA": [x - 1 for x in w_cyc_a],
            "witness_cycB": [x - 1 for x in w_cyc_b],
        })
    # Check non-monotonicity events in cyclic Def B and Def A!
    drops_b = [(rows[i]["n"], rows[i - 1]["r3_cyclic_defB_distinct3"], rows[i]["r3_cyclic_defB_distinct3"])
               for i in range(1, len(rows))
               if rows[i]["r3_cyclic_defB_distinct3"] < rows[i - 1]["r3_cyclic_defB_distinct3"]]
    drops_a = [(rows[i]["n"], rows[i - 1]["r3_cyclic_defA_d_neq_0"], rows[i]["r3_cyclic_defA_d_neq_0"])
               for i in range(1, len(rows))
               if rows[i]["r3_cyclic_defA_d_neq_0"] < rows[i - 1]["r3_cyclic_defA_d_neq_0"]]
    splits = [r["n"] for r in rows if r["defA_vs_defB_gap"] != 0]
    return {
        "n_max": n_max,
        "defA_neq_defB_at_N": splits,
        "non_monotonic_drops_defB": drops_b,
        "non_monotonic_drops_defA": drops_a,
        "rows": rows,
    }


def run_p1c_ruzsa_one_flip(n_max: int = 28):
    """Exact Ruzsa Genus 'One-Flip' Phase Diagram on {1, ..., N}."""
    rows = []
    caps = {k: {0: 0} for k in ("schur", "gp_int", "gp_rat", "ap3", "asym123", "sidon")}
    for n in range(1, n_max + 1):
        # 1-based elements 1..n represented as bit i = (i+1)
        # 1. Schur: x + y = z (allowing x = y, i.e. 2x = z, OR distinct x < y < z? Let's do distinct x < y < z AND note standard Schur!)
        # Actually standard sum-free forbids x + y = z with x, y, z in A (including x=y, i.e., {x, 2x}). Max is ceil(n/2) (odd numbers)!
        schur_edges = []
        for x in range(1, n + 1):
            for y in range(x, n + 1):
                z = x + y
                if z <= n:
                    schur_edges.append((1 << (x - 1)) | (1 << (y - 1)) | (1 << (z - 1)))

        # 2. 3-GP integer ratio r >= 2: a, a*r, a*r^2 <= n
        gp_int_edges = []
        for a in range(1, n + 1):
            r = 2
            while a * r * r <= n:
                gp_int_edges.append((1 << (a - 1)) | (1 << (a * r - 1)) | (1 << (a * r * r - 1)))
                r += 1

        # 3. 3-GP rational ratio: a < b < c with a*c = b^2
        gp_rat_edges = []
        for b in range(2, n):
            b2 = b * b
            for a in range(1, b):
                if b2 % a == 0:
                    c = b2 // a
                    if b < c <= n:
                        gp_rat_edges.append((1 << (a - 1)) | (1 << (b - 1)) | (1 << (c - 1)))

        # 4. 3-AP: x + z = 2y, x < y < z
        ap3_edges = []
        for y in range(2, n):
            for x in range(1, y):
                z = 2 * y - x
                if z <= n:
                    ap3_edges.append((1 << (x - 1)) | (1 << (y - 1)) | (1 << (z - 1)))

        # 5. Asymmetric convex TI: x + 2z = 3y, x, y, z distinct in [n]
        asym_edges = []
        for x in range(1, n + 1):
            for z in range(1, n + 1):
                if x == z:
                    continue
                if (x + 2 * z) % 3 == 0:
                    y = (x + 2 * z) // 3
                    if 1 <= y <= n and y != x and y != z:
                        asym_edges.append((1 << (x - 1)) | (1 << (y - 1)) | (1 << (z - 1)))

        # 6. Sidon (B_2): a + b = c + d with {a,b} != {c,d} (includes 2a = c+d, i.e., 3-APs!)
        sidon_edges = []
        for a in range(1, n + 1):
            for b in range(a, n + 1):
                s = a + b
                for c in range(a + 1, n + 1):
                    d = s - c
                    if c <= d <= n:
                        sidon_edges.append((1 << (a - 1)) | (1 << (b - 1)) | (1 << (c - 1)) | (1 << (d - 1)))

        # Only translation-invariant problems (ap3, asym123, sidon) can use suffix caps directly!
        res_schur, _ = exact_max_indep_hypergraph(n, schur_edges, None)
        assert res_schur == (n + 1) // 2, f"Schur theorem failed at n={n}"
        res_gp_int, _ = exact_max_indep_hypergraph(n, gp_int_edges, None)
        res_gp_rat, _ = exact_max_indep_hypergraph(n, gp_rat_edges, None)
        res_ap3, _ = exact_max_indep_hypergraph(n, ap3_edges, caps["ap3"])
        caps["ap3"][n] = res_ap3
        res_asym, _ = exact_max_indep_hypergraph(n, asym_edges, caps["asym123"])
        caps["asym123"][n] = res_asym
        res_sidon, _ = exact_max_indep_hypergraph(n, sidon_edges, caps["sidon"])
        caps["sidon"][n] = res_sidon

        rows.append({
            "n": n,
            "schur_sumfree": res_schur,
            "gp3_integer_ratio": res_gp_int,
            "gp3_rational_ratio": res_gp_rat,
            "ap3_x_plus_z_eq_2y": res_ap3,
            "asym_x_plus_2z_eq_3y": res_asym,
            "sidon_B2": res_sidon,
        })
    return {"n_max": n_max, "rows": rows}


def run_p1d_affine_lp_hierarchy():
    """Exact rationalized dual upper bounds from Affine-L-Cut LP Hierarchy on [N]."""
    import numpy as np
    from scipy.optimize import linprog

    # Known exact r_3(L) for small L (verified independently!)
    r3_exact = {3: 2, 4: 3, 5: 4, 6: 4, 9: 5, 11: 6, 14: 8}
    Ns = [15, 20, 25, 30, 35, 40]
    Ls = [3, 4, 5, 9, 14]

    # Compute exact r_3(N) for these Ns
    caps = {0: 0}
    for n in range(1, max(Ns) + 1):
        edges = [
            (1 << a) | (1 << (a + d)) | (1 << (a + 2 * d))
            for d in range(1, (n - 1) // 2 + 1)
            for a in range(n - 2 * d)
        ]
        caps[n], _ = exact_max_indep_hypergraph(n, edges, caps)
    for L, val in r3_exact.items():
        assert caps[L] == val

    table = []
    for N in Ns:
        entry = {"N": N, "r3_exact": caps[N], "levels": {}}
        for L in Ls:
            if L > N:
                continue
            # Build all L-term AP constraints: sum_{i=0}^{L-1} w_{a + i*d} <= r3(L)
            # AND all smaller cuts of length 3 (so L-cuts strictly strengthen L=3!)
            # Actually let's test PURE affine-L cuts (just length L) AND cumulative {3, ..., L}!
            constraints = []
            rhs = []
            for ell in sorted({3, L}):
                if ell > N:
                    continue
                cap_ell = caps[ell]
                for d in range(1, (N - 1) // (ell - 1) + 1):
                    for a in range(N - (ell - 1) * d):
                        constraints.append([a + i * d for i in range(ell)])
                        rhs.append(cap_ell)
            m = len(constraints)
            A_ub = np.zeros((m, N), dtype=float)
            for row_idx, idxs in enumerate(constraints):
                for j in idxs:
                    A_ub[row_idx, j] = 1.0
            b_ub = np.array(rhs, dtype=float)
            c = -np.ones(N, dtype=float)
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, 1.0), method="highs")
            assert res.success, f"LP failed for N={N}, L={L}"
            primal_val = float(-res.fun)

            # EXACT RATIONAL DUAL CERTIFICATE VERIFICATION!
            # Dual problem: min sum_i y_i b_i + sum_j z_j
            # s.t. y >= 0, z >= 0, (A^T y)_j + z_j >= 1 for all j in 0..N-1.
            # Take HiGHS duals y_raw = -res.ineqlin.marginals (nonnegative),
            # convert to exact Fractions with denom <= 10^6, then set
            # z_j = max(0, 1 - (A^T y)_j) in exact Fraction arithmetic!
            # Then (y, z) is 100% MATHEMATICALLY GUARANTEED dual feasible -> exact upper bound on r_3(N)!
            y_raw = np.maximum(0.0, -res.ineqlin.marginals)
            y_frac = [Fraction(float(v)).limit_denominator(100000) if v > 1e-12 else Fraction(0) for v in y_raw]
            col_sum = [Fraction(0)] * N
            dual_obj = Fraction(0)
            active_cuts = 0
            for row_idx, yf in enumerate(y_frac):
                if yf > 0:
                    active_cuts += 1
                    dual_obj += yf * rhs[row_idx]
                    for j in constraints[row_idx]:
                        col_sum[j] += yf
            for j in range(N):
                if col_sum[j] < 1:
                    dual_obj += (1 - col_sum[j])
            assert dual_obj >= caps[N], f"Dual certificate violated exact r3 at N={N}, L={L}!"
            entry["levels"][str(L)] = {
                "num_constraints": m,
                "active_dual_cuts": active_cuts,
                "primal_float": round(primal_val, 6),
                "certified_exact_dual_ub_float": round(float(dual_obj), 6),
                "certified_exact_dual_ub_floor": int(dual_obj),
                "integrality_gap_ratio": round(float(dual_obj) / caps[N], 6),
                "density_ub": round(float(dual_obj) / N, 6),
            }
        table.append(entry)
    return {"table": table}


def main():
    t0 = time.perf_counter()
    print("[P1A] Computing full maximal 3-AP-free spectrum for N=1..25...")
    spectrum_rows = [exact_maximal_spectrum_3(n) for n in range(1, 26)]
    print(f"  done in {time.perf_counter()-t0:.2f}s. Checking exact s_3(N) for N=26..36...")
    t1 = time.perf_counter()
    s3_extended = []
    for n in range(1, 37):
        s, w = exact_s3_branch_and_bound(n)
        if n <= 25:
            assert s == spectrum_rows[n - 1]["s3"], f"Mismatch s3({n}): {s} vs {spectrum_rows[n-1]['s3']}"
        theo_lb = math.ceil((1 + math.sqrt(1 + 24 * n)) / 6)
        s3_extended.append({
            "n": n,
            "s3": s,
            "theo_lb": theo_lb,
            "slack": s - theo_lb,
            "witness": w,
        })
    print(f"  s_3(1..36) done in {time.perf_counter()-t1:.2f}s.")

    t2 = time.perf_counter()
    print("[P1A-4] Computing exact s_4(N) for N=1..22...")
    s4_rows = []
    for n in range(1, 23):
        s4, w4 = exact_s4_branch_and_bound(n)
        s4_rows.append({"n": n, "s4": s4, "witness": w4})
    print(f"  s_4(1..22) done in {time.perf_counter()-t2:.2f}s.")

    t3 = time.perf_counter()
    print("[P1B] Computing cyclic Z/NZ (Def A vs Def B) vs interval [N] for N=1..34...")
    p1b = run_p1b_cyclic(34)
    print(f"  P1B done in {time.perf_counter()-t3:.2f}s.")

    t4 = time.perf_counter()
    print("[P1C] Computing Ruzsa Genus 'One-Flip' Phase Diagram for N=1..28...")
    p1c = run_p1c_ruzsa_one_flip(28)
    print(f"  P1C done in {time.perf_counter()-t4:.2f}s.")

    t5 = time.perf_counter()
    print("[P1D] Computing Affine-L-Cut LP Hierarchy with exact rational dual certificates...")
    p1d = run_p1d_affine_lp_hierarchy()
    print(f"  P1D done in {time.perf_counter()-t5:.2f}s.")

    payload = {
        "P1A_maximal_spectrum_3": spectrum_rows,
        "P1A_s3_exact_1_to_36": s3_extended,
        "P1A_s4_exact_1_to_22": s4_rows,
        "P1B_cyclic_vs_interval": p1b,
        "P1C_ruzsa_one_flip": p1c,
        "P1D_affine_lp_hierarchy": p1d,
    }
    OUT_FILE.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    # Print crisp highlights
    print("\n=== HIGHLIGHTS ===")
    holes_found = [(r["n"], r["s3"], r["r3"], r["spectrum_holes"]) for r in spectrum_rows if r["spectrum_holes"]]
    print("Spectrum holes in maximal 3-AP-free sets (N=1..25):", holes_found)
    print("s_3(N) for N=1..36:", [(r["n"], r["s3"], r["theo_lb"]) for r in s3_extended])
    print("s_4(N) for N=1..22:", [(r["n"], r["s4"]) for r in s4_rows])
    print("Cyclic DefA != DefB at N:", p1b["defA_neq_defB_at_N"])
    print("Cyclic DefB non-monotonic drops:", p1b["non_monotonic_drops_defB"])
    print("Ruzsa One-Flip at N=28:", p1c["rows"][-1])
    print("LP Hierarchy at N=40:", p1d["table"][-1])


if __name__ == "__main__":
    main()
