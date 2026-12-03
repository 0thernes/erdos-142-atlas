#!/usr/bin/env python3
"""Exact Exhaustive Construction & 3-AP / 4-AP Atlas of ALL 51 Groups of Order 32.

By Schreier's theorem, every group of order 32 has an index-2 normal subgroup H
isomorphic to one of the 14 groups of order 16, and is completely determined by:
  - an automorphism phi in Aut(H),
  - a cocycle element c in H with phi(c) = c and phi(phi(x)) = c * x * c^{-1} for all x in H,
with multiplication on H x {0, 1}:
  (x, 0)(y, 0) = (xy, 0)
  (x, 0)(y, 1) = (xy, 1)
  (x, 1)(y, 0) = (x * phi(y), 1)
  (x, 1)(y, 1) = (x * phi(y) * c, 0).

This script:
  1. Independently builds all 14 groups of order 16 (reusing order16_atlas.py).
  2. Enumerates index-2 extensions (H, phi, c), verifying EVERY group axiom.
  3. Deduplicates up to EXACT GROUP ISOMORPHISM (backtracking bijection search
     keyed by fine invariants) until ALL 51 isomorphism classes of order 32 are found!
  4. Computes EXACT alpha_3(G) and alpha_4(G) (1-sided AND 2-sided) for ALL 51 groups
     via CaDiCaL SAT, verifying every witness.
  5. Detects ALL ISOSPECTRAL NON-ABELIAN SPLITTINGS at order 32 (including extraspecial
     2_+^{1+4} vs 2_-^{1+4} and all same-order-profile non-abelian/abelian families)!
"""
import json
import sys
import time
from collections import Counter
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

sys.path.insert(0, str(Path(__file__).parent))
from order16_atlas import build_all_14_order16, verify_group, elem_order, inv_map, extract_aps, solve_alpha


def generating_set(T):
    """Find a small generating set of group T."""
    n = len(T)
    gens = []
    sub = {0}
    # Prefer higher-order elements first for small generating sets
    elems = sorted(range(1, n), key=lambda x: -elem_order(T, x))
    for x in elems:
        if x in sub:
            continue
        gens.append(x)
        # Close subgroup
        changed = True
        while changed:
            changed = False
            new = {T[a][b] for a in sub for b in list(sub) + gens}
            if not new.issubset(sub):
                sub |= new
                changed = True
        if len(sub) == n:
            break
    return gens


def find_automorphisms(T):
    """Find all automorphisms of a 16-element group T via generator mapping."""
    n = len(T)
    gens = generating_set(T)
    orders = [elem_order(T, x) for x in range(n)]
    by_order = {}
    for x in range(n):
        by_order.setdefault(orders[x], []).append(x)

    # Precompute words representing all elements in terms of gens via BFS
    parent = {0: None}
    queue = [0]
    for u in queue:
        for gi, g in enumerate(gens):
            v = T[u][g]
            if v not in parent:
                parent[v] = (u, gi)
                queue.append(v)

    autos = []
    k = len(gens)
    img_gens = [0] * k

    def backtrack(idx):
        if idx == k:
            # Extend homomorphism along BFS tree and verify full homomorphism + bijection
            phi = [-1] * n
            phi[0] = 0
            for u in queue[1:]:
                p, gi = parent[u]
                phi[u] = T[phi[p]][img_gens[gi]]
            if len(set(phi)) != n:
                return
            # Verify homomorphism on all pairs (u, g) -> sufficient since gens generate T!
            for u in range(n):
                pu = phi[u]
                for gi, g in enumerate(gens):
                    if phi[T[u][g]] != T[pu][img_gens[gi]]:
                        return
            autos.append(tuple(phi))
            return
        g = gens[idx]
        for cand in by_order[orders[g]]:
            img_gens[idx] = cand
            backtrack(idx + 1)

    backtrack(0)
    return autos


def fine_invariant(T):
    """Strong isomorphism invariant for order-32 groups (very fast, separates almost all 51)."""
    n = len(T)
    inv = inv_map(T)
    orders = [elem_order(T, x) for x in range(n)]
    ord_prof = tuple(sorted(Counter(orders).items()))
    center = [x for x in range(n) if all(T[x][y] == T[y][x] for y in range(n))]
    z_prof = tuple(sorted(Counter(orders[x] for x in center).items()))
    # Derived subgroup
    derived = {T[T[inv[x]][inv[y]]][T[x][y]] for x in range(n) for y in range(n)}
    changed = True
    while changed:
        changed = False
        new = {T[a][b] for a in derived for b in derived}
        if not new.issubset(derived):
            derived |= new
            changed = True
    d_prof = tuple(sorted(Counter(orders[x] for x in derived).items()))
    # Conjugacy classes with (size, element order)
    seen = set()
    cc = []
    for x in range(n):
        if x in seen:
            continue
        cls = {T[T[g][x]][inv[g]] for g in range(n)}
        seen |= cls
        cc.append((len(cls), orders[x]))
    cc.sort()
    # Squares profile (for each s, how many x have x^2 = s, plus order of s)
    sq_cnt = Counter(T[x][x] for x in range(n))
    sq_prof = tuple(sorted((cnt, orders[s]) for s, cnt in sq_cnt.items()))
    # Commuting counts per element (order, #commuting, #square roots)
    elem_sigs = []
    for x in range(n):
        c_cnt = sum(1 for y in range(n) if T[x][y] == T[y][x])
        elem_sigs.append((orders[x], c_cnt, sq_cnt.get(x, 0)))
    elem_sig_prof = tuple(sorted(Counter(elem_sigs).items()))
    return (ord_prof, z_prof, d_prof, tuple(cc), sq_prof, elem_sig_prof)


def are_isomorphic(T1, T2):
    """Exact group isomorphism test between two 32-element groups."""
    n = len(T1)
    gens = generating_set(T1)
    # Build element signatures in both groups to prune candidates dramatically
    def sigs(T):
        inv = inv_map(T)
        ords = [elem_order(T, x) for x in range(n)]
        sq = Counter(T[x][x] for x in range(n))
        res = []
        for x in range(n):
            c_cnt = sum(1 for y in range(n) if T[x][y] == T[y][x])
            # Also order of x^2 and size of conjugacy class
            cc_sz = len({T[T[g][x]][inv[g]] for g in range(n)})
            res.append((ords[x], c_cnt, sq.get(x, 0), cc_sz))
        return res

    s1 = sigs(T1)
    s2 = sigs(T2)
    if Counter(s1) != Counter(s2):
        return False

    by_sig2 = {}
    for y in range(n):
        by_sig2.setdefault(s2[y], []).append(y)

    # BFS word tree on T1
    parent = {0: None}
    queue = [0]
    for u in queue:
        for gi, g in enumerate(gens):
            v = T1[u][g]
            if v not in parent:
                parent[v] = (u, gi)
                queue.append(v)

    k = len(gens)
    img = [0] * k

    def bt(idx):
        if idx == k:
            phi = [-1] * n
            phi[0] = 0
            for u in queue[1:]:
                p, gi = parent[u]
                phi[u] = T2[phi[p]][img[gi]]
            if len(set(phi)) != n:
                return False
            for u in range(n):
                pu = phi[u]
                for gi, g in enumerate(gens):
                    if phi[T1[u][g]] != T2[pu][img[gi]]:
                        return False
            return True
        g = gens[idx]
        for cand in by_sig2[s1[g]]:
            img[idx] = cand
            if bt(idx + 1):
                return True
        return False

    return bt(0)


def build_extension_32(T16, phi, c):
    """Build 32-element group table for Schreier extension (H, phi, c)."""
    # Element (x, b) encoded as x + 16*b
    T32 = [[0] * 32 for _ in range(32)]
    for x in range(16):
        Tx = T16[x]
        for y in range(16):
            # (x, 0)(y, 0) = (xy, 0)
            T32[x][y] = Tx[y]
            # (x, 0)(y, 1) = (xy, 1)
            T32[x][16 + y] = 16 + Tx[y]
            py = phi[y]
            xpy = Tx[py]
            # (x, 1)(y, 0) = (x*phi(y), 1)
            T32[16 + x][y] = 16 + xpy
            # (x, 1)(y, 1) = (x*phi(y)*c, 0)
            T32[16 + x][16 + y] = T16[xpy][c]
    return T32


def enumerate_all_51_order32():
    t0 = time.time()
    g16 = build_all_14_order16()
    classes = []      # list of (label, table, fine_inv)
    by_inv = {}       # fine_inv -> list of indices into classes

    for sg, name, T16 in g16:
        inv16 = inv_map(T16)
        autos = find_automorphisms(T16)
        # Deduplicate autos up to conjugacy inside Aut(H)? Even iterating all valid (phi, c) is super fast!
        # Wait: |Aut(C2^4)| = |GL(4,2)| = 20,160! For C2^4, phi^2 = id (since c is central in C2^4!)
        # Actually for C2^4, ANY extension of C2^4 by C2 has phi an involution in GL(4,2) (only 3 conjugacy classes: id, 1 Jordan block, 2 Jordan blocks!).
        if name == "C2^4":
            # Only need representatives of conjugacy classes of involutions in GL(4,2):
            # 1) id
            # 2) swap bit 0 and bit 1 (rank 1: e0 -> e0+e1)
            # 3) (e0 -> e0+e1, e2 -> e2+e3) (rank 2)
            def make_lin(mat):
                res = []
                for x in range(16):
                    y = 0
                    for i in range(4):
                        if (x >> i) & 1:
                            y ^= mat[i]
                    res.append(y)
                return tuple(res)
            autos = [
                make_lin([1, 2, 4, 8]),       # id
                make_lin([3, 2, 4, 8]),       # 1 transposition Jordan block
                make_lin([3, 2, 12, 8]),      # 2 Jordan blocks
            ]
        elif name == "C4xC2^2":
            # Filter involutions/valid phi quickly: we only need phi whose square is inner (= id since abelian!)
            autos = [phi for phi in autos if all(phi[phi[x]] == x for x in range(16))]
        elif name == "C4xC4":
            autos = [phi for phi in autos if all(phi[phi[x]] == x for x in range(16))]

        valid_pairs = 0
        for phi in autos:
            # Find all c in H with phi(c) == c and phi(phi(x)) == c * x * c^{-1}
            for c in range(16):
                if phi[c] != c:
                    continue
                cinv = inv16[c]
                ok = True
                for x in range(16):
                    if phi[phi[x]] != T16[T16[c][x]][cinv]:
                        ok = False
                        break
                if not ok:
                    continue
                valid_pairs += 1
                T32 = build_extension_32(T16, phi, c)
                finv = fine_invariant(T32)
                is_new = True
                for idx in by_inv.get(finv, []):
                    if are_isomorphic(T32, classes[idx][1]):
                        is_new = False
                        break
                if is_new:
                    verify_group(f"G32_{len(classes)+1}", T32)
                    idx = len(classes)
                    classes.append((f"ext({name},c={c})", T32, finv))
                    by_inv.setdefault(finv, []).append(idx)
        print(f"After H={name:<14} (autos={len(autos):>4}, valid_ext={valid_pairs:>4}): total order-32 classes = {len(classes)} ({time.time()-t0:.1f}s)", flush=True)
        if len(classes) == 51:
            break

    assert len(classes) == 51, f"Expected 51 order-32 groups, found {len(classes)}!"
    print(f"\nCONFIRMED: ALL 51/51 ISOMORPHISM CLASSES OF ORDER 32 CONSTRUCTED & AXIOM-VERIFIED in {time.time()-t0:.1f}s!\n", flush=True)
    return classes


def classify_famous_name(T, inv):
    ord_prof = dict(inv[0])
    z_sz = sum(c for _, c in inv[1])
    d_sz = sum(c for _, c in inv[2])
    if d_sz == 1:
        # Abelian (7 groups)
        if 32 in ord_prof: return "C32"
        if 16 in ord_prof: return "C16xC2"
        if ord_prof == {1:1, 2:3, 4:12, 8:16}: return "C8xC4"
        if ord_prof == {1:1, 2:7, 4:8, 8:16}: return "C8xC2^2"
        if ord_prof == {1:1, 2:7, 4:24}: return "C4xC4xC2"
        if ord_prof == {1:1, 2:15, 4:16}: return "C4xC2^3"
        if ord_prof == {1:1, 2:31}: return "C2^5"
    # Extraspecial 2-groups: |Z|=|G'|=2, exponent 4 (only 2 of them!)
    if z_sz == 2 and d_sz == 2 and max(ord_prof) == 4:
        if ord_prof.get(2, 0) == 19: return "2_+^{1+4} (D8*D8)"
        if ord_prof.get(2, 0) == 11: return "2_-^{1+4} (D8*Q8)"
    # Maximal class (|Z|=2, |G'|=8, exp=16)
    if z_sz == 2 and d_sz == 8 and 16 in ord_prof:
        if ord_prof.get(2, 0) == 17: return "D32"
        if ord_prof.get(2, 0) == 9: return "SD32"
        if ord_prof.get(2, 0) == 1: return "Q32"
    if z_sz == 8 and d_sz == 2 and 16 in ord_prof:
        return "M32"
    return f"NA_Z{z_sz}_D{d_sz}"


def main():
    classes = enumerate_all_51_order32()
    # Sort deterministically: abelian first, then by order profile, Z, G'
    enriched = []
    for idx, (origin, T, finv) in enumerate(classes):
        ord_prof = dict(finv[0])
        z_sz = sum(c for _, c in finv[1])
        d_sz = sum(c for _, c in finv[2])
        name = classify_famous_name(T, finv)
        aps3 = extract_aps(T, 3, False)
        a3, w3 = solve_alpha(32, aps3)
        aps4 = extract_aps(T, 4, False)
        a4, w4 = solve_alpha(32, aps4)
        enriched.append({
            "id": idx + 1,
            "name": name,
            "origin": origin,
            "abelian": (d_sz == 1),
            "center_size": z_sz,
            "derived_size": d_sz,
            "order_profile": ord_prof,
            "n_ap3": len(aps3), "alpha3": a3, "w3": w3,
            "n_ap4": len(aps4), "alpha4": a4, "w4": w4,
        })
        op_str = ",".join(f"{o}:{c}" for o, c in sorted(ord_prof.items()))
        print(f"#{idx+1:02d} {name:<18} {'AB' if d_sz==1 else 'NA'} Z={z_sz:2d} G'={d_sz:2d} [{op_str:<26}] | #3={len(aps3):3d} a3={a3:2d} | #4={len(aps4):3d} a4={a4:2d}", flush=True)

    # Sort by order profile and report ALL isospectral splittings!
    print("\n=== ALL ISOSPECTRAL (SAME ELEMENT-ORDER PROFILE) SPLITTINGS AT ORDER 32 ===")
    by_op = {}
    for r in enriched:
        key = tuple(sorted(r["order_profile"].items()))
        by_op.setdefault(key, []).append(r)

    splits_a3 = 0
    splits_a4 = 0
    for key, grp in sorted(by_op.items()):
        a3s = sorted({r["alpha3"] for r in grp})
        a4s = sorted({r["alpha4"] for r in grp})
        if len(a3s) > 1 or len(a4s) > 1:
            if len(a3s) > 1: splits_a3 += 1
            if len(a4s) > 1: splits_a4 += 1
            print(f"\nProfile {dict(key)} (n_groups={len(grp)}, a3 in {a3s}, a4 in {a4s}):")
            for r in sorted(grp, key=lambda x: (x["alpha4"], x["alpha3"], not x["abelian"])):
                print(f"  #{r['id']:02d} {r['name']:<18} {'AB' if r['abelian'] else 'NA'} Z={r['center_size']:2d} G'={r['derived_size']:2d}  "
                      f"#3={r['n_ap3']:3d} a3={r['alpha3']:2d}  #4={r['n_ap4']:3d} a4={r['alpha4']:2d}")

    print(f"\nSUMMARY: {len(by_op)} distinct order profiles across 51 groups; "
          f"a3 splits on {splits_a3} profiles, a4 splits on {splits_a4} profiles!")

    # Save full results + tables (compact)
    out = Path(__file__).parent / "order32_results.json"
    out.write_text(json.dumps(enriched, indent=2))
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
