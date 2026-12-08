#!/usr/bin/env python3
"""Generate modular zero-Mathlib Lean 4.35.0 kernel-checked N_8-orbit Binary-Totalizer
+ witness-driven O(N) 4-AP LRAT proofs for the Order-64 Commutator Rigidity Staircase:
  - Z_4^3     (|G'| = 1, abelian,   exp 4, spec (1,7,56,0),  448 4-APs) -> alpha_4 = 36
  - H_4^(2)   (|G'| = 2, G'=Z_2,    exp 4, spec (1,7,56,0),  448 4-APs) -> alpha_4 = 36
  - Twist2    (|G'| = 4, G'=Z_2^2,  exp 4, spec (1,7,56,0),  448 4-APs) -> alpha_4 = 34
  - H_4       (|G'| = 4, G'=Z_4,    exp 8, spec (1,7,40,16), 832 4-APs) -> alpha_4 = 32
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

CADICAL = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')
ROOT = Path(__file__).resolve().parents[2]
TMP = ROOT / ".tmp" / "o64_gen"
TMP.mkdir(parents=True, exist_ok=True)


def enc(x: int, y: int, z: int) -> int:
    return (x % 4) * 16 + (y % 4) * 4 + (z % 4)


def dec(u: int) -> tuple[int, int, int]:
    return u // 16, (u // 4) % 4, u % 4


N8 = [enc(2 * x, 2 * y, 2 * z) for x in range(2) for y in range(2) for z in range(2)]
FREE56 = [i for i in range(64) if i not in N8]


def ap4_wits_and_clauses(n: int, mul) -> tuple[list[tuple[int, int]], list[list[int]]]:
    """Returns `(wits, clauses)` matching `Order64N8Engine.ap4ClausesOfWits` 1-to-1."""
    seen: set[tuple[int, int, int, int]] = set()
    wits: list[tuple[int, int]] = []
    clauses: list[list[int]] = []
    for a in range(n):
        for g in range(n):
            t0 = a
            t1 = mul(t0, g)
            t2 = mul(t1, g)
            t3 = mul(t2, g)
            if t0 != t1 and t0 != t2 and t0 != t3 and t1 != t2 and t1 != t3 and t2 != t3:
                s = tuple(sorted((t0, t1, t2, t3)))
                if s not in seen:
                    seen.add(s)
                    wits.append((a, g))
                    clauses.append([-(t0 + 1), -(t1 + 1), -(t2 + 1), -(t3 + 1)])
    return wits, clauses


def build_ttree(fuel: int, lits: list[int]):
    """Matches `Order64N8Engine.buildTTree`."""
    if fuel == 0 or len(lits) <= 1:
        return ("leaf", lits[0] if lits else 0)
    mid = len(lits) // 2
    return ("node", build_ttree(fuel - 1, lits[:mid]), build_ttree(fuel - 1, lits[mid:]))


def tot_merge_clauses(outs_l: list[int], outs_r: list[int], outs: list[int], k: int, is_root: bool) -> list[list[int]]:
    cl: list[list[int]] = []
    for a in range(len(outs_l) + 1):
        for b in range(len(outs_r) + 1):
            s = a + b
            if s == 0:
                continue
            elif s == k + 1:
                pre_l = [] if a == 0 else [-outs_l[a - 1]]
                pre_r = [] if b == 0 else [-outs_r[b - 1]]
                cl.append(pre_l + pre_r)
            elif s <= len(outs) and not is_root:
                pre_l = [] if a == 0 else [-outs_l[a - 1]]
                pre_r = [] if b == 0 else [-outs_r[b - 1]]
                cl.append(pre_l + pre_r + [outs[s - 1]])
    return cl


def tot_encode(tree, k: int, is_root: bool, next_var: int) -> tuple[list[int], list[list[int]], int]:
    if tree[0] == "leaf":
        return ([tree[1]], [], next_var)
    _, left, right = tree
    outs_l, cl_l, nv1 = tot_encode(left, k, False, next_var)
    outs_r, cl_r, nv2 = tot_encode(right, k, False, nv1)
    m = min(len(outs_l) + len(outs_r), k)
    outs = [] if is_root else [nv2 + i + 1 for i in range(m)]
    nv3 = nv2 if is_root else nv2 + m
    merge_cl = tot_merge_clauses(outs_l, outs_r, outs, k, is_root)
    return (outs, cl_l + cl_r + merge_cl, nv3)


FREE56_TREE = build_ttree(10, [-(v + 1) for v in FREE56])


def dimacs_to_lean_lit(d: int) -> int:
    return 2 * (d - 1) if d > 0 else 2 * (-d - 1) + 1


def solve_orbit_lrat(tag: str, aps: list[list[int]], target: int, mask: int) -> tuple[int, int, list[tuple[int, list[int], list[int]]]]:
    units = [[(N8[i] + 1) if ((mask >> i) & 1) else -(N8[i] + 1)] for i in range(8)]
    p = mask.bit_count()
    cap = 56 - (target - p)
    _, tot_cl, nv = tot_encode(FREE56_TREE, cap, True, 64)
    clauses = aps + units + tot_cl
    num_init = len(clauses)
    cnf_path = TMP / f"{tag}.cnf"
    lrat_path = TMP / f"{tag}.lrat"
    with cnf_path.open("w", encoding="ascii") as f:
        f.write(f"p cnf {nv} {num_init}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    best_steps: list[tuple[int, list[int], list[int]]] | None = None
    best_cfg = "default"
    for cfg_name, flags in [("plain", ["--plain"]), ("unsat", ["--unsat"]), ("default", [])]:
        cur_lrat = TMP / f"{tag}_{cfg_name}.lrat"
        r = subprocess.run(
            [str(CADICAL), "-q", "--lrat=true", "--binary=false", *flags, str(cnf_path), str(cur_lrat)],
            capture_output=True,
        )
        if r.returncode != 20:
            continue
        adds: dict[int, tuple[list[int], list[int]]] = {}
        empty_id = None
        with cur_lrat.open("r", encoding="ascii") as f:
            for line in f:
                parts = line.split()
                if not parts or parts[1] == "d":
                    continue
                cid = int(parts[0])
                z = parts.index("0")
                lits = [int(x) for x in parts[1:z]]
                hints = [abs(int(x)) for x in parts[z + 1 : -1]]
                adds[cid] = (lits, hints)
                if len(lits) == 0:
                    empty_id = cid
        if empty_id is None:
            continue
        used = {empty_id}
        stack = [empty_id]
        while stack:
            c = stack.pop()
            if c <= num_init:
                continue
            for h in adds[c][1]:
                if h not in used:
                    used.add(h)
                    if h > num_init:
                        stack.append(h)
        kept_ids = sorted(c for c in used if c > num_init)
        remap = {old: num_init + 1 + idx for idx, old in enumerate(kept_ids)}
        cur_steps: list[tuple[int, list[int], list[int]]] = []
        for old in kept_ids:
            lits, hints = adds[old]
            new_id = remap[old]
            new_lits = [dimacs_to_lean_lit(x) for x in lits]
            new_hints = [h if h <= num_init else remap[h] for h in hints]
            cur_steps.append((new_id, new_lits, new_hints))
        if best_steps is None or len(cur_steps) < len(best_steps):
            best_steps = cur_steps
            best_cfg = cfg_name
            lrat_path.write_bytes(cur_lrat.read_bytes())
    assert best_steps is not None, f"CaDiCaL failed on {tag}"
    steps = best_steps
    print(f"  [{tag}] mask={mask} (p={p}): nv={nv} init={num_init} trimmed={len(steps)} ({best_cfg}, {time.time()-t0:.2f}s)", flush=True)
    return nv, num_init, steps


def compute_orbit_data_from_tables(name: str, mul, aut_tables: list[tuple[int, ...]]):
    n8_idx = {v: i for i, v in enumerate(N8)}
    for tab in aut_tables:
        assert len(set(tab)) == 64, f"aut not bij in {name}"
        for a in range(64):
            for b in range(64):
                assert tab[mul(a, b)] == mul(tab[a], tab[b]), f"aut not hom in {name}"

    def n8_perm(tab):
        return tuple(n8_idx[tab[v]] for v in N8)

    id_tab = tuple(range(64))
    seen_p = {n8_perm(id_tab): id_tab}
    q = [id_tab]
    while q:
        cur = q.pop(0)
        for gtab in aut_tables:
            nxt = tuple(gtab[cur[i]] for i in range(64))
            p = n8_perm(nxt)
            if p not in seen_p:
                seen_p[p] = nxt
                q.append(nxt)

    all_auts = list(seen_p.values())
    orbs_seen: dict[int, int] = {}
    raw_map: dict[int, tuple[tuple[int, ...], int, int]] = {}
    for m in range(256):
        if m.bit_count() < 5:
            continue
        best = None
        best_info = None
        for ftab in all_auts:
            for ti, t in enumerate(N8):
                img_mask = 0
                for i in range(8):
                    j = n8_idx[mul(t, ftab[N8[i]])]
                    if (m >> j) & 1:
                        img_mask |= (1 << i)
                if best is None or img_mask < best:
                    best = img_mask
                    best_info = (ftab, ti, img_mask)
        orbs_seen[best] = orbs_seen.get(best, 0) + 1
        raw_map[m] = best_info

    used_tabs = []
    tab_to_idx = {}
    omap = {}
    for m, (ftab, ti, orb) in raw_map.items():
        if ftab not in tab_to_idx:
            tab_to_idx[ftab] = len(used_tabs)
            used_tabs.append(ftab)
        omap[m] = (tab_to_idx[ftab], ti, orb)

    orbs = sorted(orbs_seen.keys())
    print(f"{name}: |Aut_N8|={len(all_auts)}, used_auts={len(used_tabs)}, orbs({len(orbs)})={orbs}", flush=True)
    return used_tabs, orbs, omap


def compute_orbit_data(name: str, mul, aut_gen_specs: list[tuple[str, object]]):
    tables = [tuple(fn(u) for u in range(64)) for _, fn in aut_gen_specs]
    return compute_orbit_data_from_tables(name, mul, tables)


def discover_full_aut_h4(mul_h4) -> list[tuple[int, ...]]:
    e1, e2 = enc(1, 0, 0), enc(0, 1, 0)
    inv_map = {a: b for a in range(64) for b in range(64) if mul_h4(a, b) == 0}

    def pow_g(g: int, k: int) -> int:
        res = 0
        for _ in range(k):
            res = mul_h4(res, g)
        return res

    def comm(a: int, b: int) -> int:
        return mul_h4(mul_h4(inv_map[a], inv_map[b]), mul_h4(a, b))

    n8_idx = {v: i for i, v in enumerate(N8)}
    seen_p: dict[tuple[int, ...], tuple[int, ...]] = {}
    for fe1 in range(64):
        if pow_g(fe1, 4) != 0:
            continue
        for fe2 in range(64):
            if pow_g(fe2, 4) != 0:
                continue
            fe3 = comm(fe1, fe2)
            if pow_g(fe3, 2) == 0 or pow_g(fe3, 4) != 0:
                continue
            if mul_h4(fe1, fe3) != mul_h4(fe3, fe1) or mul_h4(fe2, fe3) != mul_h4(fe3, fe2):
                continue
            tab = [0] * 64
            for x in range(4):
                px = pow_g(fe1, x)
                for y in range(4):
                    pxy = mul_h4(px, pow_g(fe2, y))
                    for z in range(4):
                        c = (z - x * y) % 4
                        tab[enc(x, y, z)] = mul_h4(pxy, pow_g(fe3, c))
            if len(set(tab)) != 64:
                continue
            ok = all(tab[mul_h4(a, b)] == mul_h4(tab[a], tab[b]) for a in range(64) for b in range(64))
            if ok:
                p = tuple(n8_idx[tab[v]] for v in N8)
                if p not in seen_p:
                    seen_p[p] = tuple(tab)
    print(f"H4 exact full Aut search: {len(seen_p)} distinct N_8 actions!", flush=True)
    return list(seen_p.values())


def fmt_wits_def(name: str, wits: list[tuple[int, int]], public: bool = False) -> str:
    vis = "" if public else "private "
    lines = [f"{vis}def {name} : List (Nat × Nat) := ["]
    for i in range(0, len(wits), 12):
        sub = wits[i : i + 12]
        comma = "," if i + 12 < len(wits) else ""
        lines.append("  " + ", ".join(f"({a},{g})" for a, g in sub) + comma)
    lines.append("]\n")
    return "\n".join(lines)


def fmt_lrat_defs(prefix: str, steps: list[tuple[int, list[int], list[int]]], chunk_size: int = 200, public: bool = False) -> str:
    vis = "" if public else "private "
    lines = []
    chunks = []
    for ci in range(0, len(steps), chunk_size):
        sub = steps[ci : ci + chunk_size]
        cname = f"{prefix}_c{ci // chunk_size}"
        chunks.append(cname)
        lines.append(f"private def {cname} : List LRATStep := [")
        for idx, (cid, lits, hints) in enumerate(sub):
            comma = "," if idx + 1 < len(sub) else ""
            l_s = ",".join(map(str, lits))
            h_s = ",".join(map(str, hints))
            lines.append(f"  .add {cid} [{l_s}] [{h_s}]{comma}")
        lines.append("]")
    if len(chunks) == 1:
        lines.append(f"{vis}def {prefix} : List LRATStep := {chunks[0]}")
    else:
        lines.append(f"{vis}def {prefix} : List LRATStep := " + " ++ ".join(chunks))
    return "\n".join(lines)


def fmt_aut_table(name: str, used_tabs: list[tuple[int, ...]]) -> str:
    """Pack each 64-entry permutation into a single 384-bit Nat for O(1) GMP kernel lookup!"""
    lines = [f"private def {name}_auts : List (Fin 64 → Fin 64) := ["]
    for i, tab in enumerate(used_tabs):
        packed = 0
        for x, y in enumerate(tab):
            packed |= (y & 63) << (6 * x)
        comma = "," if i + 1 < len(used_tabs) else ""
        lines.append(f"  (fun x => ⟨(Nat.land (Nat.shiftRight {hex(packed)} (6 * x.val)) 63) % 64, Nat.mod_lt _ (by decide)⟩){comma}")
    lines.append("]")
    return "\n".join(lines)


def fmt_omap(name: str, omap: dict[int, tuple[int, int, int]]) -> str:
    """Pack all 256 (ai, ti, orb) triples into a single 4096-bit Nat (16 bits/entry) for O(1) GMP lookup!"""
    packed = 0
    for m in range(256):
        ai, ti, orb = omap.get(m, (0, 0, 0))
        entry = (ai & 31) | ((ti & 7) << 5) | ((orb & 255) << 8)
        packed |= entry << (16 * m)
    lines = [
        f"private def {name}_omapPacked : Nat := {hex(packed)}",
        f"private def {name}_omap (m : Nat) : Nat × Nat × Nat :=",
        f"  let e := Nat.land (Nat.shiftRight {name}_omapPacked (16 * m)) 65535",
        f"  (Nat.land e 31, Nat.land (Nat.shiftRight e 5) 7, Nat.shiftRight e 8)",
    ]
    return "\n".join(lines)


def find_witness_mask(mul, target_size: int) -> int:
    from pysat.solvers import Cadical195
    _, aps = ap4_wits_and_clauses(64, mul)
    full_tree = build_ttree(10, [-(v + 1) for v in range(64)])
    _, tot_cl, _ = tot_encode(full_tree, 64 - target_size, True, 64)
    s = Cadical195(bootstrap_with=aps + tot_cl)
    assert s.solve(), f"UNSAT for witness size {target_size}"
    model = s.get_model()
    wit = sum((1 << i) for i in range(64) if model[i] > 0)
    assert wit.bit_count() == target_size
    s.delete()
    return wit


def gen_z4cube():
    mul_z43 = lambda u, v: enc(dec(u)[0] + dec(v)[0], dec(u)[1] + dec(v)[1], dec(u)[2] + dec(v)[2])
    gens_z43 = [
        ("swap_xy", lambda u: enc(dec(u)[1], dec(u)[0], dec(u)[2])),
        ("swap_yz", lambda u: enc(dec(u)[0], dec(u)[2], dec(u)[1])),
        ("shear_xy", lambda u: enc(dec(u)[0] + dec(u)[1], dec(u)[1], dec(u)[2])),
    ]
    wits, aps = ap4_wits_and_clauses(64, mul_z43)
    auts, orbs, omap = compute_orbit_data("Z4xZ4xZ4", mul_z43, gens_z43)
    proofs = []
    tot_steps = 0
    for orb in orbs:
        nv, ni, steps = solve_orbit_lrat(f"z43_m{orb}", aps, 37, orb)
        proofs.append((orb, nv, steps))
        tot_steps += len(steps)

    parts = [f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) kernel-checked Binary-Totalizer LRAT proof of:

- **`exact_Z4xZ4xZ4 : Z4xZ4xZ4.ExactMax 36`** (order-64 abelian group #8/11 in P1 Prop. 5.21;
  {len(orbs)} `N_8`-orbits, {tot_steps:,} trimmed LRAT steps total).
- **`Z4xZ4xZ4_spectrum`** (`(1, 7, 56, 0)`) and **`Z4xZ4xZ4_ap4_cnt`** (`448` unordered 4-APs).
-/

import Order64N8Engine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Staircase64Z4Cube

open Order64Abelian
open LeanLRAT
open Order64N8Engine

theorem Z4xZ4xZ4_spectrum : orderSpectrum64 Z4xZ4xZ4 = (1, 7, 56, 0) := by decide
theorem Z4xZ4xZ4_ap4_cnt  : countUnorderedAP4 Z4xZ4xZ4 = 448 := by decide
''']
    parts.append(fmt_wits_def("z43_ap4Wits", wits))
    parts.append(fmt_aut_table("z43", auts))
    parts.append(fmt_omap("z43", omap))
    parts.append(f"private def z43_orbs : List Nat := {orbs}\n")
    for orb, nv, steps in proofs:
        parts.append(fmt_lrat_defs(f"lrat_z43_{orb}", steps))
        parts.append(f"private theorem chk_z43_{orb} : checkLRAT {nv} (groupN8CNF Z4xZ4xZ4 z43_ap4Wits 37 {orb}) lrat_z43_{orb} = true := by decide\n")
    cases_str = " | ".join(["rfl"] * len(proofs))
    arms = "".join(f"  · exact ⟨{nv}, lrat_z43_{orb}, chk_z43_{orb}⟩\n" for orb, nv, _ in proofs)
    parts.append(f'''
/-- Kernel-checked LRAT upper bound `α_4(Z_4^3) ≤ 36`. -/
theorem upper_Z4xZ4xZ4_36 : Z4xZ4xZ4.UpperBound 36 := by
  apply upperBound_of_n8_orbits Z4xZ4xZ4 z43_ap4Wits 37 (by decide) z43_auts z43_orbs z43_omap
    (by decide) (by decide) (by decide)
  intro orb horb
  simp only [z43_orbs, List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with {cases_str}
{arms}
/-- **Exact two-sided kernel-checked equality `α_4(Z_4^3) = 36` (Order-64 abelian group #8/11)!** -/
theorem exact_Z4xZ4xZ4 : Z4xZ4xZ4.ExactMax 36 :=
  ⟨lower_Z4xZ4xZ4_36, upper_Z4xZ4xZ4_36⟩

end Staircase64Z4Cube
''')
    out_path = ROOT / "lean" / "Staircase64Z4Cube.lean"
    out_path.write_text("\n".join(parts), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes, {tot_steps:,} steps)", flush=True)


def gen_h4half():
    mul_h42 = lambda u, v: enc(dec(u)[0] + dec(v)[0], dec(u)[1] + dec(v)[1], dec(u)[2] + dec(v)[2] + 2 * dec(u)[0] * dec(v)[1])
    gens_h42 = [
        ("z_plus_x", lambda u: enc(dec(u)[0], dec(u)[1], dec(u)[2] + dec(u)[0])),
        ("z_plus_y", lambda u: enc(dec(u)[0], dec(u)[1], dec(u)[2] + dec(u)[1])),
        ("swap_xy", lambda u: enc(dec(u)[1], dec(u)[0], dec(u)[2] + 2 * dec(u)[0] * dec(u)[1])),
        ("shear_xy", lambda u: enc(dec(u)[0] + dec(u)[1], dec(u)[1], dec(u)[2] + dec(u)[1] * (dec(u)[1] - 1))),
    ]
    wits, aps = ap4_wits_and_clauses(64, mul_h42)
    auts, orbs, omap = compute_orbit_data("H4Half", mul_h42, gens_h42)
    h42_wit = find_witness_mask(mul_h42, 36)

    proofs = []
    tot_steps = 0
    for orb in orbs:
        nv, ni, steps = solve_orbit_lrat(f"h42_m{orb}", aps, 37, orb)
        proofs.append((orb, nv, steps))
        tot_steps += len(steps)

    parts = [f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) kernel-checked Binary-Totalizer LRAT proof of:

- **`exact_H4Half : H4Half.ExactMax 36`** (order-64 non-abelian class-2 exponent-4 group with `G' ≅ Z_2`,
  identical order spectrum `(1, 7, 56, 0)` and identical `448` unordered 4-APs as `Z_4^3` and `Twist2`,
  {len(orbs)} `N_8`-orbits, {tot_steps:,} trimmed LRAT steps total — proving `|G'| = 2` causes ZERO drop!).
-/

import Order64N8Engine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Order64H4HalfLRAT

open Order64Abelian
open LeanLRAT
open Order64N8Engine

private def p64 (x y z : Nat) : Fin 64 := ⟨16 * (x % 4) + 4 * (y % 4) + z % 4, by omega⟩
private def gx (a : Fin 64) : Nat := a.val / 16
private def gy (a : Fin 64) : Nat := (a.val / 4) % 4
private def gz (a : Fin 64) : Nat := a.val % 4

private theorem p64_x (x y z : Nat) : gx (p64 x y z) = x % 4 := by unfold gx p64; dsimp only; omega
private theorem p64_y (x y z : Nat) : gy (p64 x y z) = y % 4 := by unfold gy p64; dsimp only; omega
private theorem p64_z (x y z : Nat) : gz (p64 x y z) = z % 4 := by unfold gz p64; dsimp only; omega

private theorem p64_eq {{x1 y1 z1 x2 y2 z2 : Nat}}
    (hx : x1 % 4 = x2 % 4) (hy : y1 % 4 = y2 % 4) (hz : z1 % 4 = z2 % 4) :
    p64 x1 y1 z1 = p64 x2 y2 z2 := by
  apply Fin.ext; unfold p64; dsimp only; rw [hx, hy, hz]

private theorem p64_eta (a : Fin 64) : p64 (gx a) (gy a) (gz a) = a := by
  apply Fin.ext; unfold p64 gx gy gz; have := a.isLt; dsimp only; omega

private theorem mod4_h42_l (u v w : Fin 4) :
    (2 * ((u.val + v.val) % 4) * w.val) % 4 = (2 * u.val * w.val + 2 * v.val * w.val) % 4 := by decide +revert

private theorem mod4_h42_r (u v w : Fin 4) :
    (2 * u.val * ((v.val + w.val) % 4)) % 4 = (2 * u.val * v.val + 2 * u.val * w.val) % 4 := by decide +revert

private theorem mod4_h42_inv_mul (x y z : Fin 4) :
    ((12 - z.val + 2 * x.val * y.val) % 4 + z.val + 2 * ((4 - x.val) % 4) * y.val) % 4 = 0 := by decide +revert

private theorem mod4_h42_mul_inv (x y z : Fin 4) :
    (z.val + (12 - z.val + 2 * x.val * y.val) % 4 + 2 * x.val * ((4 - y.val) % 4)) % 4 = 0 := by decide +revert

private theorem gx_lt (a : Fin 64) : gx a < 4 := by unfold gx; omega
private theorem gy_lt (a : Fin 64) : gy a < 4 := by unfold gy; omega
private theorem gz_lt (a : Fin 64) : gz a < 4 := by unfold gz; omega

/-- Non-abelian class-2 order-64 exponent-4 group `H_4^(2)` with `|G'| = 2` (`G' ≅ Z_2`):
    `(x1, y1, z1) * (x2, y2, z2) = (x1 + x2, y1 + y2, z1 + z2 + 2 * x1 * y2) mod 4`. -/
def H4Half : FinGroup 64 where
  mul a b := p64 (gx a + gx b) (gy a + gy b) (gz a + gz b + 2 * gx a * gy b)
  one := p64 0 0 0
  inv a := p64 (4 - gx a) (4 - gy a) (12 - gz a + 2 * gx a * gy a)
  mul_assoc a b c := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · omega
    · omega
    · have h1 := mod4_h42_l ⟨gx a, gx_lt a⟩ ⟨gx b, gx_lt b⟩ ⟨gy c, gy_lt c⟩
      have h2 := mod4_h42_r ⟨gx a, gx_lt a⟩ ⟨gy b, gy_lt b⟩ ⟨gy c, gy_lt c⟩
      dsimp only at h1 h2
      omega
  one_mul a := by
    refine Eq.trans ?_ (p64_eta a)
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z] <;> omega
  mul_one a := by
    refine Eq.trans ?_ (p64_eta a)
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z] <;> omega
  inv_mul a := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · have := gx_lt a; omega
    · have := gy_lt a; omega
    · exact mod4_h42_inv_mul ⟨gx a, gx_lt a⟩ ⟨gy a, gy_lt a⟩ ⟨gz a, gz_lt a⟩
  mul_inv a := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · have := gx_lt a; omega
    · have := gy_lt a; omega
    · exact mod4_h42_mul_inv ⟨gx a, gx_lt a⟩ ⟨gy a, gy_lt a⟩ ⟨gz a, gz_lt a⟩

theorem H4Half_nonabelian : ∃ a b : Fin 64, H4Half.mul a b ≠ H4Half.mul b a :=
  ⟨⟨16, by decide⟩, ⟨4, by decide⟩, by decide⟩

theorem H4Half_spectrum : orderSpectrum64 H4Half = (1, 7, 56, 0) := by decide
theorem H4Half_ap4_cnt  : countUnorderedAP4 H4Half = 448 := by decide

theorem lower_H4Half_36 : H4Half.LowerBound 36 :=
  lowerBound_of_mask H4Half {hex(h42_wit)} (by decide) (by decide)
''']
    parts.append(fmt_wits_def("h42_ap4Wits", wits))
    parts.append(fmt_aut_table("h42", auts))
    parts.append(fmt_omap("h42", omap))
    parts.append(f"private def h42_orbs : List Nat := {orbs}\n")
    for orb, nv, steps in proofs:
        parts.append(fmt_lrat_defs(f"lrat_h42_{orb}", steps))
        parts.append(f"private theorem chk_h42_{orb} : checkLRAT {nv} (groupN8CNF H4Half h42_ap4Wits 37 {orb}) lrat_h42_{orb} = true := by decide\n")
    cases_str = " | ".join(["rfl"] * len(proofs))
    arms = "".join(f"  · exact ⟨{nv}, lrat_h42_{orb}, chk_h42_{orb}⟩\n" for orb, nv, _ in proofs)
    parts.append(f'''
/-- Kernel-checked LRAT upper bound `α_4(H_4^(2)) ≤ 36`. -/
theorem upper_H4Half_36 : H4Half.UpperBound 36 := by
  apply upperBound_of_n8_orbits H4Half h42_ap4Wits 37 (by decide) h42_auts h42_orbs h42_omap
    (by decide) (by decide) (by decide)
  intro orb horb
  simp only [h42_orbs, List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with {cases_str}
{arms}
/-- **Exact two-sided kernel-checked equality `α_4(H_4^(2)) = 36`!** -/
theorem exact_H4Half : H4Half.ExactMax 36 :=
  ⟨lower_H4Half_36, upper_H4Half_36⟩

end Order64H4HalfLRAT
''')
    out_path = ROOT / "lean" / "Order64H4HalfLRAT.lean"
    out_path.write_text("\n".join(parts), encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes, {tot_steps:,} steps)", flush=True)


def gen_sharded_group(
    mod_prefix: str,
    group_expr: str,
    target: int,
    wits: list[tuple[int, int]],
    aps: list[list[int]],
    auts: list[tuple[int, ...]],
    orbs: list[int],
    omap: dict[int, tuple[int, int, int]],
    extra_header: str,
    lower_expr: str,
    exact_val: int,
    spec_tuple: tuple[int, int, int, int],
    ap4_count: int,
    max_shard_steps: int = 10000,
):
    proofs: dict[int, tuple[int, list[tuple[int, list[int], list[int]]]]] = {}
    tot_steps = 0
    for orb in orbs:
        nv, ni, steps = solve_orbit_lrat(f"{mod_prefix.lower()}_m{orb}", aps, target, orb)
        proofs[orb] = (nv, steps)
        tot_steps += len(steps)

    shards: list[list[int]] = []
    cur: list[int] = []
    cur_steps = 0
    for orb in orbs:
        st = len(proofs[orb][1])
        if cur and cur_steps + st > max_shard_steps:
            shards.append(cur)
            cur = [orb]
            cur_steps = st
        else:
            cur.append(orb)
            cur_steps += st
    if cur:
        shards.append(cur)

    def_mod = f"{mod_prefix}Def"
    def_path = ROOT / "lean" / f"{def_mod}.lean"
    def_body = extra_header + "\n" + fmt_wits_def("ap4Wits", wits, public=True)
    def_path.write_text(
        f"import Order64N8Engine\n\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n\nnamespace {def_mod}\nopen Order64Abelian LeanLRAT Order64N8Engine\n\n{def_body}\nend {def_mod}\n",
        encoding="utf-8",
    )
    print(f"Wrote {def_path} ({def_path.stat().st_size:,} bytes)", flush=True)

    shard_mods = []
    for si, sorbs in enumerate(shards):
        smod = f"{mod_prefix}Shard{si}"
        shard_mods.append(smod)
        s_steps = sum(len(proofs[o][1]) for o in sorbs)
        sparts = [f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 Binary-Totalizer LRAT verification shard {si} for `{mod_prefix}`
(orbits {sorbs}, {s_steps:,} trimmed LRAT steps).
-/

import {def_mod}

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace {smod}

open Order64Abelian LeanLRAT Order64N8Engine {def_mod}
''']
        for orb in sorbs:
            nv, steps = proofs[orb]
            sparts.append(fmt_lrat_defs(f"lrat_{orb}", steps, chunk_size=200, public=True))
            sparts.append(f"theorem chk_{orb} : checkLRAT {nv} (groupN8CNF {group_expr} {def_mod}.ap4Wits {target} {orb}) lrat_{orb} = true := by decide\n")
        sparts.append(f"end {smod}\n")
        spath = ROOT / "lean" / f"{smod}.lean"
        spath.write_text("\n".join(sparts), encoding="utf-8")
        print(f"Wrote {spath} ({spath.stat().st_size:,} bytes, orbs={sorbs}, steps={s_steps:,})", flush=True)

    imports_str = "\n".join(f"import {sm}" for sm in shard_mods)
    opens_str = " ".join(["Order64Abelian", "LeanLRAT", "Order64N8Engine", def_mod] + shard_mods)
    cases_str = " | ".join(["rfl"] * len(orbs))
    orb_to_mod = {orb: shard_mods[si] for si, sorbs in enumerate(shards) for orb in sorbs}
    arms = "".join(
        f"  · exact ⟨{proofs[orb][0]}, {orb_to_mod[orb]}.lrat_{orb}, {orb_to_mod[orb]}.chk_{orb}⟩\n"
        for orb in orbs
    )
    main_code = f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) kernel-checked Binary-Totalizer LRAT
proof of `{group_expr}.ExactMax {exact_val}` ({len(orbs)} `N_8`-orbits, {tot_steps:,} trimmed LRAT steps).
-/

{imports_str}

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace {mod_prefix}LRAT

open {opens_str}

theorem spectrum : orderSpectrum64 {group_expr} = {spec_tuple} := by decide
theorem ap4_cnt  : countUnorderedAP4 {group_expr} = {ap4_count} := by decide

{fmt_aut_table("g", auts)}
{fmt_omap("g", omap)}
private def g_orbs : List Nat := {orbs}

theorem upper_{exact_val} : {group_expr}.UpperBound {exact_val} := by
  apply upperBound_of_n8_orbits {group_expr} {def_mod}.ap4Wits {target} (by decide) g_auts g_orbs g_omap
    (by decide) (by decide) (by decide)
  intro orb horb
  simp only [g_orbs, List.mem_cons, List.not_mem_nil, or_false] at horb
  rcases horb with {cases_str}
{arms}
theorem exact_{exact_val} : {group_expr}.ExactMax {exact_val} :=
  ⟨{lower_expr}, upper_{exact_val}⟩

end {mod_prefix}LRAT
'''
    mpath = ROOT / "lean" / f"{mod_prefix}LRAT.lean"
    mpath.write_text(main_code, encoding="utf-8")
    print(f"Wrote {mpath} ({mpath.stat().st_size:,} bytes, {len(shard_mods)} shards, {tot_steps:,} total steps)", flush=True)


def gen_h4():
    mul_h4 = lambda u, v: enc(dec(u)[0] + dec(v)[0], dec(u)[1] + dec(v)[1], dec(u)[2] + dec(v)[2] + dec(u)[0] * dec(v)[1])
    wits, aps = ap4_wits_and_clauses(64, mul_h4)
    aut_tabs = discover_full_aut_h4(mul_h4)
    auts, orbs, omap = compute_orbit_data_from_tables("Order64H4", mul_h4, aut_tabs)
    gen_sharded_group(
        "Order64H4", "H4", 33, wits, aps, auts, orbs, omap,
        "", "lower_H4_32", 32, (1, 7, 40, 16), 832, max_shard_steps=13000,
    )


def gen_twist2():
    mul_tw2 = lambda u, v: enc(
        dec(u)[0] + dec(v)[0],
        dec(u)[1] + dec(v)[1] + 2 * dec(u)[0] * dec(v)[2],
        dec(u)[2] + dec(v)[2] + 2 * dec(u)[0] * dec(v)[1],
    )
    gens_tw2 = [
        ("swap_yz", lambda u: enc(dec(u)[0], dec(u)[2], dec(u)[1])),
        ("y_plus_x", lambda u: enc(dec(u)[0], dec(u)[1] + dec(u)[0], dec(u)[2] + dec(u)[0] * (dec(u)[0] - 1))),
        ("y_plus_2z", lambda u: enc(dec(u)[0], dec(u)[1] + 2 * dec(u)[2], dec(u)[2])),
        ("x_plus_2y", lambda u: enc(dec(u)[0] + 2 * dec(u)[1], dec(u)[1], dec(u)[2])),
        ("x_plus_2z", lambda u: enc(dec(u)[0] + 2 * dec(u)[2], dec(u)[1], dec(u)[2])),
    ]
    wits, aps = ap4_wits_and_clauses(64, mul_tw2)
    auts, orbs, omap = compute_orbit_data("Order64Twist2", mul_tw2, gens_tw2)
    tw2_wit = find_witness_mask(mul_tw2, 34)

    extra = f'''private def p64 (x y z : Nat) : Fin 64 := ⟨16 * (x % 4) + 4 * (y % 4) + z % 4, by omega⟩
private def gx (a : Fin 64) : Nat := a.val / 16
private def gy (a : Fin 64) : Nat := (a.val / 4) % 4
private def gz (a : Fin 64) : Nat := a.val % 4

private theorem p64_x (x y z : Nat) : gx (p64 x y z) = x % 4 := by unfold gx p64; dsimp only; omega
private theorem p64_y (x y z : Nat) : gy (p64 x y z) = y % 4 := by unfold gy p64; dsimp only; omega
private theorem p64_z (x y z : Nat) : gz (p64 x y z) = z % 4 := by unfold gz p64; dsimp only; omega

private theorem p64_eq {{x1 y1 z1 x2 y2 z2 : Nat}}
    (hx : x1 % 4 = x2 % 4) (hy : y1 % 4 = y2 % 4) (hz : z1 % 4 = z2 % 4) :
    p64 x1 y1 z1 = p64 x2 y2 z2 := by
  apply Fin.ext; unfold p64; dsimp only; rw [hx, hy, hz]

private theorem p64_eta (a : Fin 64) : p64 (gx a) (gy a) (gz a) = a := by
  apply Fin.ext; unfold p64 gx gy gz; have := a.isLt; dsimp only; omega

private theorem mod4_mul2_add (u v w : Fin 4) :
    (2 * ((u.val + v.val) % 4) * w.val) % 4 = (2 * u.val * w.val + 2 * v.val * w.val) % 4 := by decide +revert

private theorem mod4_mul2_add3 (u v w : Fin 4) (e : Fin 2) :
    (2 * u.val * ((v.val + w.val + 2 * e.val) % 4)) % 4 = (2 * u.val * v.val + 2 * u.val * w.val) % 4 := by decide +revert

private theorem mod4_inv_mul (x y z : Fin 4) :
    ((12 - y.val + 2 * x.val * z.val) % 4 + y.val + 2 * ((4 - x.val) % 4) * z.val) % 4 = 0 := by decide +revert

private theorem mod4_mul_inv (x y z : Fin 4) :
    (y.val + (12 - y.val + 2 * x.val * z.val) % 4 + 2 * x.val * ((12 - z.val + 2 * x.val * y.val) % 4)) % 4 = 0 := by decide +revert

private theorem gx_lt (a : Fin 64) : gx a < 4 := by unfold gx; omega
private theorem gy_lt (a : Fin 64) : gy a < 4 := by unfold gy; omega
private theorem gz_lt (a : Fin 64) : gz a < 4 := by unfold gz; omega

/-- Non-abelian class-2 order-64 exponent-4 group `Twist2` with `G' ≅ Z_2^2` (`|G'| = 4`),
    EXACT SAME order spectrum `(1, 7, 56, 0)` and EXACT SAME `448` unordered 4-APs as `Z_4^3`
    and `H_4^(2)`, yet strict pure-commutator drop `α_4(Twist2) = 34 < 36`! -/
def Twist2 : FinGroup 64 where
  mul a b := p64 (gx a + gx b) (gy a + gy b + 2 * gx a * gz b) (gz a + gz b + 2 * gx a * gy b)
  one := p64 0 0 0
  inv a := p64 (4 - gx a) (12 - gy a + 2 * gx a * gz a) (12 - gz a + 2 * gx a * gy a)
  mul_assoc a b c := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · omega
    · have h1 := mod4_mul2_add ⟨gx a, gx_lt a⟩ ⟨gx b, gx_lt b⟩ ⟨gz c, gz_lt c⟩
      have h2 := mod4_mul2_add3 ⟨gx a, gx_lt a⟩ ⟨gz b, gz_lt b⟩ ⟨gz c, gz_lt c⟩ ⟨(gx b * gy c) % 2, Nat.mod_lt _ (by decide)⟩
      dsimp only at h1 h2
      have hpar : (gz b + gz c + 2 * gx b * gy c) % 4 = (gz b + gz c + 2 * ((gx b * gy c) % 2)) % 4 := by
        have hm : 2 * gx b * gy c = 2 * (gx b * gy c) := by ac_rfl
        omega
      rw [hpar]
      omega
    · have h1 := mod4_mul2_add ⟨gx a, gx_lt a⟩ ⟨gx b, gx_lt b⟩ ⟨gy c, gy_lt c⟩
      have h2 := mod4_mul2_add3 ⟨gx a, gx_lt a⟩ ⟨gy b, gy_lt b⟩ ⟨gy c, gy_lt c⟩ ⟨(gx b * gz c) % 2, Nat.mod_lt _ (by decide)⟩
      dsimp only at h1 h2
      have hpar : (gy b + gy c + 2 * gx b * gz c) % 4 = (gy b + gy c + 2 * ((gx b * gz c) % 2)) % 4 := by
        have hm : 2 * gx b * gz c = 2 * (gx b * gz c) := by ac_rfl
        omega
      rw [hpar]
      omega
  one_mul a := by
    refine Eq.trans ?_ (p64_eta a)
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z] <;> omega
  mul_one a := by
    refine Eq.trans ?_ (p64_eta a)
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z] <;> omega
  inv_mul a := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · have := gx_lt a; omega
    · exact mod4_inv_mul ⟨gx a, gx_lt a⟩ ⟨gy a, gy_lt a⟩ ⟨gz a, gz_lt a⟩
    · exact mod4_inv_mul ⟨gx a, gx_lt a⟩ ⟨gz a, gz_lt a⟩ ⟨gy a, gy_lt a⟩
  mul_inv a := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · have := gx_lt a; omega
    · exact mod4_mul_inv ⟨gx a, gx_lt a⟩ ⟨gy a, gy_lt a⟩ ⟨gz a, gz_lt a⟩
    · exact mod4_mul_inv ⟨gx a, gx_lt a⟩ ⟨gz a, gz_lt a⟩ ⟨gy a, gy_lt a⟩

theorem Twist2_nonabelian : ∃ a b : Fin 64, Twist2.mul a b ≠ Twist2.mul b a :=
  ⟨⟨16, by decide⟩, ⟨4, by decide⟩, by decide⟩

theorem lower_Twist2_34 : Twist2.LowerBound 34 :=
  lowerBound_of_mask Twist2 {hex(tw2_wit)} (by decide) (by decide)
'''
    gen_sharded_group(
        "Order64Twist2", "Twist2", 35, wits, aps, auts, orbs, omap,
        extra, "lower_Twist2_34", 34, (1, 7, 56, 0), 448, max_shard_steps=10000,
    )


if __name__ == "__main__":
    which = sys.argv[1:] or ["z4cube", "h4half", "h4", "twist2"]
    for w in which:
        if w == "z4cube":
            gen_z4cube()
        elif w == "h4half":
            gen_h4half()
        elif w == "h4":
            gen_h4()
        elif w == "twist2":
            gen_twist2()
