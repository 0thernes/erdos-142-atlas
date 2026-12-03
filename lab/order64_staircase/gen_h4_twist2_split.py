#!/usr/bin/env python3
"""Generate compact, balanced zero-Mathlib Lean 4.35.0 shards using `Staircase64SplitEngine`
for the two non-abelian flagship groups of the Order-64 Commutator Rigidity Staircase:
  - Order64H4     (H_4,    G' = Z_4,   exp 8, spec (1,7,40,16), 832 4-APs -> alpha_4 = 32)
  - Order64Twist2 (Twist2, G' = Z_2^2, exp 4, spec (1,7,56,0),  448 4-APs -> alpha_4 = 34,
                   using free m=255 stabilizer symmetry `16 in S` cutting m=255 from 27,773 -> 13,074!)
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_n8_lrat_lean import (
    CADICAL,
    FREE56_TREE,
    N8,
    ROOT,
    TMP,
    ap4_wits_and_clauses,
    compute_orbit_data,
    compute_orbit_data_from_tables,
    dec,
    dimacs_to_lean_lit,
    discover_full_aut_h4,
    enc,
    find_witness_mask,
    fmt_aut_table,
    fmt_lrat_defs,
    fmt_omap,
    fmt_wits_def,
    tot_encode,
)


def solve_orbit_ext(tag: str, aps: list[list[int]], target: int, mask: int, extras: list[tuple[int, bool]]):
    units = [[(N8[i] + 1) if ((mask >> i) & 1) else -(N8[i] + 1)] for i in range(8)]
    ex_units = [[(v + 1) if b else -(v + 1)] for v, b in extras]
    p = mask.bit_count()
    cap = 56 - (target - p)
    _, tot_cl, nv = tot_encode(FREE56_TREE, cap, True, 64)
    clauses = aps + units + ex_units + tot_cl
    num_init = len(clauses)
    cnf_path = TMP / f"{tag}.cnf"
    lrat_path = TMP / f"{tag}.lrat"
    with cnf_path.open("w", encoding="ascii") as f:
        f.write(f"p cnf {nv} {num_init}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    best_steps = None
    best_cfg = "plain"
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
        cur_steps = []
        for old in kept_ids:
            lits, hints = adds[old]
            cur_steps.append(
                (remap[old], [dimacs_to_lean_lit(x) for x in lits], [h if h <= num_init else remap[h] for h in hints])
            )
        if best_steps is None or len(cur_steps) < len(best_steps):
            best_steps = cur_steps
            best_cfg = cfg_name
            lrat_path.write_bytes(cur_lrat.read_bytes())
    assert best_steps is not None, f"CaDiCaL failed on {tag}"
    print(f"  [{tag}] mask={mask} extras={extras}: nv={nv} init={num_init} trimmed={len(best_steps):,} ({best_cfg}, {time.time()-t0:.2f}s)", flush=True)
    return nv, num_init, best_steps


def emit_split_group(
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
    m255_sym: tuple[int, list[tuple[int, ...]]] | None = None,
    max_shard_steps: int = 6500,
):
    # Clean old shards
    for old in (ROOT / "lean").glob(f"{mod_prefix}Shard*.lean"):
        old.unlink()

    proofs: dict[int, tuple[int, list[tuple[int, list[int], list[int]]], list[tuple[int, bool]]]] = {}
    tot_steps = 0
    for orb in orbs:
        extras = [(m255_sym[0], True)] if (m255_sym is not None and orb == 255) else []
        nv, ni, steps = solve_orbit_ext(f"{mod_prefix.lower()}_m{orb}", aps, target, orb, extras)
        proofs[orb] = (nv, steps, extras)
        tot_steps += len(steps)

    # Bin-pack orbits into balanced shards <= max_shard_steps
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
        f"import Staircase64SplitEngine\n\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n\nnamespace {def_mod}\nopen Order64Abelian LeanLRAT Staircase64SplitEngine\n\n{def_body}\nend {def_mod}\n",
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

open Order64Abelian LeanLRAT Staircase64SplitEngine {def_mod}
''']
        for orb in sorbs:
            nv, steps, extras = proofs[orb]
            sparts.append(fmt_lrat_defs(f"lrat_{orb}", steps, chunk_size=200, public=False))
            if extras:
                v0, stab_tabs = m255_sym
                sparts.append(fmt_aut_table(f"stab_{orb}", stab_tabs))
                sparts.append(
                    f"private theorem chk_{orb} : checkLRAT {nv} (groupN8CNFExt {group_expr} {def_mod}.ap4Wits {target} {orb} [({v0}, true)]) lrat_{orb} = true := by decide\n"
                )
                sparts.append(
                    f"theorem refute_{orb} (S : Fin 64 → Bool) (hfree : {group_expr}.AP4Free S)\n"
                    f"    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = ({orb} : Nat).testBit i) : subsetCard S < {target} :=\n"
                    f"  n8_m255_extra_unit_sound {group_expr} {def_mod}.ap4Wits {target} (by decide) ⟨{v0}, by decide⟩ stab_{orb}_auts (by decide) {nv} lrat_{orb} chk_{orb} S hfree hmatch\n"
                )
            else:
                sparts.append(
                    f"private theorem chk_{orb} : checkLRAT {nv} (groupN8CNFExt {group_expr} {def_mod}.ap4Wits {target} {orb} []) lrat_{orb} = true := by decide\n"
                )
                sparts.append(
                    f"theorem refute_{orb} (S : Fin 64 → Bool) (hfree : {group_expr}.AP4Free S)\n"
                    f"    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = ({orb} : Nat).testBit i) : subsetCard S < {target} :=\n"
                    f"  n8_orbit_lrat_sound_ext {group_expr} {def_mod}.ap4Wits {target} {orb} [] {nv} lrat_{orb} chk_{orb} S hfree hmatch (fun _ h => by cases h)\n"
                )
        sparts.append(f"end {smod}\n")
        spath = ROOT / "lean" / f"{smod}.lean"
        spath.write_text("\n".join(sparts), encoding="utf-8")
        print(f"Wrote {spath} ({spath.stat().st_size:,} bytes, orbs={sorbs}, steps={s_steps:,})", flush=True)

    imports_str = "\n".join(f"import {sm}" for sm in shard_mods)
    opens_str = " ".join(["Order64Abelian", "LeanLRAT", "Staircase64SplitEngine", def_mod] + shard_mods)
    cases_str = " | ".join(["rfl"] * len(orbs))
    orb_to_mod = {orb: shard_mods[si] for si, sorbs in enumerate(shards) for orb in sorbs}
    arms = "".join(
        f"  · exact {orb_to_mod[orb]}.refute_{orb} S hfree hmatch\n"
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
  apply upperBound_of_n8_orbits_gen {group_expr} {target} (by decide) g_auts g_orbs g_omap
    (by decide) (by decide) (by decide)
  intro orb horb S hfree hmatch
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
    emit_split_group(
        "Order64H4", "H4", 33, wits, aps, auts, orbs, omap,
        "", "lower_H4_32", 32, (1, 7, 40, 16), 832, m255_sym=None, max_shard_steps=6500,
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

    # 4 stabilizer automorphisms preserving N_8 setwise and mapping 16=(1,0,0) across all 4 x-odd N_8 cosets!
    f_id = tuple(range(64))
    f_yx = tuple(enc(dec(u)[0], dec(u)[1] + dec(u)[0], dec(u)[2] + dec(u)[0] * (dec(u)[0] - 1)) for u in range(64))
    f_zx = tuple(enc(dec(u)[0], dec(u)[1] + dec(u)[0] * (dec(u)[0] - 1), dec(u)[2] + dec(u)[0]) for u in range(64))
    f_yzx = tuple(f_zx[f_yx[u]] for u in range(64))
    stab_tabs = [f_id, f_yx, f_zx, f_yzx]
    # Verify locally before emitting!
    for tab in stab_tabs:
        assert len(set(tab)) == 64
        assert all(tab[mul_tw2(a, b)] == mul_tw2(tab[a], tab[b]) for a in range(64) for b in range(64))
        assert all(tab[x] in N8 for x in N8)
    covered = {mul_tw2(t, tab[16]) for tab in stab_tabs for t in N8}
    assert covered == {u for u in range(64) if (u // 16) % 2 == 1}, f"Incomplete x-odd cover: {len(covered)}"
    print("Twist2 m=255 stabilizer 4-aut x-odd cover verified (32/32)!", flush=True)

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
    emit_split_group(
        "Order64Twist2", "Twist2", 35, wits, aps, auts, orbs, omap,
        extra, "lower_Twist2_34", 34, (1, 7, 56, 0), 448, m255_sym=(16, stab_tabs), max_shard_steps=6500,
    )


if __name__ == "__main__":
    gen_h4()
    gen_twist2()
