#!/usr/bin/env python3
"""Split the two largest LRAT shards (`Order64H4Shard2` m=63 and `Order64Twist2Shard5` m=255)
into compact sub-shards (every sub-shard <= 7,247 steps, ~2-4 min in Lean, < 1.3 MB)
while preserving the exact exported `refute_63` and `refute_255` theorem signatures so
all previously compiled shards and master modules stay 100% cache-valid."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_n8_lrat_lean import ROOT, ap4_wits_and_clauses, dec, enc, fmt_aut_table, fmt_lrat_defs
from gen_h4_twist2_split import solve_orbit_ext


def lean_extras_lit(extras: list[tuple[int, bool]]) -> str:
    return "[" + ", ".join(f"({v}, {'true' if b else 'false'})" for v, b in extras) + "]"


def write_subshard(
    mod_name: str,
    def_mod: str,
    group_expr: str,
    target: int,
    orb: int,
    extras: list[tuple[int, bool]],
    nv: int,
    steps: list[tuple[int, list[int], list[int]]],
    thm_name: str,
):
    ex_str = lean_extras_lit(extras)
    hyps = "\n".join(
        f"    (h{idx} : S ⟨{v}, by decide⟩ = {'true' if b else 'false'})"
        for idx, (v, b) in enumerate(extras)
    )
    # Build proof of ∀ p ∈ extras, S ⟨p.1 % 64, _⟩ = p.2
    cases_arms = []
    for idx, (v, b) in enumerate(extras):
        cases_arms.append(f"  · exact h{idx}")
    if len(extras) == 1:
        extra_pf = f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n  subst hp; exact h0"
    else:
        ors = " | ".join(["rfl"] * len(extras))
        extra_pf = (
            f"  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
            f"  rcases hp with {ors}\n"
            + "\n".join(cases_arms)
        )
    src = f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 compact sub-shard `{mod_name}` for `{group_expr}` orbit `m = {orb}`
with extra unit constraints `{extras}` ({len(steps):,} trimmed LRAT steps).
-/

import {def_mod}

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace {mod_name}

open Order64Abelian LeanLRAT Staircase64SplitEngine {def_mod}

{fmt_lrat_defs("lrat_sub", steps, chunk_size=200, public=False)}

private theorem chk_sub : checkLRAT {nv} (groupN8CNFExt {group_expr} {def_mod}.ap4Wits {target} {orb} {ex_str}) lrat_sub = true := by decide

theorem {thm_name} (S : Fin 64 → Bool) (hfree : {group_expr}.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = ({orb} : Nat).testBit i)
{hyps} : subsetCard S < {target} := by
  refine n8_orbit_lrat_sound_ext {group_expr} {def_mod}.ap4Wits {target} {orb} {ex_str} {nv} lrat_sub chk_sub S hfree hmatch (fun p hp => ?_)
{extra_pf}

end {mod_name}
'''
    p = ROOT / "lean" / f"{mod_name}.lean"
    p.write_text(src, encoding="utf-8")
    print(f"Wrote {p.name} ({p.stat().st_size:,} B, {len(steps):,} steps)", flush=True)


def main() -> int:
    # 1. Split Order64H4Shard2 (m=63) into 4 fast sub-shards (<= 6,657 steps each!)
    mul_h4 = lambda u, v: enc(dec(u)[0] + dec(v)[0], dec(u)[1] + dec(v)[1], dec(u)[2] + dec(v)[2] + dec(u)[0] * dec(v)[1])
    _, aps_h4 = ap4_wits_and_clauses(64, mul_h4)
    h4_specs = [
        ("Order64H4Shard2aa", [(16, True), (24, True)], "refute_63_16t_24t"),
        ("Order64H4Shard2ab", [(16, True), (24, False)], "refute_63_16t_24f"),
        ("Order64H4Shard2ba", [(16, False), (17, True)], "refute_63_16f_17t"),
        ("Order64H4Shard2bb", [(16, False), (17, False)], "refute_63_16f_17f"),
    ]
    h4_tot = 0
    for mod, ex, thm in h4_specs:
        nv, _, steps = solve_orbit_ext(mod.lower(), aps_h4, 33, 63, ex)
        h4_tot += len(steps)
        write_subshard(mod, "Order64H4Def", "H4", 33, 63, ex, nv, steps, thm)

    h4_wrap = f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 wrapper shard `Order64H4Shard2` combining the 4 balanced
bit-split sub-shards for `H_4` orbit `m = 63` ({h4_tot:,} trimmed LRAT steps total, max 6,657/shard).
-/

import Order64H4Shard2aa
import Order64H4Shard2ab
import Order64H4Shard2ba
import Order64H4Shard2bb

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64H4Shard2

open Order64Abelian LeanLRAT Staircase64SplitEngine Order64H4Def

theorem refute_63 (S : Fin 64 → Bool) (hfree : H4.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (63 : Nat).testBit i) : subsetCard S < 33 := by
  cases h16 : S ⟨16, by decide⟩
  · cases h17 : S ⟨17, by decide⟩
    · exact Order64H4Shard2bb.refute_63_16f_17f S hfree hmatch h16 h17
    · exact Order64H4Shard2ba.refute_63_16f_17t S hfree hmatch h16 h17
  · cases h24 : S ⟨24, by decide⟩
    · exact Order64H4Shard2ab.refute_63_16t_24f S hfree hmatch h16 h24
    · exact Order64H4Shard2aa.refute_63_16t_24t S hfree hmatch h16 h24

end Order64H4Shard2
'''
    (ROOT / "lean" / "Order64H4Shard2.lean").write_text(h4_wrap, encoding="utf-8")
    print(f"Wrote Order64H4Shard2.lean wrapper ({h4_tot:,} total steps across 4 sub-shards)", flush=True)

    # 2. Split Order64Twist2Shard5 (m=255 + stabilizer 16=T) into 2 fast sub-shards (6,559 + 7,247 steps!)
    mul_tw2 = lambda u, v: enc(
        dec(u)[0] + dec(v)[0],
        dec(u)[1] + dec(v)[1] + 2 * dec(u)[0] * dec(v)[2],
        dec(u)[2] + dec(v)[2] + 2 * dec(u)[0] * dec(v)[1],
    )
    _, aps_t2 = ap4_wits_and_clauses(64, mul_tw2)
    t2_specs = [
        ("Order64Twist2Shard5a", [(16, True), (17, True)], "refute_255_16t_17t"),
        ("Order64Twist2Shard5b", [(16, True), (17, False)], "refute_255_16t_17f"),
    ]
    t2_tot = 0
    for mod, ex, thm in t2_specs:
        nv, _, steps = solve_orbit_ext(mod.lower(), aps_t2, 35, 255, ex)
        t2_tot += len(steps)
        write_subshard(mod, "Order64Twist2Def", "Twist2", 35, 255, ex, nv, steps, thm)

    f_id = tuple(range(64))
    f_yx = tuple(enc(dec(u)[0], dec(u)[1] + dec(u)[0], dec(u)[2] + dec(u)[0] * (dec(u)[0] - 1)) for u in range(64))
    f_zx = tuple(enc(dec(u)[0], dec(u)[1] + dec(u)[0] * (dec(u)[0] - 1), dec(u)[2] + dec(u)[0]) for u in range(64))
    f_yzx = tuple(f_zx[f_yx[u]] for u in range(64))
    stab_tabs = [f_id, f_yx, f_zx, f_yzx]

    t2_wrap = f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 wrapper shard `Order64Twist2Shard5` combining free `m = 255`
stabilizer symmetry (`16 ∈ S`) with a balanced 2-way split on `v = 17` ({t2_tot:,} trimmed LRAT steps total).
-/

import Staircase64M255Split
import Order64Twist2Shard5a
import Order64Twist2Shard5b

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Order64Twist2Shard5

open Order64Abelian LeanLRAT Staircase64SplitEngine Staircase64M255Split Order64Twist2Def

{fmt_aut_table("stab_255", stab_tabs)}

theorem refute_255 (S : Fin 64 → Bool) (hfree : Twist2.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = (255 : Nat).testBit i) : subsetCard S < 35 := by
  refine n8_m255_reduce_v0 Twist2 35 (by decide) ⟨16, by decide⟩ stab_255_auts (by decide) ?_ S hfree hmatch
  intro S'' hfree'' hmatch'' h16
  cases h17 : S'' ⟨17, by decide⟩
  · exact Order64Twist2Shard5b.refute_255_16t_17f S'' hfree'' hmatch'' h16 h17
  · exact Order64Twist2Shard5a.refute_255_16t_17t S'' hfree'' hmatch'' h16 h17

end Order64Twist2Shard5
'''
    (ROOT / "lean" / "Order64Twist2Shard5.lean").write_text(t2_wrap, encoding="utf-8")
    print(f"Wrote Order64Twist2Shard5.lean wrapper ({t2_tot:,} total steps across 2 sub-shards)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
