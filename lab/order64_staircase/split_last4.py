#!/usr/bin/env python3
"""Split the last 4 ~7K-step shards into <= 4,800-step sub-shards (~2 min each in Lean)
preserving exact theorem signatures of Order64H4Shard2ab, Order64Twist2Shard5b,
Order64H4Shard0, and Order64Twist2Shard4 so ALL cached .oleans remain 100% valid."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_n8_lrat_lean import N8, ROOT, ap4_wits_and_clauses, dec, enc
from gen_h4_twist2_split import solve_orbit_ext
from gen_subshards import write_subshard


def best_split(tag_base: str, aps, target: int, orb: int, base_extras: list[tuple[int, bool]], cands: list[int]):
    used = set(N8) | {v for v, _ in base_extras}
    best = None
    for v in cands:
        if v in used:
            continue
        nvt, _, stt = solve_orbit_ext(f"{tag_base}_v{v}t", aps, target, orb, base_extras + [(v, True)])
        nvf, _, stf = solve_orbit_ext(f"{tag_base}_v{v}f", aps, target, orb, base_extras + [(v, False)])
        mx = max(len(stt), len(stf))
        print(f"  [{tag_base}] v={v:2d}: T={len(stt):,} F={len(stf):,} max={mx:,}", flush=True)
        if best is None or mx < best[0]:
            best = (mx, v, (nvt, stt), (nvf, stf))
        if mx <= 4400:
            break
    assert best is not None
    return best


def write_wrapper_2(mod_name: str, def_mod: str, group_expr: str, target: int, orb: int,
                    base_extras: list[tuple[int, bool]], split_v: int,
                    sub_t: str, sub_f: str, thm_name: str, tot_steps: int):
    hyps = "\n".join(
        f"    (h{idx} : S ⟨{v}, by decide⟩ = {'true' if b else 'false'})"
        for idx, (v, b) in enumerate(base_extras)
    )
    hargs = "".join(f" h{idx}" for idx in range(len(base_extras)))
    hyps_part = ("\n" + hyps) if hyps else ""
    src = f'''/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 balanced 2-way wrapper `{mod_name}` on `v = {split_v}`
({tot_steps:,} trimmed LRAT steps across `{sub_t}` and `{sub_f}`).
-/

import {sub_t}
import {sub_f}

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace {mod_name}

open Order64Abelian LeanLRAT Staircase64SplitEngine {def_mod}

theorem {thm_name} (S : Fin 64 → Bool) (hfree : {group_expr}.AP4Free S)
    (hmatch : ∀ i < 8, S (n8Elems.getD i ⟨0, by decide⟩) = ({orb} : Nat).testBit i){hyps_part} : subsetCard S < {target} := by
  cases hv : S ⟨{split_v}, by decide⟩
  · exact {sub_f}.refute_leaf S hfree hmatch{hargs} hv
  · exact {sub_t}.refute_leaf S hfree hmatch{hargs} hv

end {mod_name}
'''
    p = ROOT / "lean" / f"{mod_name}.lean"
    p.write_text(src, encoding="utf-8")
    print(f"Wrote wrapper {p.name} (split v={split_v}, total={tot_steps:,})", flush=True)


def main() -> int:
    mul_h4 = lambda u, v: enc(dec(u)[0] + dec(v)[0], dec(u)[1] + dec(v)[1], dec(u)[2] + dec(v)[2] + dec(u)[0] * dec(v)[1])
    _, aps_h4 = ap4_wits_and_clauses(64, mul_h4)

    mul_tw2 = lambda u, v: enc(
        dec(u)[0] + dec(v)[0],
        dec(u)[1] + dec(v)[1] + 2 * dec(u)[0] * dec(v)[2],
        dec(u)[2] + dec(v)[2] + 2 * dec(u)[0] * dec(v)[1],
    )
    _, aps_t2 = ap4_wits_and_clauses(64, mul_tw2)

    jobs = [
        ("Order64H4Shard2ab", "Order64H4Def", "H4", aps_h4, 33, 63, [(16, True), (24, False)], "refute_63_16t_24f", [17, 18, 20, 21, 25, 28, 4]),
        ("Order64Twist2Shard5b", "Order64Twist2Def", "Twist2", aps_t2, 35, 255, [(16, True), (17, False)], "refute_255_16t_17f", [18, 20, 21, 24, 25, 4, 1]),
        ("Order64H4Shard0", "Order64H4Def", "H4", aps_h4, 33, 31, [], "refute_31", [16, 17, 20, 4, 5, 1, 24]),
        ("Order64Twist2Shard4", "Order64Twist2Def", "Twist2", aps_t2, 35, 127, [], "refute_127", [16, 17, 20, 4, 5, 1, 24]),
    ]
    all_leaves = []
    for mod, def_mod, gexpr, aps, target, orb, base_ex, thm, cands in jobs:
        print(f"=== Splitting {mod} (orb={orb}, base={base_ex}) ===", flush=True)
        mx, v, (nvt, stt), (nvf, stf) = best_split(mod.lower(), aps, target, orb, base_ex, cands)
        sub_t, sub_f = f"{mod}T", f"{mod}F"
        write_subshard(sub_t, def_mod, gexpr, target, orb, base_ex + [(v, True)], nvt, stt, "refute_leaf")
        write_subshard(sub_f, def_mod, gexpr, target, orb, base_ex + [(v, False)], nvf, stf, "refute_leaf")
        write_wrapper_2(mod, def_mod, gexpr, target, orb, base_ex, v, sub_t, sub_f, thm, len(stt) + len(stf))
        all_leaves.append((len(stt), sub_t))
        all_leaves.append((len(stf), sub_f))
    all_leaves.sort()
    print("SORTED_LEAVES:", [(m, n) for n, m in all_leaves], flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
