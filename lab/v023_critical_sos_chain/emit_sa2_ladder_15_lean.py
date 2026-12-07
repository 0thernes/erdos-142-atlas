#!/usr/bin/env python3
"""Emit lean/SA2UnbrokenLadder15.lean using the shallow radix-trie engine RookFolnerFast.

Certifies exact zero-gap Round-2 Sherali-Adams asymptotic limits via mirror-symmetrized
compact templates for k in {11, 13, 14, 15}:
  k = 11: lim SA_2(H_11(N)) / N = 910 / 1021  (closes the sole hole in k = 3..12!)
  k = 13: lim SA_2(H_13(N)) / N = 1596 / 1753 (prime, new record!)
  k = 14: lim SA_2(H_14(N)) / N = 2041 / 2224 (new record!)
  k = 15: lim SA_2(H_15(N)) / N = 2562 / 2773 (new record!)

Together with prior Lean theorems (k = 3..10, 12), this completes the unbroken 13-rung
exact Rook-Duality ladder lim SA_2(H_k(N))/N = R(k, 2) for EVERY integer 3 <= k <= 15.
"""
from __future__ import annotations

import json
import math
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "lab" / "v023_critical_sos_chain" / "sa2_unbroken_ladder_11_13_14_15.json"
OUT = ROOT / "lean" / "SA2UnbrokenLadder15.lean"


def expand_tpl(k: int, tpl: dict) -> list[tuple[tuple[int, ...], int]]:
    out: list[tuple[tuple[int, ...], int]] = []

    def add_atom(I: list[int], J: list[int], c: int) -> None:
        if not J:
            S = tuple(sorted(set(I)))
            p = () if not S else tuple(x - S[0] for x in S)
            out.append((p, c))
        else:
            j, *js = J
            add_atom(I, js, c)
            add_atom(I + [j], js, -c)

    add_atom(tpl["I"], tpl["J"], tpl["w"] * (k - 1))
    for n in range(k):
        e = tpl["a0"] + n * tpl["d0"]
        if e in tpl["I"]:
            add_atom(tpl["I"], tpl["J"], -tpl["w"])
        elif e not in tpl["J"]:
            add_atom(tpl["I"] + [e], tpl["J"], -tpl["w"])
    return out


def factor_using(ms: list[int], n: int, fuel: int = 20) -> list[int]:
    if n == 1:
        return []
    if n == 0 or not ms or fuel == 0:
        raise ValueError(f"Cannot factor {n} over {ms}")
    m, *rest = ms
    if m >= 2 and n % m == 0:
        return [m] + factor_using(ms, n // m, fuel - 1)
    return factor_using(rest, n, fuel - 1)


def fmt_nat_list(xs: list[int] | tuple[int, ...]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_tpl(t: dict) -> str:
    return (
        f"  {{ w := {t['w']}, a0 := {t['a0']}, d0 := {t['d0']}, "
        f"I := {fmt_nat_list(t['I'])}, J := {fmt_nat_list(t['J'])} }}"
    )


def main() -> None:
    data = json.loads(DATA.read_text(encoding="utf-8"))
    out: list[str] = []
    out.append("import RookFolnerFast")
    out.append("")
    out.append("set_option autoImplicit false")
    out.append("set_option relaxedAutoImplicit false")
    out.append("set_option maxRecDepth 200000")
    out.append("set_option maxHeartbeats 2000000")
    out.append("")
    out.append("namespace SA2UnbrokenLadder15")
    out.append("open SAHierarchyExact (sumR)")
    out.append("open RookFolnerSA")
    out.append("open RookFolnerFast")
    out.append("")
    out.append("/-! # Unbroken Exact Round-2 Sherali–Adams Rook-Duality Ladder (`k = 11, 13, 14, 15`)")
    out.append("")
    out.append("Certifies via the shallow radix-trie Følner engine `RookFolnerFast` (6/6 Lean kernels,")
    out.append("including `nanoda_bin` with `< 200` call-stack depth, zero Mathlib, zero `sorry`,")
    out.append("zero `native_decide`, standard axioms only):")
    out.append("")
    out.append("* `lim_{N → ∞} SA_2(H_11(N)) / N = 910 / 1021` (closing the sole gap in `k = 3..12`),")
    out.append("* `lim_{N → ∞} SA_2(H_13(N)) / N = 1596 / 1753` (prime record),")
    out.append("* `lim_{N → ∞} SA_2(H_14(N)) / N = 2041 / 2224` (record),")
    out.append("* `lim_{N → ∞} SA_2(H_15(N)) / N = 2562 / 2773` (record).")
    out.append("")
    out.append("Together with previously formalized `k = 3..10, 12`, this establishes the unbroken 13-rung")
    out.append("exact Rook-Duality ladder `lim SA_2(H_k(N))/N = R(k, 2)` for every integer `3 ≤ k ≤ 15`.")
    out.append("-/")
    out.append("")

    summary: dict[str, dict] = {}
    for ks in ["11", "13", "14", "15"]:
        v = data[ks]
        k = v["k"]
        M = v["M"]
        ms = v["primes"]
        numR = v["numR"]
        denR = v["denR"]

        # Mirror-symmetrize templates
        ts = list(v["templates"])
        for t in v["templates"]:
            ts.append({
                "w": t["w"],
                "a0": M - (t["a0"] + (k - 1) * t["d0"]),
                "d0": t["d0"],
                "I": [M - x for x in t["I"]],
                "J": [M - x for x in t["J"]],
            })

        pats: dict[tuple[int, ...], int] = defaultdict(int)
        abs_sum = 0
        for t in ts:
            for p, c in expand_tpl(k, t):
                pats[p] += c
                abs_sum += abs(c)

        c0 = pats[()]
        c1 = pats[(0,)]
        assert c0 > 0 and c1 < 0
        assert c0 * denR == (-c1) * numR, f"Ratio mismatch for k={k}: {c0}/{(-c1)} != {numR}/{denR}"
        scale = c0 // numR
        assert c0 == scale * numR and (-c1) == scale * denR

        # Sort canonical nonzero patterns cleanly & collect exact prime basis from gcd(p)
        P_list = sorted(((p, c) for p, c in pats.items() if c != 0), key=lambda x: (len(x[0]), x[0]))
        prime_set: set[int] = set()
        for p, _c in P_list:
            if p in ((), (0,)):
                continue
            g = math.gcd(*p)
            x = g
            d_f = 2
            while d_f * d_f <= x:
                while x % d_f == 0:
                    prime_set.add(d_f)
                    x //= d_f
                d_f += 1
            if x > 1:
                prime_set.add(x)
        ms = sorted(prime_set)
        grps: dict[tuple[int, ...], int] = defaultdict(int)
        cost = 0
        for p, c in P_list:
            if p in ((), (0,)):
                continue
            g = math.gcd(*p)
            assert g > 0
            ps = factor_using(ms, g, 20)
            sh = tuple(x // g for x in p)
            grps[sh] += c
            cost += abs(c) * len(ps)
        assert all(val <= 0 for val in grps.values()), f"Positive group for k={k}"

        summary[ks] = {
            "k": k, "M": M, "ms": ms, "numR": numR, "denR": denR,
            "c0": c0, "den_scaled": -c1, "scale": scale,
            "n_templates": len(ts), "n_patterns": len(P_list),
            "absSum": abs_sum, "cost": cost,
        }

        out.append(f"/-! ## Exact Round-2 Limit for `k = {k}`: `lim SA_2(H_{k}(N)) / N = {numR} / {denR}` -/")
        out.append("")
        out.append(f"def primes_H{k} : List Nat := {fmt_nat_list(ms)}")
        out.append("")
        out.append(f"def templates_H{k} : List SATemplate := [")
        for idx, t in enumerate(ts):
            comma = "," if idx + 1 < len(ts) else ""
            out.append(fmt_tpl(t) + comma)
        out.append("]")
        out.append("")
        out.append(f"def patterns_H{k} : List (List Nat × Int) := [")
        for idx, (p, c) in enumerate(P_list):
            comma = "," if idx + 1 < len(P_list) else ""
            out.append(f"  ({fmt_nat_list(p)}, {c}){comma}")
        out.append("]")
        out.append("")
        out.append(f"private theorem match_H{k}_ok :")
        out.append(f"    checkTemplatesMatchPatList {k} {M} templates_H{k} patterns_H{k} = some {abs_sum} := by decide")
        out.append("")
        out.append(f"private theorem cost_H{k}_ok :")
        out.append(f"    checkAndCostPatternsFast primes_H{k} {c0} ({c1}) patterns_H{k} = some {cost} := by decide")
        out.append("")
        out.append(f"private theorem primes_H{k}_ge2 : ∀ p ∈ primes_H{k}, 2 ≤ p := by")
        out.append(f"  intro p hp; simp only [primes_H{k}, List.mem_cons, List.not_mem_nil, or_false] at hp; omega")
        out.append("")
        out.append(f"/-- **EXACT ZERO-GAP ROUND-2 LIMIT FOR `k = {k}`:**")
        out.append(f"    (1) Lower bound for every `N`: `SA_2(H_{k}(N)) / N ≥ {numR} / {denR}` (Rook-Placement law);")
        out.append(f"    (2) Upper bound for every `m ≥ 1` and explicit `N ≥ N_0(m)`:")
        out.append(f"        `SA_2(H_{k}(N)) / N ≤ {numR} / {denR} + 1 / m`. -/")
        out.append(f"theorem sa2_H{k}_exact_limit_{numR}_over_{denR} :")
        out.append(f"    (∀ N : Nat, SARoundSymFeasible {k} 2 N {denR} (rookY {k} 2) ∧")
        out.append(f"      sumR N (fun i => rookY {k} 2 [i]) = ({numR} : Int) * (N : Int)) ∧")
        out.append(f"    (∀ m : Nat, 1 ≤ m →")
        out.append(f"      ∀ N : Nat, max ({M} + 1) ({abs_sum * M} + 1) * (listProd primes_H{k}) ^ (2 * ({cost} + 1) * m) ≤ N →")
        out.append(f"        ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible {k} 2 N D y →")
        out.append(f"          ({denR} : Int) * (m : Int) * sumR N (fun i => y [i]) ≤")
        out.append(f"            (({numR} : Int) * (m : Int) + ({denR} : Int)) * (N : Int) * (D : Int)) := by")
        out.append(f"  constructor")
        out.append(f"  · intro N")
        out.append(f"    have hrook := rook_sa_lower_all_k_r {k} 2 N (by decide)")
        out.append(f"    have hD : rookD {k} 2 = {denR} := by decide")
        out.append(f"    have hNum : rookNum {k} 2 = {numR} := by decide")
        out.append(f"    rw [hD, hNum] at hrook; exact hrook")
        out.append(f"  · intro m hm N hN D y hfeas")
        out.append(f"    have hub := certified_folner_upper_limit_fast {k} {M} primes_H{k} primes_H{k}_ge2 (by decide)")
        out.append(f"      {c0} {-c1} (by decide) templates_H{k} patterns_H{k} {abs_sum} {cost} match_H{k}_ok cost_H{k}_ok")
        out.append(f"      m hm N hN D y hfeas")
        out.append(f"    have hsc : ({scale} : Int) * (({denR} : Int) * (m : Int) * sumR N (fun i => y [i])) ≤")
        out.append(f"        ({scale} : Int) * ((({numR} : Int) * (m : Int) + ({denR} : Int)) * (N : Int) * (D : Int)) := by")
        out.append(f"      have hmul1 : ({scale} : Int) * ({denR} : Int) = ({-c1} : Int) := by decide")
        out.append(f"      have hmul2 : ({scale} : Int) * ({numR} : Int) = ({c0} : Int) := by decide")
        out.append(f"      have hl : ({scale} : Int) * (({denR} : Int) * (m : Int) * sumR N (fun i => y [i])) =")
        out.append(f"          ({-c1} : Int) * (m : Int) * sumR N (fun i => y [i]) := by")
        out.append(f"        rw [← Int.mul_assoc, ← Int.mul_assoc, hmul1]")
        out.append(f"      have hr : ({scale} : Int) * ((({numR} : Int) * (m : Int) + ({denR} : Int)) * (N : Int) * (D : Int)) =")
        out.append(f"          (({c0} : Int) * (m : Int) + ({-c1} : Int)) * (N : Int) * (D : Int) := by")
        out.append(f"        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, hmul2, hmul1]")
        out.append(f"      rw [hl, hr]; exact hub")
        out.append(f"    exact Int.le_of_mul_le_mul_left hsc (by decide : (0 : Int) < ({scale} : Int))")
        out.append("")

    out.append("/-! ## Unified Record Ladder Theorem (`k ∈ {11, 13, 14, 15}`) & Live Negative Tamper Controls -/")
    out.append("")
    out.append("/-- **COMBINED LINK-3 RECORD THEOREM:**")
    out.append("    Simultaneously certifies the exact zero-gap Round-2 Sherali–Adams Rook-Duality limits")
    out.append("    at `k = 11 (910/1021)`, `k = 13 (1596/1753)`, `k = 14 (2041/2224)`, and `k = 15 (2562/2773)`,")
    out.append("    completing the unbroken 13-rung exact ladder `k = 3..15`! -/")
    out.append("theorem sa2_record_rungs_11_13_14_15 :")
    out.append("    (rookNum 11 2 = 910 ∧ rookD 11 2 = 1021) ∧")
    out.append("    (rookNum 13 2 = 1596 ∧ rookD 13 2 = 1753) ∧")
    out.append("    (rookNum 14 2 = 2041 ∧ rookD 14 2 = 2224) ∧")
    out.append("    (rookNum 15 2 = 2562 ∧ rookD 15 2 = 2773) ∧")
    out.append("    (checkTemplatesMatchPatList 11 33 templates_H11 patterns_H11).isSome = true ∧")
    out.append("    (checkAndCostPatternsFast primes_H11 101920 (-114352) patterns_H11).isSome = true ∧")
    out.append("    (checkTemplatesMatchPatList 13 52 templates_H13 patterns_H13).isSome = true ∧")
    out.append("    (checkAndCostPatternsFast primes_H13 157550736 (-173049148) patterns_H13).isSome = true ∧")
    out.append("    (checkTemplatesMatchPatList 14 27 templates_H14 patterns_H14).isSome = true ∧")
    out.append("    (checkAndCostPatternsFast primes_H14 355134 (-386976) patterns_H14).isSome = true ∧")
    out.append("    (checkTemplatesMatchPatList 15 28 templates_H15 patterns_H15).isSome = true ∧")
    out.append("    (checkAndCostPatternsFast primes_H15 14280588 (-15456702) patterns_H15).isSome = true := by")
    out.append("  refine ⟨by decide, by decide, by decide, by decide,")
    out.append("    by rw [match_H11_ok]; rfl, by rw [cost_H11_ok]; rfl,")
    out.append("    by rw [match_H13_ok]; rfl, by rw [cost_H13_ok]; rfl,")
    out.append("    by rw [match_H14_ok]; rfl, by rw [cost_H14_ok]; rfl,")
    out.append("    by rw [match_H15_ok]; rfl, by rw [cost_H15_ok]; rfl⟩")
    out.append("")
    out.append("/-- Negative tamper control 1: tightening `k = 11` numerator by 1 (`101919/114352 < 910/1021`) is rejected. -/")
    out.append("theorem tamper_H11_tighter_rejected :")
    out.append("    checkAndCostPatternsFast primes_H11 101919 (-114352) patterns_H11 = none := by decide")
    out.append("")
    out.append("/-- Negative tamper control 2: dropping the first template from `k = 15` fails the trie identity check. -/")
    out.append("theorem tamper_H15_dropped_tpl_rejected :")
    out.append("    checkTemplatesMatchPatList 15 28 templates_H15.tail patterns_H15 = none := by decide")
    out.append("")
    out.append("end SA2UnbrokenLadder15")
    out.append("")

    OUT.write_text("\n".join(out), encoding="utf-8")
    print(f"Wrote {OUT} ({OUT.stat().st_size:,} bytes, {len(out)} lines)")
    for ks, s in summary.items():
        print(f"  k={ks}: {s['numR']}/{s['denR']} (scale={s['scale']}, tpls={s['n_templates']}, pats={s['n_patterns']}, absSum={s['absSum']}, cost={s['cost']})")


if __name__ == "__main__":
    main()
