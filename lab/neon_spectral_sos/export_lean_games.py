#!/usr/bin/env python3
"""
Export balanced StratBST strategy DAGs for:
  1. Avoider-Enforcer k=3 Non-Monotonicity Paradox (N=5,6,7 Avoider-first; N=5,6,7,8 Enforcer-first)
  2. Maker-Breaker k=3 exact thresholds N_MB1(3) = 5 & N_MB2(3) = 10 for ALL N : Nat
  3. Maker-Breaker k=4 Maker-first exact threshold N_MB1(4) = 13 for ALL N : Nat
  4. Maker-Breaker k=4 Breaker-first exact threshold N_MB2(4) = 17 for ALL N : Nat (separate module!)
to true O(|S| log |S|) pure-kernel zero-axiom Lean 4.35.0!
"""
import json
import sys
from pathlib import Path

sys.setrecursionlimit(200000)

ROOT = Path(__file__).resolve().parent
RES = ROOT / "results"
LEAN_DIR = ROOT / "lean" / "NeonSpectralSos"


def build_bst_expr(moves, lo: int, hi: int) -> str:
    if lo >= hi:
        return ".leaf"
    mid = (lo + hi) // 2
    a, b, mv = moves[mid]
    left = build_bst_expr(moves, lo, mid)
    right = build_bst_expr(moves, mid + 1, hi)
    return f"(.node {a} {b} {mv} {left} {right})"


def fmt_bst_def(name: str, moves) -> str:
    # For small trees emit directly; for larger trees build via tiny balanced chunks to avoid deep parser nesting
    n = len(moves)
    if n <= 600:
        return f"def {name} : StratBST :=\n  {build_bst_expr(moves, 0, n)}\n"
    # Split into balanced top levels so each Lean def is small & fast to elaborate!
    out = []
    def emit_rec(tag: str, lo: int, hi: int) -> str:
        if hi - lo <= 300:
            return build_bst_expr(moves, lo, hi)
        mid = (lo + hi) // 2
        a, b, mv = moves[mid]
        lt = emit_rec(tag + "L", lo, mid)
        rt = emit_rec(tag + "R", mid + 1, hi)
        out.append(f"private def {tag} : StratBST := .node {a} {b} {mv} {lt} {rt}")
        return tag
    top = emit_rec(name + "_root", 0, n)
    out.append(f"def {name} : StratBST := {top}")
    return "\n".join(out) + "\n"


def load_strat(name: str):
    d = json.loads((RES / name).read_text(encoding="utf-8"))
    moves = sorted((int(a), int(b), int(mv)) for a, b, mv in d["moves"])
    return d["N"], d["k"], d["start_turn"], d["winner"], moves


def solve_mb_small(N: int, k: int, start_turn: int):
    lines = []
    for a in range(N):
        for d in range(1, N):
            if a + (k - 1) * d >= N:
                break
            m = 0
            for j in range(k):
                m |= 1 << (a + j * d)
            lines.append(m)
    all_mask = (1 << N) - 1
    order = sorted(range(N), key=lambda i: (-sum(1 for m in lines if (m >> i) & 1), abs(2 * i - (N - 1))))
    tt = {}

    def has_ap(s):
        return any((s & m) == m for m in lines)

    def any_live(br):
        return any((br & m) == 0 for m in lines)

    def solve(mk, br, turn):
        if has_ap(mk):
            return 1
        avail = all_mask & ~(mk | br)
        if avail == 0 or not any_live(br):
            return -1
        key = (mk, br, turn)
        if key in tt:
            return tt[key][0]
        if turn == 0:
            for mv in order:
                if (avail >> mv) & 1:
                    if solve(mk | (1 << mv), br, 1) == 1:
                        tt[key] = (1, mv)
                        return 1
            tt[key] = (-1, -1)
            return -1
        else:
            for mv in order:
                if (avail >> mv) & 1:
                    if solve(mk, br | (1 << mv), 0) == -1:
                        tt[key] = (-1, mv)
                        return -1
            tt[key] = (1, -1)
            return 1

    w = solve(0, 0, start_turn)
    strat = {}
    stack = [(0, 0, start_turn)]
    seen = set()
    while stack:
        mk, br, turn = stack.pop()
        if has_ap(mk):
            continue
        avail = all_mask & ~(mk | br)
        if avail == 0 or not any_live(br):
            continue
        if (mk, br, turn) in seen:
            continue
        seen.add((mk, br, turn))
        if (w == 1 and turn == 0) or (w == -1 and turn == 1):
            _, mv = tt[(mk, br, turn)]
            strat[(mk, br)] = mv
            if turn == 0:
                stack.append((mk | (1 << mv), br, 1))
            else:
                stack.append((mk, br | (1 << mv), 0))
        else:
            for mv in range(N):
                if (avail >> mv) & 1:
                    if turn == 0:
                        stack.append((mk | (1 << mv), br, 1))
                    else:
                        stack.append((mk, br | (1 << mv), 0))
    return w, sorted((a, b, mv) for (a, b), mv in strat.items())


def main():
    lines = [
        "import NeonSpectralSos.PositionalGamesDag",
        "",
        "/-!",
        "# Kernel-Proved Positional `k`-AP Game Theorems (O(|S| log |S|) Pure Kernel, Zero Axioms!)",
        "-/",
        "",
        "namespace NeonSpectralSos",
        "",
        "set_option maxRecDepth 64000",
        "set_option maxHeartbeats 80000000",
        "",
    ]

    ae_specs = [
        ("ae3_N5_af", "ae3_N5_af.json", "EnforcerWins", "enforcerWins_of_dag", "false"),
        ("ae3_N6_af", "ae3_N6_af.json", "AvoiderWins", "avoiderWins_of_dag", "false"),
        ("ae3_N7_af", "ae3_N7_af.json", "EnforcerWins", "enforcerWins_of_dag", "false"),
        ("ae3_N5_ef", "ae3_N5_ef.json", "AvoiderWins", "avoiderWins_of_dag", "true"),
        ("ae3_N6_ef", "ae3_N6_ef.json", "EnforcerWins", "enforcerWins_of_dag", "true"),
        ("ae3_N7_ef", "ae3_N7_ef.json", "AvoiderWins", "avoiderWins_of_dag", "true"),
        ("ae3_N8_ef", "ae3_N8_ef.json", "EnforcerWins", "enforcerWins_of_dag", "true"),
    ]
    for name, fname, pred, thm, turn_s in ae_specs:
        N, k, st, w, moves = load_strat(fname)
        lines.append(fmt_bst_def(f"bst_{name}", moves))
        lines.append(f"theorem {name}_wins : {pred} {N} {k} 0 0 {turn_s} :=")
        lines.append(f"  {thm} (by omega) bst_{name} {turn_s} rfl")
        lines.append("")

    lines.extend([
        "/-- **THEOREM (Avoider–Enforcer `k = 3` Strict Non-Monotonicity Paradox, Avoider-First):** -/",
        "theorem ae3_nonmonotonic_paradox_avoider_first :",
        "    EnforcerWins 5 3 0 0 false ∧ AvoiderWins 6 3 0 0 false ∧ EnforcerWins 7 3 0 0 false :=",
        "  ⟨ae3_N5_af_wins, ae3_N6_af_wins, ae3_N7_af_wins⟩",
        "",
        "/-- **THEOREM (Avoider–Enforcer `k = 3` Strict Non-Monotonicity Paradox, Enforcer-First):** -/",
        "theorem ae3_nonmonotonic_paradox_enforcer_first :",
        "    AvoiderWins 5 3 0 0 true ∧ EnforcerWins 6 3 0 0 true ∧",
        "    AvoiderWins 7 3 0 0 true ∧ EnforcerWins 8 3 0 0 true :=",
        "  ⟨ae3_N5_ef_wins, ae3_N6_ef_wins, ae3_N7_ef_wins, ae3_N8_ef_wins⟩",
        "",
    ])

    for N, turn_i, turn_s, expected_w in [(4, 0, "false", -1), (5, 0, "false", 1), (9, 1, "true", -1), (10, 1, "true", 1)]:
        w, moves = solve_mb_small(N, 3, turn_i)
        assert w == expected_w
        tag = f"mb3_N{N}_{'mf' if turn_i == 0 else 'bf'}"
        lines.append(fmt_bst_def(f"bst_{tag}", moves))
        if w == 1:
            lines.append(f"theorem {tag}_wins : MakerWins {N} 3 0 0 {turn_s} :=")
            lines.append(f"  makerWins_of_dag (by omega) bst_{tag} {turn_s} rfl")
        else:
            lines.append(f"theorem {tag}_wins : BreakerWins {N} 3 0 0 {turn_s} :=")
            lines.append(f"  breakerWins_of_dag (by omega) bst_{tag} {turn_s} rfl")
        lines.append("")

    lines.extend([
        "/-- **THEOREM (Exact `3`-AP Maker–Breaker Maker-First Threshold `N_MB1(3) = 5` for ALL `N : Nat`):** -/",
        "theorem mb3_maker_first_threshold (N : Nat) :",
        "    MakerWins N 3 0 0 false ↔ 5 ≤ N := by",
        "  constructor",
        "  · intro hm",
        "    by_cases h5 : 5 ≤ N",
        "    · exact h5",
        "    · exfalso; exact not_maker_and_breaker hm (breakerWins_anti_mono (by omega) mb3_N4_mf_wins)",
        "  · intro h5; exact makerWins_mono h5 mb3_N5_mf_wins",
        "",
        "/-- **THEOREM (Exact `3`-AP Maker–Breaker Breaker-First Threshold `N_MB2(3) = 10` for ALL `N : Nat`):** -/",
        "theorem mb3_breaker_first_threshold (N : Nat) :",
        "    MakerWins N 3 0 0 true ↔ 10 ≤ N := by",
        "  constructor",
        "  · intro hm",
        "    by_cases h10 : 10 ≤ N",
        "    · exact h10",
        "    · exfalso; exact not_maker_and_breaker hm (breakerWins_anti_mono (by omega) mb3_N9_bf_wins)",
        "  · intro h10; exact makerWins_mono h10 mb3_N10_bf_wins",
        "",
    ])

    for fname, tag in [("mb4_N12_mf.json", "mb4_N12_mf"), ("mb4_N13_mf.json", "mb4_N13_mf")]:
        N, k, st, w, moves = load_strat(fname)
        lines.append(fmt_bst_def(f"bst_{tag}", moves))
        if w == 1:
            lines.append(f"theorem {tag}_wins : MakerWins {N} 4 0 0 false :=")
            lines.append(f"  makerWins_of_dag (by omega) bst_{tag} false rfl")
        else:
            lines.append(f"theorem {tag}_wins : BreakerWins {N} 4 0 0 false :=")
            lines.append(f"  breakerWins_of_dag (by omega) bst_{tag} false rfl")
        lines.append("")

    lines.extend([
        "/-- **THEOREM (Exact `4`-AP Maker–Breaker Maker-First Threshold `N_MB1(4) = 13` for ALL `N : Nat`):** -/",
        "theorem mb4_maker_first_threshold (N : Nat) :",
        "    MakerWins N 4 0 0 false ↔ 13 ≤ N := by",
        "  constructor",
        "  · intro hm",
        "    by_cases h13 : 13 ≤ N",
        "    · exact h13",
        "    · exfalso; exact not_maker_and_breaker hm (breakerWins_anti_mono (by omega) mb4_N12_mf_wins)",
        "  · intro h13; exact makerWins_mono h13 mb4_N13_mf_wins",
        "",
        "end NeonSpectralSos",
    ])

    out = LEAN_DIR / "PositionalGamesProofs.lean"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
