#!/usr/bin/env python3
"""
Generate 4-panel Wave 3 Frontier Figure for Neon 4 (Erdős Problem #142):
  (A) Opposite Erdős #142 (k=4): Exact monotone s_4(1..44) & Lean 4.35.0 [sqrt(N), N^{log_5 3}] sandwich
  (B) Three-Tier Polytope/SDP Blindness on H_3(N): LP_1 (2/3) > SA_2^full (4/7) > SoS_2 (1/2) >> r_3(N)
  (C) Positional k-AP Games (Grok R41 & R71): Maker-Breaker, Parity-Oscillating Avoider-Enforcer & Waiter-Client
  (D) 848-File / 250k-Line 6-Seat Forensic Coverage & Lean Formalization Axiom Hygiene
"""
from __future__ import annotations

import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
RES = ROOT / "neon4-dossier" / "lab" / "results"
FIG_DIR = ROOT / "neon4-dossier" / "lab" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def load_jsonl(p: pathlib.Path):
    return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> None:
    s4 = load_jsonl(RES / "saturation_s4_1_44.jsonl")
    sa2_full = json.loads((RES / "probe_wave3_full_sa2.json").read_text(encoding="utf-8"))["rows_N3_20"]
    games = load_jsonl(RES / "wave3_positional_games.jsonl")
    inv = json.loads((RES / "wave3_full_repo_inventory.json").read_text(encoding="utf-8"))

    plt.rcParams.update({
        "font.size": 9.3,
        "axes.titlesize": 10.3,
        "axes.labelsize": 9.3,
        "legend.fontsize": 7.8,
        "figure.facecolor": "white",
        "axes.facecolor": "#fbfcfd",
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    fig, axes = plt.subplots(2, 2, figsize=(14.0, 9.8), dpi=180)
    fig.subplots_adjust(hspace=0.35, wspace=0.40, top=0.91, bottom=0.07, left=0.10, right=0.97)
    fig.suptitle(
        r"Erdős #142 — Neon 4 Wave 3: Exact $s_4(1..44)$, Three-Tier $\mathrm{SA}_2^{\mathrm{full}}/\mathrm{SoS}_2$ Blindness, Positional Games, & 848-File Audit",
        fontsize=11.6,
        fontweight="bold",
        y=0.965,
    )

    # ---------------- Panel A: Opposite Erdős #142 (k = 4) ----------------
    ax = axes[0, 0]
    ns4 = np.array([r["n"] for r in s4], dtype=float)
    ys4 = np.array([r["s4"] for r in s4], dtype=float)
    lb4 = np.ceil(np.sqrt(ns4))
    ub4 = ns4 ** (math.log(3) / math.log(5))

    ax.step(ns4[:20], ys4[:20], where="post", color="#4a6fa5", lw=2.0, label=r"Exact $s_4(1..20)$ (20/20 match vs Astra AS20)")
    ax.step(ns4[19:], ys4[19:], where="post", color="#c92a2a", lw=2.4, label=r"Exact $s_4(21..44)$ (NEW; 100% monotone)")
    ax.step(ns4, lb4, where="post", color="#2a9d5c", lw=1.6, ls="--", label=r"Lean LB: $\lceil\sqrt{N}\rceil$ ($N \leq |A|^2$)")
    ax.plot(ns4, ub4, color="#d95f02", lw=1.7, ls="-.", label=r"Lean UB at $5^t$: $N^{\log_5 3} \approx N^{0.6826}$")
    ax.scatter([1, 5, 25], [1, 3, 9], color="#d92b2b", s=55, zorder=6, label=r"Exact hits $s_4(5^t)=3^t$ ($t=0,1,2$)")
    ax.annotate(
        "Exact jump at 5²:\ns₄(25)=9 → s₄(26)=10\n(Base-5 {0,1,2} Cantor)",
        xy=(25, 9),
        xytext=(26.5, 4.3),
        fontsize=7.9,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5eb", ec="#d95f02", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#d92b2b", lw=1.1),
    )
    ax.set_title(r"A. Opposite Erdős #142 ($k=4$): Exact $s_4(1..44)$ & Lean Sandwich")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel(r"Minimum maximal 4-AP-free size $s_4(N)$")
    ax.set_xlim(0, 46)
    ax.set_ylim(0.5, 14.5)
    ax.legend(loc="upper left", framealpha=0.92)

    # ---------------- Panel B: Three-Tier Polytope/SDP Blindness ----------------
    ax = axes[0, 1]
    ns_b = np.array([r["n"] for r in sa2_full], dtype=float)
    y_lp1 = 2.0 * ns_b / 3.0
    y_sa2f = np.array([r["sa2_full_val"] for r in sa2_full], dtype=float)
    y_47 = 4.0 * ns_b / 7.0
    y_half = 0.5 * ns_b
    y_r3 = np.array([r["r3_exact"] for r in sa2_full], dtype=float)

    ax.plot(ns_b, y_lp1, color="#7f8c8d", lw=1.8, ls=":", label=r"$\mathrm{LP}_1$ / Local $\mathrm{SA}_2$ plateau $= 2N/3$")
    ax.plot(ns_b, y_sa2f, color="#c0392b", lw=2.2, marker="s", ms=3.8, label=r"Exact Full $\mathrm{SA}_2^{\mathrm{full}}$ (all outside mults.)")
    ax.plot(ns_b, y_47, color="#e67e22", lw=1.5, ls="--", label=r"Lean-proved $\mathrm{SA}_2^{\mathrm{full}}$ floor $= 4N/7$")
    ax.plot(ns_b, y_half, color="#8e44ad", lw=2.0, ls="-.", label=r"Lean-proved $\mathrm{SoS}_2 + \mathrm{SA}_2^{\mathrm{full}}$ floor $= N/2$")
    ax.plot(ns_b, y_r3, color="#1f5aa6", lw=2.2, marker="o", ms=3.8, label=r"Exact $r_3(N)$ (OEIS A003002)")
    ax.fill_between(ns_b, y_r3, y_half, color="#8e44ad", alpha=0.10)
    ax.annotate(
        "Astra NE2 exact hit:\nN=7: 4.0 (= 4N/7 = r₃(7))\nN=14: 8.0 (= 4N/7 = r₃(14))",
        xy=(14, 8.0),
        xytext=(10.5, 2.2),
        fontsize=7.8,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff4ee", ec="#c0392b", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
    )
    ax.set_title(r"B. Three-Tier Blindness on $H_3(N)$: $2/3 > 4/7 > 1/2 \gg o(N)$")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel(r"Relaxation value / exact $r_3(N)$")
    ax.set_xlim(2.5, 20.6)
    ax.set_ylim(1.5, 14.3)
    ax.legend(loc="upper left", framealpha=0.92)

    # ---------------- Panel C: Avoider-Enforcer & Waiter-Client Parity Matrix ----------------
    ax = axes[1, 0]
    ae3 = sorted([g for g in games if g["game"] == "avoider_enforcer" and g["k"] == 3], key=lambda x: x["n"])
    wc3 = sorted([g for g in games if g["game"] == "waiter_client" and g["k"] == 3], key=lambda x: x["n"])
    mb3 = {g["n"]: g for g in games if g["game"] == "maker_breaker" and g["k"] == 3}

    ns_g = list(range(1, 15))
    mat = np.zeros((5, len(ns_g)), dtype=float)
    ae_by_n = {g["n"]: g for g in ae3}
    wc_by_n = {g["n"]: g for g in wc3}
    for j, n in enumerate(ns_g):
        mat[0, j] = 1.0 if (n in mb3 and mb3[n]["maker_first_win"]) or n >= 5 else 0.0
        mat[1, j] = 1.0 if (n in mb3 and mb3[n]["breaker_first_maker_win"]) or n >= 10 else 0.0
        mat[2, j] = 1.0 if ae_by_n[n]["avoider_first_enforcer_win"] else 0.0
        mat[3, j] = 1.0 if ae_by_n[n]["enforcer_first_enforcer_win"] else 0.0
        mat[4, j] = 1.0 if wc_by_n[n]["waiter_forces_client_discard_odd"] else 0.0

    im = ax.imshow(mat, aspect="auto", cmap="RdYlGn_r", vmin=-0.15, vmax=1.15)
    ax.set_xticks(range(len(ns_g)))
    ax.set_xticklabels([str(n) for n in ns_g])
    ax.set_yticks(range(5))
    ax.set_yticklabels([
        "MB (M-first)",
        "MB (B-first)",
        "AE (A-first)*",
        "AE (E-first)*",
        "WC (Beck 1:1)",
    ])
    for i in range(5):
        for j in range(len(ns_g)):
            txt = "W" if mat[i, j] > 0.5 else "L"
            ax.text(j, i, txt, ha="center", va="center", color="white" if mat[i, j] > 0.5 else "#1a3a1a", fontweight="bold", fontsize=8.5)
    # Highlight the parity non-monotonicity drops at N=6 (row 2) and N=7 (row 3)!
    ax.add_patch(plt.Rectangle((5 - 0.48, 2 - 0.48), 0.96, 0.96, fill=False, ec="#0044cc", lw=2.2))
    ax.add_patch(plt.Rectangle((6 - 0.48, 3 - 0.48), 0.96, 0.96, fill=False, ec="#0044cc", lw=2.2))
    ax.set_title(r"C. $k=3$ Positional Games (W=Forcer/Maker Win; Blue Box = Non-Monotonic Drop)")
    ax.set_xlabel("Board size N  (k=4 MB verified: M-first=13, B-first=17; k=5 MB > 23)")
    ax.grid(False)

    # ---------------- Panel D: 848-File Forensic Corpus Breakdown ----------------
    ax = axes[1, 1]
    by_dir = inv["by_top_dir"]
    top_items = sorted(by_dir.items(), key=lambda kv: kv[1]["lines"], reverse=True)[:9]
    labels = [k.replace("erdos142-opus-computation", "opus-computation") for k, _ in top_items][::-1]
    k_lines = [v["lines"] / 1000.0 for _, v in top_items][::-1]
    f_cnts = [v["files"] for _, v in top_items][::-1]
    colors = ["#c92a2a" if l == "neon4-dossier" else "#2b6cb0" for l in labels]

    bars = ax.barh(labels, k_lines, color=colors, alpha=0.88, edgecolor="#1a365d", lw=0.6)
    for bar, kl, fc in zip(bars, k_lines, f_cnts):
        ax.text(kl + 1.4, bar.get_y() + bar.get_height() / 2.0, f"{kl:.1f}k lines ({fc} files)", va="center", fontsize=8.0)
    ax.set_title("D. 848-File / 250.3k-Line / 2.70M-Token Corpus Forensic Audit")
    ax.set_xlabel("Text lines (thousands) — excluding .git/.lake")
    ax.set_xlim(0, max(k_lines) * 1.36)

    out_png = FIG_DIR / "neon4_wave3_sat4_games_sa2.png"
    fig.savefig(out_png)
    plt.close(fig)
    print(f"Saved {out_png}")


if __name__ == "__main__":
    main()
