#!/usr/bin/env python3
"""
Generate 4-panel Wave 2 Frontier Figure for Neon 4 (Erdős Problem #142):
  (A) Doubled D-Flow beta_3(1..26), beta_4(1..10), beta_5(1..6), beta_6(1..4) + Slow Variation
  (B) Exact Entropy Ratio log2(I_3(N)) / r_3(N) for N = 1..52 (0 log-concavity failures)
  (C) Opposite Erdős #142: Exact s_3(1..65) vs Lean-proved sqrt(2N/3) and Base-4 Cantor bounds
  (D) Relaxation Blindness Hierarchy on H_3(N): LP_1, SA_2, Lean-proved SoS_2 >= N/2 vs r_3(N)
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
    flows = json.loads((RES / "probe_wave2_flows.json").read_text(encoding="utf-8"))
    ent = load_jsonl(RES / "entropy_I3_1_52.jsonl")
    sat = load_jsonl(RES / "saturation_s3_1_65.jsonl")

    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
        "figure.facecolor": "white",
        "axes.facecolor": "#fbfcfd",
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    fig, axes = plt.subplots(2, 2, figsize=(13.5, 9.6), dpi=180)
    fig.subplots_adjust(hspace=0.33, wspace=0.25, top=0.91, bottom=0.07, left=0.07, right=0.96)
    fig.suptitle(
        r"Erdős #142 — Neon 4 Wave 2 Frontier: Extended $\beta_k(D)$, Entropy $N\leq 52$, Exact $\Theta(\sqrt{N})$ Saturation, and $\mathrm{SoS}_2$ Barrier",
        fontsize=12.0,
        fontweight="bold",
        y=0.965,
    )

    # ---------------- Panel A: Extended beta_k(D) ----------------
    ax = axes[0, 0]
    b3 = flows["beta_extended"]["beta3_1_26"]
    b4 = flows["beta_extended"]["beta4_1_10"]
    b5 = flows["beta_extended"]["beta5_1_6"]
    b6 = flows["beta_extended"]["beta6_1_4"]

    d3 = [r["D"] for r in b3]
    y3 = [r["float"] for r in b3]
    ax.step(d3[:13], y3[:13], where="post", color="#1f5aa6", lw=2.0, label="β₃(D), D≤13 (prior)")
    ax.step(d3[12:], y3[12:], where="post", color="#d92b2b", lw=2.4, label="β₃(D), D=14..26 (NEW: 8/27 at D=19..26)")
    ax.step([r["D"] for r in b4], [r["float"] for r in b4], where="post", color="#2a9d5c", lw=1.8, ls="--", label="β₄(D), D≤10 (NEW: 6/11 at D=7..10)")
    ax.step([r["D"] for r in b5], [r["float"] for r in b5], where="post", color="#8c44ad", lw=1.8, ls="-.", label="β₅(D), D≤6 (NEW: 11/17 at D=6)")
    ax.step([r["D"] for r in b6], [r["float"] for r in b6], where="post", color="#e07b18", lw=1.8, ls=":", label="β₆(D), D≤4 (NEW: 5/6, 4/5)")

    ax.scatter([19], [8 / 27], color="#d92b2b", s=48, zorder=5)
    ax.annotate(
        "D=19: 8/27 ≈ 0.2963\n(14.27M states; fixes D=19..26)",
        xy=(19, 8 / 27),
        xytext=(10.2, 0.16),
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff3f3", ec="#d92b2b", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#d92b2b", lw=1.1),
    )
    ax.set_title(r"A. Bounded-Difference Density Flow $\beta_k(D)$ (Dual-Certified)")
    ax.set_xlabel("Forbidden step cutoff D")
    ax.set_ylabel(r"Exact limiting density $\beta_k(D)$")
    ax.set_xlim(0.5, 26.8)
    ax.set_ylim(0.10, 0.92)
    ax.legend(loc="upper right", framealpha=0.92)

    # ---------------- Panel B: Exact Entropy I_3(1..52) ----------------
    ax = axes[0, 1]
    ns_e = [r["n"] for r in ent]
    ratios_e = [r["log2_I3_over_r3"] for r in ent]
    ax.plot(ns_e[:32], ratios_e[:32], color="#4a6fa5", lw=1.8, marker="o", ms=3.2, label="N ≤ 32 (cross-checked 32/32 vs lab/out)")
    ax.plot(ns_e[31:], ratios_e[31:], color="#0e8a6d", lw=2.2, marker="o", ms=3.8, label="N = 33..52 (NEW: I₃(52)=1.278×10⁹)")
    ax.axhline(1.0, color="#666666", ls=":", lw=1.0, label="Trivial subset floor (1.0)")
    peak = flows["entropy_audit_1_52"]["peak_log2_I3_over_r3"]
    ax.scatter([peak["n"]], [peak["ratio"]], color="#c92a2a", s=50, zorder=5)
    ax.annotate(
        f"Peak {peak['ratio']:.4f} at N={peak['n']}\n(7,726 extremizers; 0/52 LC fails)",
        xy=(peak["n"], peak["ratio"]),
        xytext=(24.5, 1.84),
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.25", fc="#eefbf6", ec="#0e8a6d", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#c92a2a", lw=1.1),
    )
    ax.set_title("B. Exact Entropy Ratio log₂ I₃(N) / r₃(N) (N = 1..52)")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel("log₂ I₃(N) / r₃(N)")
    ax.set_xlim(0, 54)
    ax.set_ylim(0.95, 1.98)
    ax.legend(loc="lower right", framealpha=0.92)

    # ---------------- Panel C: Opposite Saturation s_3(1..65) ----------------
    ax = axes[1, 0]
    ns_s = np.array([r["n"] for r in sat], dtype=float)
    ys_s = np.array([r["s3"] for r in sat], dtype=float)
    lb_curve = np.ceil((1.0 + np.sqrt(1.0 + 24.0 * ns_s)) / 6.0)
    sqrt_n = np.sqrt(ns_s)

    ax.step(ns_s, ys_s, where="post", color="#1a4e8a", lw=2.3, label="Exact s₃(N) (N=1..65; monotone)")
    ax.step(ns_s, lb_curve, where="post", color="#2a9d5c", lw=1.6, ls="--", label="Lean LB: ⌈(1+√(1+24N))/6⌉ ~ √(2N/3)")
    ax.plot(ns_s, sqrt_n, color="#d95f02", lw=1.6, ls="-.", label="Lean UB at 4ᵗ: √N (Q_t Base-4 Cantor)")
    ax.scatter([1, 4, 16, 64], [1, 2, 4, 8], color="#d92b2b", s=55, zorder=6, label="Exact hits s₃(4ᵗ)=2ᵗ (t=0,1,2,3)")
    ax.annotate(
        "Exact jump at 4³:\ns₃(64)=8 → s₃(65)=9",
        xy=(64, 8),
        xytext=(34, 9.1),
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff6ea", ec="#d95f02", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#d92b2b", lw=1.1),
    )
    ax.set_title("C. Opposite Erdős #142: Exact s₃(1..65) & Lean Θ(√N) Sandwich")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel("Minimum maximal 3-AP-free size s₃(N)")
    ax.set_xlim(0, 67)
    ax.set_ylim(0.5, 10.6)
    ax.legend(loc="upper left", framealpha=0.92)

    # ---------------- Panel D: SA_2 / SoS_2 Blindness Hierarchy (F31) ----------------
    ax = axes[1, 1]
    sa_rows = flows["sa2_sos2_hierarchy_F31"]["rows_N3_25"]
    ns_h = [r["n"] for r in sa_rows]
    ax.plot(ns_h, [r["lp1_val"] for r in sa_rows], color="#7f8c8d", lw=2.6, ls=":", label="LP₁ (3-AP linear) = 2N/3")
    ax.plot(ns_h, [r["sa2_val"] for r in sa_rows], color="#c0392b", lw=1.8, marker="s", ms=3.5, label="Exact SA₂ (Deg-2 Sherali-Adams) ≡ 2N/3")
    ax.plot(ns_h, [r["sos2_proven_lb"] for r in sa_rows], color="#8e44ad", lw=2.0, ls="--", label="Lean-proved SoS₂ + SA₂ floor = N/2")
    ax.plot(ns_h, [r["r3_exact"] for r in sa_rows], color="#1f5aa6", lw=2.2, marker="o", ms=3.8, label="Exact r₃(N) (OEIS A003002)")
    ax.fill_between(ns_h, [r["r3_exact"] for r in sa_rows], [r["sos2_proven_lb"] for r in sa_rows], color="#8e44ad", alpha=0.10)
    ax.annotate(
        "Unbounded gap ≥ (N/2)/r₃(N) → ∞\n(SA₂ ≡ 2N/3; SoS₂ blind to Roth o(N)!)",
        xy=(21, 10.5),
        xytext=(11.5, 2.7),
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.25", fc="#f6effa", ec="#8e44ad", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#8e44ad", lw=1.1),
    )
    ax.set_title("D. Polytope/SDP Blindness on H₃(N): LP₁, SA₂, SoS₂ vs r₃(N)")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel("Relaxation value / exact r₃(N)")
    ax.set_xlim(2.5, 25.8)
    ax.set_ylim(1.5, 18.0)
    ax.legend(loc="upper left", framealpha=0.92)

    out_png = FIG_DIR / "neon4_wave2_beta19_entropy_sat.png"
    fig.savefig(out_png)
    plt.close(fig)
    print(f"Saved {out_png}")


if __name__ == "__main__":
    main()
