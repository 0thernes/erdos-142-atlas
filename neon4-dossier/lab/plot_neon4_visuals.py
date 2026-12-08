"""Generate publication-grade visual evidence figures for Neon 4 Erdos #142 dossier."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
RES = HERE / "results"
FIG = HERE / "figures"
FIG.mkdir(parents=True, exist_ok=True)


def make_fig1(p1, p2):
    fig, axes = plt.subplots(2, 2, figsize=(13.5, 9.5), dpi=160)
    fig.patch.set_facecolor("#FAFAFC")

    # Panel A: Opposite Erdos #142 (s_3 vs LB vs r_3 vs Cyclic DefB sawtooth)
    ax = axes[0, 0]
    ns_s3 = [r["n"] for r in p1["P1A_s3_exact_1_to_36"]]
    s3 = [r["s3"] for r in p1["P1A_s3_exact_1_to_36"]]
    lb = [r["theo_lb"] for r in p1["P1A_s3_exact_1_to_36"]]
    ns_c = [r["n"] for r in p1["P1B_cyclic_vs_interval"]["rows"]]
    r3_int = [r["r3_interval"] for r in p1["P1B_cyclic_vs_interval"]["rows"]]
    r3_cycB = [r["r3_cyclic_defB_distinct3"] for r in p1["P1B_cyclic_vs_interval"]["rows"]]
    r3_cycA = [r["r3_cyclic_defA_d_neq_0"] for r in p1["P1B_cyclic_vs_interval"]["rows"]]

    ax.plot(ns_c, r3_int, "o-", color="#1B4F72", lw=2.0, ms=3.5, label=r"$r_3([N])$ (interval max)")
    ax.plot(ns_c, r3_cycB, "s--", color="#D35400", lw=1.4, ms=3.0, alpha=0.85, label=r"$r_3^{\mathrm{cyc}}(\mathbb{Z}/N\mathbb{Z})$ Def B (sawtooth)")
    ax.plot(ns_c, r3_cycA, ":", color="#922B21", lw=1.3, alpha=0.75, label=r"$r_3^{\mathrm{cyc}}$ Def A ($d\neq 0$ even-$N$ bug)")
    ax.plot(ns_s3, s3, "^-", color="#1E8449", lw=2.0, ms=4.0, label=r"$s_3(N)$ (min maximal / saturation)")
    ax.plot(ns_s3, lb, "--", color="#5D6D7E", lw=1.4, label=r"Lean-proved LB $\lceil(1+\sqrt{1+24N})/6\rceil$")
    ax.scatter([16], [4], s=95, facecolors="none", edgecolors="#1E8449", linewidths=2.2, zorder=6)
    ax.annotate("Tight: $s_3(16)=4$\n(Lean-proved!)", xy=(16, 4), xytext=(19, 2.2),
                arrowprops=dict(arrowstyle="->", color="#1E8449", lw=1.2), fontsize=8.5, color="#145A32", fontweight="bold")
    ax.set_title("A. Opposite & Distorted Duals: Max vs Saturation vs Cyclic Sawtooth", fontsize=10.5, fontweight="bold")
    ax.set_xlabel("Ambient size $N$")
    ax.set_ylabel("Cardinality")
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=7.6, loc="upper left", framealpha=0.9)

    # Panel B: Spin-Glass Breathing & Shattering (degeneracy + 2-swap components + OGP)
    ax = axes[0, 1]
    rows2b = p2["P2B_spinglass_extremizers"]["rows"]
    ns2b = [r["n"] for r in rows2b]
    deg = [r["degeneracy"] for r in rows2b]
    c2 = [r["components_2swap"] for r in rows2b]
    ogp_ns = [t[0] for t in p2["P2B_spinglass_extremizers"]["overlap_gaps"]]
    ogp_degs = [rows2b[n - 1]["degeneracy"] for n in ogp_ns]

    ax.semilogy(ns2b, deg, "o-", color="#5B2C6F", lw=1.8, ms=3.8, label=r"Ground-state degeneracy $|\mathcal{E}_3(N)|$")
    ax.semilogy(ns2b, c2, "s--", color="#C0392B", lw=1.5, ms=3.5, label="Disconnected 2-swap clusters (shattering)")
    ax.scatter(ogp_ns, ogp_degs, s=90, color="#F1C40F", edgecolors="#7D6608", linewidths=1.5, zorder=6, label="Exact Overlap Gap (OGP) detected")
    for n_cry in (14, 20, 26, 32, 36):
        ax.axvline(n_cry, color="#2E86C1", alpha=0.18, lw=1.2)
    ax.annotate("Crystal collapses\n(deg=1 or 2)", xy=(14, 1), xytext=(5, 1.5),
                arrowprops=dict(arrowstyle="->", color="#2E86C1", lw=1.1), fontsize=8, color="#1B4F72")
    ax.annotate("OGP gap {5,6,7}\nN=37", xy=(37, 4), xytext=(28, 1.3),
                arrowprops=dict(arrowstyle="->", color="#7D6608", lw=1.1), fontsize=8, color="#7D6608", fontweight="bold")
    ax.set_title("B. Spin-Glass Breathing, 2-Swap Shattering & Overlap Gaps", fontsize=10.5, fontweight="bold")
    ax.set_xlabel("$N$")
    ax.set_ylabel("Count (log scale)")
    ax.grid(True, which="both", alpha=0.22)
    ax.legend(fontsize=7.8, loc="upper left", framealpha=0.9)

    # Panel C: Spatial Inversion Duality at N=36 (Extremizer Boundary-Tentacles vs Saturation Center-Pack)
    ax = axes[1, 0]
    row36 = rows2b[35]
    marg36 = row36["site_marginals"]
    sat36 = p1["P1A_s3_exact_1_to_36"][35]["witness"]
    xs = np.arange(1, 37)
    ax.bar(xs, marg36, width=0.75, color="#2980B9", alpha=0.78, label=r"Extremizer $\mathcal{E}_3(36)$ marginal ($r_3=14$)")
    sat_y = [1.05 if x in sat36 else 0.0 for x in xs]
    ax.scatter(sat36, [1.08] * len(sat36), marker="v", s=75, color="#1E8449", zorder=6,
               label=r"Saturation witness $s_3(36)=8$ (100% inner half!)")
    ax.axvspan(0.5, 9.5, color="#E74C3C", alpha=0.08, label=r"Outer quartiles (low $\mathcal{H}_3$ degree)")
    ax.axvspan(27.5, 36.5, color="#E74C3C", alpha=0.08)
    ax.axhline(14 / 36, color="#34495E", ls="--", lw=1.2, label=f"Uniform density $14/36 = {14/36:.3f}$")
    ax.set_ylim(0, 1.48)
    ax.set_xlim(0.2, 36.8)
    ax.set_title("C. Spatial Inversion Duality at $N=36$: Boundary Extremizer vs Center Saturation", fontsize=10.5, fontweight="bold")
    ax.set_xlabel("Integer site $x \\in [1, 36]$")
    ax.set_ylabel("Occupation probability")
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=7.6, loc="upper center", ncol=2, framealpha=0.94)

    # Panel D: Fourier / Additive-Energy / Doubling Inversion Paradox
    ax = axes[1, 1]
    rows2c = p2["P2C_fourier_energy_gowers"]["rows"]
    ns2c = [r["n"] for r in rows2c]
    e_ext = [r["extremizer"]["E_norm"]["mean"] for r in rows2c]
    e_rnd = [r["random_same_size_200"]["E_norm"]["mean"] for r in rows2c]
    f_ext = [r["extremizer"]["fourier_bias_numerical"]["mean"] for r in rows2c]
    f_rnd = [r["random_same_size_200"]["fourier_bias_numerical"]["mean"] for r in rows2c]
    k_ext = [r["extremizer"]["doubling_K"]["mean"] for r in rows2c]
    k_rnd = [r["random_same_size_200"]["doubling_K"]["mean"] for r in rows2c]

    ax.plot(ns2c, f_rnd, "o--", color="#E67E22", lw=1.6, label=r"Random Fourier bias $\max|\hat{1}_A|/|A|$")
    ax.plot(ns2c, f_ext, "o-", color="#A04000", lw=2.1, label=r"Extremizer Fourier bias (LOWER!)")
    ax.plot(ns2c, e_rnd, "s--", color="#5DADE2", lw=1.6, label=r"Random additive energy $E(A)/|A|^3$")
    ax.plot(ns2c, e_ext, "s-", color="#1B4F72", lw=2.1, label=r"Extremizer additive energy (LOWER!)")
    ax2 = ax.twinx()
    ax2.plot(ns2c, k_ext, "^-", color="#1E8449", lw=1.8, label=r"Extremizer doubling $K=|A+A|/|A|$ (HIGHER!)")
    ax2.plot(ns2c, k_rnd, "^--", color="#82E0AA", lw=1.4, label=r"Random doubling $K$")
    ax2.set_ylabel("Sumset doubling $K(A) = |A+A|/|A|$", color="#1E8449")
    ax2.tick_params(axis="y", labelcolor="#1E8449")
    ax.set_ylim(0.24, 0.80)
    ax2.set_ylim(2.4, 5.4)
    ax.set_title("D. Pre-Asymptotic Fourier & Energy Inversion Paradox", fontsize=10.5, fontweight="bold")
    ax.set_xlabel("$N$")
    ax.set_ylabel("Normalized bias / additive energy")
    ax.grid(True, alpha=0.25)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, fontsize=6.9, loc="upper center", ncol=2, framealpha=0.94)

    fig.suptitle("Erdős #142 — Neon 4 Conceptual-Blockbusting Lab: Opposite Duals, Spin-Glass Shattering & Spectral Inversion",
                 fontsize=12.5, fontweight="bold", y=0.985)
    fig.tight_layout(rect=[0, 0, 1, 0.96])
    out = FIG / "neon4_opposite_and_spinglass.png"
    fig.savefig(out, dpi=160)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2(p1, p2, p3):
    fig, axes = plt.subplots(2, 2, figsize=(13.5, 9.5), dpi=160)
    fig.patch.set_facecolor("#FAFAFC")

    # Panel A: Complex Lee-Yang / Fisher Zeros of Z_N(z)
    ax = axes[0, 0]
    rows2a = p2["P2A_partition_lee_yang"]["rows"]
    palette = {14: ("#2E86C1", "o", 45), 20: ("#D35400", "s", 45), 24: ("#8E44AD", "^", 55)}
    for n, (col, mk, sz) in palette.items():
        pts = rows2a[n - 1]["roots_xy_numerical"]
        re = [p[0] for p in pts]
        im = [p[1] for p in pts]
        ax.scatter(re, im, s=sz, marker=mk, color=col, alpha=0.88, label=f"$Z_{{{n}}}(z)$ zeros (deg={rows2a[n-1]['r3']})")
    ax.axhline(0, color="#2C3E50", lw=0.8, alpha=0.6)
    ax.axvline(0, color="#2C3E50", lw=0.8, alpha=0.6)
    ax.plot([0, 0.5], [0, 0], color="#C0392B", lw=2.5, alpha=0.5, label=r"Physical positive real ray $\mathbb{R}_{>0}$")
    ax.set_xlim(-2.2, 0.5)
    ax.set_ylim(-1.1, 1.1)
    ax.set_title("A. Complex Lee-Yang / Fisher Zeros of Partition Function $Z_N(z)$", fontsize=10.5, fontweight="bold")
    ax.set_xlabel(r"$\mathrm{Re}(z)$")
    ax.set_ylabel(r"$\mathrm{Im}(z)$")
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=8, loc="upper left", framealpha=0.92)

    # Panel B: Exact Sprague-Grundy Nimbers G_3(1..21)
    ax = axes[0, 1]
    sg = p2["P2D_sprague_grundy"]
    ns = [r["n"] for r in sg]
    gs = [r["nimber_G3"] for r in sg]
    colors = ["#27AE60" if g > 0 else "#BDC3C7" for g in gs]
    bars = ax.bar(ns, gs, color=colors, edgecolor="#2C3E50", lw=0.8)
    for n_val, g_val in zip(ns, gs):
        ax.text(n_val, g_val + 0.08, str(g_val), ha="center", va="bottom", fontsize=8.5,
                fontweight="bold" if g_val > 0 else "normal", color="#145A32" if g_val > 0 else "#566573")
    ax.annotate("8-pair $(2m,2m+1)$ illusion\nSHATTERS at $N=17$ ($G=2$!)", xy=(17, 2.04), xytext=(12.4, 2.65),
                arrowprops=dict(arrowstyle="->", color="#C0392B", lw=1.4), fontsize=8.4, color="#922B21", fontweight="bold")
    ax.set_ylim(0, 3.6)
    ax.set_xticks(ns)
    ax.set_title(r"B. Impartial 3-AP-Free Game Sprague-Grundy Nimbers $\mathcal{G}_3(N)$", fontsize=10.5, fontweight="bold")
    ax.set_xlabel("Interval size $N$")
    ax.set_ylabel(r"Nimber $\mathcal{G}_3(N)$ (0 = 2nd-player P-position)")
    ax.grid(True, axis="y", alpha=0.25)

    # Panel C: Exact Integer Behrend Horizon vs Salem-Spencer (10^3 to 10^20)
    ax = axes[1, 0]
    env = p3["P3B_behrend_horizon_exact"]["decade_envelope_10e3_to_10e20"]
    logN = [r["log10_N"] for r in env]
    ratio = [r["behrend_over_salem_spencer"] for r in env]
    ms = [r["best_m"] for r in env]
    ax.semilogy(logN, ratio, "o-", color="#1F618D", lw=2.2, ms=5.0, label="Exact integer Behrend / Exact Salem-Spencer $S(N)$")
    ax.axhline(1.0, color="#C0392B", ls="--", lw=1.6, label="Parity threshold (Behrend overtakes Cantor base-3)")
    ax.axvspan(3, 6.5, color="#F39C12", alpha=0.12, label="Binary Hamming artifact regime ($m=2$)")
    ax.axvline(15.745, color="#1E8449", ls=":", lw=1.8, label=r"First exact overtake: $N=27^{11}\approx 5.56\times 10^{15}$")
    ax.scatter([15.745], [1.070355], s=95, color="#1E8449", zorder=6)
    ax.annotate("OEIS $N\\leq 211$\n($\\log_{10} N \\leq 2.32$)", xy=(3.0, 0.22), xytext=(3.8, 0.36),
                arrowprops=dict(arrowstyle="->", color="#566573", lw=1.2), fontsize=8.2, color="#2C3E50", fontweight="bold")
    ax.annotate("Behrend Horizon!\n$d=11,m=14$: $1.070\\times$", xy=(15.745, 1.07), xytext=(10.0, 1.65),
                arrowprops=dict(arrowstyle="->", color="#1E8449", lw=1.3), fontsize=8.5, color="#145A32", fontweight="bold")
    ax.set_ylim(0.08, 6.5)
    ax.set_title("C. Exact Integer Behrend Horizon vs Salem-Spencer Base-3", fontsize=10.5, fontweight="bold")
    ax.set_xlabel(r"Scale $\log_{10} N$")
    ax.set_ylabel(r"Ratio $B_{\mathrm{exact}}(N) / S_{\mathrm{base3}}(N)$ (log scale)")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=7.3, loc="upper left", framealpha=0.94)

    # Panel D: Non-Monotonic Affine-L-Cut LP Hierarchy at N=40
    ax = axes[1, 1]
    lp40 = next(r for r in p1["P1D_affine_lp_hierarchy"]["table"] if r["N"] == 40)
    ls_keys = ["3", "4", "5", "9", "14"]
    ubs = [lp40["levels"][k]["certified_exact_dual_ub_float"] for k in ls_keys]
    x_pos = np.arange(len(ls_keys))
    bar_cols = ["#7F8C8D", "#7F8C8D", "#7F8C8D", "#2980B9", "#E67E22"]
    ax.bar(x_pos, ubs, color=bar_cols, edgecolor="#2C3E50", width=0.58)
    for xp, ub in zip(x_pos, ubs):
        ax.text(xp, ub + 0.4, f"{ub:.2f}", ha="center", va="bottom", fontsize=9, fontweight="bold")
    ax.axhline(lp40["r3_exact"], color="#1E8449", ls="--", lw=2.0, label=f"Exact integer optimum $r_3(40) = {lp40['r3_exact']}$")
    ax.annotate("Non-monotonic bounce!\n$r_3(14)/14 = 4/7 > 5/9 = r_3(9)/9$", xy=(4, 24.0), xytext=(1.5, 29.2),
                arrowprops=dict(arrowstyle="->", color="#D35400", lw=1.3), fontsize=8.5, color="#A04000", fontweight="bold")
    ax.set_xticks(x_pos)
    ax.set_xticklabels([f"L={k}\n($r_3(L)/L$)" for k in ls_keys])
    ax.set_ylim(0, 33)
    ax.set_title("D. Certified Exact Dual LP Bounds vs Cut Length $L$ at $N=40$", fontsize=10.5, fontweight="bold")
    ax.set_ylabel("Certified Rational Dual Upper Bound")
    ax.grid(True, axis="y", alpha=0.25)
    ax.legend(fontsize=8.5, loc="lower right", framealpha=0.92)

    fig.suptitle("Erdős #142 — Neon 4 Conceptual-Blockbusting Lab: Lee-Yang Zeros, Nimbers, Behrend Horizon & LP Non-Monotonicity",
                 fontsize=12.5, fontweight="bold", y=0.985)
    fig.tight_layout(rect=[0, 0, 1, 0.96])
    out = FIG / "neon4_leeyang_games_horizon.png"
    fig.savefig(out, dpi=160)
    plt.close(fig)
    print(f"Saved {out}")


def main():
    p1 = json.loads((RES / "probe_opposite_duals.json").read_text(encoding="utf-8"))
    p2 = json.loads((RES / "probe_spinglass_fourier_games.json").read_text(encoding="utf-8"))
    p3 = json.loads((RES / "probe_behrend_horizon.json").read_text(encoding="utf-8"))
    make_fig1(p1, p2)
    make_fig2(p1, p2, p3)


if __name__ == "__main__":
    main()
