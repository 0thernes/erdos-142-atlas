#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 2 publication-grade Matplotlib figures directly from the exact verified
witness `witness_n49152.json` for our AMS-LaTeX preprint."""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def make_fig1():
    """Figure 1: 80-year Behrend 4c progression + high-precision Dec 2026 zoom."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)
    plt.rcParams.update({"font.size": 9.5, "axes.edgecolor": "#333333"})

    # Panel A: 80-year historical collapse (1946 -> 2026)
    labels_a = [
        "Behrend\n(1946)",
        "Elkin / GW\n(2010–11)",
        "Elsholtz–\nRoth (Nov)",
        "Bendkule\nK=5 (Dec)",
        "Lewis\n1-tier",
        "This Work\n(Dec 15)",
    ]
    vals_a = [3.39729, 2.82843, 2.60685, 2.58569, 2.50534, 2.50533]
    colors_a = ["#9aa0a6", "#7f8c8d", "#5c7cfa", "#3b5bdb", "#2b8a3e", "#c92a2a"]
    x_a = np.arange(len(labels_a))
    bars = ax1.bar(x_a, vals_a, color=colors_a, width=0.58, edgecolor="#222222", linewidth=0.7)
    ax1.set_ylim(2.40, 3.55)
    ax1.set_xticks(x_a)
    ax1.set_xticklabels(labels_a, fontsize=7.6)
    ax1.set_ylabel(r"Upper Bound on $C_{4c}$ (binary-log scale)")
    ax1.set_title("(a) 80-Year Trajectory of Behrend Constant $C_{4c}$", fontweight="bold", pad=8)
    ax1.grid(axis="y", linestyle="--", alpha=0.35)
    for b, v in zip(bars, vals_a):
        ax1.text(b.get_x() + b.get_width() / 2, v + 0.025, f"{v:.5f}" if v < 2.6 else f"{v:.3f}",
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold")

    # Panel B: High-resolution zoom of Dec 14–15, 2026 torus-tower frontier (units of 10^-6 above 2.505332)
    records = [
        ("Gu PR #840\n(Dec 15, Python)", 2.505333822, "#5c7cfa"),
        ("Donahue PR #860\n(Dec 15, Lean+Py)", 2.505332615, "#1971c2"),
        ("Donahue P17\n(Dec 15, Lean+Py)", 2.505332603, "#0b7285"),
        ("Kawane [Kaw2026b]\n(Dec 15, Python)", 2.505332492, "#e67700"),
        ("THIS WORK\n(Dec 15, 6-Kernel Lean+2xPy)", 2.505332346, "#c92a2a"),
    ]
    y_pos = np.arange(len(records))
    offsets_ppm = [(r[1] - 2.505332) * 1e6 for r in records]
    cols = [r[2] for r in records]
    hbars = ax2.barh(y_pos, offsets_ppm, color=cols, height=0.54, edgecolor="#222222", linewidth=0.7)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels([r[0] for r in records], fontsize=8.0)
    ax2.invert_yaxis()
    ax2.set_xlim(0.0, 2.55)
    ax2.set_xlabel(r"$(C_{4c} - 2.505332) \times 10^6$  (lower is sharper)")
    ax2.set_title("(b) Dec 15, 2026 Row-Memory & $\\sigma$-Asymmetric Frontier", fontweight="bold", pad=8)
    ax2.grid(axis="x", linestyle="--", alpha=0.35)
    for bar, (lbl, val, _) in zip(hbars, records):
        w = bar.get_width()
        ax2.text(w + 0.04, bar.get_y() + bar.get_height() / 2, f"{val:.9f}",
                 va="center", ha="left", fontsize=7.9,
                 fontweight="bold" if "THIS WORK" in lbl else "normal",
                 color="#c92a2a" if "THIS WORK" in lbl else "#111111")

    # Annotate exact beat over Kawane in clean whitespace
    ax2.annotate(
        r"$-1.46 \times 10^{-7}$ vs. [Kaw2026b]" + "\n" + r"($C_{\mathrm{nat}} < 2.085826$)",
        xy=(1.02, 4.0), xytext=(1.28, 2.25),
        arrowprops=dict(arrowstyle="->", color="#c92a2a", lw=1.2, connectionstyle="arc3,rad=-0.18"),
        fontsize=8.0, fontweight="bold", color="#c92a2a",
        bbox=dict(boxstyle="round,pad=0.30", fc="#fff5f5", ec="#c92a2a", lw=0.85),
    )

    fig.tight_layout(w_pad=2.2)
    out = FIG_DIR / "fig1_behrend4c_progression.png"
    fig.savefig(out, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2():
    """Figure 2: Verified eigenfunction W(x), decoupled H(t), affine slope envelope W'(s) <= b0+b1*s,
    and sensitivity proxy residual S(s) - (alpha0 + alpha1*s) from witness_n49152.json."""
    with open(ROOT / "witness_n49152.json", "r", encoding="utf-8") as fh:
        data = json.load(fh)
    n = data["n"]
    j0, j1 = data["j0"], data["j1"]
    pieces, step = data["pieces"], data["step"]
    q = pieces * step
    unit = data["unit"]
    w_ord = np.array(data["w_ord"], dtype=np.float64) / unit
    h_knots = np.array(data["h_knots"], dtype=np.float64) / unit

    a = n / (4.0 * j0)
    B = n / (2.0 * j1)
    g = B - 2.0 * a
    T = q * B / n
    L, lo = -0.5, -1.0 / 3.0
    r = j0 / n
    kappa = data["kappa"][0] / data["kappa"][1]
    lam = data["lam"][0] / data["lam"][1]
    b0_sl, b1_sl = 1.2665, 0.762
    alpha0, alpha1 = 0.267597, -0.151837
    p1, p2 = alpha0 - alpha1 / 3.0, alpha1 * g

    xs_ord = L + np.arange(len(w_ord)) / n
    ts = np.linspace(0.0, T, pieces + 1)

    fig, axes = plt.subplots(2, 2, figsize=(11.0, 7.6), dpi=300)
    plt.rcParams.update({"font.size": 9.2})

    # (a) Witness W(x) across [-1/2, 1/(2B)] with key landmarks
    ax = axes[0, 0]
    ax.plot(xs_ord[::16], w_ord[::16], color="#1c7ed6", lw=1.6, label=r"Unmarked witness $W(x)$")
    ax.axvline(0.0, color="#868e96", ls=":", lw=1.0)
    ax.axvline(r, color="#e67700", ls="--", lw=1.1, label=rf"$r = j_0/n \approx {r:.4f}$")
    ax.axvline((r - 2.0 / 3.0) / B, color="#ae3ec9", ls="-.", lw=1.0, label=r"$x_* = (r - 2/3)/B$")
    ax.axvspan(g * r + lo - kappa, g * L + lo + kappa, color="#ffe8cc", alpha=0.55, label=r"$[A_{\mathrm{lo}}, A_{\mathrm{hi}}]$")
    ax.set_xlabel(r"$x \in [-1/2, 1/(2B)]$")
    ax.set_ylabel(r"$W(x)$")
    ax.set_title(r"(a) Verified Unmarked Eigenfunction $W(x)$ ($n = 49{,}152$)", fontweight="bold")
    ax.grid(True, ls="--", alpha=0.35)
    ax.legend(fontsize=7.6, loc="lower right")

    # (b) Decoupled marked boundary H(t) vs unmarked W(1/(2B))
    ax = axes[0, 1]
    ax.plot(ts * 1e3, (1.0 - h_knots) * 1e5, "o-", color="#c92a2a", ms=3.8, lw=1.5,
            label=r"Marked $1 - H(t)$ ($H' \leq 0.00829 < 1/64$)")
    ax.scatter([0.0], [(1.0 - w_ord[-1]) * 1e5], color="#1c7ed6", s=55, zorder=5,
               label=rf"Unmarked $1 - W(1/(2B))$ ($\Delta_H = {(h_knots[0]-w_ord[-1])*1e5:.2f}\times 10^{{-5}}$)")
    ax.annotate(r"Decoupled jump $\Delta_H \approx 3.03 \times 10^{-5}$",
                xy=(0.15, (1.0 - w_ord[-1]) * 1e5), xytext=(2.2, 5.2),
                arrowprops=dict(arrowstyle="->", color="#1c7ed6", lw=1.2, connectionstyle="arc3,rad=0.15"),
                fontsize=8.0, color="#1864ab", fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.25", fc="#e7f5ff", ec="#1c7ed6", lw=0.8))
    ax.set_xlabel(r"Mark coordinate $t \times 10^3$  ($T \approx 10.651 \times 10^{-3}$)")
    ax.set_ylabel(r"Deficit $(1 - H(t)) \times 10^5$")
    ax.set_ylim(-0.4, 8.5)
    ax.set_title(r"(b) Decoupled Marked Profile $H(t)$ vs. $W(1/(2B))$", fontweight="bold")
    ax.grid(True, ls="--", alpha=0.35)
    ax.legend(fontsize=7.6, loc="upper right")

    # (c) Cellwise slope W'(s) vs certified affine upper envelope b0 + b1*s on [A_lo, A_hi]
    ax = axes[1, 0]
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    i_lo = int((A_lo - L) * n)
    i_hi = int(math.ceil((A_hi - L) * n))
    s_cells = L + (np.arange(i_lo, i_hi) + 0.5) / n
    slopes = (w_ord[i_lo + 1 : i_hi + 1] - w_ord[i_lo:i_hi]) * n
    env = b0_sl + b1_sl * (L + np.arange(i_lo, i_hi) / n)
    ax.plot(s_cells[::8], slopes[::8], color="#2b8a3e", lw=1.4, label=r"Actual cellwise $W'(s)$")
    ax.plot(s_cells[::8], env[::8], "--", color="#c92a2a", lw=1.5, label=r"Certified envelope $1.2665 + 0.762\,s$")
    ax.fill_between(s_cells[::8], slopes[::8], env[::8], color="#ffc9c9", alpha=0.35, label="Certified slack (> 0.0006)")
    ax.set_xlabel(r"$s \in [A_{\mathrm{lo}}, A_{\mathrm{hi}}]$")
    ax.set_ylabel(r"Slope $W'(s)$")
    ax.set_title(r"(c) Affine Slope Envelope $0 < W'(s) \leq b_0 + b_1 s$", fontweight="bold")
    ax.grid(True, ls="--", alpha=0.35)
    ax.legend(fontsize=7.8, loc="lower right")

    # (d) Linear sensitivity proxy residual S(s) - (alpha0 + alpha1*s) across [A_lo, A_hi]
    ax = axes[1, 1]
    ss = np.linspace(A_lo, A_hi, 1200)
    u_gs = (g * ss + lo - L) * n
    ix = np.floor(u_gs).astype(np.int64)
    fr = u_gs - ix
    W_gs = w_ord[ix] + fr * (w_ord[ix + 1] - w_ord[ix])
    S_val = (W_gs + kappa * ss * (p1 + p2 * ss)) / (2.0 * lam)
    resid = (S_val - (alpha0 + alpha1 * ss)) * 1e5
    ax.plot(ss, resid, color="#5f3dc4", lw=1.4, label=r"$[S(s) - (\alpha_0 + \alpha_1 s)] \times 10^5$")
    ax.axhline(3.5 * 2 * lam, color="#c92a2a", ls="--", lw=1.1, label=r"Signed $\pm 2\lambda\varepsilon_\pm$ ceiling ($\approx \pm 4.06\times 10^{-5}$)")
    ax.axhline(-3.5 * 2 * lam, color="#c92a2a", ls="--", lw=1.1)
    ax.set_xlabel(r"$s \in [A_{\mathrm{lo}}, A_{\mathrm{hi}}]$")
    ax.set_ylabel(r"Proxy residual $\times 10^5$")
    ax.set_title(r"(d) Exact Sensitivity Residual (1,341 Breakpoints Checked)", fontweight="bold")
    ax.grid(True, ls="--", alpha=0.35)
    ax.legend(fontsize=7.6, loc="upper center")

    fig.tight_layout(h_pad=2.0, w_pad=2.0)
    out = FIG_DIR / "fig2_signed_eigenfunction_envelope.png"
    fig.savefig(out, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
