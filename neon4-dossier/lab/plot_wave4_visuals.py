#!/usr/bin/env python3
"""
Generate 4-panel Wave 4 Frontier Figure for Neon 4 (Erdős Problem #142):
  (A) Sub-Linear & Boundary Deformations (N=1..42): Klein-Bottle r_3^KB, AM-GM r_3^{AM-GM}, Braid r_3^{Braid} vs r_3(N)
  (B) Linear-Density Refutations & Pre-Asymptotic Traps: Carryless XOR r_3^xor, Parity-Locked r_3^{alt}, Prime-Omega r_3^Omega
  (C) Sharp Combinatorial Barriers: Holographic Membrane r_3^partial = 4, 2-Color W(3,2)=9 Break, & Syndetic tau_min(N)
  (D) Option D Min-Destruction Greedy vs Base-3 Cantor S(N) (N=20..5000): Power-of-3 Oscillations, Zero Behrend Emergence
"""
from __future__ import annotations

import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
RES = HERE / "results"
FIG_DIR = HERE / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Exact OEIS A003002 r_3(1..42) (verified against opus-dossier/data/b003002.txt)
R3_1_42 = [
    1, 2, 2, 3, 4, 4, 4, 4, 5, 5,
    6, 6, 7, 8, 8, 8, 8, 8, 8, 9,
    9, 9, 9, 10, 10, 11, 11, 11, 11, 12,
    12, 13, 13, 13, 13, 14, 14, 14, 14, 15,
    16, 16,
]

# Selected verified OEIS A003002 values up to N=211 for Panel D reference
R3_REF = {20: 9, 41: 16, 81: 23, 100: 27, 150: 35, 211: 43}


def load_jsonl(p: pathlib.Path):
    return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]


def main() -> None:
    rows = load_jsonl(RES / "wave4_transcript_objects.jsonl")
    by_obj: dict[str, list[dict]] = {}
    for r in rows:
        by_obj.setdefault(r["obj"], []).append(r)

    kb = sorted(by_obj["klein_bottle"], key=lambda x: x["n"])
    xor = sorted(by_obj["xor_shift"], key=lambda x: x["n"])
    alt = sorted(by_obj["parity_locked"], key=lambda x: x["n"])
    braid = sorted(by_obj["braid_ge2"], key=lambda x: x["n"])
    amgm = sorted(by_obj["am_gm"], key=lambda x: x["n"])
    omega = sorted(by_obj["omega_dual"], key=lambda x: x["n"])
    disj = sorted(by_obj["disjoint_2color"], key=lambda x: x["n"])
    synd = sorted(by_obj["syndetic_tau_min"], key=lambda x: x["n"])
    optd = sorted(by_obj["option_d_greedy"], key=lambda x: x["n"])

    plt.rcParams.update({
        "font.size": 9.1,
        "axes.titlesize": 10.1,
        "axes.labelsize": 9.1,
        "legend.fontsize": 7.6,
        "figure.facecolor": "white",
        "axes.facecolor": "#fbfcfd",
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    fig, axes = plt.subplots(2, 2, figsize=(14.2, 10.0), dpi=180)
    fig.subplots_adjust(hspace=0.35, wspace=0.32, top=0.905, bottom=0.075, left=0.065, right=0.945)
    fig.suptitle(
        r"Erdős #142 — Neon 4 Wave 4: Forensic Audit & Exact Computation of 10 Unstudied Variants (314 Rust Records + 12 Lean Theorems)",
        fontsize=11.4,
        fontweight="bold",
        y=0.962,
    )

    # ---------------- Panel A: Sub-Linear & Boundary Deformations ----------------
    ax = axes[0, 0]
    ns42 = np.arange(1, 43)
    y_r3 = np.array(R3_1_42, dtype=float)
    y_kb = np.array([r["val"] for r in kb], dtype=float)
    y_amgm = np.array([r["val"] for r in amgm], dtype=float)
    y_braid = np.array([r["val"] for r in braid], dtype=float)
    y_braid_ub = np.array([R3_1_42[(n // 2) - 1] + R3_1_42[((n + 1) // 2) - 1] if n >= 2 else 1 for n in range(1, 43)], dtype=float)

    ax.plot(ns42, y_braid_ub, color="#a78bfa", lw=1.3, ls=":", label=r"Lean UB: $r_3(\lfloor N/2\rfloor)+r_3(\lceil N/2\rceil)$")
    ax.step(ns42, y_braid, where="post", color="#7c3aed", lw=1.9, ls="-.", label=r"Obj #21 Braid ($d\geq 2$): $r_3^{\mathrm{Braid}}(N)$")
    ax.step(ns42, y_r3, where="post", color="#1f5aa6", lw=2.3, label=r"Classical $r_3(N)$ (OEIS A003002)")
    ax.step(ns42, y_kb, where="post", color="#c92a2a", lw=1.9, ls="--", label=r"Obj #1 Klein-Bottle: $r_3^{\mathrm{KB}}(N)$ (13 splits)")
    ax.step(ns42, y_amgm, where="post", color="#d97706", lw=1.6, ls=":", label=r"Obj #12 AM-GM: $r_3^{\mathrm{AM-GM}}(N)$ (14 splits)")
    ax.scatter([41], [16], color="#c92a2a", s=55, zorder=6)
    ax.annotate(
        r"$N=41$: $r_3^{\mathrm{KB}} = r_3 = 16$" + "\n(Cantor crystal survives;\nrefutes self-destruction)",
        xy=(41, 16),
        xytext=(21.5, 17.5),
        fontsize=7.6,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#c92a2a", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#c92a2a", lw=1.1),
    )
    ax.annotate(
        "First KB split:\nN=20 (8 vs 9)",
        xy=(20, 8),
        xytext=(24.5, 4.2),
        fontsize=7.6,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fffbeb", ec="#d97706", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#c92a2a", lw=1.0),
    )
    ax.set_title(r"A. Sub-Linear Deformations ($N=1..42$): Klein-Bottle, AM-GM & Braid")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel("Maximum valid subset size")
    ax.set_xlim(0.5, 43.5)
    ax.set_ylim(0.5, 22.8)
    ax.legend(loc="upper left", framealpha=0.93)

    # ---------------- Panel B: Linear-Density Refutations & Pre-Asymptotic Traps ----------------
    ax = axes[0, 1]
    n_xor = np.array([r["n"] for r in xor], dtype=float)
    d_xor = np.array([r["val"] / r["n"] for r in xor], dtype=float)
    d_odd = np.array([r["odd_pop_lb"] / r["n"] for r in xor], dtype=float)

    n_alt = np.array([r["n"] for r in alt], dtype=float)
    d_alt = np.array([r["size"] / r["n"] for r in alt], dtype=float)

    n_omg = np.array([r["n"] for r in omega], dtype=float)
    d_omg = np.array([r["val"] / r["n"] for r in omega], dtype=float)

    d_r3 = y_r3[:40] / np.arange(1, 41)

    ax.axhline(0.5, color="#334155", lw=1.1, ls="--", alpha=0.65, label=r"Linear density $1/2$ threshold")
    ax.plot(n_omg, d_omg, color="#e11d48", lw=2.0, ls="-.", marker="^", ms=3.0, label=r"Obj #25 Prime-$\Omega$: $r_3^{\Omega}(N)/N$ (Lean: $o(N)$)")
    ax.plot(n_xor, d_xor, color="#0f766e", lw=2.1, marker="o", ms=3.0, label=r"Obj #18 Carryless XOR: $r_3^{\oplus}(N)/N$ ($\Theta(N)$)")
    ax.plot(n_xor, d_odd, color="#14b8a6", lw=1.3, ls=":", label=r"Odd-popcount Lean LB ($\geq \lfloor N/2\rfloor / N$)")
    ax.plot(n_alt, d_alt, color="#4f46e5", lw=1.9, marker="s", ms=2.8, label=r"Obj #9 Parity-Locked: $2m(N)/N$ ($\geq 2\lfloor N/4\rfloor/N$)")
    ax.plot(np.arange(1, 41), d_r3, color="#64748b", lw=1.5, ls="--", label=r"Classical $r_3(N)/N$")

    ax.scatter([31], [17 / 31], color="#0f766e", s=58, zorder=7)
    ax.annotate(
        r"$N=31$: $17/31 = 0.548$" + "\n(beats odd-pop LB=16;\nrefutes Option B!)",
        xy=(31, 17 / 31),
        xytext=(25.8, 0.215),
        fontsize=7.4,
        bbox=dict(boxstyle="round,pad=0.25", fc="#f0fdfa", ec="#0f766e", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#0f766e", lw=1.1),
    )
    ax.annotate(
        r"$N=34$: $24/34 = 0.706$" + "\n(pre-asymptotic trap;\nLean proves $o(N)$ via\n" + r"$\log_2 N$ fibers!)",
        xy=(34, 24 / 34),
        xytext=(21.5, 0.77),
        fontsize=7.4,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff1f2", ec="#e11d48", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#e11d48", lw=1.1),
    )
    ax.set_title(r"B. Linear-Density Refutations ($\Theta(N)$) vs. Pre-Asymptotic $o(N)$ Trap")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel("Density |A| / N")
    ax.set_xlim(1, 41)
    ax.set_ylim(0.18, 1.05)
    ax.legend(loc="lower left", fontsize=7.0, framealpha=0.94)

    # ---------------- Panel C: Holographic Wall, 2-Color Ramsey, & Syndetic tau_min ----------------
    ax = axes[1, 0]
    n_disj = np.array([r["n"] for r in disj], dtype=float)
    y_disj = np.array([r["val"] for r in disj], dtype=float)
    y_2r3 = 2.0 * y_r3[:26]

    y_holo = np.array([1, 2, 2, 3] + [4] * 38, dtype=float)

    n_synd = np.array([r["n"] for r in synd], dtype=float)
    y_tau = np.array([r["tau_min"] for r in synd], dtype=float)

    l1, = ax.plot(n_disj, y_2r3, color="#94a3b8", lw=1.3, ls=":", label=r"Uncoupled UB $2 r_3(N)$")
    l2, = ax.plot(n_disj, y_disj, color="#2563eb", lw=2.1, marker="o", ms=3.2, label=r"Obj #24 Disjoint 2-Color $r_3^{\mathrm{disj}}(N)$")
    l3, = ax.step(ns42, y_holo, where="post", color="#dc2626", lw=2.3, label=r"Obj #3 Holographic Wall $r_3^{\partial}(N)=4$ ($\forall N\geq 5$)")

    ax.scatter([9], [8], color="#2563eb", s=55, zorder=6)
    ax.annotate(
        r"$W(3,2)=9$ break:" + "\n" + r"$r_3^{\mathrm{disj}}(8)=8 \to (9)=8 < 9$",
        xy=(9, 8),
        xytext=(1.6, 13.8),
        fontsize=7.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="#eff6ff", ec="#2563eb", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#2563eb", lw=1.1),
    )
    ax.annotate(
        "Lean 4 exact wall:\n" + r"$r_3^{\partial}(N) = 4\ \forall N \geq 5$" + "\n" + r"(unique $\{0,1,N-2,N-1\}\ \forall N\geq 8$)",
        xy=(29, 4),
        xytext=(20.2, 6.6),
        fontsize=7.4,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fef2f2", ec="#dc2626", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.1),
    )

    ax2 = ax.twinx()
    ax2.grid(False)
    l4, = ax2.step(n_synd, y_tau, where="post", color="#15803d", lw=2.1, ls="--", label=r"Obj #15 Syndetic $\tau_{\min}(N)$ (right axis)")
    ax2.scatter([1, 3, 9, 23, 34], [1, 2, 3, 4, 5], color="#15803d", s=38, zorder=6)
    ax2.set_ylabel(r"Minimum achievable max-gap $\tau_{\min}(N)$", color="#15803d")
    ax2.tick_params(axis="y", labelcolor="#15803d")
    ax2.set_ylim(0.5, 6.4)
    ax2.set_yticks([1, 2, 3, 4, 5, 6])

    ax.set_title(r"C. Sharp Barriers: Holographic Wall, 2-Color $W(3,2)=9$, & Syndetic $\tau_{\min}$")
    ax.set_xlabel("Interval size N")
    ax.set_ylabel("Subset size (left axis)")
    ax.set_xlim(0.5, 43.5)
    ax.set_ylim(0.5, 24.5)
    lines = [l1, l2, l3, l4]
    ax.legend(lines, [ln.get_label() for ln in lines], loc="upper left", framealpha=0.93)

    # ---------------- Panel D: Option D Greedy vs Base-3 Cantor ----------------
    ax = axes[1, 1]
    n_d = np.array([r["n"] for r in optd], dtype=float)
    y_gr = np.array([r["greedy"] for r in optd], dtype=float)
    y_ca = np.array([r["cantor"] for r in optd], dtype=float)
    n_ref = np.array(sorted(R3_REF.keys()), dtype=float)
    y_ref = np.array([R3_REF[int(k)] for k in n_ref], dtype=float)

    n_grid = np.geomspace(20, 5000, 200)
    y_slope = 1.22 * (n_grid ** (math.log(2) / math.log(3)))

    ax.loglog(n_grid, y_slope, color="#64748b", lw=1.4, ls=":", label=r"Reference $1.22\,N^{\log_3 2}$ ($\log_3 2 \approx 0.6309$)")
    ax.loglog(n_d, y_ca, color="#1f5aa6", lw=2.0, ls="--", marker="s", ms=4.2, label=r"Base-3 Cantor set $S(N)$ (no digit 2)")
    ax.loglog(n_d, y_gr, color="#c92a2a", lw=2.2, marker="o", ms=4.4, label=r"Option D min-destruction greedy ($N=20..5000$)")
    ax.loglog(n_ref, y_ref, color="#111827", lw=0.0, marker="*", ms=8.5, zorder=7, label=r"Exact OEIS $r_3(N)$ ($N \leq 211$)")

    ax.annotate(
        r"Beats Cantor at $3^k$ troughs:" + "\nN=81 (1.25×), 243 (1.28×),\n729 (1.23×), 2187 (1.24×)",
        xy=(243, 41),
        xytext=(24, 105),
        fontsize=7.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff5f5", ec="#c92a2a", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#c92a2a", lw=1.1),
    )
    ax.annotate(
        "N=5000: Greedy 259 vs Cantor 256\n(ratio 1.012; oscillates 0.81×–1.28×,\nzero Behrend shell emergence)",
        xy=(5000, 259),
        xytext=(260, 11.5),
        fontsize=7.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="#f8fafc", ec="#334155", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#334155", lw=1.1),
    )
    ax.set_title(r"D. Option D Min-Destruction Greedy vs. Base-3 Cantor ($N=20..5000$)")
    ax.set_xlabel("Interval size N (log scale)")
    ax.set_ylabel("Constructed 3-AP-free set size (log scale)")
    ax.set_xlim(17, 6500)
    ax.set_ylim(6.5, 420)
    ax.legend(loc="upper left", framealpha=0.93)

    out_path = FIG_DIR / "neon4_wave4_transcript_audit_25.png"
    fig.savefig(out_path, dpi=180)
    plt.close(fig)
    print(f"WROTE {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
