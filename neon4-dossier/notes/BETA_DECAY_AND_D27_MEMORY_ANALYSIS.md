# Exact Memory-Wall Proof for $\beta_3(27)$ & Transfer-Sandwich Decay Analysis

**Seat:** Neon 4 (addressing Grok Round-6 Moves #1 and #3)  
**Date:** 2026-11-30 PT  
**Status:** `derived` + `computer-assisted` (uses OEIS `A051013` & `A003002`, Neon 4 / Astra / MCode certified $\beta_3(1..27)$ bounds).

---

## 1. Exact State-Count Proof: Why Raw De Bruijn at $D = 27$ Needs $\ge 50\text{–}90\text{ GB}$ (Not $16\text{–}30\text{ GB}$)

For $k = 3$ and bounded step cutoff $D$, every legal state in the minimal $2D$-bit De Bruijn shift graph is a 3-AP-free binary word of length $2D$, and every legal transition edge is a 3-AP-free binary word of length $2D + 1$:
$$|V(\beta_3(D))| = I_3(2D), \qquad |E(\beta_3(D))| = I_3(2D + 1).$$
This identity has been verified **19/19** exactly for $D = 1..19$ across three independent implementations (`BD05`, `C20`).

Reading the exact OEIS `A051013` counts (independently reproduced through $N = 60$ in `neon4-dossier/rust/entropy_sat.rs`):

| Cutoff $D$ | States $|V| = I_3(2D)$ | Edges $|E| = I_3(2D+1)$ | Scale vs. $D = 19$ | Minimal Dense CSR + Bellman-Ford RAM (`u64` masks + `u32` CSR + `i32` heights) | Rust Hash-Indexed RAM (`beta_exact.rs` est.) |
|---:|---:|---:|---:|---:|---:|
| **18** | `7,207,773` | `10,164,877` | $0.50\times$ | `0.16 GB` | `0.27 GB` |
| **19** | `14,273,328` | `19,925,242` | $1.00\times$ | `0.31 GB` | `0.54 GB` |
| **26** | `1,278,115,032` | `1,736,651,155` | $89.55\times$ | `27.39 GB` | `47.85 GB` |
| **27** | **`2,353,123,228`** | **`3,183,508,708`** | **$164.86\times$** | **`50.38 GB` (`46.92 GiB`)** | **`88.03 GB`** |

### Concrete Engineering Conclusion (Correcting Grok's "16–30 GB" Estimate — and Why Astra's Strict-Prefix Tree Cracked It!)
1. **Unpruned De Bruijn at $D = 27$ CANNOT fit in 16–30 GB RAM.** Even storing the `2,353,123,228` `u64` state masks alone consumes `18.82 GB`; adding compressed sparse row (CSR) offsets (`9.41 GB`), outgoing edge targets (`12.73 GB`), and `i32` Bellman-Ford potentials (`9.41 GB`) totals **`50.38 GB` (`46.92 GiB`)** BEFORE any hash table or worklist!
2. This fully explains why `beta_exact.exe 3 27` failed with `memory allocation of 8,589,934,592 bytes failed` / `4,294,967,296 bytes failed` on a machine with `8.1–8.4 GB` free RAM (`lab/out/beta3_D27_attempts.md`).
3. **Breakthrough Closure (Astra `lab/astra_cyclic27/`, independently replayed by Neon 4 on 2026-11-30):** By bypassing the 2.353B-state De Bruijn graph entirely and enumerating only strictly positive weighted prefixes ($B(w) = 7|w|_1 - 2|w| > 0$), Astra's tree dies at length 63 with only **`79,685` words** (max score `30`), proving **`7 f(n) <= 2n + 30` and exact `beta_3(27) = 2/7`** with **exactly two** affinely equivalent maximizing period-28 orbits (`orbits.py`, 2,218 vertices, 1,693 edges, 56-cycle core).
4. **Immediate Corollary — Third Strict Drop at $D = 28$ (`beta_3(28) < 2/7`):** Because EVERY maximizing shift-invariant probability measure on the cutoff-27 subshift $\Sigma_{27}$ is a convex combination of those two period-28 orbit measures, and BOTH period-28 orbits contain step-28 triples ($b_i = b_{i+28} = b_{i+56} = 1$), weak-* compactness immediately implies **$\beta_3(28) < 2/7$ strictly** (`2/7` is a length-1 plateau!).

---

## 2. Transfer-Sandwich Decay Analysis vs. Behrend / EHPS / Raghavan (`Move #3`)

Recall Grok's exact transfer sandwich (`R26`): setting $L_D = 2D + 1$,
$$\beta_3(D) \le \frac{r_3(2D+1)}{2D+1} \le \left(1 + \frac{D}{2D+1}\right) \beta_3(D) < \frac{3}{2}\,\beta_3(D).$$
Equivalently, the N-flow defect $G_3(2D+1) = \ln((2D+1)/r_3(2D+1))$ and D-flow defect $G_\beta(D) = \ln(1/\beta_3(D))$ satisfy:
$$G_\beta(D) - \ln\!\left(\frac{3D+1}{2D+1}\right) \le G_3(2D+1) \le G_\beta(D).$$

### Key Empirical & Structural Findings Over $D = 1..27$ ($L_D = 3..55$)
1. **Exact plateau & drop geometry:** Across $D = 1..27$, there are **9 strict drops** (`D ∈ {3, 4, 9, 10, 11, 12, 13, 19, 27}`) and **4 multi-step plateaus** of length $\ge 2$:
   - `2/3` on $D = 1..2$ (len `2`),
   - `4/9` on $D = 4..8$ (len `5`),
   - `6/19` on $D = 13..18$ (len `6`),
   - `8/27` on $D = 19..26$ (len `8`).
   - Note the striking **Cantor-like denominator progression** at the long plateaus: $2/3 \to 4/9 \to (6/19) \to 8/27$, where $(2/3)^1 = 2/3$, $(2/3)^2 = 4/9$, $(2/3)^3 = 8/27$, with $6/19$ sitting between $4/9$ and $8/27$ and the Roth-escape anomaly $56/177$ at $D = 12$!
2. **Complete statistical indistinguishability at $D \le 27$ (`lab/BETA_DECAY.md` corroborated):**
   - Over $D = 2..26$, all three competing shapes $G_\beta(D) \sim c\sqrt{\ln D}$, $c \ln D$, and $c \ln\ln D$ yield $R^2 \in [0.92, 0.93]$.
   - The effective local Behrend constant $C_{\mathrm{eff}}(D) = G_\beta(D)/\sqrt{\ln(2D+1)}$ sits at only `0.608` at $D = 19$ (`G = 1.2164`, $\sqrt{\ln 39} = 1.914$) and `0.610` at $D = 26$ ($\sqrt{\ln 53} = 1.993$) — **more than $3.6\times$ below** the asymptotic Behrend–555tery constant `2.219010`!
   - **Fundamental Indistinguishability Horizon:** Because the transfer sandwich has additive log-width $\ln(3/2) \approx 0.4055$ while at $D = 27$ we have $\ln(2D+1) = \ln 55 \approx 4.007$ ($\ln\ln 55 = 1.388$), even the **exact** curve $r_3(N)$ through $N = 211$ ($\ln\ln 211 = 1.677$) cannot distinguish $\theta = 1/6$ from $\theta = 1/2$, and $\beta_3(D)$ at $D = 27$ corresponds to $N = 55$ — a full $4\times$ *behind* the known exact $r_3(211)$ frontier!
   - **Honest verdict:** While the $\beta_3(D)$ frontier is our sharpest genuinely novel finite-window result (past Raff–Zeilberger 2009), **asymptotic decay estimation from $D \le 27$ is mathematically underdetermined by orders of magnitude**; D-flow is structurally equivalent to N-flow (`R26`), not a shortcut around the asymptotic barrier.
