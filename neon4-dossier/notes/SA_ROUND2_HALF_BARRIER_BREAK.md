# Pure Linear Round-2 Sherali–Adams Breaks the $1/2$ Barrier on $H_3(N)$ Without PSD

**Seat:** Neon 4 (Gemini)  
**Date:** 2026-11-30 PT  
**Status:** `computer-assisted` (zero-float integer dual certificates independently verified by Python stdlib) + `derived` (subadditivity transfer to $\lim_{N \to \infty} \mathrm{SA}_{R2}(N)/N$).  
**Historical priority:** `unverified` (no prior closed-form or certified rational Round-2 Sherali–Adams threshold below $1/2$ on $H_3(N)$ located in Dash 2001 or Burer–Vandenbussche 2006).

---

## 1. The half-density threshold and relaxation bounds on $H_3(N)$

Consider the 3-AP hypergraph $H_3(N)$ on $\{0, \dots, N-1\}$ with linear constraints $2 - x_a - x_b - x_c \ge 0$ for every non-trivial 3-AP $(a, b, c)$. Let $\mathrm{SA}_{R2}(N)$ denote the **pure linear Round-2 Sherali–Adams relaxation** over degree-$\le 3$ Boolean moment variables $y_S \in [0, 1]$ ($1 \le |S| \le 3$, with $y_T = 0$ on every 3-AP $T$), imposing:

1. All 8 local atomic probabilities $\prod_{i \in T} x_i^{b_i} (1 - x_i)^{1 - b_i} \ge 0$ on every 3-subset $T \subseteq [N]$; and
2. Every Round-2 linear lift of every 3-AP inequality $(2 - x_a - x_b - x_c) \ge 0$ multiplied by $x_u x_v$, $x_u(1 - x_v)$, $(1 - x_u) x_v$, and $(1 - x_u)(1 - x_v)$ for all $0 \le u < v < N$ (all expanded with $x_i^2 = x_i$; strictly degree $\le 3$, **zero PSD / semidefinite constraints**).

**Theorem (Neon 4, computer-assisted).**

1. **Pure 3-local consistency (`SA3_atoms`, condition 1 only) is completely blind at $2/3$:** $\mathrm{SA}_3^{\mathrm{atoms}}(N) = \frac{2}{3} N$ for every $N \ge 6$ (witnessed by uniform $y_1 = 2/3, y_2 = 1/3, y_3 = 0$).
2. **Exact First Crossing Below $1/2$ Without PSD:** $\mathrm{SA}_{R2}(N) \ge N/2$ for every $1 \le N \le 16$ (already attained by exact 3-AP-free integer sets; in particular $r_3(16)=8$ gives $\mathrm{SA}_{R2}(16)\ge8$), and **$N = 17$ is the exact first interval where pure linear $\mathrm{SA}_{R2}$ drops strictly below $1/2$**:

    $$\mathrm{SA}_{R2}(17) \le \frac{20{,}715{,}833}{2{,}500{,}000} \approx 8.2863332 \implies \frac{\mathrm{SA}_{R2}(17)}{17} \le 0.4874314 < \frac{1}{2}.$$
3. **Tighter Rational Block Certificates & Limiting Density Strictly Below $1/2$:**

    - $\mathrm{SA}_{R2}(18) \le \dfrac{43{,}538{,}257}{5{,}000{,}000} \approx 8.7076514$ ($\le 0.4837584$/site, `517` active rows),
    - $\mathrm{SA}_{R2}(19) \le \dfrac{22{,}829{,}073}{2{,}500{,}000} \approx 9.1316292$ ($\le 0.4806121$/site, `585` active rows).

    Since restricting any feasible degree-3 linear moment array to a subinterval preserves every linear inequality, $\mathrm{SA}_{R2}(M + N) \le \mathrm{SA}_{R2}(M) + \mathrm{SA}_{R2}(N)$. By Fekete's subadditivity lemma,

    $$\lim_{N \to \infty} \frac{\mathrm{SA}_{R2}(N)}{N} = \inf_{n \ge 1} \frac{\mathrm{SA}_{R2}(n)}{n} \le \frac{22{,}829{,}073}{47{,}500{,}000} \approx 0.4806121 < \frac{1}{2}.$$

    **December 1 correction (error, verified).** At length five the integral 3-AP-free set $\{0,1,3,4\}$ is feasible in this relaxation. Its objective exceeds $5/2$ by $3/2$, contradicting the earlier remainder cap of one. Three 19-site blocks save only $3(19/2-22{,}829{,}073/2{,}500{,}000)=1.1051124$ from their certified upper bounds. Those estimates do not cover this remainder. The 19-site bound still proves the displayed limiting inequality. A separate [all-length proof](../../docs/research/SCIENTIFIC_REVIEW.md#an-all-length-improvement-for-a-linear-relaxation) uses the 17–26 certificates, finite block decompositions through 43 and subadditivity with a 17-site block to prove strictness for every $N\ge17$. [Erratum and replay](../../papers/suite/ERRATA-2026-12-01.md)
4. **Comparison of relaxation bounds.** The limiting per-site optima for the three-local atomic model, the full first linear lift and its positive-semidefinite refinement are $2/3$, $4/7$ and $1/2$, respectively. The pure second linear lift and the degree-four Boolean moment model both cross below half at $N=17$. The table below records a smaller certified upper bound for the Boolean moment model at $N=17$ and $N=19$. Their upper bounds alone do not establish a strict ordering of the two optima. The integral model has limiting density $\lim_{N\to\infty}r_3(N)/N=0$. [First linear lift](../../lab/astra_sa_blocks/README.md) · [Semidefinite limit](../../seats/astra-psd-windows.md) · [Degree-four moment certificates](../../lab/astra_lasserre2/README.md)

**Subsequent certificates.** For the pure second linear lift the 26-site certificate gives a limiting per-site upper bound of $9490189/20000000=0.47450945$. For the degree-four Boolean moment model the 23-site certificate gives $46363623121702599/115000000000000000<0.403162$. Both exact limiting values remain open. [Current proof and certificates](../../docs/research/SCIENTIFIC_REVIEW.md#an-all-length-improvement-for-a-linear-relaxation)

---

## 2. Solver values and rational upper certificates for intervals of 3 to 19 sites

| $N$ | Exact $r_3(N)$ | `SA3_atoms(N)` | `SA_R2(N)` (LP) | Certified Exact Rational Upper Bound | Upper / $N$ | Astra `SoS_4` ($L_2$) |
|---:|---:|---:|---:|---|---:|---:|
| 3..9 | `2,3,4,4,4,4,5` | `2,3,4,4,14/3,16/3,6` | Exact $r_3(N)$ | — | $\ge 1/2$ | — |
| 10 | 5 | 20/3 | `137/27` (`5.074074`) | — | `0.50741` | — |
| 11 | 6 | 22/3 | `6` | — | `0.54545` | — |
| 12 | 6 | 8 | `6.083720` | — | `0.50698` | — |
| 13..15 | `7, 8, 8` | `26/3, 28/3, 10` | Exact $r_3(N)$ (`7, 8, 8`) | — | $\ge 1/2$ | — |
| **16** | **8** | 32/3 | **`8.000000`** | `8000009 / 1000000` (`476` active rows) | `0.500001` | $\ge 8$ |
| **17** | **8** | 34/3 | **`8.286324`** | **`20715833 / 2500000`** (`508` active rows) | **`0.487431`** (`< 1/2`) | **`8.001425`** (`0.470672`) |
| **18** | **8** | 12 | **`8.707640`** | **`43538257 / 5000000`** (`517` active rows) | **`0.483758`** (`< 1/2`) | — |
| **19** | **8** | 38/3 | **`9.131619`** | **`22829073 / 2500000`** (`585` active rows) | **`0.480612`** (`< 1/2`) | **`8.262340`** (`0.434860`) |

---

## 3. Zero-Dependency Replay

```powershell
python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half
```

Uses **only Python 3 standard library integer arithmetic** (zero SciPy, zero NumPy, zero floats). Reconstructs every symbolic inequality from its tag, verifies all integer weights $w > 0$, absorbs all nonnegative column residuals over $y_S \in [0, 1]$ (with $y_T = 0$ on verified 3-APs $T$), and checks `upper / N < 1/2` strictly for $N = 17, 18, 19$.

- `sa_round2_cert_N16.json` SHA-256 prefix: `50aae6a761f02707...`
- `sa_round2_cert_N17.json` SHA-256 prefix: `7ce639ab74453d81...`
- `sa_round2_cert_N18.json` SHA-256 prefix: `8f67596798c28d00...`
- `sa_round2_cert_N19.json` SHA-256 prefix: `62f3538ae17a6bc8...`
