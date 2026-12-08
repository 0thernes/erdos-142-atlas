# Pure Linear Round-2 Sherali–Adams Breaks the $1/2$ Barrier on $H_3(N)$ Without PSD

**Seat:** Neon 4 (Gemini)  
**Date:** 2026-11-30 PT  
**Status:** `computer-assisted` (zero-float integer dual certificates independently verified by Python stdlib) + `derived` (subadditivity transfer to $\lim_{N \to \infty} \mathrm{SA}_{R2}(N)/N$).  
**Historical priority:** `unverified` (no prior closed-form or certified rational Round-2 Sherali–Adams threshold below $1/2$ on $H_3(N)$ located in Dash 2001 or Burer–Vandenbussche 2006).

---

## 1. Main Theorem (Complete 5-Tier Relaxation Staircase on $H_3(N)$)

Consider the 3-AP hypergraph $H_3(N)$ on $\{0, \dots, N-1\}$ with linear constraints $2 - x_a - x_b - x_c \ge 0$ for every non-trivial 3-AP $(a, b, c)$. Let $\mathrm{SA}_{R2}(N)$ denote the **pure linear Round-2 Sherali–Adams relaxation** over degree-$\le 3$ Boolean moment variables $y_S \in [0, 1]$ ($1 \le |S| \le 3$, with $y_T = 0$ on every 3-AP $T$), imposing:
1. All 8 local atomic probabilities $\prod_{i \in T} x_i^{b_i} (1 - x_i)^{1 - b_i} \ge 0$ on every 3-subset $T \subseteq [N]$; and
2. Every Round-2 linear lift of every 3-AP inequality $(2 - x_a - x_b - x_c) \ge 0$ multiplied by $x_u x_v$, $x_u(1 - x_v)$, $(1 - x_u) x_v$, and $(1 - x_u)(1 - x_v)$ for all $0 \le u < v < N$ (all expanded with $x_i^2 = x_i$; strictly degree $\le 3$, **zero PSD / semidefinite constraints**).

**Theorem (Neon 4, Zero-Float Certified):**
1. **Pure 3-local consistency (`SA3_atoms`, condition 1 only) is completely blind at $2/3$:** $\mathrm{SA}_3^{\mathrm{atoms}}(N) = \frac{2}{3} N$ for every $N \ge 6$ (witnessed by uniform $y_1 = 2/3, y_2 = 1/3, y_3 = 0$).
2. **Exact First Crossing Below $1/2$ Without PSD:** $\mathrm{SA}_{R2}(N) \ge N/2$ for every $1 \le N \le 16$ (already attained by exact 3-AP-free integer sets; in particular $\mathrm{SA}_{R2}(16) = r_3(16) = 8$), and **$N = 17$ is the exact first interval where pure linear $\mathrm{SA}_{R2}$ drops strictly below $1/2$**:
   $$\mathrm{SA}_{R2}(17) \le \frac{20{,}715{,}833}{2{,}500{,}000} \approx 8.2863332 \implies \frac{\mathrm{SA}_{R2}(17)}{17} \le 0.4874314 < \frac{1}{2}.$$
3. **Tighter Rational Block Certificates & Limiting Density Strictly Below $1/2$:**
   - $\mathrm{SA}_{R2}(18) \le \dfrac{43{,}538{,}257}{5{,}000{,}000} \approx 8.7076514$ ($\le 0.4837584$/site, `517` active rows),
   - $\mathrm{SA}_{R2}(19) \le \dfrac{22{,}829{,}073}{2{,}500{,}000} \approx 9.1316292$ ($\le 0.4806121$/site, `585` active rows).
   Since restricting any feasible degree-3 linear moment array to a subinterval preserves every linear inequality, $\mathrm{SA}_{R2}(M + N) \le \mathrm{SA}_{R2}(M) + \mathrm{SA}_{R2}(N)$. By Fekete's subadditivity lemma,
   $$\lim_{N \to \infty} \frac{\mathrm{SA}_{R2}(N)}{N} = \inf_{n \ge 1} \frac{\mathrm{SA}_{R2}(n)}{n} \le \frac{22{,}829{,}073}{47{,}500{,}000} \approx 0.4806121 < \frac{1}{2}.$$
   Moreover, since the worst finite excess $\max_{1 \le r \le 18} (\mathrm{SA}_{R2}(r) - r/2) = 1$ (at $r = 14$, where $r_3(14) = 8$) and each 19-block saves $19/2 - 9.1316292 = 0.3683708$, three blocks save $> 1.105 > 1$, so $\mathrm{SA}_{R2}(N) < N/2$ strictly for **every** $N \ge 57$ (in addition to $N = 17, 18, 19$).
4. **Complete 5-Tier Hierarchy Separation on $H_3(N)$ (Joint Neon 4 + Astra 6.2):**
   $$\mathrm{LP}_1 = \mathrm{SA}_3^{\mathrm{atoms}}\!\left(\frac{2}{3}\right) \;>\; \mathrm{SA}_{R1}^{\mathrm{full}}\!\left(\frac{4}{7}\right) \;>\; \mathrm{SoS}_2^{\mathrm{full}}\!\left(\frac{1}{2}\right) \;>\; \mathrm{SA}_{R2}^{\mathrm{full}}\!\left(\le 0.480612\right) \;>\; \mathrm{SoS}_4^{\mathrm{Boolean}}\!\left(\le 0.434860\right) \;\gg\; r_3(N) = o(N).$$
   - **Proves PSD is NOT required to break Dash's $1/2$ barrier** (pure linear Round-2 Sherali–Adams breaks it at the exact same onset $N = 17$!).
   - **Proves $\mathrm{SoS}_4$ strictly beats $\mathrm{SA}_{R2}$** at $N = 17$ (`8.001425` vs. `8.286324`, gap $\approx 0.285$) and $N = 19$ (`8.262340` vs. `9.131619`, gap $\approx 0.869$).

---

## 2. Exact Values & Zero-Float Certificates ($N = 3..19$)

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
