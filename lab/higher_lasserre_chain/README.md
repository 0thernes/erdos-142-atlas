# Higher-Order Lasserre, Prime-$k$ Saturation, and Open Cutoff Frontier Chain (`v0.21.0`)

**Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA  
**License:** Apache-2.0 (`OEIS` references retain `CC BY-SA 4.0`)  
**Epistemic Boundary:** **Erdős Problem #142 on $r_k(N)$ remains OPEN.** Nothing in this directory claims a solution to Erdős #142. Exploratory Moonlab/QGTL/QRNG diagnostics are strictly separated from formal mathematical theorems.

---

## Chained Breakthrough Summary (Links 1–4)

### Link 1 — Universal Higher-Order Lasserre / Degree-$2r$ SoS Barriers (`Q7`)
- **Lean 4.35.0 Module:** [`lean/HigherOrderLasserreBarrier.lean`](../../lean/HigherOrderLasserreBarrier.lean) (zero-Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`; `indicator_feasible` strictly `[propext, Quot.sound]`).
- **Standalone Palomar Registry Package:** [`lean/palomar_higher_lasserre/`](../../lean/palomar_higher_lasserre/) (`Challenge.lean`, `Solution.lean`, `NonVacuity.lean`, `Falsify/NegControlBadZero.lean`, `comparator.json`, `formalization.yaml`, `STATEMENT_FIDELITY.md`).
- **Headline Theorems (`proof-checked` across all 6 independent Lean kernels):**
  1. `indicator_feasible`: Soundness of literal integer-scaled level-$r$ Boolean Lasserre ($r_k(N) \le L_r^+(H_k(N)) \le L_r(H_k(N))$).
  2. `quad_bernoulli_mobius_decomp` + `deltaInt_eq_zero_of_unhit`: Exact pure-integer $p$-biased Möbius decomposition and support-cancellation identity.
  3. `lasserre_critical_two_sevenths_all_r_k`: **Universal constant barrier** $L_r^+(H_k(N)) \ge \frac{2}{7} N$ for **all** $r \ge 2$, **all** $k \ge 2r$, and **all** $N \in \mathbb{N}$ (corollaries: $L_2^+(H_4(N)) \ge \frac{2}{7} N$, $L_3^+(H_6(N)) \ge \frac{2}{7} N$).
  4. `bounded_codegree_lasserre_linear_barrier`: **Abstract bounded-pair-codegree hypergraph barrier** $L_r^+(\mathcal{H}) \ge N / \bigl(2 + 8^r(r + r^2 \Delta_2 k + 1)^r\bigr)$ for **all** $r \ge 1$, $k \ge r + 2$, and $N \in \mathbb{N}$ whenever every pair of vertices lies in at most $\Delta_2$ edges.
  5. `lasserre_linear_blindness_all_k_ge_r_plus_2`, `lasserre3_H5_linear_barrier_all_N`, `lasserre4_H6_linear_barrier_all_N`: **Linear blindness** $L_r^+(H_k(N)) = \Omega_{r,k}(N)$ for **all** $r \ge 1, k \ge r + 2$, including **Degree-6 SoS on 5-APs** ($L_3^+(H_5(N)) \ge c_3 N$) and **Degree-8 SoS on 6-APs** ($L_4^+(H_6(N)) \ge c_4 N$).
  6. `pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1`: Exact sharpness witness proving that unboosted $p$-biased Bernoulli hits unbounded $\Theta(N)$ row degree precisely at the boundary $k = r + 1$.
- **Compiled Eshkol Automatic Differentiation Finding (`eshkol_higher_lasserre_ad.esk`):** Exact differentiation of $\alpha_r = (1 + (r(2r-1))^{1/r})^{-1}$ locates the continuous global minimum at $r^* = 2.4493784$, where $\alpha(r^*) = 0.284703 < 2/7 = 0.285714$ dips strictly below $2/7$ *between* the integers $r = 2$ ($\alpha_2 = 0.289898$) and $r = 3$ ($\alpha_3 = 0.288499$), explaining why discrete $r \ge 2$ universally clears $2/7$.

### Link 3A — Open Bounded-Difference Cutoff Closures (`Q3/Q4`)
- **Lean 4.35.0 Module:** [`lean/CutoffFrontierV021.lean`](../../lean/CutoffFrontierV021.lean) (zero-Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, with all 3 boundary negative controls strictly `[propext, Quot.sound]`), proving general `periodic_cutoff_lower`, `strict_prefix_upper_sound`, all three periodic lower bounds, and three sharp period-boundary negative controls.
- **Native OpenMP/C++20 + Safe Rust Dual Verifiers:** `dfs_k3_d85.cpp`, `dfs_cutoff_omp.cpp`, `verify_cutoffs_rust.rs`, `cutoff_rust_dual_receipt.txt`, `cutoff_breakthroughs_v021.json`.
- **Triple-Crown Open Cutoff Advances:**
  - **$k = 3, D = 85\text{--}90$ (strictly breaks the $\beta_3(69\text{--}84) = 1/5$ plateau at $D = 85$):**
    $$17/91 \; (0.186813) \;\le\; \beta_3(85\text{--}90) \;\le\; 5/26 \; (0.192308) \;<\; 1/5$$
    - Lower: `W91` (`17/91`, valid $D = 1\text{--}90$, fails $D = 91$, `k3_D85_to_90_lower_17_91`).
    - Upper at $D = 85$: $5 f_{3,85}(n) \le n + 39$ (bit-for-bit C++/Rust match `5,871,983,093` visits); $96 f_{3,85}(n) \le 19n + 757$ (`14.30B` visits); $46 f_{3,85}(n) \le 9n + 374$ (`30.54B` visits); $26 f_{3,85}(n) \le 5n + 222$ (`79,186,871,485` visits, `peak = 222`, `maxD = 48/100`).
  - **$k = 4, D = 35\text{--}54$ (strictly breaks the $\beta_4(27\text{--}34) = 2/5$ plateau at $D = 35$ and brackets 20 cutoffs within $2/715 = 0.002797$):**
    $$21/55 \; (0.381818) \;\le\; \beta_4(35\text{--}54) \;\le\; 5/13 \; (0.384615) \;<\; 2/5$$
    - Lower: `W55` (`21/55`, valid $D = 1\text{--}54$, fails $D = 55$, `k4_D35_to_54_lower_21_55`, verified in Lean, NASM ASM+C11, Safe Rust, Zig, Python).
    - Upper at $D = 35$: $5 f_{4,35}(n) \le 2n + 32$ (bit-for-bit C++/Rust match `2,279,529,420` visits); $48 f_{4,35}(n) \le 19n + 318$ (`9.42B` visits); $18 f_{4,35}(n) \le 7n + 126$ (`45.58B` visits); $13 f_{4,35}(n) \le 5n + 94$ (`133,409,549,035` visits, `peak = 94`, `maxD = 95/180`).
  - **$k = 5, D = 25\text{--}26$ (nearly halves the open $[5/9, 3/5]$ bracket):**
    $$5/9 \; (0.555556) \;\le\; \beta_5(25\text{--}26) \;\le\; 11/19 \; (0.578947) \;<\; 3/5$$
    - Lower: `W27` (`15/27 = 5/9`, valid $D = 1\text{--}26$, fails $D = 27$, `k5_D25_to_26_lower_5_9`).
    - Upper at $D = 25$: $22 f_{5,25}(n) \le 13n + 186$ (bit-for-bit C++/Rust match `3,808,044,827` visits); $12 f_{5,25}(n) \le 7n + 110$ (`19.99B` visits); $19 f_{5,25}(n) \le 11n + 182$ (`59,751,122,184` visits, `peak = 182`, `maxD = 66/160`).

### Link 3B — Universal Prime-$k$ Saturation & Exact $s_5(1\text{--}42)$, $s_6(1\text{--}35)$ Censuses (`Q10`)
- **Lean 4.35.0 Module:** [`lean/HigherKSaturation.lean`](../../lean/HigherKSaturation.lean) (imports `PrimeBaseSaturation`, zero-Mathlib, zero `sorry`, zero `native_decide`, passes all 6 independent Lean kernels).
- **Headline Theorems (`proof-checked`):**
  - `prime_k_saturation`: $s_p(p^t) \le (p - 1)^t = N^{\log_p(p-1)}$ for **every prime** $p \ge 3$, every omitted slot $s < p$, and every $t \in \mathbb{N}$ — yielding the first kernel-checked infinite sublinear saturation bounds for $k \in \{7, 11, 13, 17, 19, 23\}$ (e.g., $s_7(7^t) \le 6^t \approx N^{0.920782}$).
  - `prime_or_succ_prime_saturation`: Unified covering theorem for all $k \ge 3$ with $\operatorname{IsPrime}(k) \lor \operatorname{IsPrime}(k+1)$.
  - `neg_control_base8_k7_fails`, `neg_control_base9_k8_fails`, `neg_control_base10_k9_fails`: Constructive composite-base negative controls (`[propext, Quot.sound]` only).
  - `s5_42_upper_18`, `s6_35_upper_20`: Kernel-checked optimal maximal saturation witnesses matching exact CaDiCaL 1.9.5 censuses `s_5(1..42)` and `s_6(1..35)` (`s5_s6_exact_censuses.json`).

### Link 4 — Eight-Language Cross-Verification & Quarantined Exploratory Diagnostics
| Layer / Language | Source File | Receipt / Output | Scope & Role |
|---|---|---|---|
| Lean 4.35.0 (6 kernels) | `run_6kernel_audit.py` | `six_kernel_audit_report.json` | Formal proof checking (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin` + negative tamper) |
| Eshkol AD (native LLVM) | `eshkol_higher_lasserre_ad.esk` | `eshkol_higher_lasserre_receipt.txt` | Exact continuous derivative $r^* = 2.4493784$ of $\alpha_r$, scaling exponents, sensitivities |
| NASM x86-64 ASM + ISO C11 | `lasserre_u_kernel.asm`, `verify_higher_lasserre_asm.c` | `asm_c11_verifier_receipt.txt` | Integer quadratic forms, AM-GM margins, `W55`/`W27` periodic witnesses + negative controls |
| Safe Rust (`forbid(unsafe)`) | `verify_higher_lasserre.rs`, `verify_cutoffs_rust.rs` | `rust_verifier_receipt.txt`, `cutoff_rust_dual_receipt.txt` | Exact integer Lasserre + bit-for-bit cutoff DFS visit verification (`2.28B`, `5.87B`, `3.81B`) |
| Zig 0.17.0 (`-OReleaseSafe`) | `verify_higher_lasserre.zig` | `zig_verifier_receipt.txt` | Independent overflow-checked integer Lasserre, witnesses, prime-$k$ exponents |
| C++20 / OpenMP | `dfs_cutoff_omp.cpp`, `dfs_k3_d85.cpp` | `cutoff_breakthroughs_v021.json` | Zero-checkpoint strict-positive-prefix upper bounds up to $133.41 \times 10^9$ visits |
| Python 3.12 + NumPy | `verify_higher_lasserre.py` | `higher_lasserre_verification_report.json` | Spectral $\lambda_{\min} > 0$ + negative tamper $\lambda_{\min} < 0$ + `W91`/`W55`/`W27` + `s_5`/`s_6` |
| Moonlab + QGTL + `quantum_rng` | `moonlab_qgtl_qrng_higher_lasserre.c` | `moonlab_qgtl_qrng_receipt.txt` | **Quarantined exploratory diagnostic:** 16-qubit `libquantumsim.dll` entanglement + QGTL susceptibility across $H_3\text{--}H_6$ + pre-registered 40v40 QRNG vs SplitMix64 RCT on $\mathbb{Z}/55\mathbb{Z}$ (honest null Welch $z = +1.169$, rediscovered `21/55` witness) |

---

## Reproducibility Commands

```powershell
$py = (py -3.12 -c "import sys; print(sys.executable)")
& $py lab\higher_lasserre_chain\verify_higher_lasserre.py
& $py lab\higher_lasserre_chain\run_6kernel_audit.py
```
