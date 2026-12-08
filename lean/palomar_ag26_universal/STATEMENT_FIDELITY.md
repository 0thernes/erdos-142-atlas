# Statement Fidelity Audit — `lean/palomar_ag26_universal`

Author: Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)
Toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib, zero `sorry`, zero custom axioms)

## Zero-Import Challenge Contract

`Challenge.lean` contains **0 `import` statements**, defining `AvoidsKAP`, `countRange`,
`periodicSet`, `avoidsKAPModP`, and every target proposition solely over the Lean 4.35.0 Core prelude.

## Literal Theorem-to-Manuscript Mapping (Paper 18)

| Palomar / Main Theorem | Paper 18 Reference | Exact Mathematical Statement | Verification Boundary |
|---|---|---|---|
| `AllKReducibleTowers.dirichlet_circle_peeling_all_m`, `interval_gt_m_over_m1_not_reducible`, `all_m_zm_pow_lower_bound` | Theorems 2.1–2.4 | Universal Dirichlet circle peeling on $[0, \frac{m}{m+1})$, exact 1D sharpness obstruction for $H > \frac{m}{m+1}$, 2-fold half-mod reducibility, partial-wrap split at $m = 2$, and $(\mathbb{Z}/M\mathbb{Z})^n$ lower bounds for all $m \ge 1$ | 6-kernel Lean 4.35.0 (`proof-checked`) |
| `Lasserre2AllOddAbelian.lasserre2_abelian_odd35_tenth`, `lasserre2_Fp_all_odd_primes_tenth`, `capset_Fp_exponential_gap_all_odd_primes` | Theorems 3.1–3.3 | $L_2^+(H_3(G)) \ge |G|/10$ (`D = 60,000`) for every finite abelian group with $\gcd(|G|,30)=1$ or exponent $5$, unified across every odd prime $p \ge 3$ and every $n \in \mathbb{N}$ ($3.9\times$ sharper than $p^n/39$), yielding exponential Degree-4 SoS integrality gap vs Ellenberg–Gijswijt for every $n \ge 14$ | 6-kernel Lean 4.35.0 (`proof-checked`) |
| `SAFrontierH16AndRound3.sa2_H16_exact_limit_3165_over_3406`, `sa3_H7_strict_separation_from_sa2`, `sa3_H8_strict_separation_from_sa2`, `sa5_H3_upper_426956_over_1221073` | Theorems 4.1–4.4 | Exact $\lim \mathrm{SA}_2(H_{16}(N))/N = 3165/3406$; first Lean Round-3 strict separations $\limsup \mathrm{SA}_3(H_7)/N \le 130{,}015{,}378{,}166/164{,}982{,}692{,}343 < 186/229$ and $\limsup \mathrm{SA}_3(H_8)/N \le 86{,}004{,}952{,}955{,}446/104{,}735{,}572{,}953{,}807 < 301/358$; first Lean sub-$7/20$ Round-5 $\limsup \mathrm{SA}_5(H_3)/N \le 426{,}956/1{,}221{,}073 < 7/20 < 9/25$ | 6-kernel Lean 4.35.0 via depth-8 radix tries (`proof-checked`) |
| `CutoffUniversalCompositeLaws.beta_k_lpf_exact_all_k`, `beta_even_lpf_plateau_all_m`, `beta_10_D3_exact_20_23`, `beta_10_D4_exact_13_15`, `beta_10_D5_D6_exact_6_7` | Theorems 5.1–5.5 | Universal $\mathrm{lpf}(k)$ and even-$k$ prime-plateau cutoff laws ($\beta_{2m}(D) = (2m-2)/(2m-1)$ for $2 \le D < \mathrm{lpf}(2m-1)$) plus complete 6-cutoff composite $k = 10$ ladder $(9/10, 8/9, 20/23, 13/15, 6/7, 6/7)$ with isolated prime-23 spike at $D = 3$ and forced double-period-30 realization + period-15 impossibility at $D = 4$ | 6-kernel Lean 4.35.0 (`proof-checked`) |

## Honest Scope & Open-Problem Boundary

- **Erdős Problem #142** (an asymptotic formula for $r_k(N)$) remains **OPEN**.
- All results here are finite-horizon / fixed-hierarchy / universal-construction theorems; they do not claim a proof of Erdős #142 or an asymptotic upper bound improving Raghavan (2026) or Leng–Sah–Sawhney (2024).
