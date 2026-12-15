# Statement Fidelity Audit — `erdos-142-uniform-doubling-k`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington)
- **Toolchain:** Lean `v4.35.0` (zero Mathlib, `autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Status:** Machine-checked (`zero sorry`, `zero admit`, `zero native_decide`, `zero custom axioms`); not externally peer reviewed. Does not resolve Erdős Problem #142, which remains open.

## First-Principles Definitions

| Mathematical Object | Lean 4 Definition (`UniformDoublingK.Palomar`) | Fidelity Verification |
|---|---|---|
| $k$-AP-free subset $A \subseteq \{0,\dots,N-1\}$ | `ValidSet k N A := A.Nodup ∧ (∀ x ∈ A, x < N) ∧ IsKAPFree k A` where `IsKAPFree k A := ∀ a d, 0 < d → (∀ i < k, a + i * d ∈ A) → False` | Exact literal match: forbidding `d > 0` excludes constant progressions; `A.Nodup` prevents duplicate-count inflation; `x < N` restricts to the $N$-element interval $\{0,\dots,N-1\}$. |
| Extremal size $r_k(N)$ | `r k N := maxUpTo (fun m => ∃ A : List Nat, ValidSet k N A ∧ A.length = m) N` | Proved in `UniformDoublingK.Core` (`r_spec`, `r_le_of_valid`, `r_le_self`, `r_eq_self_of_lt`, `r_lt_self_of_ge`, `r_mono`, `r_subadd`) directly from `ValidSet` without axiomatizing `r`. |
| Binary bit-length $\lceil \log_2(n+1) \rceil$ | `bitLen 0 = 0`, `bitLen (n+1) = 1 + bitLen ((n+1)/2)` | Proved in `Core`: `n < 2 ^ bitLen n` and `bitLen n ≤ n / 2 + 1` for `n ≥ 4`. |

## Theorem-by-Theorem Audit (`PalomarChallenge.lean` vs. `PalomarSolution.lean`)

1. **`all_k_cantor_doubling`:** Exact match to Theorem 1 (`(2m + 1) * r k N ≤ (m + 1) * r k (2 * N)` for all `k ≥ 4`, `1 ≤ m ≤ 2^d`, `2 * m * (k - 1)^d ≤ (k - 3) * (k - 2)^d`, and EVERY `N ≥ 1`). Cleared-denominator integer form eliminates division-by-zero junk values.
2. **`all_k_general_multiplier_cantor`:** Exact match to Theorem 2 for arbitrary integer multiplier `M ≥ 2`, `k ≥ M + 2`, and every `N ≥ 1`.
3. **`universal_ceiling_all_M`:** Exact match to Theorem 3 (`N₀ = ⌈k/M⌉ ≥ 1` and `N₀ * r k (M * N₀) ≤ (M * N₀ - 1) * r k N₀`). Matches the exact infimum upper bound $M - 1/\lceil k/M \rceil$ without asymptotic slack.
4. **`all_k_exact_first_order_rate`:** Exact match to Theorem 4 (`k ≥ 10`, `d = bitLen k`, `m = ((k - 3) * (k - 1 - d)) / (2 * (k - 1)) ≥ 1`, `(2m + 1) * r k N ≤ (m + 1) * r k (2 * N)`), yielding $2 - \frac{2}{k} - O(\frac{\log k}{k^2})$.
5. **`inf_doubling_tends_to_two`:** Exact match to Theorem 5 (`∀ q ≥ 1, ∃ K₀, ∀ k ≥ K₀, ∀ N ≥ 1, (2q - 1) * r k N ≤ q * r k (2 * N)`), proving $\lim_{k \to \infty} \inf_{N \ge 1} \frac{r_k(2N)}{r_k(N)} = 2$.
6. **`small_k_sharp_all_N_bounds`:** Exact match to Theorem 6 (7 simultaneous unconditional all-$N$ lower bounds for $k \ge 6, 7, 8, 9, 10, 12, 16$: $17/11, 21/13, 5/3, 32/19, 19/11, 16/9, 11/6$). Note: during formalization, Lean's kernel caught a subtle $N = 1$ edge case (`fa + cb > fW` when `fW = 0, fa = 0, cb = 1`) in an initial draft LP script, forcing strict enforcement of `a + b ≤ W` in all mixed floor/ceiling separation constraints; all 7 rational bounds survived unchanged with strictly sound certificates.

## Non-Vacuity & Negative Controls

- `NonVacuity.lean` proves concrete witnesses `r 4 2 = 2`, `r 4 4 ≤ 3`, `r 6 5 = 5`, `r 6 6 ≤ 5`, and concrete instantiations of Theorems 1–5.
- `Falsify/` contains three negative controls verifying that the framework rejects false claims:
  - `Falsify/BadCeiling.lean`: attempts to exceed the universal ceiling at $k = 6$ ($5/3$ vs. $5/3 + \varepsilon$ at $N = 3$).
  - `Falsify/BadGap.lean`: attempts the $N = 1$ edge case `fl 24 4 1 + cl 24 6 1 ≤ fl 24 12 1` that Lean caught in `sep_fcf`.
  - `Falsify/BadMonotonicity.lean`: attempts the false bound `r 4 4 = 4` (contradicted by `r_lt_self_of_ge`).
