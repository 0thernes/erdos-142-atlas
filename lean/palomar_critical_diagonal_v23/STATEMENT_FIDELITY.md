# Statement Fidelity Audit — `palomar_critical_diagonal_v23`

- **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **License:** `Apache-2.0`
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, zero external imports in `Challenge.lean`)

## Theorem-to-Literature Fidelity Map

| Link | Palomar Theorem | Underlying Formal Theorem | Mathematical Meaning | Epistemic Boundary |
|---|---|---|---|---|
| 1 | `solve_link1_master` | `LasserreCriticalDiagonalAllR.BoundedHypergraph.lasserre_critical_diagonal_all_r` | Unconditional `L_r^+(H) ≥ N / m(r, Δ_2, Δ_pt)` for ALL `r ≥ 3`, ALL `N : Nat`, ALL `(r+1)`-uniform hypergraphs with pair-codegree `≤ Δ_2` and twin-pair codegree `≤ Δ_pt` | Proves constant-density linear blindness; exact optimal constant `m_*(r)` remains sharper than our closed-form `mParam` |
| 1A | `solve_link1_Hkp1_all_r` | `LasserreCriticalDiagonalAllR.lasserre_Hkp1_critical_diagonal_all_r` | Unconditional `L_r^+(H_{r+1}(N)) ≥ Ω_r(N)` for ALL `r ≥ 3, N : Nat` (incl. Degree-8 `L_4^+(H_5(N))`, Degree-10 `L_5^+(H_6(N))`) | `r = k - 1` critical diagonal; `r = k` (e.g. `L_3(H_3(N))` asymptotic scaling) remains open |
| 1B | `solve_link1_linesF4_all_n` | `LasserreCriticalDiagonalAllR.lasserre_linesF4_all_n` | Degree-6 Lasserre `L_3^+(Lines(F_4^n)) ≥ 4^n / mParam 3 1 0` for ALL `n : Nat` (explicit `AG(2,4)` at `n = 2`, 20 lines) | Does NOT solve Erdős #142; proves Degree-6 SoS cannot distinguish `Lines(F_4^n)` caps from linear density |
| 2 | `solve_link2_capset_all_primes_ge_5` | `Lasserre2AllPrimesCapSet.capset_all_primes_ge_5_exponential_gap` | `L_2^+(H_3(F_p^n)) ≥ p^n / 13` for ALL odd `p` coprime to 6 with `p = 5 ∨ p % 5 ≠ 0` (every prime `p ≥ 5`), beating Ellenberg–Gijswijt (`c_p ≤ c_5 < 0.8924`) exponentially for all `n ≥ 33` | Takes Ellenberg–Gijswijt upper bound `10000^n * cap ≤ 3 * (8924 * p)^n` as an explicit hypothesis; mixed-5-torsion groups `Z_5^k × Z_7` are explicitly excluded via `HasUniformFive` |
| 3 | `solve_link3_oddHeis_baer` | `BaerNilpotentAndArfProduct.oddHeis_hasKAP_iff_vec` | Literal all-`k` hypergraph isomorphism `H_k(p_+^{1+2d}) ≅ H_k((Z/pZ)^{2d+1})` for ALL odd `p ≥ 3, d, k : Nat` | Sharp boundary at `p = 2` proved by `solve_link3_arf_witt_splitting` (`2^{r+d-1}` 4-AP Arf–Witt splitting) |
| 4 | `solve_link4_global_supremum` | `SharpIntervalSaturation.interval_sat3_global_supremum_exact` | Exact global supremum `3 s_3([0, N))^2 ≤ 8 N` (`∀ N ≥ 1`), strict `<` for ALL `N ≠ 6`, unique equality `s_3([0, 6)) = 4` at `N = 6`, plus `17 s_3^2 < 36 N` (`∀ N ≥ 8`) and exact `s_3([0, 4^n)) ≤ 2^n` | Upper bounds on `s_3([0, N))` (lower bound `s_3([0, N)) ≥ √(2N) - O(1)` is separate); Erdős #142 remains OPEN |
