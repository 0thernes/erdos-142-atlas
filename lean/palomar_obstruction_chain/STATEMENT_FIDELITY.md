# Statement Fidelity & Non-Vacuity Audit (`palomar_obstruction_chain`)

## Literal-Statement Fidelity Matrix

| Mathematical Statement | Lean Challenge & Solution | Fidelity Verification |
|---|---|---|
| Karingula–Lovett (`arXiv:2609.27044v1`, Sep 2026): Every `k ≥ 4` AP-supported tensor nonzero on all `k`-APs over any finite abelian group `G` (`|G| = N ≥ 1`) and any field `F` has slice rank `≥ N` | `Challenge_KaringulaLovett_MaximalSliceRank` / `solve_karingula_lovett_maximal_slice_rank` | Zero-division-by-2 proof over arbitrary `FieldLike F` and `FinAbelianGroup N`; standard axioms `[propext, Classical.choice, Quot.sound]`. |
| Karingula–Lovett nontrivial `k`-AP variant (`d ≠ 0`): slice rank `≥ N - 1` | `Challenge_KaringulaLovett_NontrivialKAP` / `solve_karingula_lovett_nontrivial_kap` | Direct instantiation on off-diagonal pairs `Good = {(x_0, x_1) : x_0 ≠ x_1}` (`|Good| = N(N-1)`). |
| Csajbók–Nagy (`arXiv:2606.30186v1`, Jun 2026): Every cyclic group `Z/mZ` (`m ≥ 1`) admits a complete (saturated) 3-AP-free subset `A` with `|A|^2 < 4m` (`s_3(Z/mZ) < 2√m`) | `Challenge_CsajbokNagy_AllM_Cyclic3APSat` / `solve_csajbok_nagy_all_m_cyclic_3ap_sat` | Pure `{3, 4}` mixed-radix construction + 5-profile dyadic tiling + 31 kernel-checked small witnesses; standard Lean 4 axioms, zero `native_decide`. |
| Sharp `√m` cyclic 3-AP saturation subsequence at `m = 4^a` (`a ≥ 1`) | `Challenge_CsajbokNagy_Pow4ExactSqrt` / `solve_csajbok_nagy_pow4_exact_sqrt` | Exact base-4 Cantor set of cardinality `2^a`, `|A|^2 = 4^a`. |
| Sabatini (`arXiv:2611.14464v1`, Nov 2026): Every finite class-2 nilpotent group `G` (even or odd order) admits an abelian Baer group on `H_0 = G^2 Z(G)` transferring every `k`-AP upper bound `M` to `|H_0| * |S| ≤ |G| * M` | `Challenge_Sabatini_Class2BaerTransfer` / `solve_sabatini_class2_baer_transfer` | Root-independent alternating central 2-cocycle `β(u^2 z, v^2 t) = [u, v]^2`, explicit Baer law `a ⊕ b = a b β(a, b)⁻¹`, exact progression preservation + zero-choice double counting. |
| Zero-loss odd-order / full-square-root class-2 Baer correspondence | `Challenge_Sabatini_OddClass2ExactMax` / `solve_sabatini_odd_class2_exact_max` | Exhibits an abelian group `A` on `Fin n` satisfying `∀ k S, HasKAP G k S ↔ HasKAP A k S`. |

## Non-Vacuity & Negative Controls
1. **Concrete non-vacuity (`NonVacuity.lean`):**
   - `Z_5` over `𝔽_2`: explicit 4-AP indicator tensor has slice rank `≥ 5`.
   - `Z / 1000Z`: explicit complete 3-AP-free set satisfies `|A|^2 < 4000`.
   - Heisenberg group `H_3` (order 27, non-abelian, odd-order class-2 nilpotent): admits an abelian Baer group on `Fin 27` with identical `k`-APs for all `k`.
2. **Semantic negative controls (`Falsify/NegControls.lean`):**
   - At `k = 3` on `Z_4`, `(x_0, x_1) ↦ x_0 + 2(x_1 - x_0)` fails injectivity (`(0,1)` and `(0,3)` collide at `2`), demarcating the `k = 3` vs `k ≥ 4` slice-rank phase transition.
   - `[0, 1, 2]` in `Z/7Z` fails `Complete3APFreeMod 7` (contains a 3-AP), and `[0, 1]` fails `Complete3APFreeMod 7` (incomplete at `3`).
   - Non-nilpotent `S_3` (order 6) strictly violates `IsClass2Nilpotent S3`.
3. **Live negative tamper test (`run_palomar_5kernel_audit.py`):** Confirms that injecting `sorry` or a false arithmetic statement triggers immediate non-zero exit rejection.

## Epistemic Boundary
These theorems formally certify three structural pillars of 2026 additive combinatorics (polynomial-method barriers for `k ≥ 4`, universal cyclic 3-AP saturation `< 2√m`, and class-2 nilpotent Baer density transfer). They do **NOT** prove Erdős Problem #142, which remains **OPEN**.
