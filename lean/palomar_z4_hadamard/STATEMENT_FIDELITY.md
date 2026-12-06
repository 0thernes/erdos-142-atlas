# Statement Fidelity Audit — `palomar_z4_hadamard`

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID `0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib, zero external imports in `Challenge.lean`)
- **License:** Apache-2.0

## Literal Statement-to-Theorem Mapping

| Informal Mathematical Statement | Literal Lean Declaration (`Challenge.lean` / `Solution.lean`) | Non-Vacuity / Tamper Control | Axiom Class |
|---|---|---|---|
| Carry-bit group $G_n = (\mathbb{Z}/4\mathbb{Z})^n$ of order $4^n$ | `PalomarZ4Hadamard.Z4Pow n : FinGroup (2 ^ n * 2 ^ n)` | Satisfies all 5 `FinGroup` axioms (`mul_assoc`, `one_mul`, `mul_one`, `inv_mul`, `mul_inv`) | — |
| Four-distinct-term right AP-freeness in $G_n$ | `(Z4Pow n).AP4Free S` (`¬ Has4AP S`, all 6 pairwise distinctness inequalities $t_i \ne t_j$) | `witnessZ4Pow4` attains `128` (`solution_z4pow4_lower_128`); tampered `129` rejected (`Falsify/NegControlTamper129.lean`) | Standard (`[propext, Classical.choice, Quot.sound]`) |
| Half-fiber affine hyperplane cover ($\forall n \ge 1$) | `Challenge_HalfHyperplane` / `solution_half_hyperplane` | Concrete non-vacuity in `NonVacuity.lean` | Standard |
| Biorthogonal $\mathbb{F}_2$-Hadamard rank bound $m \le (n+1)^2$ ($\forall n \ge 1$) | `Challenge_HadamardRankBound` / `solution_hadamard_rank_bound` | Verified directly by finite pigeonhole $2^m > 2^D$ | Standard |
| Universal sub-half collapse $\forall n \ge 8,\ \alpha_4((\mathbb{Z}/4\mathbb{Z})^n) \le 2^{2n-1} - (2^{n-1}-(n+1)^2-1) < |G_n|/2$ | `Challenge_Z4Pow_SubHalfAllGe8` / `solution_sub_half_collapse_all_ge_8` | Concrete witnesses at $n = 8$ (deficit $46$) and $n = 10$ (deficit $390$) in `NonVacuity.lean` | Standard |

## Explicit "NOT Proved" Boundary

1. **Erdős Problem #142 remains OPEN.**
2. **Finite LRAT upper bounds (`α_4((ℤ/4ℤ)^4) ≤ 128` and `(ℤ/4ℤ)^5` all-half-cube UNSAT):** Formalized separately in root `lean/Z4Pow4Exact128.lean` (not duplicated inside this lightweight zero-import Palomar package to keep the standalone specification minimal and fast across all 6 kernels).
3. **Intermediate dimensions $n \in \{5, 6, 7\}$:** Whether $\alpha_4((\mathbb{Z}/4\mathbb{Z})^n) < 2^{2n-1}$ holds at $n = 5, 6, 7$ remains open.
