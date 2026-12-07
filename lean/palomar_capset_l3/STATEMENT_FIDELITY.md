# Statement Fidelity Audit — `palomar_capset_l3`

- **Erdős #142 remains OPEN (`$10,000`).** This package proves an unconditional all-`n` Degree-6 Sum-of-Squares (Order-3 Lasserre) lower barrier on the ternary cap-set hypergraph $H_3(\mathbb{F}_3^n)$, breaking strictly past $N^{2/3}$ to $\Omega(N^{3/4}) = \Omega(3^{3n/4})$ for every $n \ge 28$ (and every $n \ge 0$ with explicit constant $1/698$).
- **Exact match to textbook Degree-6 SoS / Order-3 Lasserre SDP:**
  - `FeasibleLasserre (HasLineF3 n) (3^n) 3 D μ` enforces `D > 0`, `μ [] = D`, exact affine-line vanishing `μ S = 0` for every canonical subset `S ⊆ [0, 3^n)` of size `≤ 6` containing three distinct collinear points `a + b + c = 0` in `F_3^n`, and exact positive semidefiniteness `∀ v, 0 ≤ ∑_{|I|,|J| ≤ 3} v_I v_J μ(I ∪ J)`.
  - `solve_integral_soundness` proves every true cap set `A ⊆ F_3^n` is feasible with objective `|A|`, ensuring zero statement drift (`L_3(H_3(F_3^n)) ≥ L_3^+(H_3(F_3^n)) ≥ r_3(F_3^n)`).
  - `solve_three_fourths_all_n` proves `(3^n)^3 * D^4 ≤ 698^4 * sumObj^4` for all `n : Nat` and `(3^n)^3 * D^4 ≤ 13^4 * sumObj^4` for all `n ≥ 28`.
  - `solve_strictly_beats_two_thirds` proves `(3^n)^2 * D^3 < sumObj^3` for all `n ≥ 28`.
- **No hidden weakening:** Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).
- **Non-vacuity & negative controls:** `NonVacuity.lean` certifies `[0, 1, 2]` vs `[0, 1, 3]`, the 4-cap `[0, 1, 3, 4]` in `F_3^2`, and the `n = 28` super-`N^{2/3}` witness; `Falsify/NegControlLineZero.lean` proves a line-violating constant-1 vector is rejected.
