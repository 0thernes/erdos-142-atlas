# Statement Fidelity Audit — `palomar_critical_lasserre`

- **Erdős #142 remains OPEN (`$10,000`).** This package proves universal lower barriers on the fixed-level `r` Lasserre / Sum-of-Squares hierarchy along the critical diagonal `k = r + 1` (`r ≥ 3`), showing that degree-`2r` SoS is linearly blind (`L_r^+(H_{r+1}(N)) = Θ_r(N)`) even though pure unboosted Bernoulli moments fail with `Θ(N)` `(1, r)` row degree.
- **Exact match to textbook Lasserre / SoS SDP:**
  - `FeasibleLasserre (HasKAP k) N r D μ` enforces `D > 0`, `μ [] = D`, exact hyperedge vanishing `μ S = 0` for every canonical subset `S ⊆ [0, N)` of cardinality `≤ 2r` containing a nontrivial `k`-AP (`∃ a d, 0 < d ∧ ∀ i < k, a + i * d ∈ S`), and exact positive semidefiniteness `∀ v, 0 ≤ ∑_{|I|,|J| ≤ r} v_I v_J μ(I ∪ J)`.
  - Objective `sumObjLasserre N μ = ∑_{i < N} μ [i]`, giving exact rational lower bound `L_r^+(H_{r+1}(N)) ≥ N / diagDenom r` via `diagDenom r * sumObjLasserre N μ = N * D` with `diagDenom r` independent of `N`.
- **No hidden weakening:** Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).
- **Non-vacuity & negative controls:** `NonVacuity.lean` instantiates `N = 100` for `(r=3, k=4)` and `(r=4, k=5)`; `Falsify/NegControlBadZero.lean` proves a 4-AP-violating constant-1 vector is rejected.
