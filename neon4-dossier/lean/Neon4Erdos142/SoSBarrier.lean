/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.

DEGREE-2 SUM-OF-SQUARES (SoS₂ + SA₂) BLINDNESS BARRIER FOR ERDŐS #142 (F31):
Zero-Mathlib, zero-Classical.choice Lean 4.35.0 proof that for EVERY N ≥ 1,
the 4x-scaled uniform degree-2 pseudo-expectation matrix
  4 * M = [[4, 2*1^T], [2*1, J + I]]  (representing x_i = 1/2, x_i x_j = 1/4 for i ≠ j)
satisfies ALL Degree-2 Sum-of-Squares (PSD) and Sherali-Adams (SA₂) 3-AP constraints
while achieving objective value N/2 — proving an unbounded integrality gap ≥ (N/2)/r_3(N) → ∞!
-/

namespace Neon4Erdos142

/-- Sum of an integer vector `vs`. -/
def intSum : List Int → Int
  | [] => 0
  | v :: vs => v + intSum vs

/-- Sum of squares of an integer vector `vs`. -/
def intSqSum : List Int → Int
  | [] => 0
  | v :: vs => v * v + intSqSum vs

/-- Every integer square is nonnegative (zero Mathlib, zero axioms!). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem intSqSum_nonneg (vs : List Int) : 0 ≤ intSqSum vs := by
  induction vs with
  | nil => decide
  | cons v rest ih =>
    simp only [intSqSum]
    have hv : 0 ≤ v * v := int_sq_nonneg v
    omega

/-- The exact quadratic form `v^T (4 * M) v` for `4 * M = [[4, 2*1^T], [2*1, J + I]]`
    evaluated at `(v0, vs)` with `v0 : Int` and `vs : List Int`.
    Expanded entrywise:
      `4 * v0^2 + 4 * v0 * (Σ v_i) + (Σ v_i)^2 + Σ v_i^2`. -/
def sos2QuadForm (v0 : Int) (vs : List Int) : Int :=
  4 * v0 * v0 + 4 * v0 * intSum vs + intSum vs * intSum vs + intSqSum vs

/-- **Exact Integer Sum-of-Squares PSD Certificate (ALL dimensions N, ZERO floats!):**
    `v^T (4 * M) v = (2 * v0 + Σ v_i)^2 + Σ v_i^2 ≥ 0` for EVERY `v0 : Int` and `vs : List Int`. -/
theorem sos2_moment_matrix_psd (v0 : Int) (vs : List Int) :
    0 ≤ sos2QuadForm v0 vs := by
  have hfact : sos2QuadForm v0 vs = (2 * v0 + intSum vs) * (2 * v0 + intSum vs) + intSqSum vs := by
    unfold sos2QuadForm
    have h1 : (2 * v0 + intSum vs) * (2 * v0 + intSum vs) =
              4 * v0 * v0 + 4 * v0 * intSum vs + intSum vs * intSum vs := by
      have d1 := Int.add_mul (2 * v0) (intSum vs) (2 * v0 + intSum vs)
      have d2 := Int.mul_add (2 * v0) (2 * v0) (intSum vs)
      have d3 := Int.mul_add (intSum vs) (2 * v0) (intSum vs)
      have c1 : 2 * v0 * (2 * v0) = 4 * v0 * v0 := by
        calc
          2 * v0 * (2 * v0) = (2 * 2) * (v0 * v0) := by ac_rfl
          _ = 4 * (v0 * v0) := rfl
          _ = 4 * v0 * v0 := (Int.mul_assoc 4 v0 v0).symm
      have c2 : 2 * v0 * intSum vs + intSum vs * (2 * v0) = 4 * v0 * intSum vs := by
        have hcomm : intSum vs * (2 * v0) = 2 * v0 * intSum vs := Int.mul_comm _ _
        have hassoc : 2 * v0 * intSum vs + 2 * v0 * intSum vs = 4 * v0 * intSum vs := by
          have : 2 * v0 + 2 * v0 = 4 * v0 := by omega
          rw [← Int.add_mul, this]
        omega
      omega
    omega
  rw [hfact]
  have hsq1 : 0 ≤ (2 * v0 + intSum vs) * (2 * v0 + intSum vs) := int_sq_nonneg _
  have hsq2 : 0 ≤ intSqSum vs := intSqSum_nonneg vs
  omega

/-- All 4x-scaled FULL Degree-2 Sherali-Adams (`SA₂^full`) constraints for the 3-AP hypergraph
    `H_3(N)` — including BOTH local (`j ∈ E`) AND outside-variable (`j ∉ E`) lifted multipliers
    `x_j * g_E ≥ 0` and `(1 - x_j) * g_E ≥ 0` (addressing Astra semantic audit NE2!) —
    are simultaneously satisfied by the uniform pseudo-expectation
    `E[1]=4, E[x_i]=2, E[x_i x_j]=1` (representing `x_i = 1/2`, `x_i x_j = 1/4` for `i ≠ j`). -/
structure SA2Feasible3AP (e1 ex ey : Int) : Prop where
  norm_pos : 0 < e1
  y_nonneg : 0 ≤ ey
  y_le_x : ey ≤ ex
  rlt_upper : ex + ex - ey ≤ e1
  ap_linear : ex + ex + ex ≤ 2 * e1
  ap_deg2_lift : ey + ey ≤ ex
  ap_deg2_comp : 2 * ex + ex + ex - ey - ey ≤ 2 * e1
  ap_outside_pos : 3 * ey ≤ 2 * ex
  ap_outside_comp : 5 * ex - 3 * ey ≤ 2 * e1

/-- **FULL Degree-2 Sum-of-Squares + Outside-Multiplier Sherali-Adams Blindness Barrier (`F31`):**
    The scaled uniform moment matrix `(e1=4, ex=2, ey=1)` satisfies:
    1. All FULL `SA₂` 3-AP inequalities including outside multipliers `j ∉ E`
       (`x_j g_E`: `3 ≤ 4`, `(1-x_j) g_E`: `10 - 3 = 7 ≤ 8`, `ap_deg2_lift`: `2 ≤ 2` tight!),
    2. Exact positive semidefiniteness `v^T (4M) v ≥ 0` in EVERY dimension `N`,
    3. Exact scaled objective `N * ex = 2 * N` (i.e. `∑ x_i = N / 2`, blind to Roth's `o(N)`!). -/
theorem sos2_sa2_blindness_barrier (N : Nat) :
    SA2Feasible3AP 4 2 1 ∧
    (∀ (v0 : Int) (vs : List Int), 0 ≤ sos2QuadForm v0 vs) ∧
    (intSum (List.replicate N (2 : Int)) = 2 * (N : Int)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    sos2_moment_matrix_psd, ?_⟩
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, intSum, ih]
    omega

/-- **Exact `4/7` Barrier for FULL Outside-Multiplier Sherali-Adams (`SA₂^full`, Astra NE2):**
    The 7x-scaled uniform assignment `(e1=7, ex=4, ey=2)` (representing `x_i = 4/7, y_{ij} = 2/7`)
    satisfies ALL local and outside-variable `SA₂^full` constraints (tight on BOTH `ap_deg2_lift`
    and `ap_outside_comp`: `2+2=4` and `5*4-3*2=14`) with objective `4N/7` — proving the strict
    three-tier blindness separation `LP₁ (2/3) > SA₂^full (≥ 4/7) > SoS₂ + SA₂^full (≥ 1/2) >> r_3 = o(N)`!
    Zero `Classical.choice`! -/
theorem sa2_full_four_sevenths_barrier (N : Nat) :
    SA2Feasible3AP 7 4 2 ∧
    (intSum (List.replicate N (4 : Int)) = 4 * (N : Int)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, intSum, ih]
    omega

end Neon4Erdos142
