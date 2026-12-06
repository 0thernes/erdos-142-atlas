/-
  Lasserre3H4Final.lean — Unconditional Order-3 Lasserre (Degree-6 SoS) Linear Barrier
  for the 4-AP Hypergraph H_4(N): L_3^+(H_4(N)) ≥ N / 17 for ALL N : Nat.

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.

  Breaks past the pure truncated-Bernoulli wall (r ≤ k - 2) to the critical threshold
  r = k - 1 = 3 for k = 4 via:
    1. Exact Q_1 vertex-completion Sum-of-Squares cancellation of Θ(N) (1,3) cross-terms.
    2. Exact C_6 pair-completion 6-set moment lifting canceling non-4-AP (3,3) cross-terms.
    3. Universal N-independent row-sum domination (L_2 ≤ 1712 ≤ 8192; L_3 ≤ 100432 ≤ 131072).
-/

import Lasserre3H4RowSums

set_option autoImplicit false

namespace Lasserre3H4

/-- Unconditional PSDness of the Order-3 Lasserre moment matrix `M_3(muL3H4 N)` for ALL `N : Nat`
    and ALL integer test vectors `v : Row3 → Int`! -/
theorem quadL3_muL3H4_nonneg (N : Nat) (v : Row3 → Int) :
    0 ≤ quadL3 N (muL3H4 N) v := by
  rw [quadL3_muL3H4_eq_Q1_split]
  let W := W3 N v
  have h0 : 0 ≤ 8 * (W .empty * W .empty) := Int.mul_nonneg (by omega) (sq_nonneg _)
  have h1 : 0 ≤ 64 * sumRange N (fun i => W (.one i) * W (.one i)) :=
    Int.mul_nonneg (by omega) (sumRange_nonneg (fun _ _ => sq_nonneg _))
  have hQ : 0 ≤ Q1Sum N W := Q1Sum_nonneg N W
  have hW2_nn : 0 ≤ sumPairs N (fun a b => W (.two a b) * W (.two a b)) :=
    sumPairs_nonneg (fun _ _ _ _ => sq_nonneg _)
  have hW3_nn : 0 ≤ sumTriples N (fun a b c => W (.three a b c) * W (.three a b c)) :=
    sumTriples_nonneg (fun _ _ _ _ _ _ => sq_nonneg _)
  -- 1) (2,2) AM-GM domination: 4 * S22 ≥ -192 * ∑ W_2^2!
  have hS22 : -192 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) ≤
      4 * sumPairs N (fun a b => sumPairs N (fun c d =>
        W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d))) := by
    have hpt : ∀ a b, a < b → b < N → ∀ c d, c < d → d < N →
        -(2 * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
               absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)))) ≤
        4 * (W (.two a b) * W (.two c d) * deltaW N (.two a b) (.two c d)) := by
      intro a b _ _ c d _ _
      have ha := amgm_sym (deltaW N (.two a b) (.two c d)) (W (.two a b)) (W (.two c d))
      omega
    have hsum := sumPairs_le (N := N) (fun a b hab hb =>
      sumPairs_le (N := N) (fun c d hcd hd => hpt a b hab hb c d hcd hd))
    rw [sumPairs_congr (fun a b _ _ => sumPairs_mul_left N 4 _), sumPairs_mul_left] at hsum
    -- Simplify LHS into -4 * ∑_e W_e^2 * (∑_f |deltaW e f|)
    have hL :
        sumPairs N (fun a b => sumPairs N (fun c d =>
          -(2 * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
                 absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)))))) =
        -4 * sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
          sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) := by
      have hrew : ∀ a b c d : Nat,
          -(2 * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
                 absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)))) =
          -2 * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b))) +
          -2 * (absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d))) := by
        intro a b c d; omega
      rw [sumPairs_congr (fun a b _ _ => sumPairs_congr (fun c d _ _ => hrew a b c d)),
          sumPairs_congr (fun a b _ _ => sumPairs_add_fn N _ _), sumPairs_add_fn,
          sumPairs_congr (fun a b _ _ => sumPairs_mul_left N (-2) _), sumPairs_mul_left,
          sumPairs_congr (fun a b _ _ => sumPairs_mul_left N (-2) _), sumPairs_mul_left]
      have hpart1 : sumPairs N (fun a b => sumPairs N (fun c d =>
            absInt (deltaW N (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)))) =
          sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
            sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) := by
        apply sumPairs_congr; intro a b _ _
        rw [← sumPairs_mul_left]
        exact sumPairs_congr (fun c d _ _ => Int.mul_comm _ _)
      have hpart2 : sumPairs N (fun a b => sumPairs N (fun c d =>
            absInt (deltaW N (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)))) =
          sumPairs N (fun c d => (W (.two c d) * W (.two c d)) *
            sumPairs N (fun a b => absInt (deltaW N (.two c d) (.two a b)))) := by
        rw [sumPairs_swap_sumPairs]
        apply sumPairs_congr; intro c d hcd hd
        rw [← sumPairs_mul_left]
        apply sumPairs_congr; intro a b hab hb
        rw [deltaW_symm (show (Row3.two a b).valid N from ⟨hab, hb⟩) (show (Row3.two c d).valid N from ⟨hcd, hd⟩),
            Int.mul_comm]
      rw [hpart1, hpart2]; omega
    rw [hL] at hsum
    have hbd : sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
          sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d)))) ≤
        48 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
      rw [← sumPairs_mul_left]
      apply sumPairs_le; intro a b hab _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_22_le_48 (N := N) hab) (sq_nonneg (W (.two a b)))
      rw [Int.mul_comm _ 48] at hm; exact hm
    omega
  -- 2) (2,3) AM-GM domination with λ = 4: 8 * S23 ≥ -1520 * ∑ W_2^2 - 12800 * ∑ W_3^2!
  have hS23 : -1520 * sumPairs N (fun a b => W (.two a b) * W (.two a b))
      - 12800 * sumTriples N (fun x y z => W (.three x y z) * W (.three x y z)) ≤
      8 * sumPairs N (fun a b => sumTriples N (fun x y z =>
        W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z))) := by
    have hpt : ∀ a b, a < b → b < N → ∀ x y z, x < y → y < z → z < N →
        -(absInt (deltaW N (.two a b) (.three x y z)) * (W (.two a b) * W (.two a b)) +
          16 * absInt (deltaW N (.two a b) (.three x y z)) * (W (.three x y z) * W (.three x y z))) ≤
        8 * (W (.two a b) * W (.three x y z) * deltaW N (.two a b) (.three x y z)) :=
      fun a b _ _ x y z _ _ _ => amgm_4 (deltaW N (.two a b) (.three x y z)) (W (.two a b)) (W (.three x y z))
    have hsum := sumPairs_le (N := N) (fun a b hab hb =>
      sumTriples_le (N := N) (fun x y z hxy hyz hz => hpt a b hab hb x y z hxy hyz hz))
    rw [sumPairs_congr (fun a b _ _ => sumTriples_mul_left N 8 _), sumPairs_mul_left] at hsum
    have hL :
        sumPairs N (fun a b => sumTriples N (fun x y z =>
          -(absInt (deltaW N (.two a b) (.three x y z)) * (W (.two a b) * W (.two a b)) +
            16 * absInt (deltaW N (.two a b) (.three x y z)) * (W (.three x y z) * W (.three x y z))))) =
        -sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
          sumTriples N (fun x y z => absInt (deltaW N (.two a b) (.three x y z))))
        - 16 * sumTriples N (fun x y z => (W (.three x y z) * W (.three x y z)) *
          sumPairs N (fun a b => absInt (deltaW N (.two a b) (.three x y z)))) := by
      have hrew : ∀ a b x y z : Nat,
          -(absInt (deltaW N (.two a b) (.three x y z)) * (W (.two a b) * W (.two a b)) +
            16 * absInt (deltaW N (.two a b) (.three x y z)) * (W (.three x y z) * W (.three x y z))) =
          (-1) * ((W (.two a b) * W (.two a b)) * absInt (deltaW N (.two a b) (.three x y z))) +
          (-16) * ((W (.three x y z) * W (.three x y z)) * absInt (deltaW N (.two a b) (.three x y z))) := by
        intro a b x y z
        have e1 : absInt (deltaW N (.two a b) (.three x y z)) * (W (.two a b) * W (.two a b)) =
            (W (.two a b) * W (.two a b)) * absInt (deltaW N (.two a b) (.three x y z)) := Int.mul_comm _ _
        have e2 : 16 * absInt (deltaW N (.two a b) (.three x y z)) * (W (.three x y z) * W (.three x y z)) =
            16 * ((W (.three x y z) * W (.three x y z)) * absInt (deltaW N (.two a b) (.three x y z))) := by ac_rfl
        omega
      rw [sumPairs_congr (fun a b _ _ => sumTriples_congr (fun x y z _ _ _ => hrew a b x y z)),
          sumPairs_congr (fun a b _ _ => sumTriples_add_fn N _ _), sumPairs_add_fn,
          sumPairs_congr (fun a b _ _ => sumTriples_mul_left N (-1) _), sumPairs_mul_left,
          sumPairs_congr (fun a b _ _ => sumTriples_mul_left N (-16) _), sumPairs_mul_left,
          sumPairs_congr (fun a b _ _ => sumTriples_mul_left N _ _),
          ← sumTriples_swap_sumPairs,
          sumTriples_congr (fun x y z _ _ _ => sumPairs_mul_left N _ _)]
      omega
    rw [hL] at hsum
    have hb2 : sumPairs N (fun a b => (W (.two a b) * W (.two a b)) *
          sumTriples N (fun x y z => absInt (deltaW N (.two a b) (.three x y z)))) ≤
        1520 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
      rw [← sumPairs_mul_left]
      apply sumPairs_le; intro a b hab _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_23_le_1520 (N := N) hab) (sq_nonneg (W (.two a b)))
      rw [Int.mul_comm _ 1520] at hm; exact hm
    have hb3 : sumTriples N (fun x y z => (W (.three x y z) * W (.three x y z)) *
          sumPairs N (fun a b => absInt (deltaW N (.two a b) (.three x y z)))) ≤
        800 * sumTriples N (fun x y z => W (.three x y z) * W (.three x y z)) := by
      rw [← sumTriples_mul_left]
      apply sumTriples_le; intro x y z hxy hyz _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_32_le_800 (N := N) hxy hyz) (sq_nonneg (W (.three x y z)))
      rw [Int.mul_comm _ 800] at hm; exact hm
    omega
  -- 3) (3,3) AM-GM domination: 4 * S33 ≥ -87632 * ∑ W_3^2!
  have hS33 : -87632 * sumTriples N (fun a b c => W (.three a b c) * W (.three a b c)) ≤
      4 * sumTriples N (fun a b c => sumTriples N (fun x y z =>
        W (.three a b c) * W (.three x y z) *
        (deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z))) := by
    let R (a b c x y z : Nat) : Int := deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z
    have hpt : ∀ a b c, a < b → b < c → c < N → ∀ x y z, x < y → y < z → z < N →
        -(2 * (absInt (R a b c x y z) * (W (.three a b c) * W (.three a b c)) +
               absInt (R a b c x y z) * (W (.three x y z) * W (.three x y z)))) ≤
        4 * (W (.three a b c) * W (.three x y z) * R a b c x y z) := by
      intro a b c _ _ _ x y z _ _ _
      have ha := amgm_sym (R a b c x y z) (W (.three a b c)) (W (.three x y z))
      omega
    have hsum := sumTriples_le (N := N) (fun a b c hab hbc hc =>
      sumTriples_le (N := N) (fun x y z hxy hyz hz => hpt a b c hab hbc hc x y z hxy hyz hz))
    rw [sumTriples_congr (fun a b c _ _ _ => sumTriples_mul_left N 4 _), sumTriples_mul_left] at hsum
    have hL :
        sumTriples N (fun a b c => sumTriples N (fun x y z =>
          -(2 * (absInt (R a b c x y z) * (W (.three a b c) * W (.three a b c)) +
                 absInt (R a b c x y z) * (W (.three x y z) * W (.three x y z)))))) =
        -4 * sumTriples N (fun a b c => (W (.three a b c) * W (.three a b c)) *
          sumTriples N (fun x y z => absInt (R a b c x y z))) := by
      have hrew : ∀ a b c x y z : Nat,
          -(2 * (absInt (R a b c x y z) * (W (.three a b c) * W (.three a b c)) +
                 absInt (R a b c x y z) * (W (.three x y z) * W (.three x y z)))) =
          -2 * (absInt (R a b c x y z) * (W (.three a b c) * W (.three a b c))) +
          -2 * (absInt (R a b c x y z) * (W (.three x y z) * W (.three x y z))) := by
        intro a b c x y z; omega
      rw [sumTriples_congr (fun a b c _ _ _ => sumTriples_congr (fun x y z _ _ _ => hrew a b c x y z)),
          sumTriples_congr (fun a b c _ _ _ => sumTriples_add_fn N _ _), sumTriples_add_fn,
          sumTriples_congr (fun a b c _ _ _ => sumTriples_mul_left N (-2) _), sumTriples_mul_left,
          sumTriples_congr (fun a b c _ _ _ => sumTriples_mul_left N (-2) _), sumTriples_mul_left]
      have hpart1 : sumTriples N (fun a b c => sumTriples N (fun x y z =>
            absInt (R a b c x y z) * (W (.three a b c) * W (.three a b c)))) =
          sumTriples N (fun a b c => (W (.three a b c) * W (.three a b c)) *
            sumTriples N (fun x y z => absInt (R a b c x y z))) := by
        apply sumTriples_congr; intro a b c _ _ _
        rw [← sumTriples_mul_left]
        exact sumTriples_congr (fun x y z _ _ _ => Int.mul_comm _ _)
      have hpart2 : sumTriples N (fun a b c => sumTriples N (fun x y z =>
            absInt (R a b c x y z) * (W (.three x y z) * W (.three x y z)))) =
          sumTriples N (fun x y z => (W (.three x y z) * W (.three x y z)) *
            sumTriples N (fun a b c => absInt (R x y z a b c))) := by
        rw [sumTriples_swap_sumTriples]
        apply sumTriples_congr; intro x y z hxy hyz hz
        rw [← sumTriples_mul_left]
        apply sumTriples_congr; intro a b c hab hbc hc
        have hRsym : R a b c x y z = R x y z a b c := by
          dsimp only [R]
          rw [deltaW_symm (show (Row3.three a b c).valid N from ⟨hab, hbc, hc⟩)
                (show (Row3.three x y z).valid N from ⟨hxy, hyz, hz⟩),
              commonComp_symm]
        rw [hRsym, Int.mul_comm]
      rw [hpart1, hpart2]; omega
    rw [hL] at hsum
    have hbd : sumTriples N (fun a b c => (W (.three a b c) * W (.three a b c)) *
          sumTriples N (fun x y z => absInt (R a b c x y z))) ≤
        21908 * sumTriples N (fun a b c => W (.three a b c) * W (.three a b c)) := by
      rw [← sumTriples_mul_left]
      apply sumTriples_le; intro a b c hab hbc _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_33_le_21908 (N := N) hab hbc) (sq_nonneg (W (.three a b c)))
      rw [Int.mul_comm _ 21908] at hm; exact hm
    dsimp only [R] at hsum hbd
    omega
  -- Combine all parts: 4 * (L2 + L3) ≥ 6480 * ∑ W_2^2 + 30640 * ∑ W_3^2 ≥ 0!
  dsimp only [W] at h0 h1 hQ hW2_nn hW3_nn hS22 hS23 hS33
  omega

/-- Complete Order-3 Lasserre (Degree-6 SoS) feasibility of `muL3H4 N` for ALL `N : Nat`. -/
theorem muL3H4_feasibleL3H4 (N : Nat) : FeasibleL3H4 N D17 (muL3H4 N) :=
  ⟨by decide, muL3H4_empty N, muL3H4_zero_4ap N, muL3H4_nonneg N, quadL3_muL3H4_nonneg N⟩

/-- **Crown Jewel Theorem (Link 1 — Breaking the `r = k - 2` Pure-Bernoulli Wall):**
    For EVERY `N : Nat`, the non-symmetric Order-3 Lasserre / Degree-6 Sum-of-Squares
    relaxation on the 4-AP hypergraph `H_4(N)` has value at least `N / 17`, i.e.,
    `L_3^+(H_4(N)) ≥ N / 17`, unconditionally and with zero `sorry` and zero Mathlib. -/
theorem lasserre3_H4_linear_barrier_all_N (N : Nat) :
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleL3H4 N D μ ∧
      17 * sumRange N (fun i => μ [i]) = (N : Int) * D :=
  ⟨D17, muL3H4 N, muL3H4_feasibleL3H4 N, muL3H4_objective N⟩

/-- Concrete non-vacuity check at `N = 1000`: `D = 193,100,552`, `∑ μ([i]) = 11,358,856,000`,
    giving exact value `1000 / 17 > 58.8235`. -/
theorem lasserre3_H4_nonvacuity :
    FeasibleL3H4 1000 193100552 (muL3H4 1000) ∧
    sumRange 1000 (fun i => muL3H4 1000 [i]) = 11358856000 := by
  refine ⟨muL3H4_feasibleL3H4 1000, ?_⟩
  have hobj := muL3H4_objective 1000
  have hd : D17 = 193100552 := by decide
  rw [hd] at hobj
  omega

end Lasserre3H4
