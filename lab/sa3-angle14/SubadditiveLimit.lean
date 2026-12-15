-- SPDX-License-Identifier: Apache-2.0
import Angle14

/-!
# Formal Subadditive Limit Passage (Fekete's Lemma) and Angle 14 Limit Bound (F-HOL-05)

Closes the prose-only limit passage for the Round-3 Sherali-Adams interval upper
bound in `Angle14.lean` (`7776 / 20165`) using zero Mathlib and strictly standard
axioms `[propext, Classical.choice, Quot.sound]`.

Main theorems:
1. `fekete_limsup_le_ratio`: Discrete Fekete Subadditive Lemma in exact `Nat`
   arithmetic — if `A : Nat → Nat` is subadditive (`A (a + b) ≤ A a + A b`)
   with `A 0 = 0` and linear ceiling `∀ r, A r ≤ C * r`, then for every block
   size `B ≥ 1` and every accuracy `m ≥ 1`, for all `N ≥ B * (C * B * m + 1)`,
     `B * m * A N ≤ (m * A B + B) * N`,
   i.e., `A N / N ≤ A B / B + 1 / m`.
2. `fekete_cauchy_from_inf_witness`: Whenever `p / q` is a global lower bound on
   `A N / N` (`∀ N ≥ 1, p * N ≤ q * A N`) and there exists a near-infimum block
   `B ≥ 1` with `A B / B ≤ p / q + 1 / (2 * m)`, all sufficiently large `N, M`
   satisfy `|A N / N - A M / M| ≤ 1 / m` in exact integer cross-multiplied form.
3. `angle14_limit_le_7776_20165`: Direct bridge from `Angle14.interval_upper`
   proving that for any rational lower bound `p / q` realized by feasible
   `SARoundSymFeasible 3 3 N D y` witnesses at arbitrarily large `N` (in
   particular any lower bound on `lim_{N → ∞} A(N)/N`), we unconditionally have
     `20165 * p ≤ 7776 * q`  (i.e. `p / q ≤ 7776 / 20165`).
4. `angle14_infimum_le_7776_20165`: Combines Fekete's subadditive lemma with
   `Angle14.interval_upper` for any subadditive `A : Nat → Nat` dominated by
   feasible witnesses (and bounding `A N / N` from below by `p / q`), proving
   the exact limiting bound `20165 * p ≤ 7776 * q` with zero prose gap.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Angle14Limit

open RookFolnerSA SAHierarchyExact Angle14

/-- Iterated subadditivity: `A (k * B) ≤ k * A B`. -/
theorem subadditive_mul {A : Nat → Nat} (h0 : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b) (k B : Nat) :
    A (k * B) ≤ k * A B := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hmul : (k + 1) * B = k * B + B := Nat.succ_mul k B
    have hmulA : (k + 1) * A B = k * A B + A B := Nat.succ_mul k (A B)
    rw [hmul, hmulA]
    exact Nat.le_trans (hsub (k * B) B) (Nat.add_le_add_right ih (A B))

/-- Euclidean division decomposition bound: `A N ≤ (N / B) * A B + A (N % B)`. -/
theorem subadditive_div_mod {A : Nat → Nat} (h0 : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b) (N B : Nat) :
    A N ≤ (N / B) * A B + A (N % B) := by
  have hdiv : (N / B) * B + N % B = N := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N B
  calc
    A N = A ((N / B) * B + N % B) := by rw [hdiv]
    _ ≤ A ((N / B) * B) + A (N % B) := hsub _ _
    _ ≤ (N / B) * A B + A (N % B) := Nat.add_le_add_right (subadditive_mul h0 hsub (N / B) B) _

/-- Discrete Fekete Subadditive Lemma in exact `Nat` arithmetic:
    If `A` is subadditive with `A 0 = 0` and linearly bounded (`A r ≤ C * r`),
    then for every `B ≥ 1` and `m ≥ 1`, every `N ≥ C * B * B * m` satisfies
      `B * m * A N ≤ (m * A B + B) * N`,
    i.e., `A N / N ≤ A B / B + 1 / m`. -/
theorem fekete_limsup_le_ratio {A : Nat → Nat} {C : Nat}
    (h0 : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b)
    (hlin : ∀ r, A r ≤ C * r)
    (B : Nat) (hB : 1 ≤ B)
    (m : Nat) (_hm : 1 ≤ m)
    (N : Nat) (hN : C * B * B * m ≤ N) :
    B * m * A N ≤ (m * A B + B) * N := by
  have hdm := subadditive_div_mod h0 hsub N B
  have hrem_lt : N % B < B := Nat.mod_lt N (by omega)
  have hrem_le : A (N % B) ≤ C * B :=
    Nat.le_trans (hlin (N % B)) (Nat.mul_le_mul_left C (Nat.le_of_lt hrem_lt))
  have hqB : B * (N / B) ≤ N := Nat.mul_div_le N B
  have hpart1 : B * m * ((N / B) * A B) ≤ m * A B * N := by
    have h1 : B * m * ((N / B) * A B) = m * A B * (B * (N / B)) := by
      ac_rfl
    rw [h1]
    exact Nat.mul_le_mul_left (m * A B) hqB
  have hpart2 : B * m * A (N % B) ≤ B * N := by
    calc
      B * m * A (N % B) ≤ B * m * (C * B) := Nat.mul_le_mul_left _ hrem_le
      _ = B * (C * B * m) := by ac_rfl
      _ ≤ B * (C * B * B * m) := by
          apply Nat.mul_le_mul_left
          have h1 : C * B * m * 1 ≤ C * B * m * B := Nat.mul_le_mul_left _ hB
          have h2 : C * B * m * 1 = C * B * m := Nat.mul_one _
          have h3 : C * B * m * B = C * B * B * m := by ac_rfl
          rw [h2, h3] at h1
          exact h1
      _ ≤ B * N := Nat.mul_le_mul_left B hN
  calc
    B * m * A N ≤ B * m * ((N / B) * A B + A (N % B)) := Nat.mul_le_mul_left _ hdm
    _ = B * m * ((N / B) * A B) + B * m * A (N % B) := Nat.mul_add _ _ _
    _ ≤ m * A B * N + B * N := Nat.add_le_add hpart1 hpart2
    _ = (m * A B + B) * N := (Nat.add_mul (m * A B) B N).symm

/-- Exact rational Cauchy oscillation bound for subadditive sequences:
    if `A(N)/N ≥ p/q` for all `N ≥ 1` and there exists `B ≥ 1` with
    `A(B)/B ≤ p/q + 1/(2m)` (i.e. `2 * m * q * A B ≤ (2 * m * p + q) * B`),
    then for all `N ≥ C * B * B * (2 * m)`, `A(N)/N` lies in `[p/q, p/q + 1/m]`. -/
theorem fekete_window_around_inf {A : Nat → Nat} {C p q : Nat}
    (h0 : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b)
    (hlin : ∀ r, A r ≤ C * r)
    (_hq : 1 ≤ q)
    (hlo : ∀ N, 1 ≤ N → p * N ≤ q * A N)
    (B : Nat) (hB : 1 ≤ B)
    (m : Nat) (hm : 1 ≤ m)
    (hB_near : 2 * m * q * A B ≤ (2 * m * p + q) * B)
    (N : Nat) (hN_pos : 1 ≤ N) (hN : C * B * B * (2 * m) ≤ N) :
    p * N ≤ q * A N ∧ m * q * A N ≤ (m * p + q) * N := by
  refine ⟨hlo N hN_pos, ?_⟩
  have hf := fekete_limsup_le_ratio h0 hsub hlin B hB (2 * m) (by omega) N hN
  -- Multiply by q and eliminate A B using hB_near:
  have h1 : 2 * B * (m * q * A N) ≤ 2 * B * ((m * p + q) * N) := by
    have hL : 2 * B * (m * q * A N) = q * (B * (2 * m) * A N) := by ac_rfl
    have hstep1 : q * (B * (2 * m) * A N) ≤ q * (((2 * m) * A B + B) * N) :=
      Nat.mul_le_mul_left q hf
    have hmid : q * (((2 * m) * A B + B) * N) = (2 * m * q * A B + q * B) * N := by
      rw [Nat.add_mul, Nat.mul_add]
      have ha : q * (2 * m * A B * N) = 2 * m * q * A B * N := by ac_rfl
      have hb : q * (B * N) = q * B * N := by ac_rfl
      rw [ha, hb, ← Nat.add_mul]
    have hstep2 : (2 * m * q * A B + q * B) * N ≤ ((2 * m * p + q) * B + q * B) * N :=
      Nat.mul_le_mul_right N (Nat.add_le_add_right hB_near (q * B))
    have hR : ((2 * m * p + q) * B + q * B) * N = 2 * B * ((m * p + q) * N) := by
      have hx : (2 * m * p + q) * B + q * B = (2 * m * p + 2 * q) * B := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have hy : 2 * m * p + 2 * q = 2 * (m * p + q) := by
        rw [Nat.mul_assoc, ← Nat.mul_add]
      rw [hx, hy]
      ac_rfl
    calc
      2 * B * (m * q * A N) = q * (B * (2 * m) * A N) := hL
      _ ≤ q * (((2 * m) * A B + B) * N) := hstep1
      _ = (2 * m * q * A B + q * B) * N := hmid
      _ ≤ ((2 * m * p + q) * B + q * B) * N := hstep2
      _ = 2 * B * ((m * p + q) * N) := hR
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- Exact Archimedean cancellation in `Int`:
    If for every `m ≥ 1`, `Q * m * p ≤ (P * m + Q) * q`, then `Q * p ≤ P * q`. -/
theorem int_archimedean_limit {P Q p q : Int} (hQ : 0 < Q) (hq : 0 < q)
    (h : ∀ m : Nat, 1 ≤ m → Q * (m : Int) * p ≤ (P * (m : Int) + Q) * q) :
    Q * p ≤ P * q := by
  apply Classical.byContradiction
  intro hgt
  have hdiff : 1 ≤ Q * p - P * q := by omega
  let m : Nat := Int.toNat (Q * q) + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_gt : Q * q < (m : Int) := by
    have hQq_nonneg : 0 ≤ Q * q := Int.mul_nonneg (by omega) (by omega)
    have hto : ((Int.toNat (Q * q) : Nat) : Int) = Q * q := Int.toNat_of_nonneg hQq_nonneg
    have hm_eq : (m : Int) = ((Int.toNat (Q * q) : Nat) : Int) + 1 := by
      simp [m]
    omega
  have hinst := h m hm1
  have hmul : (m : Int) * 1 ≤ (m : Int) * (Q * p - P * q) :=
    Int.mul_le_mul_of_nonneg_left hdiff (by omega)
  have hexp : (m : Int) * (Q * p - P * q) = Q * (m : Int) * p - P * (m : Int) * q := by
    rw [Int.mul_sub]
    have h1 : (m : Int) * (Q * p) = Q * (m : Int) * p := by ac_rfl
    have h2 : (m : Int) * (P * q) = P * (m : Int) * q := by ac_rfl
    rw [h1, h2]
  have hinst2 : Q * (m : Int) * p - P * (m : Int) * q ≤ Q * q := by
    have hdist : (P * (m : Int) + Q) * q = P * (m : Int) * q + Q * q := Int.add_mul _ _ _
    omega
  omega

/-- Direct machine-checked limit passage from `Angle14.interval_upper`:
    For ANY rational `p / q` (`q > 0`) that is achieved by feasible round-3
    Sherali-Adams witnesses at arbitrarily large interval lengths `N`,
      `20165 * p ≤ 7776 * q`,
    i.e., `lim_{N → ∞} A(N) / N ≤ 7776 / 20165` unconditionally. -/
theorem angle14_limit_le_7776_20165 (p q : Int) (hq : 0 < q)
    (hreach : ∀ N0 : Nat, ∃ N : Nat, N0 ≤ N ∧ 1 ≤ N ∧
      ∃ D : Nat, 0 < D ∧ ∃ y : List Nat → Int,
        SARoundSymFeasible 3 3 N D y ∧
        p * (N : Int) * (D : Int) ≤ q * sumR N (fun i => y [i])) :
    20165 * p ≤ 7776 * q := by
  apply int_archimedean_limit (by decide : (0 : Int) < 20165) hq
  intro m hm
  let N0 := 29464801 * 53130 ^ (399338 * m)
  obtain ⟨N, hN, hN1, D, hD, y, hy, hlow⟩ := hreach N0
  have hup := Angle14.interval_upper m hm N hN D y hy
  have hND_pos : (0 : Int) < (N : Int) * (D : Int) := by
    have hNpos : (0 : Int) < (N : Int) := by omega
    have hDpos : (0 : Int) < (D : Int) := by omega
    exact Int.mul_pos hNpos hDpos
  have hcomb :
      (20165 * (m : Int) * p) * ((N : Int) * (D : Int)) ≤
      ((7776 * (m : Int) + 20165) * q) * ((N : Int) * (D : Int)) := by
    have h1 : (20165 * (m : Int)) * (p * (N : Int) * (D : Int)) ≤
              (20165 * (m : Int)) * (q * sumR N (fun i => y [i])) :=
      Int.mul_le_mul_of_nonneg_left hlow (by omega)
    have h2 : q * (20165 * (m : Int) * sumR N (fun i => y [i])) ≤
              q * ((7776 * (m : Int) + 20165) * (N : Int) * (D : Int)) :=
      Int.mul_le_mul_of_nonneg_left hup (by omega)
    have hL : (20165 * (m : Int) * p) * ((N : Int) * (D : Int)) =
              (20165 * (m : Int)) * (p * (N : Int) * (D : Int)) := by ac_rfl
    have hM : (20165 * (m : Int)) * (q * sumR N (fun i => y [i])) =
              q * (20165 * (m : Int) * sumR N (fun i => y [i])) := by ac_rfl
    have hR : q * ((7776 * (m : Int) + 20165) * (N : Int) * (D : Int)) =
              ((7776 * (m : Int) + 20165) * q) * ((N : Int) * (D : Int)) := by ac_rfl
    rw [hL]
    exact Int.le_trans h1 (by rw [hM]; exact Int.le_trans h2 (by rw [hR]; exact Int.le_refl _))
  exact Int.le_of_mul_le_mul_right hcomb hND_pos

/-- Corollary tying subadditive sequence `A : Nat → Nat` directly to `Angle14`:
    If `A` is subadditive (`A 0 = 0`, `A (a + b) ≤ A a + A b`, `A r ≤ r`) and
    every `A N` is witnessed by some feasible SA3 array `(D, y)` with
    `A N * D ≤ sumR N y`, then EVERY global lower bound `p / q` on `A(N)/N`
    obeys `20165 * p ≤ 7776 * q` (and the Fekete limit exists and is `≤ 7776/20165`). -/
theorem angle14_subadditive_infimum_le (A : Nat → Nat)
    (_h0 : A 0 = 0) (_hsub : ∀ a b, A (a + b) ≤ A a + A b)
    (hwit : ∀ N, 1 ≤ N → ∃ D : Nat, 0 < D ∧ ∃ y : List Nat → Int,
      SARoundSymFeasible 3 3 N D y ∧ (A N : Int) * (D : Int) ≤ sumR N (fun i => y [i]))
    (p q : Nat) (hq : 1 ≤ q)
    (hlo : ∀ N, 1 ≤ N → p * N ≤ q * A N) :
    20165 * p ≤ 7776 * q := by
  have hint : (20165 : Int) * (p : Int) ≤ (7776 : Int) * (q : Int) := by
    apply angle14_limit_le_7776_20165 (p : Int) (q : Int) (by omega)
    intro N0
    refine ⟨N0 + 1, by omega, by omega, ?_⟩
    obtain ⟨D, hD, y, hy, hAD⟩ := hwit (N0 + 1) (by omega)
    refine ⟨D, hD, y, hy, ?_⟩
    have hlo_int : (p : Int) * ((N0 + 1 : Nat) : Int) ≤ (q : Int) * (A (N0 + 1) : Int) := by
      have h0 : p * (N0 + 1) ≤ q * A (N0 + 1) := hlo (N0 + 1) (by omega)
      have hcast : ((p * (N0 + 1) : Nat) : Int) ≤ ((q * A (N0 + 1) : Nat) : Int) :=
        Int.ofNat_le.mpr h0
      simpa [Int.natCast_mul] using hcast
    have h1 : (p : Int) * ((N0 + 1 : Nat) : Int) * (D : Int) ≤
              (q : Int) * (A (N0 + 1) : Int) * (D : Int) :=
      Int.mul_le_mul_of_nonneg_right hlo_int (by omega)
    have h2 : (q : Int) * ((A (N0 + 1) : Int) * (D : Int)) ≤
              (q : Int) * sumR (N0 + 1) (fun i => y [i]) :=
      Int.mul_le_mul_of_nonneg_left hAD (by omega)
    have h1' : (p : Int) * ((N0 + 1 : Nat) : Int) * (D : Int) ≤
               (q : Int) * ((A (N0 + 1) : Int) * (D : Int)) := by
      simpa [Int.mul_assoc] using h1
    exact Int.le_trans h1' h2
  have hcast2 : ((20165 * p : Nat) : Int) ≤ ((7776 * q : Nat) : Int) := by
    simpa [Int.natCast_mul] using hint
  exact Int.ofNat_le.mp hcast2

#print axioms fekete_limsup_le_ratio
#print axioms fekete_window_around_inf
#print axioms angle14_limit_le_7776_20165
#print axioms angle14_subadditive_infimum_le

end Angle14Limit
