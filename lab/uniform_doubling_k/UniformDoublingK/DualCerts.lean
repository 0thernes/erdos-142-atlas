-- SPDX-License-Identifier: Apache-2.0
import UniformDoublingK.Core

/-!
# Sharp All-N Dual-Certified Rational Improvements (k = 6, 7, 8, 9, 10, 12, 16, 20, 32, 64, 128)

Proves Theorem 6 of `PalomarChallenge.lean` and higher Cantor-packing corollaries for
ALL integers `N ≥ 1` (zero divisibility assumptions, zero rounding errors) using exact
mixed floor/ceiling subadditivity and two-block separation certificates.
-/

namespace UniformDoublingK.DualCerts

open UniformDoublingK.Palomar
open UniformDoublingK.Core

def fl (D a N : Nat) : Nat := (a * N) / D
def cl (D a N : Nat) : Nat := (a * N + D - 1) / D

private theorem fl_D (D N : Nat) (hD : 1 ≤ D) : fl D D N = N := by
  unfold fl; exact Nat.mul_div_right N (by omega)

private theorem cl_D (D N : Nat) (hD : 1 ≤ D) : cl D D N = N := by
  unfold cl
  have h1 : D * N + D - 1 = D * N + (D - 1) := by omega
  rw [h1, Nat.mul_add_div (by omega)]
  have h0 : (D - 1) / D = 0 := Nat.div_eq_of_lt (by omega)
  omega

private theorem fl_2D (D N : Nat) (hD : 1 ≤ D) : fl D (2 * D) N = 2 * N := by
  unfold fl
  have : 2 * D * N = (2 * N) * D := by rw [Nat.mul_assoc, Nat.mul_comm D N, ← Nat.mul_assoc]
  rw [this, Nat.mul_div_cancel _ (by omega)]

private theorem cl_2D (D N : Nat) (hD : 1 ≤ D) : cl D (2 * D) N = 2 * N := by
  unfold cl
  have h1 : 2 * D * N + D - 1 = D * (2 * N) + (D - 1) := by
    have : 2 * D * N = D * (2 * N) := by rw [Nat.mul_comm 2 D, Nat.mul_assoc]
    omega
  rw [h1, Nat.mul_add_div (by omega)]
  have h0 : (D - 1) / D = 0 := Nat.div_eq_of_lt (by omega)
  omega

private theorem mono_ff {k D a b N : Nat} (hk : 1 ≤ k) (hab : a ≤ b) :
    r k (fl D a N) ≤ r k (fl D b N) :=
  r_mono hk (Nat.div_le_div_right (Nat.mul_le_mul_right N hab))

private theorem sub_ffc {k D a b s N : Nat} (hk : 1 ≤ k) (hD : 1 ≤ D) (hs : a + b = s) :
    r k (fl D s N) ≤ r k (fl D a N) + r k (cl D b N) := by
  subst hs
  have hle : fl D (a + b) N ≤ fl D a N + cl D b N := by
    unfold fl cl
    have h1 := Nat.div_add_mod (a * N) D
    have h2 := Nat.mod_lt (a * N) (show 0 < D by omega)
    have h3 := Nat.div_add_mod (b * N + D - 1) D
    have h4 := Nat.mod_lt (b * N + D - 1) (show 0 < D by omega)
    have h5 := Nat.div_add_mod ((a + b) * N) D
    have h6 := Nat.mod_lt ((a + b) * N) (show 0 < D by omega)
    have hsum : (a + b) * N = a * N + b * N := Nat.add_mul a b N
    have hmul : D * ((a + b) * N / D) < D * (a * N / D + (b * N + D - 1) / D + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hlt := Nat.lt_of_mul_lt_mul_left hmul
    omega
  exact Nat.le_trans (r_mono hk hle) (r_subadd hk)

private theorem sub_ccc {k D a b s N : Nat} (hk : 1 ≤ k) (hD : 1 ≤ D) (hs : a + b = s) :
    r k (cl D s N) ≤ r k (cl D a N) + r k (cl D b N) := by
  subst hs
  have hle : cl D (a + b) N ≤ cl D a N + cl D b N := by
    unfold cl
    have h1 := Nat.div_add_mod (a * N + D - 1) D
    have h2 := Nat.mod_lt (a * N + D - 1) (show 0 < D by omega)
    have h3 := Nat.div_add_mod (b * N + D - 1) D
    have h4 := Nat.mod_lt (b * N + D - 1) (show 0 < D by omega)
    have h5 := Nat.div_add_mod ((a + b) * N + D - 1) D
    have h6 := Nat.mod_lt ((a + b) * N + D - 1) (show 0 < D by omega)
    have hsum : (a + b) * N = a * N + b * N := Nat.add_mul a b N
    have hmul : D * (((a + b) * N + D - 1) / D) < D * ((a * N + D - 1) / D + (b * N + D - 1) / D + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hlt := Nat.lt_of_mul_lt_mul_left hmul
    omega
  exact Nat.le_trans (r_mono hk hle) (r_subadd hk)

private theorem sep_fff {k D a b W N : Nat} (hk : 3 ≤ k) (hD : 1 ≤ D)
    (hlin : (k - 1) * (a + b) ≤ (k - 2) * W) :
    r k (fl D a N) + r k (fl D b N) ≤ r k (fl D W N) := by
  have habW : fl D a N + fl D b N ≤ fl D W N := by
    unfold fl
    have h1 := Nat.div_add_mod (a * N) D
    have h2 := Nat.div_add_mod (b * N) D
    have h3 := Nat.div_add_mod (W * N) D
    have h4 := Nat.mod_lt (W * N) (show 0 < D by omega)
    have hab_le_W : a + b ≤ W := by
      have : (k - 2) * (a + b) ≤ (k - 2) * W :=
        Nat.le_trans (Nat.mul_le_mul_right (a + b) (by omega)) hlin
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hN : (a + b) * N ≤ W * N := Nat.mul_le_mul_right N hab_le_W
    rw [Nat.add_mul] at hN
    have hmul : D * (a * N / D + b * N / D) < D * (W * N / D + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hmul)
  have hcond : (k - 1) * (fl D a N + fl D b N) ≤ (k - 2) * fl D W N + (k - 1) := by
    unfold fl
    have h1 : D * (a * N / D) ≤ a * N := Nat.mul_div_le _ _
    have h2 : D * (b * N / D) ≤ b * N := Nat.mul_div_le _ _
    have h3 : W * N < D * (W * N / D + 1) := by
      have hm := Nat.div_add_mod (W * N) D
      have hr := Nat.mod_lt (W * N) (show 0 < D by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hstep1 : D * ((k - 1) * (a * N / D + b * N / D)) ≤ (k - 1) * ((a + b) * N) := by
      rw [Nat.mul_left_comm D (k - 1), Nat.mul_add, Nat.add_mul]
      exact Nat.mul_le_mul_left (k - 1) (by omega)
    have hstep2 : (k - 1) * ((a + b) * N) ≤ (k - 2) * (W * N) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right N hlin
    have hstep3 : (k - 2) * (W * N) < D * ((k - 2) * (W * N / D) + (k - 1) + 1) := by
      have hm2 : (k - 2) * (D * (W * N / D + 1)) = D * ((k - 2) * (W * N / D) + (k - 2)) := by
        rw [Nat.mul_left_comm (k - 2) D, Nat.mul_add, Nat.mul_one]
      have hlt : (k - 2) * (W * N) < D * ((k - 2) * (W * N / D) + (k - 2)) := by
        rw [← hm2]; exact Nat.mul_lt_mul_of_pos_left h3 (by omega)
      have hle' : D * ((k - 2) * (W * N / D) + (k - 2)) ≤ D * ((k - 2) * (W * N / D) + (k - 1) + 1) :=
        Nat.mul_le_mul_left D (by omega)
      omega
    have hlt_all := Nat.lt_of_le_of_lt (Nat.le_trans hstep1 hstep2) hstep3
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt_all)
  exact two_block_sep_W hk habW hcond

private theorem fl_decomp (D a N : Nat) (hD : 1 ≤ D) :
    fl D a N = a * (N / D) + fl D a (N % D) := by
  unfold fl
  have hN : a * N = D * (a * (N / D)) + a * (N % D) := by
    calc a * N = a * (D * (N / D) + N % D) := by rw [Nat.div_add_mod N D]
      _ = a * (D * (N / D)) + a * (N % D) := Nat.mul_add _ _ _
      _ = D * (a * (N / D)) + a * (N % D) := by rw [Nat.mul_left_comm a D (N / D)]
  rw [hN, Nat.mul_add_div (by omega)]

private theorem cl_decomp (D a N : Nat) (hD : 1 ≤ D) :
    cl D a N = a * (N / D) + cl D a (N % D) := by
  unfold cl
  have hN : a * N + D - 1 = D * (a * (N / D)) + (a * (N % D) + D - 1) := by
    have h1 : a * N = D * (a * (N / D)) + a * (N % D) := by
      calc a * N = a * (D * (N / D) + N % D) := by rw [Nat.div_add_mod N D]
        _ = a * (D * (N / D)) + a * (N % D) := Nat.mul_add _ _ _
        _ = D * (a * (N / D)) + a * (N % D) := by rw [Nat.mul_left_comm a D (N / D)]
    omega
  rw [hN, Nat.mul_add_div (by omega)]

private theorem sep_fcf {k k0 D a b W N : Nat} (hk0 : 3 ≤ k0) (hk : k0 ≤ k) (hD : 1 ≤ D)
    (hlin : (k0 - 1) * (a + b) ≤ (k0 - 2) * W)
    (hres : (List.range D).all (fun rem =>
      decide (fl D a rem + cl D b rem ≤ fl D W rem ∧
              (k0 - 1) * (fl D a rem + cl D b rem) ≤ (k0 - 2) * fl D W rem + (k0 - 1))) = true) :
    r k (fl D a N) + r k (cl D b N) ≤ r k (fl D W N) := by
  have hrem := List.all_eq_true.mp hres (N % D) (List.mem_range.mpr (Nat.mod_lt N (by omega)))
  have ⟨hr1, hr2⟩ := of_decide_eq_true hrem
  rw [fl_decomp D a N hD, cl_decomp D b N hD, fl_decomp D W N hD]
  have hab_le_W : a + b ≤ W := by
    have : (k0 - 2) * (a + b) ≤ (k0 - 2) * W :=
      Nat.le_trans (Nat.mul_le_mul_right (a + b) (by omega)) hlin
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hqW : (a + b) * (N / D) ≤ W * (N / D) := Nat.mul_le_mul_right _ hab_le_W
  rw [Nat.add_mul] at hqW
  have habW : (a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D)) ≤ W * (N / D) + fl D W (N % D) := by
    omega
  have hcond_k0 : (k0 - 1) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
      (k0 - 2) * (W * (N / D) + fl D W (N % D)) + (k0 - 1) := by
    have hq : (k0 - 1) * (a * (N / D) + b * (N / D)) ≤ (k0 - 2) * (W * (N / D)) := by
      rw [← Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (N / D) hlin
    have hL : (k0 - 1) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) =
        (k0 - 1) * (a * (N / D) + b * (N / D)) + (k0 - 1) * (fl D a (N % D) + cl D b (N % D)) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hR : (k0 - 2) * (W * (N / D) + fl D W (N % D)) =
        (k0 - 2) * (W * (N / D)) + (k0 - 2) * fl D W (N % D) := Nat.mul_add _ _ _
    omega
  have hcond_k : (k - 1) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
      (k - 2) * (W * (N / D) + fl D W (N % D)) + (k - 1) := by
    have hdiff : (k - k0) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
        (k - k0) * (W * (N / D) + fl D W (N % D)) := Nat.mul_le_mul_left _ habW
    have hk1 : k - 1 = (k0 - 1) + (k - k0) := by omega
    have hk2 : k - 2 = (k0 - 2) + (k - k0) := by omega
    rw [hk1, hk2, Nat.add_mul, Nat.add_mul]
    omega
  exact two_block_sep_W (by omega) habW hcond_k

private theorem sep_fcc {k k0 D a b W N : Nat} (hk0 : 3 ≤ k0) (hk : k0 ≤ k) (hD : 1 ≤ D)
    (hlin : (k0 - 1) * (a + b) ≤ (k0 - 2) * W)
    (hres : (List.range D).all (fun rem =>
      decide (fl D a rem + cl D b rem ≤ cl D W rem ∧
              (k0 - 1) * (fl D a rem + cl D b rem) ≤ (k0 - 2) * cl D W rem + (k0 - 1))) = true) :
    r k (fl D a N) + r k (cl D b N) ≤ r k (cl D W N) := by
  have hrem := List.all_eq_true.mp hres (N % D) (List.mem_range.mpr (Nat.mod_lt N (by omega)))
  have ⟨hr1, hr2⟩ := of_decide_eq_true hrem
  rw [fl_decomp D a N hD, cl_decomp D b N hD, cl_decomp D W N hD]
  have hab_le_W : a + b ≤ W := by
    have : (k0 - 2) * (a + b) ≤ (k0 - 2) * W :=
      Nat.le_trans (Nat.mul_le_mul_right (a + b) (by omega)) hlin
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hqW : (a + b) * (N / D) ≤ W * (N / D) := Nat.mul_le_mul_right _ hab_le_W
  rw [Nat.add_mul] at hqW
  have habW : (a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D)) ≤ W * (N / D) + cl D W (N % D) := by
    omega
  have hcond_k0 : (k0 - 1) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
      (k0 - 2) * (W * (N / D) + cl D W (N % D)) + (k0 - 1) := by
    have hq : (k0 - 1) * (a * (N / D) + b * (N / D)) ≤ (k0 - 2) * (W * (N / D)) := by
      rw [← Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (N / D) hlin
    have hL : (k0 - 1) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) =
        (k0 - 1) * (a * (N / D) + b * (N / D)) + (k0 - 1) * (fl D a (N % D) + cl D b (N % D)) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hR : (k0 - 2) * (W * (N / D) + cl D W (N % D)) =
        (k0 - 2) * (W * (N / D)) + (k0 - 2) * cl D W (N % D) := Nat.mul_add _ _ _
    omega
  have hcond_k : (k - 1) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
      (k - 2) * (W * (N / D) + cl D W (N % D)) + (k - 1) := by
    have hdiff : (k - k0) * ((a * (N / D) + fl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
        (k - k0) * (W * (N / D) + cl D W (N % D)) := Nat.mul_le_mul_left _ habW
    have hk1 : k - 1 = (k0 - 1) + (k - k0) := by omega
    have hk2 : k - 2 = (k0 - 2) + (k - k0) := by omega
    rw [hk1, hk2, Nat.add_mul, Nat.add_mul]
    omega
  exact two_block_sep_W (by omega) habW hcond_k

private theorem sep_ccc {k k0 D a b W N : Nat} (hk0 : 3 ≤ k0) (hk : k0 ≤ k) (hD : 1 ≤ D)
    (hlin : (k0 - 1) * (a + b) ≤ (k0 - 2) * W)
    (hres : (List.range D).all (fun rem =>
      decide (cl D a rem + cl D b rem ≤ cl D W rem ∧
              (k0 - 1) * (cl D a rem + cl D b rem) ≤ (k0 - 2) * cl D W rem + (k0 - 1))) = true) :
    r k (cl D a N) + r k (cl D b N) ≤ r k (cl D W N) := by
  have hrem := List.all_eq_true.mp hres (N % D) (List.mem_range.mpr (Nat.mod_lt N (by omega)))
  have ⟨hr1, hr2⟩ := of_decide_eq_true hrem
  rw [cl_decomp D a N hD, cl_decomp D b N hD, cl_decomp D W N hD]
  have hab_le_W : a + b ≤ W := by
    have : (k0 - 2) * (a + b) ≤ (k0 - 2) * W :=
      Nat.le_trans (Nat.mul_le_mul_right (a + b) (by omega)) hlin
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hqW : (a + b) * (N / D) ≤ W * (N / D) := Nat.mul_le_mul_right _ hab_le_W
  rw [Nat.add_mul] at hqW
  have habW : (a * (N / D) + cl D a (N % D)) + (b * (N / D) + cl D b (N % D)) ≤ W * (N / D) + cl D W (N % D) := by
    omega
  have hcond_k0 : (k0 - 1) * ((a * (N / D) + cl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
      (k0 - 2) * (W * (N / D) + cl D W (N % D)) + (k0 - 1) := by
    have hq : (k0 - 1) * (a * (N / D) + b * (N / D)) ≤ (k0 - 2) * (W * (N / D)) := by
      rw [← Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (N / D) hlin
    have hL : (k0 - 1) * ((a * (N / D) + cl D a (N % D)) + (b * (N / D) + cl D b (N % D))) =
        (k0 - 1) * (a * (N / D) + b * (N / D)) + (k0 - 1) * (cl D a (N % D) + cl D b (N % D)) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hR : (k0 - 2) * (W * (N / D) + cl D W (N % D)) =
        (k0 - 2) * (W * (N / D)) + (k0 - 2) * cl D W (N % D) := Nat.mul_add _ _ _
    omega
  have hcond_k : (k - 1) * ((a * (N / D) + cl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
      (k - 2) * (W * (N / D) + cl D W (N % D)) + (k - 1) := by
    have hdiff : (k - k0) * ((a * (N / D) + cl D a (N % D)) + (b * (N / D) + cl D b (N % D))) ≤
        (k - k0) * (W * (N / D) + cl D W (N % D)) := Nat.mul_le_mul_left _ habW
    have hk1 : k - 1 = (k0 - 1) + (k - k0) := by omega
    have hk2 : k - 2 = (k0 - 2) + (k - k0) := by omega
    rw [hk1, hk2, Nat.add_mul, Nat.add_mul]
    omega
  exact two_block_sep_W (by omega) habW hcond_k

private theorem sep_fff_ge {k k0 D a b W N : Nat} (hk0 : 3 ≤ k0) (hk : k0 ≤ k) (hD : 1 ≤ D)
    (hlin : (k0 - 1) * (a + b) ≤ (k0 - 2) * W) :
    r k (fl D a N) + r k (fl D b N) ≤ r k (fl D W N) := by
  have hab_le_W : a + b ≤ W := by
    have : (k0 - 2) * (a + b) ≤ (k0 - 2) * W :=
      Nat.le_trans (Nat.mul_le_mul_right (a + b) (by omega)) hlin
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hlin_k : (k - 1) * (a + b) ≤ (k - 2) * W := by
    have hdiff : (k - k0) * (a + b) ≤ (k - k0) * W := Nat.mul_le_mul_left _ hab_le_W
    have hk1 : k - 1 = (k0 - 1) + (k - k0) := by omega
    have hk2 : k - 2 = (k0 - 2) + (k - k0) := by omega
    rw [hk1, hk2, Nat.add_mul, Nat.add_mul]
    omega
  exact sep_fff (by omega) hD hlin_k

/-! ## Sharp All-N Dual Certificates (k = 6, 7, 8, 9, 10, 12, 16 + Higher Cantor Corollaries) -/

/-- **`k ≥ 6`, `∀ N ≥ 1`: `17 * r_k(N) ≤ 11 * r_k(2 * N)` (`17/11 ≈ 1.5455`, 12 ineqs).** -/
theorem k6_all_N_17_over_11 (k N : Nat) (hk : 6 ≤ k) (_hN : 1 ≤ N) :
    17 * r k N ≤ 11 * r k (2 * N) := by
  have hD : 1 ≤ 25 := by decide
  have hk1 : 1 ≤ k := by omega
  have h_sub1 := sub_ffc (k := k) (D := 25) (a := 6) (b := 19) (s := 25) (N := N) hk1 hD rfl
  have h_sub2 := sub_ffc (k := k) (D := 25) (a := 8) (b := 17) (s := 25) (N := N) hk1 hD rfl
  have h_sub3 := sub_ffc (k := k) (D := 25) (a := 10) (b := 15) (s := 25) (N := N) hk1 hD rfl
  have h_sub4 := sub_ffc (k := k) (D := 25) (a := 21) (b := 4) (s := 25) (N := N) hk1 hD rfl
  have h_sub5 := sub_ffc (k := k) (D := 25) (a := 23) (b := 2) (s := 25) (N := N) hk1 hD rfl
  have h_sep1 := sep_fff_ge (k := k) (k0 := 6) (D := 25) (a := 6) (b := 6) (W := 15) (N := N) (by decide) hk hD (by decide)
  have h_sep2 := sep_fcc (k := k) (k0 := 6) (D := 25) (a := 8) (b := 4) (W := 15) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep3 := sep_fcc (k := k) (k0 := 6) (D := 25) (a := 10) (b := 2) (W := 15) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep4 := sep_fff_ge (k := k) (k0 := 6) (D := 25) (a := 15) (b := 25) (W := 50) (N := N) (by decide) hk hD (by decide)
  have h_sep5 := sep_ccc (k := k) (k0 := 6) (D := 25) (a := 15) (b := 25) (W := 50) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep6 := sep_fcf (k := k) (k0 := 6) (D := 25) (a := 21) (b := 19) (W := 50) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep7 := sep_fcf (k := k) (k0 := 6) (D := 25) (a := 23) (b := 17) (W := 50) (N := N) (by decide) hk hD (by decide) (by decide)
  have hN1 : fl 25 25 N = N := fl_D 25 N hD
  have hN2 : cl 25 25 N = N := cl_D 25 N hD
  have h2N1 : fl 25 50 N = 2 * N := fl_2D 25 N hD
  have h2N2 : cl 25 50 N = 2 * N := cl_2D 25 N hD
  rw [hN1] at h_sub1 h_sub2 h_sub3 h_sub4 h_sub5 h_sep4
  rw [hN2] at h_sep5
  rw [h2N1] at h_sep4 h_sep6 h_sep7
  rw [h2N2] at h_sep5
  omega

/-- **`k ≥ 7`, `∀ N ≥ 1`: `21 * r_k(N) ≤ 13 * r_k(2 * N)` (`21/13 ≈ 1.6154`, 13 ineqs).** -/
theorem k7_all_N_21_over_13 (k N : Nat) (hk : 7 ≤ k) (_hN : 1 ≤ N) :
    21 * r k N ≤ 13 * r k (2 * N) := by
  have hD : 1 ≤ 18 := by decide
  have hk1 : 1 ≤ k := by omega
  have h_sub1 := sub_ffc (k := k) (D := 18) (a := 1) (b := 16) (s := 17) (N := N) hk1 hD rfl
  have h_sub2 := sub_ffc (k := k) (D := 18) (a := 2) (b := 16) (s := 18) (N := N) hk1 hD rfl
  have h_sub3 := sub_ffc (k := k) (D := 18) (a := 6) (b := 12) (s := 18) (N := N) hk1 hD rfl
  have h_sub4 := sub_ffc (k := k) (D := 18) (a := 12) (b := 6) (s := 18) (N := N) hk1 hD rfl
  have h_sub5 := sub_ffc (k := k) (D := 18) (a := 14) (b := 4) (s := 18) (N := N) hk1 hD rfl
  have h_sub6 := sub_ffc (k := k) (D := 18) (a := 17) (b := 1) (s := 18) (N := N) hk1 hD rfl
  have h_sep1 := sep_fff_ge (k := k) (k0 := 7) (D := 18) (a := 1) (b := 2) (W := 4) (N := N) (by decide) hk hD (by decide)
  have h_sep2 := sep_fcc (k := k) (k0 := 7) (D := 18) (a := 2) (b := 1) (W := 4) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep3 := sep_fcc (k := k) (k0 := 7) (D := 18) (a := 4) (b := 6) (W := 12) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep4 := sep_fcc (k := k) (k0 := 7) (D := 18) (a := 6) (b := 4) (W := 12) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep5 := sep_fff_ge (k := k) (k0 := 7) (D := 18) (a := 12) (b := 18) (W := 36) (N := N) (by decide) hk hD (by decide)
  have h_sep6 := sep_ccc (k := k) (k0 := 7) (D := 18) (a := 12) (b := 18) (W := 36) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep7 := sep_fcf (k := k) (k0 := 7) (D := 18) (a := 14) (b := 16) (W := 36) (N := N) (by decide) hk hD (by decide) (by decide)
  have hN1 : fl 18 18 N = N := fl_D 18 N hD
  have hN2 : cl 18 18 N = N := cl_D 18 N hD
  have h2N1 : fl 18 36 N = 2 * N := fl_2D 18 N hD
  have h2N2 : cl 18 36 N = 2 * N := cl_2D 18 N hD
  rw [hN1] at h_sub2 h_sub3 h_sub4 h_sub5 h_sub6 h_sep5
  rw [hN2] at h_sep6
  rw [h2N1] at h_sep5 h_sep7
  rw [h2N2] at h_sep6
  omega

/-- **`k ≥ 8`, `∀ N ≥ 1`: `5 * r_k(N) ≤ 3 * r_k(2 * N)` (`5/3 ≈ 1.6667`, Cantor depth `d = 1, m = 2`).** -/
theorem k8_all_N_5_over_3 (k N : Nat) (hk : 8 ≤ k) (hN : 1 ≤ N) :
    5 * r k N ≤ 3 * r k (2 * N) := by
  have hpack : 2 * 2 * (k - 1) ^ 1 ≤ (k - 3) * (k - 2) ^ 1 := by
    simp only [Nat.pow_one]
    have h1 : (k - 3) * (k - 2) = (k - 3) * (k - 8) + 6 * (k - 3) := by
      have : k - 2 = (k - 8) + 6 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (k - 3) 6]
    omega
  exact all_k_cantor_doubling_proof k 1 2 N (by omega) (by decide) (by decide) hpack hN

/-- **`k ≥ 9`, `∀ N ≥ 1`: `32 * r_k(N) ≤ 19 * r_k(2 * N)` (`32/19 ≈ 1.6842`, 25 ineqs).** -/
theorem k9_all_N_32_over_19 (k N : Nat) (hk : 9 ≤ k) (_hN : 1 ≤ N) :
    32 * r k N ≤ 19 * r k (2 * N) := by
  have hD : 1 ≤ 24 := by decide
  have hk1 : 1 ≤ k := by omega
  have h_m1 := mono_ff (k := k) (D := 24) (a := 24) (b := 25) (N := N) hk1 (by decide)
  have h_sub1 := sub_ffc (k := k) (D := 24) (a := 1) (b := 23) (s := 24) (N := N) hk1 hD rfl
  have h_sub2 := sub_ffc (k := k) (D := 24) (a := 2) (b := 22) (s := 24) (N := N) hk1 hD rfl
  have h_sub3 := sub_ffc (k := k) (D := 24) (a := 3) (b := 21) (s := 24) (N := N) hk1 hD rfl
  have h_sub4 := sub_ffc (k := k) (D := 24) (a := 6) (b := 18) (s := 24) (N := N) hk1 hD rfl
  have h_sub5 := sub_ccc (k := k) (D := 24) (a := 6) (b := 18) (s := 24) (N := N) hk1 hD rfl
  have h_sub6 := sub_ffc (k := k) (D := 24) (a := 7) (b := 17) (s := 24) (N := N) hk1 hD rfl
  have h_sub7 := sub_ffc (k := k) (D := 24) (a := 19) (b := 5) (s := 24) (N := N) hk1 hD rfl
  have h_sub8 := sub_ffc (k := k) (D := 24) (a := 20) (b := 4) (s := 24) (N := N) hk1 hD rfl
  have h_sub9 := sub_ffc (k := k) (D := 24) (a := 21) (b := 3) (s := 24) (N := N) hk1 hD rfl
  have h_sub10 := sub_ffc (k := k) (D := 24) (a := 22) (b := 1) (s := 23) (N := N) hk1 hD rfl
  have h_sub11 := sub_ffc (k := k) (D := 24) (a := 23) (b := 1) (s := 24) (N := N) hk1 hD rfl
  have h_sep1 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 1) (b := 6) (W := 8) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep2 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 2) (b := 5) (W := 8) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep3 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 3) (b := 4) (W := 8) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep4 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 6) (b := 1) (W := 8) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep5 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 6) (b := 3) (W := 11) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep6 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 7) (b := 8) (W := 18) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep7 := sep_fcc (k := k) (k0 := 9) (D := 24) (a := 6) (b := 11) (W := 20) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep8 := sep_ccc (k := k) (k0 := 9) (D := 24) (a := 18) (b := 24) (W := 48) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep9 := sep_fcf (k := k) (k0 := 9) (D := 24) (a := 19) (b := 23) (W := 48) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep10 := sep_fcf (k := k) (k0 := 9) (D := 24) (a := 20) (b := 22) (W := 48) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep11 := sep_fcf (k := k) (k0 := 9) (D := 24) (a := 21) (b := 21) (W := 48) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep12 := sep_fcf (k := k) (k0 := 9) (D := 24) (a := 22) (b := 20) (W := 48) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep13 := sep_fcf (k := k) (k0 := 9) (D := 24) (a := 25) (b := 17) (W := 48) (N := N) (by decide) hk hD (by decide) (by decide)
  have hN1 : fl 24 24 N = N := fl_D 24 N hD
  have hN2 : cl 24 24 N = N := cl_D 24 N hD
  have h2N1 : fl 24 48 N = 2 * N := fl_2D 24 N hD
  have h2N2 : cl 24 48 N = 2 * N := cl_2D 24 N hD
  rw [hN1] at h_m1 h_sub1 h_sub2 h_sub3 h_sub4 h_sub6 h_sub7 h_sub8 h_sub9 h_sub11
  rw [hN2] at h_sub5 h_sep8
  rw [h2N1] at h_sep9 h_sep10 h_sep11 h_sep12 h_sep13
  rw [h2N2] at h_sep8
  omega

/-- **`k ≥ 10`, `∀ N ≥ 1`: `19 * r_k(N) ≤ 11 * r_k(2 * N)` (`19/11 ≈ 1.7273`, 11 ineqs).** -/
theorem k10_all_N_19_over_11 (k N : Nat) (hk : 10 ≤ k) (_hN : 1 ≤ N) :
    19 * r k N ≤ 11 * r k (2 * N) := by
  have hD : 1 ≤ 27 := by decide
  have hk1 : 1 ≤ k := by omega
  have h_sub1 := sub_ffc (k := k) (D := 27) (a := 2) (b := 25) (s := 27) (N := N) hk1 hD rfl
  have h_sub2 := sub_ffc (k := k) (D := 27) (a := 6) (b := 21) (s := 27) (N := N) hk1 hD rfl
  have h_sub3 := sub_ccc (k := k) (D := 27) (a := 6) (b := 21) (s := 27) (N := N) hk1 hD rfl
  have h_sub4 := sub_ffc (k := k) (D := 27) (a := 23) (b := 4) (s := 27) (N := N) hk1 hD rfl
  have h_sep1 := sep_fff_ge (k := k) (k0 := 10) (D := 27) (a := 2) (b := 6) (W := 9) (N := N) (by decide) hk hD (by decide)
  have h_sep2 := sep_fcc (k := k) (k0 := 10) (D := 27) (a := 2) (b := 6) (W := 9) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep3 := sep_fcc (k := k) (k0 := 10) (D := 27) (a := 6) (b := 4) (W := 12) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep4 := sep_fcc (k := k) (k0 := 10) (D := 27) (a := 6) (b := 12) (W := 21) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep5 := sep_fcc (k := k) (k0 := 10) (D := 27) (a := 9) (b := 9) (W := 21) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep6 := sep_ccc (k := k) (k0 := 10) (D := 27) (a := 21) (b := 27) (W := 54) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep7 := sep_fcf (k := k) (k0 := 10) (D := 27) (a := 23) (b := 25) (W := 54) (N := N) (by decide) hk hD (by decide) (by decide)
  have hN1 : fl 27 27 N = N := fl_D 27 N hD
  have hN2 : cl 27 27 N = N := cl_D 27 N hD
  have h2N1 : fl 27 54 N = 2 * N := fl_2D 27 N hD
  have h2N2 : cl 27 54 N = 2 * N := cl_2D 27 N hD
  rw [hN1] at h_sub1 h_sub2 h_sub4
  rw [hN2] at h_sub3 h_sep6
  rw [h2N1] at h_sep7
  rw [h2N2] at h_sep6
  omega

/-- **`k ≥ 12`, `∀ N ≥ 1`: `16 * r_k(N) ≤ 9 * r_k(2 * N)` (`16/9 ≈ 1.7778`, 13 ineqs).** -/
theorem k12_all_N_16_over_9 (k N : Nat) (hk : 12 ≤ k) (_hN : 1 ≤ N) :
    16 * r k N ≤ 9 * r k (2 * N) := by
  have hD : 1 ≤ 22 := by decide
  have hk1 : 1 ≤ k := by omega
  have h_sub1 := sub_ffc (k := k) (D := 22) (a := 2) (b := 20) (s := 22) (N := N) hk1 hD rfl
  have h_sub2 := sub_ffc (k := k) (D := 22) (a := 4) (b := 18) (s := 22) (N := N) hk1 hD rfl
  have h_sub3 := sub_ffc (k := k) (D := 22) (a := 18) (b := 4) (s := 22) (N := N) hk1 hD rfl
  have h_sub4 := sub_ffc (k := k) (D := 22) (a := 20) (b := 2) (s := 22) (N := N) hk1 hD rfl
  have h_sep1 := sep_fff_ge (k := k) (k0 := 12) (D := 22) (a := 2) (b := 4) (W := 7) (N := N) (by decide) hk hD (by decide)
  have h_sep2 := sep_fcc (k := k) (k0 := 12) (D := 22) (a := 4) (b := 2) (W := 7) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep3 := sep_fff_ge (k := k) (k0 := 12) (D := 22) (a := 4) (b := 4) (W := 9) (N := N) (by decide) hk hD (by decide)
  have h_sep4 := sep_fcc (k := k) (k0 := 12) (D := 22) (a := 4) (b := 4) (W := 9) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep5 := sep_fcc (k := k) (k0 := 12) (D := 22) (a := 7) (b := 9) (W := 18) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep6 := sep_fcc (k := k) (k0 := 12) (D := 22) (a := 9) (b := 7) (W := 18) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep7 := sep_fff_ge (k := k) (k0 := 12) (D := 22) (a := 18) (b := 22) (W := 44) (N := N) (by decide) hk hD (by decide)
  have h_sep8 := sep_ccc (k := k) (k0 := 12) (D := 22) (a := 18) (b := 22) (W := 44) (N := N) (by decide) hk hD (by decide) (by decide)
  have h_sep9 := sep_fcf (k := k) (k0 := 12) (D := 22) (a := 20) (b := 20) (W := 44) (N := N) (by decide) hk hD (by decide) (by decide)
  have hN1 : fl 22 22 N = N := fl_D 22 N hD
  have hN2 : cl 22 22 N = N := cl_D 22 N hD
  have h2N1 : fl 22 44 N = 2 * N := fl_2D 22 N hD
  have h2N2 : cl 22 44 N = 2 * N := cl_2D 22 N hD
  rw [hN1] at h_sub1 h_sub2 h_sub3 h_sub4 h_sep7
  rw [hN2] at h_sep8
  rw [h2N1] at h_sep7 h_sep9
  rw [h2N2] at h_sep8
  omega

/-- Helper: monotonicity in `k` of the Cantor packing inequality `2 * m * (k - 1)^d ≤ (k - 3) * (k - 2)^d`. -/
private theorem cantor_pack_mono {k0 k d m : Nat} (hk0 : 4 ≤ k0) (hk : k0 ≤ k)
    (h0 : 2 * m * (k0 - 1) ^ d ≤ (k0 - 3) * (k0 - 2) ^ d) :
    2 * m * (k - 1) ^ d ≤ (k - 3) * (k - 2) ^ d := by
  have hbase : (k - 1) * (k0 - 2) ≤ (k - 2) * (k0 - 1) := by
    have h1 : (k - 1) * (k0 - 2) + (k - 1) = (k - 1) * (k0 - 1) := by
      calc (k - 1) * (k0 - 2) + (k - 1)
          = (k - 1) * (k0 - 2) + (k - 1) * 1 := by rw [Nat.mul_one]
        _ = (k - 1) * (k0 - 2 + 1) := (Nat.mul_add _ _ _).symm
        _ = (k - 1) * (k0 - 1) := by congr 1; omega
    have h2 : (k - 2) * (k0 - 1) + (k0 - 1) = (k - 1) * (k0 - 1) := by
      calc (k - 2) * (k0 - 1) + (k0 - 1)
          = (k - 2) * (k0 - 1) + 1 * (k0 - 1) := by rw [Nat.one_mul]
        _ = (k - 2 + 1) * (k0 - 1) := (Nat.add_mul _ _ _).symm
        _ = (k - 1) * (k0 - 1) := by congr 1; omega
    omega
  have hpow : (k - 1) ^ d * (k0 - 2) ^ d ≤ (k - 2) ^ d * (k0 - 1) ^ d := by
    clear h0
    induction d with
    | zero => simp
    | succ d ih =>
      calc (k - 1) ^ (d + 1) * (k0 - 2) ^ (d + 1)
          = ((k - 1) ^ d * (k0 - 2) ^ d) * ((k - 1) * (k0 - 2)) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mul_mul_comm]
        _ ≤ ((k - 2) ^ d * (k0 - 1) ^ d) * ((k - 2) * (k0 - 1)) := Nat.mul_le_mul ih hbase
        _ = (k - 2) ^ (d + 1) * (k0 - 1) ^ (d + 1) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mul_mul_comm]
  have hpos : 0 < (k0 - 1) ^ d * (k0 - 2) ^ d :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hstep1 : (k0 - 1) ^ d * (k0 - 2) ^ d * (2 * m * (k - 1) ^ d) =
      (2 * m * (k0 - 1) ^ d) * ((k - 1) ^ d * (k0 - 2) ^ d) := by
    calc (k0 - 1) ^ d * (k0 - 2) ^ d * (2 * m * (k - 1) ^ d)
        = ((k0 - 1) ^ d * (2 * m)) * ((k0 - 2) ^ d * (k - 1) ^ d) := Nat.mul_mul_mul_comm _ _ _ _
      _ = (2 * m * (k0 - 1) ^ d) * ((k - 1) ^ d * (k0 - 2) ^ d) := by
            rw [Nat.mul_comm ((k0 - 1) ^ d) (2 * m), Nat.mul_comm ((k0 - 2) ^ d) ((k - 1) ^ d)]
  have hstep2 : (2 * m * (k0 - 1) ^ d) * ((k - 1) ^ d * (k0 - 2) ^ d) ≤
      ((k0 - 3) * (k0 - 2) ^ d) * ((k - 2) ^ d * (k0 - 1) ^ d) :=
    Nat.mul_le_mul h0 hpow
  have hstep3 : ((k0 - 3) * (k0 - 2) ^ d) * ((k - 2) ^ d * (k0 - 1) ^ d) ≤
      ((k - 3) * (k0 - 2) ^ d) * ((k - 2) ^ d * (k0 - 1) ^ d) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hstep4 : ((k - 3) * (k0 - 2) ^ d) * ((k - 2) ^ d * (k0 - 1) ^ d) =
      (k0 - 1) ^ d * (k0 - 2) ^ d * ((k - 3) * (k - 2) ^ d) := by
    calc ((k - 3) * (k0 - 2) ^ d) * ((k - 2) ^ d * (k0 - 1) ^ d)
        = ((k - 3) * (k - 2) ^ d) * ((k0 - 2) ^ d * (k0 - 1) ^ d) := Nat.mul_mul_mul_comm _ _ _ _
      _ = ((k0 - 1) ^ d * (k0 - 2) ^ d) * ((k - 3) * (k - 2) ^ d) := by
            rw [Nat.mul_comm ((k - 3) * (k - 2) ^ d), Nat.mul_comm ((k0 - 2) ^ d) ((k0 - 1) ^ d)]
  have hcomb : (k0 - 1) ^ d * (k0 - 2) ^ d * (2 * m * (k - 1) ^ d) ≤
      (k0 - 1) ^ d * (k0 - 2) ^ d * ((k - 3) * (k - 2) ^ d) := by
    rw [hstep1]; exact Nat.le_trans hstep2 (Nat.le_trans hstep3 (Nat.le_of_eq hstep4))
  exact Nat.le_of_mul_le_mul_left hcomb hpos

/-- **`k ≥ 16`, `∀ N ≥ 1`: `11 * r_k(N) ≤ 6 * r_k(2 * N)` (`11/6 ≈ 1.8333`, Cantor `d = 3, m = 5`).** -/
theorem k16_all_N_11_over_6 (k N : Nat) (hk : 16 ≤ k) (hN : 1 ≤ N) :
    11 * r k N ≤ 6 * r k (2 * N) :=
  all_k_cantor_doubling_proof k 3 5 N (by omega) (by decide) (by decide)
    (cantor_pack_mono (k0 := 16) (by decide) hk (by decide)) hN

/-- **`k ≥ 20`, `∀ N ≥ 1`: `15 * r_k(N) ≤ 8 * r_k(2 * N)` (`15/8 = 1.8750`, Cantor `d = 3, m = 7`).** -/
theorem k20_all_N_15_over_8 (k N : Nat) (hk : 20 ≤ k) (hN : 1 ≤ N) :
    15 * r k N ≤ 8 * r k (2 * N) :=
  all_k_cantor_doubling_proof k 3 7 N (by omega) (by decide) (by decide)
    (cantor_pack_mono (k0 := 20) (by decide) hk (by decide)) hN

/-- **`k ≥ 32`, `∀ N ≥ 1`: `25 * r_k(N) ≤ 13 * r_k(2 * N)` (`25/13 ≈ 1.9231`, Cantor `d = 4, m = 12`).** -/
theorem k32_all_N_25_over_13 (k N : Nat) (hk : 32 ≤ k) (hN : 1 ≤ N) :
    25 * r k N ≤ 13 * r k (2 * N) :=
  all_k_cantor_doubling_proof k 4 12 N (by omega) (by decide) (by decide)
    (cantor_pack_mono (k0 := 32) (by decide) hk (by decide)) hN

/-- **`k ≥ 64`, `∀ N ≥ 1`: `57 * r_k(N) ≤ 29 * r_k(2 * N)` (`57/29 ≈ 1.9655`, Cantor `d = 5, m = 28`).** -/
theorem k64_all_N_57_over_29 (k N : Nat) (hk : 64 ≤ k) (hN : 1 ≤ N) :
    57 * r k N ≤ 29 * r k (2 * N) :=
  all_k_cantor_doubling_proof k 5 28 N (by omega) (by decide) (by decide)
    (cantor_pack_mono (k0 := 64) (by decide) hk (by decide)) hN

/-- **`k ≥ 128`, `∀ N ≥ 1`: `119 * r_k(N) ≤ 60 * r_k(2 * N)` (`119/60 ≈ 1.9833`, Cantor `d = 6, m = 59`).** -/
theorem k128_all_N_119_over_60 (k N : Nat) (hk : 128 ≤ k) (hN : 1 ≤ N) :
    119 * r k N ≤ 60 * r k (2 * N) :=
  all_k_cantor_doubling_proof k 6 59 N (by omega) (by decide) (by decide)
    (cantor_pack_mono (k0 := 128) (by decide) hk (by decide)) hN

end UniformDoublingK.DualCerts
