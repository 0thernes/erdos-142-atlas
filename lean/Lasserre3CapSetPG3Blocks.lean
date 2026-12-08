-- SPDX-License-Identifier: Apache-2.0

import Lasserre2CapSetBarrier
import Lasserre3CapSetPG3Data

/-!
# Local Block Positive-Semidefiniteness for the PG(n, 3) Degree-6 Cap-Set Lasserre Barrier

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`.

Proves unconditional positive semidefiniteness for all three finite projective-flat blocks
of the 6-term `PG(n, 3)` Degree-6 Sum-of-Squares decomposition at `D_FULL = 25,412,184`:
1. `quadQL18_nonneg`: 18x18 affine-line block `QL18` via exact `S_3` block diagonalization
   into `2 * T3 + 3 * S3_1 + S3_2` and explicit 3-square Sylvester completions.
2. `quadQLi8_nonneg`: 8x8 infinite-line block `QLi` via the 1-line 13-square integer identity
   `6 * (3*(∑ u)^2 + ∑_{k<4} (8*(u_{2k}-u_{2k+1})^2 + u_{2k}^2 + u_{2k+1}^2))`.
3. `quadQP72_nonneg`: 72x72 affine-plane block `QP72` via the pure-integer 2D `F_3^2`
   Fourier Parseval identity `36 * QP = 4 * M0 + 3 * ∑_{d<4} N_d` + `K = 1` shifted Cholesky
   + Gershgorin diagonal dominance (`+630` on `M0`, `≥ +11,865` on `N0..N3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetPG3Blocks

open Lasserre2Cert
open Lasserre2CapSetBarrier
open Lasserre3CapSetPG3Data

/-! ## Section 1. Elementary Helpers & Symmetric Diagonally-Dominant PSD Lemma -/

private theorem nonneg_of_pos_mul_nonneg {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hlt : x < 0 := by omega
    have hmul : c * x < 0 := Int.mul_neg_of_pos_of_neg hc hlt
    omega

private theorem abs_pair_sq_bound (a x y : Int) :
    0 ≤ Int.ofNat a.natAbs * (x * x) + Int.ofNat a.natAbs * (y * y) + 2 * (x * y * a) := by
  by_cases ha : 0 ≤ a
  · have hnat : Int.ofNat a.natAbs = a := Int.natAbs_of_nonneg ha
    rw [hnat]
    have hmul : 0 ≤ a * ((x + y) * (x + y)) := Int.mul_nonneg ha (Lasserre2Cert.sq_nonneg (x + y))
    have hid : a * ((x + y) * (x + y)) = a * (x * x) + a * (y * y) + 2 * (x * y * a) := by
      grind
    rw [← hid]; exact hmul
  · have hna : 0 ≤ -a := by omega
    have hnat : Int.ofNat a.natAbs = -a := by
      have := Int.natAbs_of_nonneg hna
      rw [Int.natAbs_neg] at this; exact this
    rw [hnat]
    have hmul : 0 ≤ (-a) * ((x - y) * (x - y)) := Int.mul_nonneg hna (Lasserre2Cert.sq_nonneg (x - y))
    have hid : (-a) * ((x - y) * (x - y)) = (-a) * (x * x) + (-a) * (y * y) + 2 * (x * y * a) := by
      grind
    rw [← hid]; exact hmul

def offAbsSum (n : Nat) (M : Nat → Nat → Int) (i : Nat) : Int :=
  sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs)

theorem sumRange_single_ite {n i : Nat} (hi : i < n) (v : Int) :
    sumRange n (fun j => if j = i then v else 0) = v := by
  have hc : ∀ j, j < n → (if j = i then v else 0) = v * (if j = i then 1 else 0) := by
    intro j _; by_cases h : j = i <;> simp [h]
  rw [sumRange_congr hc, sumRange_mul_left, sumRange_single hi, Int.mul_one]

theorem quad_diagDom_nonneg (n : Nat) (M : Nat → Nat → Int)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hdom : ∀ i, i < n → offAbsSum n M i ≤ M i i)
    (x : Nat → Int) :
    0 ≤ sumRange n (fun i => sumRange n (fun j => x i * x j * M i j)) := by
  refine nonneg_of_pos_mul_nonneg (c := 2) (by decide) ?_
  have hsplit :
      2 * sumRange n (fun i => sumRange n (fun j => x i * x j * M i j)) =
      sumRange n (fun i => sumRange n (fun j =>
        if j = i then 0
        else Int.ofNat (M i j).natAbs * (x i * x i)
           + Int.ofNat (M i j).natAbs * (x j * x j)
           + 2 * (x i * x j * M i j)))
      + 2 * sumRange n (fun i => (M i i - offAbsSum n M i) * (x i * x i)) := by
    have hDiagOff :
        sumRange n (fun i => sumRange n (fun j => x i * x j * M i j)) =
        sumRange n (fun i => x i * x i * M i i)
        + sumRange n (fun i => sumRange n (fun j => if j = i then 0 else x i * x j * M i j)) := by
      rw [← sumRange_add_fn]
      refine sumRange_congr (fun i hi => ?_)
      have hrow :
          sumRange n (fun j => x i * x j * M i j) =
          sumRange n (fun j => if j = i then x i * x j * M i j else 0)
          + sumRange n (fun j => if j = i then 0 else x i * x j * M i j) := by
        rw [← sumRange_add_fn]
        refine sumRange_congr (fun j _ => ?_)
        by_cases hji : j = i <;> simp [hji]
      rw [hrow]
      have hsgl : sumRange n (fun j => if j = i then x i * x j * M i j else 0) = x i * x i * M i i := by
        have hc : ∀ j, j < n → (if j = i then x i * x j * M i j else 0) =
            if j = i then x i * x i * M i i else 0 := by
          intro j _; by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [sumRange_congr hc, sumRange_single_ite hi]
      rw [hsgl]
    have hAbs1 :
        sumRange n (fun i => sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs * (x i * x i))) =
        sumRange n (fun i => offAbsSum n M i * (x i * x i)) := by
      refine sumRange_congr (fun i _ => ?_)
      unfold offAbsSum
      rw [← sumRange_mul_right]
      refine sumRange_congr (fun j _ => ?_)
      by_cases hji : j = i <;> simp [hji]
    have hAbs2 :
        sumRange n (fun i => sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs * (x j * x j))) =
        sumRange n (fun i => offAbsSum n M i * (x i * x i)) := by
      rw [sumRange_swap]
      refine sumRange_congr (fun j hj => ?_)
      unfold offAbsSum
      rw [← sumRange_mul_right]
      refine sumRange_congr (fun i hi => ?_)
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp only [ite_eq_right hij, ite_eq_right hji]
        rw [hsym i j hi hj]
    have hExp :
        sumRange n (fun i => sumRange n (fun j =>
          if j = i then 0
          else Int.ofNat (M i j).natAbs * (x i * x i)
             + Int.ofNat (M i j).natAbs * (x j * x j)
             + 2 * (x i * x j * M i j))) =
        sumRange n (fun i => sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs * (x i * x i)))
        + sumRange n (fun i => sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs * (x j * x j)))
        + 2 * sumRange n (fun i => sumRange n (fun j => if j = i then 0 else x i * x j * M i j)) := by
      rw [← sumRange_mul_left]
      have hinner : ∀ i, i < n →
          sumRange n (fun j =>
            if j = i then 0
            else Int.ofNat (M i j).natAbs * (x i * x i)
               + Int.ofNat (M i j).natAbs * (x j * x j)
               + 2 * (x i * x j * M i j)) =
          sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs * (x i * x i))
          + sumRange n (fun j => if j = i then 0 else Int.ofNat (M i j).natAbs * (x j * x j))
          + sumRange n (fun j => 2 * (if j = i then 0 else x i * x j * M i j)) := by
        intro i _
        rw [← sumRange_add_fn, ← sumRange_add_fn]
        refine sumRange_congr (fun j _ => ?_)
        by_cases hji : j = i <;> simp [hji]
      rw [sumRange_congr hinner, sumRange_add_fn, sumRange_add_fn]
      have hm2 : sumRange n (fun i => sumRange n (fun j => 2 * (if j = i then 0 else x i * x j * M i j))) =
          sumRange n (fun i => 2 * sumRange n (fun j => if j = i then 0 else x i * x j * M i j)) :=
        sumRange_congr (fun i _ => sumRange_mul_left n 2 _)
      rw [hm2]
    rw [hExp, hAbs1, hAbs2, hDiagOff, Int.mul_add]
    have hRem :
        2 * sumRange n (fun i => (M i i - offAbsSum n M i) * (x i * x i)) =
        2 * sumRange n (fun i => x i * x i * M i i)
        - 2 * sumRange n (fun i => offAbsSum n M i * (x i * x i)) := by
      have hsub : sumRange n (fun i => (M i i - offAbsSum n M i) * (x i * x i)) =
          sumRange n (fun i => x i * x i * M i i) - sumRange n (fun i => offAbsSum n M i * (x i * x i)) := by
        rw [← sumRange_sub_fn]
        refine sumRange_congr (fun i _ => ?_)
        rw [Int.sub_mul, Int.mul_comm (M i i) (x i * x i)]
      rw [hsub, Int.mul_sub]
    rw [hRem]; omega
  rw [hsplit]
  have hP1 : 0 ≤ sumRange n (fun i => sumRange n (fun j =>
      if j = i then 0
      else Int.ofNat (M i j).natAbs * (x i * x i)
         + Int.ofNat (M i j).natAbs * (x j * x j)
         + 2 * (x i * x j * M i j))) := by
    refine sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => ?_))
    by_cases hji : j = i
    · simp [hji]
    · simp only [ite_eq_right hji]; exact abs_pair_sq_bound (M i j) (x i) (x j)
  have hP2 : 0 ≤ sumRange n (fun i => (M i i - offAbsSum n M i) * (x i * x i)) := by
    refine sumRange_nonneg (fun i hi => ?_)
    have hmi := hdom i hi
    exact Int.mul_nonneg (by omega) (Lasserre2Cert.sq_nonneg (x i))
  omega

/-- General Gram quadratic form `∑_{k<m} (∑_{i<n} L i k * x i)^2 ≥ 0`. -/
theorem quad_gram_nonneg (n m : Nat) (L : Nat → Nat → Int) (x : Nat → Int) :
    0 ≤ sumRange n (fun i => sumRange n (fun j => x i * x j * sumRange m (fun k => L i k * L j k))) := by
  have heq :
      sumRange n (fun i => sumRange n (fun j => x i * x j * sumRange m (fun k => L i k * L j k))) =
      sumRange m (fun k => (sumRange n (fun i => x i * L i k)) * (sumRange n (fun j => x j * L j k))) := by
    have h1 : ∀ i, sumRange n (fun j => x i * x j * sumRange m (fun k => L i k * L j k)) =
        sumRange m (fun k => sumRange n (fun j => (x i * L i k) * (x j * L j k))) := by
      intro i
      rw [sumRange_swap]
      refine sumRange_congr (fun j _ => ?_)
      rw [← sumRange_mul_left]
      refine sumRange_congr (fun k _ => ?_)
      grind
    rw [sumRange_congr (fun i _ => h1 i), sumRange_swap]
    refine sumRange_congr (fun k _ => ?_)
    have h2 : ∀ i, sumRange n (fun j => (x i * L i k) * (x j * L j k)) =
        (x i * L i k) * sumRange n (fun j => x j * L j k) :=
      fun i => sumRange_mul_left n _ _
    rw [sumRange_congr (fun i _ => h2 i), ← sumRange_mul_right]
  rw [heq]
  exact sumRange_nonneg (fun k _ => Lasserre2Cert.sq_nonneg _)

/-! ## Section 2. Exact PSD of `QL18` (18x18 Affine-Line Block via `S_3` 3x3 Blocks) -/

def qf3 (M : Nat → Nat → Int) (x y z : Int) : Int :=
  x * (M 0 0 * x + M 0 1 * y + M 0 2 * z) +
  y * (M 1 0 * x + M 1 1 * y + M 1 2 * z) +
  z * (M 2 0 * x + M 2 1 * y + M 2 2 * z)

theorem quad3_sylvester_nonneg (a b c d e f : Int)
    (ha : 0 < a) (hm2 : 0 < a * d - b * b)
    (hdet : 0 < a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d))
    (x y z : Int) :
    0 ≤ x * (a * x + b * y + c * z) + y * (b * x + d * y + e * z) + z * (c * x + e * y + f * z) := by
  let m2 := a * d - b * b
  let ae_bc := a * e - b * c
  let det3 := a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)
  have hpos : 0 < a * m2 := Int.mul_pos ha hm2
  refine nonneg_of_pos_mul_nonneg hpos ?_
  have hid :
      a * m2 * (x * (a * x + b * y + c * z) + y * (b * x + d * y + e * z) + z * (c * x + e * y + f * z)) =
      m2 * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
      (m2 * y + ae_bc * z) * (m2 * y + ae_bc * z) +
      a * det3 * (z * z) := by
    dsimp only [m2, ae_bc, det3]; grind
  rw [hid]
  have h1 := Int.mul_nonneg (by omega : 0 ≤ m2) (Lasserre2Cert.sq_nonneg (a * x + b * y + c * z))
  have h2 := Lasserre2Cert.sq_nonneg (m2 * y + ae_bc * z)
  have h3 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ det3)) (Lasserre2Cert.sq_nonneg z)
  omega

theorem qfT3_nonneg (x y z : Int) : 0 ≤ qf3 t3Entry x y z := by
  unfold qf3 t3Entry
  exact quad3_sylvester_nonneg 268128 1848 (-210) 368 (-44) 113 (by decide) (by decide) (by decide) x y z

theorem qfS3_nonneg (x y z : Int) : 0 ≤ qf3 s3Entry x y z := by
  unfold qf3 s3Entry
  exact quad3_sylvester_nonneg 432180 (-2058) 2058 137 49 59 (by decide) (by decide) (by decide) x y z

theorem qlS3_eq (a b : Nat) (ha : a < 18) (hb : b < 18) :
    10584 * qlEntry a b = qlS3Reconstruct a b := by
  have h := checkAllNat_spec (checkAllNat_spec qlS3Check_true a ha) b hb
  exact of_decide_eq_true h

def quadQL18 (u : Nat → Int) : Int :=
  sumRange 18 (fun a => sumRange 18 (fun b => u a * u b * qlEntry a b))

theorem quadQL18_nonneg (u : Nat → Int) : 0 ≤ quadQL18 u := by
  refine nonneg_of_pos_mul_nonneg (c := 10584) (by decide) ?_
  unfold quadQL18
  rw [← sumRange_mul_left]
  have hstep :
      sumRange 18 (fun a => 10584 * sumRange 18 (fun b => u a * u b * qlEntry a b)) =
      sumRange 18 (fun a => sumRange 18 (fun b => u a * u b * qlS3Reconstruct a b)) := by
    refine sumRange_congr (fun a ha => ?_)
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun b hb => ?_)
    have hmul : 10584 * (u a * u b * qlEntry a b) = u a * u b * (10584 * qlEntry a b) := by grind
    rw [hmul, qlS3_eq a b ha hb]
  rw [hstep]
  -- Define the 9 projected linear forms w 0..8 and S_3 transforms t, s1, s2!
  let w (p : Nat) : Int := sumRange 18 (fun a => u a * qlProjEntry p a)
  let t (k : Nat) : Int := w (3 * k) + w (3 * k + 1) + w (3 * k + 2)
  let s1 (k : Nat) : Int := w (3 * k) - w (3 * k + 1)
  let s2 (k : Nat) : Int := w (3 * k) + w (3 * k + 1) - 2 * w (3 * k + 2)
  have hlin : ∀ (f g : Nat → Int),
      sumRange 18 (fun a => sumRange 18 (fun b => (u a * f a) * (u b * g b))) =
      sumRange 18 (fun a => u a * f a) * sumRange 18 (fun b => u b * g b) := by
    intro f g
    have h1 : ∀ a, sumRange 18 (fun b => (u a * f a) * (u b * g b)) =
        (u a * f a) * sumRange 18 (fun b => u b * g b) := fun a => sumRange_mul_left 18 _ _
    rw [sumRange_congr (fun a _ => h1 a), ← sumRange_mul_right]
  -- Helper: bilinear form on 3x3 matrix collapses to qf3!
  have hBilin3 : ∀ (M : Nat → Nat → Int) (f0 f1 f2 : Nat → Int),
      sumRange 18 (fun a => sumRange 18 (fun b => u a * u b *
        (f0 a * (M 0 0 * f0 b + M 0 1 * f1 b + M 0 2 * f2 b) +
         f1 a * (M 1 0 * f0 b + M 1 1 * f1 b + M 1 2 * f2 b) +
         f2 a * (M 2 0 * f0 b + M 2 1 * f1 b + M 2 2 * f2 b)))) =
      qf3 M (sumRange 18 (fun a => u a * f0 a))
            (sumRange 18 (fun a => u a * f1 a))
            (sumRange 18 (fun a => u a * f2 a)) := by
    intro M f0 f1 f2
    let X0 := sumRange 18 (fun a => u a * f0 a)
    let X1 := sumRange 18 (fun a => u a * f1 a)
    let X2 := sumRange 18 (fun a => u a * f2 a)
    have hrow : ∀ a, sumRange 18 (fun b => u a * u b *
        (f0 a * (M 0 0 * f0 b + M 0 1 * f1 b + M 0 2 * f2 b) +
         f1 a * (M 1 0 * f0 b + M 1 1 * f1 b + M 1 2 * f2 b) +
         f2 a * (M 2 0 * f0 b + M 2 1 * f1 b + M 2 2 * f2 b))) =
        (u a * f0 a) * (M 0 0 * X0 + M 0 1 * X1 + M 0 2 * X2) +
        (u a * f1 a) * (M 1 0 * X0 + M 1 1 * X1 + M 1 2 * X2) +
        (u a * f2 a) * (M 2 0 * X0 + M 2 1 * X1 + M 2 2 * X2) := by
      intro a
      have hexp : ∀ b, u a * u b *
          (f0 a * (M 0 0 * f0 b + M 0 1 * f1 b + M 0 2 * f2 b) +
           f1 a * (M 1 0 * f0 b + M 1 1 * f1 b + M 1 2 * f2 b) +
           f2 a * (M 2 0 * f0 b + M 2 1 * f1 b + M 2 2 * f2 b)) =
          ((u a * f0 a * M 0 0) * (u b * f0 b) + (u a * f0 a * M 0 1) * (u b * f1 b) + (u a * f0 a * M 0 2) * (u b * f2 b)) +
          ((u a * f1 a * M 1 0) * (u b * f0 b) + (u a * f1 a * M 1 1) * (u b * f1 b) + (u a * f1 a * M 1 2) * (u b * f2 b)) +
          ((u a * f2 a * M 2 0) * (u b * f0 b) + (u a * f2 a * M 2 1) * (u b * f1 b) + (u a * f2 a * M 2 2) * (u b * f2 b)) := by
        intro b; grind
      rw [sumRange_congr (fun b _ => hexp b)]
      simp only [sumRange_add_fn, sumRange_mul_left]
      dsimp only [X0, X1, X2]; grind
    rw [sumRange_congr (fun a _ => hrow a)]
    simp only [sumRange_add_fn, sumRange_mul_right]
    unfold qf3; dsimp only [X0, X1, X2]
  have hId :
      sumRange 18 (fun a => sumRange 18 (fun b => u a * u b * qlS3Reconstruct a b)) =
      2 * qf3 t3Entry (t 0) (t 1) (t 2) +
      3 * qf3 s3Entry (s1 0) (s1 1) (s1 2) +
      qf3 s3Entry (s2 0) (s2 1) (s2 2) := by
    let ta (k a : Nat) : Int := qlProjEntry (3 * k) a + qlProjEntry (3 * k + 1) a + qlProjEntry (3 * k + 2) a
    let s1a (k a : Nat) : Int := qlProjEntry (3 * k) a - qlProjEntry (3 * k + 1) a
    let s2a (k a : Nat) : Int := qlProjEntry (3 * k) a + qlProjEntry (3 * k + 1) a - 2 * qlProjEntry (3 * k + 2) a
    have hta : ∀ k, sumRange 18 (fun a => u a * ta k a) = t k := by
      intro k; dsimp only [ta, t, w]
      have h : ∀ a, u a * (qlProjEntry (3 * k) a + qlProjEntry (3 * k + 1) a + qlProjEntry (3 * k + 2) a) =
          u a * qlProjEntry (3 * k) a + u a * qlProjEntry (3 * k + 1) a + u a * qlProjEntry (3 * k + 2) a := by
        intro a; grind
      rw [sumRange_congr (fun a _ => h a), sumRange_add_fn, sumRange_add_fn]
    have hs1a : ∀ k, sumRange 18 (fun a => u a * s1a k a) = s1 k := by
      intro k; dsimp only [s1a, s1, w]
      have h : ∀ a, u a * (qlProjEntry (3 * k) a - qlProjEntry (3 * k + 1) a) =
          u a * qlProjEntry (3 * k) a - u a * qlProjEntry (3 * k + 1) a := by intro a; grind
      rw [sumRange_congr (fun a _ => h a), sumRange_sub_fn]
    have hs2a : ∀ k, sumRange 18 (fun a => u a * s2a k a) = s2 k := by
      intro k; dsimp only [s2a, s2, w]
      have h : ∀ a, u a * (qlProjEntry (3 * k) a + qlProjEntry (3 * k + 1) a - 2 * qlProjEntry (3 * k + 2) a) =
          u a * qlProjEntry (3 * k) a + u a * qlProjEntry (3 * k + 1) a - 2 * (u a * qlProjEntry (3 * k + 2) a) := by
        intro a; grind
      rw [sumRange_congr (fun a _ => h a), sumRange_sub_fn, sumRange_add_fn, sumRange_mul_left]
    have hsplit3 : ∀ a b, u a * u b * qlS3Reconstruct a b =
        2 * (u a * u b * (ta 0 a * (t3Entry 0 0 * ta 0 b + t3Entry 0 1 * ta 1 b + t3Entry 0 2 * ta 2 b) +
                          ta 1 a * (t3Entry 1 0 * ta 0 b + t3Entry 1 1 * ta 1 b + t3Entry 1 2 * ta 2 b) +
                          ta 2 a * (t3Entry 2 0 * ta 0 b + t3Entry 2 1 * ta 1 b + t3Entry 2 2 * ta 2 b))) +
        3 * (u a * u b * (s1a 0 a * (s3Entry 0 0 * s1a 0 b + s3Entry 0 1 * s1a 1 b + s3Entry 0 2 * s1a 2 b) +
                          s1a 1 a * (s3Entry 1 0 * s1a 0 b + s3Entry 1 1 * s1a 1 b + s3Entry 1 2 * s1a 2 b) +
                          s1a 2 a * (s3Entry 2 0 * s1a 0 b + s3Entry 2 1 * s1a 1 b + s3Entry 2 2 * s1a 2 b))) +
        (u a * u b * (s2a 0 a * (s3Entry 0 0 * s2a 0 b + s3Entry 0 1 * s2a 1 b + s3Entry 0 2 * s2a 2 b) +
                      s2a 1 a * (s3Entry 1 0 * s2a 0 b + s3Entry 1 1 * s2a 1 b + s3Entry 1 2 * s2a 2 b) +
                      s2a 2 a * (s3Entry 2 0 * s2a 0 b + s3Entry 2 1 * s2a 1 b + s3Entry 2 2 * s2a 2 b))) := by
      intro a b; unfold qlS3Reconstruct; dsimp only [ta, s1a, s2a]; grind
    rw [sumRange_congr (fun a _ => sumRange_congr (fun b _ => hsplit3 a b))]
    simp only [sumRange_add_fn, sumRange_mul_left]
    rw [hBilin3 t3Entry (ta 0) (ta 1) (ta 2),
        hBilin3 s3Entry (s1a 0) (s1a 1) (s1a 2),
        hBilin3 s3Entry (s2a 0) (s2a 1) (s2a 2),
        hta 0, hta 1, hta 2, hs1a 0, hs1a 1, hs1a 2, hs2a 0, hs2a 1, hs2a 2]
  rw [hId]
  have h1 := qfT3_nonneg (t 0) (t 1) (t 2)
  have h2 := qfS3_nonneg (s1 0) (s1 1) (s1 2)
  have h3 := qfS3_nonneg (s2 0) (s2 1) (s2 2)
  omega

/-! ## Section 3. Exact PSD of `QLi` (8x8 Infinite-Line Block via 1-Line 13-Square Identity) -/

/-- Exact 8x8 infinite-line block entry at `D_FULL = 25,412,184` (`77` diag, `-31` opp-sign, `18` diff-dir). -/
def qliEntry (i j : Nat) : Int :=
  if i = j then 77 else if i / 2 = j / 2 then -31 else 18

def quadQLi8 (u : Nat → Int) : Int :=
  sumRange 8 (fun i => sumRange 8 (fun j => u i * u j * qliEntry i j))

theorem quadQLi8_nonneg (u : Nat → Int) : 0 ≤ quadQLi8 u := by
  have hId :
      quadQLi8 u =
      18 * ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) *
            (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7)) +
      49 * ((u 0 - u 1) * (u 0 - u 1) + (u 2 - u 3) * (u 2 - u 3) +
            (u 4 - u 5) * (u 4 - u 5) + (u 6 - u 7) * (u 6 - u 7)) +
      10 * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 +
            u 4 * u 4 + u 5 * u 5 + u 6 * u 6 + u 7 * u 7) := by
    unfold quadQLi8
    simp only [sumRange, qliEntry]
    grind
  rw [hId]
  have hs := Lasserre2Cert.sq_nonneg (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7)
  have hd0 := Lasserre2Cert.sq_nonneg (u 0 - u 1); have hd1 := Lasserre2Cert.sq_nonneg (u 2 - u 3)
  have hd2 := Lasserre2Cert.sq_nonneg (u 4 - u 5); have hd3 := Lasserre2Cert.sq_nonneg (u 6 - u 7)
  have h0 := Lasserre2Cert.sq_nonneg (u 0); have h1 := Lasserre2Cert.sq_nonneg (u 1); have h2 := Lasserre2Cert.sq_nonneg (u 2); have h3 := Lasserre2Cert.sq_nonneg (u 3)
  have h4 := Lasserre2Cert.sq_nonneg (u 4); have h5 := Lasserre2Cert.sq_nonneg (u 5); have h6 := Lasserre2Cert.sq_nonneg (u 6); have h7 := Lasserre2Cert.sq_nonneg (u 7)
  omega

/-! ## Section 4. Exact PSD of `QP72` (72x72 Affine-Plane Block via 2D `F_3^2` Fourier Parseval) -/

private theorem m0_sym (i j : Nat) (hi : i < 8) (hj : j < 8) : m0Entry i j = m0Entry j i := by
  have h := checkAllNat_spec m0DiagDomCheck_true i hi
  have h2 := Bool.and_eq_true _ _ |>.mp h
  exact of_decide_eq_true (checkAllNat_spec h2.2 j hj)

private theorem m0RowMargin_eq (i : Nat) : m0RowMargin i = m0Entry i i - offAbsSum 8 m0Entry i := by
  unfold m0RowMargin offAbsSum
  have hgo : ∀ k acc, m0RowMargin.go i k acc =
      acc + sumRange k (fun j => if j = i then 0 else Int.ofNat (m0Entry i j).natAbs) := by
    intro k
    induction k with
    | zero => intro acc; simp [m0RowMargin.go, sumRange]
    | succ k' ih =>
      intro acc
      unfold m0RowMargin.go
      rw [ih, sumRange_succ]
      by_cases hki : k' = i
      · subst hki; simp
      · have hb : (k' == i) = false := beq_false_of_ne hki
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hki]; omega
  rw [hgo 8 0, Int.zero_add]

theorem quadM0_nonneg (x : Nat → Int) :
    0 ≤ sumRange 8 (fun i => sumRange 8 (fun j => x i * x j * m0Entry i j)) := by
  refine quad_diagDom_nonneg 8 m0Entry m0_sym ?_ x
  intro i hi
  have h := Bool.and_eq_true _ _ |>.mp (checkAllNat_spec m0DiagDomCheck_true i hi)
  have hge : 0 ≤ m0RowMargin i := of_decide_eq_true h.1
  rw [m0RowMargin_eq] at hge
  omega

-- Connect `dotList (lBlockRow d i) (lBlockRow d j)` to `sumRange 16 (fun k => lEntry d i k * lEntry d j k)`!
private theorem dotListAux_eq (xs ys : List Int) (acc : Int) :
    dotListAux acc xs ys = acc + dotListAux 0 xs ys := by
  induction xs generalizing ys acc with
  | nil => simp [dotListAux]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotListAux]
    | cons b bs =>
      unfold dotListAux
      rw [ih bs (acc + a * b), ih bs (0 + a * b)]
      omega

private theorem sumRange_shift_split (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange_succ, ih, sumRange_succ]; omega

private theorem dotList_eq_sumRange (d i j : Nat) (hi : i < 16) (hj : j < 16) :
    Lasserre3CapSetPG3Data.dotList (lBlockRow d i) (lBlockRow d j) = sumRange 16 (fun k => lEntry d i k * lEntry d j k) := by
  have hgen : ∀ (n : Nat) (xs ys : List Int), xs.length ≤ n → ys.length ≤ n →
      Lasserre3CapSetPG3Data.dotList xs ys = sumRange n (fun k => xs.getD k 0 * ys.getD k 0) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hx hy
      cases xs with
      | nil => cases ys with | nil => rfl | cons _ _ => simp at hy
      | cons _ _ => simp at hx
    | succ m ih =>
      intro xs ys hx hy
      rw [sumRange_shift_split]
      cases xs with
      | nil =>
        have hz : sumRange m (fun k => ([].getD (k + 1) (0 : Int)) * ys.getD (k + 1) 0) = 0 :=
          sumRange_eq_zero (fun k _ => by simp)
        rw [hz]; simp [Lasserre3CapSetPG3Data.dotList, dotListAux]
      | cons a as =>
        cases ys with
        | nil =>
          have hz : sumRange m (fun k => (a :: as).getD (k + 1) (0 : Int) * ([].getD (k + 1) 0)) = 0 :=
            sumRange_eq_zero (fun k _ => by simp)
          rw [hz]; simp [Lasserre3CapSetPG3Data.dotList, dotListAux]
        | cons b bs =>
          have h1 : Lasserre3CapSetPG3Data.dotList (a :: as) (b :: bs) = a * b + Lasserre3CapSetPG3Data.dotList as bs := by
            show dotListAux (0 + a * b) as bs = a * b + dotListAux 0 as bs
            rw [dotListAux_eq as bs (0 + a * b), Int.zero_add]
          rw [h1]
          have hx' : as.length ≤ m := by simp at hx; omega
          have hy' : bs.length ≤ m := by simp at hy; omega
          rw [ih as bs hx' hy']
          simp [List.getD]
  have hlen : ∀ (d' i' : Nat), i' < 16 → (lBlockRow d' i').length ≤ 16 := by
    intro d' i' hi'
    have hchk : checkAllNat 4 (fun dd => checkAllNat 16 (fun ii => decide ((lBlockRow dd ii).length ≤ 16))) = true := by
      decide
    -- Handle d' < 4 or d' >= 4 (since lBlockRow maps _ => l3Row)
    by_cases hd : d' < 4
    · exact of_decide_eq_true (checkAllNat_spec (checkAllNat_spec hchk d' hd) i' hi')
    · have h3 : lBlockRow d' i' = lBlockRow 3 i' := by
        unfold lBlockRow; match d' with
        | 0 | 1 | 2 => omega
        | _ + 3 => rfl
      rw [h3]
      exact of_decide_eq_true (checkAllNat_spec (checkAllNat_spec hchk 3 (by decide)) i' hi')
  exact hgen 16 (lBlockRow d i) (lBlockRow d j) (hlen d i hi) (hlen d j hj)

private theorem nBlock_sym (d i j : Nat) (hd : d < 4) (hi : i < 16) (hj : j < 16) :
    nEntry d i j = nEntry d j i := by
  by_cases hi8 : i < 8 <;> by_cases hj8 : j < 8
  · have h := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec nHermCheck_true d hd) i hi8) j hj8
    have h3 := Bool.and_eq_true _ _ |>.mp h
    have h2 := Bool.and_eq_true _ _ |>.mp h3.1
    exact of_decide_eq_true h2.2
  · have h := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec nHermCheck_true d hd) i hi8) (j - 8) (by omega)
    have h3 := Bool.and_eq_true _ _ |>.mp h
    have hsub : 8 + (j - 8) = j := by omega
    have hEq := of_decide_eq_true h3.2
    rw [hsub] at hEq
    -- wait: hEq says nEntry d i j = nEntry d (8 + (j-8)) i = nEntry d j i? Check nHermCheck!
    -- nHermCheck line 4: nEntry d o1 (8 + o2) = nEntry d (8 + o2) o1 -> exact!
    exact hEq
  · have h := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec nHermCheck_true d hd) j hj8) (i - 8) (by omega)
    have h3 := Bool.and_eq_true _ _ |>.mp h
    have hsub : 8 + (i - 8) = i := by omega
    have hEq := of_decide_eq_true h3.2
    rw [hsub] at hEq
    exact hEq.symm
  · have h1 := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec nHermCheck_true d hd) (i - 8) (by omega)) (j - 8) (by omega)
    have h2 := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec nHermCheck_true d hd) (j - 8) (by omega)) (i - 8) (by omega)
    have ha := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h1).1).1
    have hb := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h2).1).1
    have hc := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h1).1
    have hsi : 8 + (i - 8) = i := by omega
    have hsj : 8 + (j - 8) = j := by omega
    have e1 := of_decide_eq_true ha.1; rw [hsi, hsj] at e1
    have e2 := of_decide_eq_true hb.1; rw [hsi, hsj] at e2
    have e3 := of_decide_eq_true hc.2
    rw [e1, e2, e3]

private theorem nRowMargin_eq (d i : Nat) (hd : d < 4) (hi : i < 16) :
    let R (a b : Nat) := nEntry d a b - sumRange 16 (fun k => lEntry d a k * lEntry d b k)
    nRowMargin d i = R i i - offAbsSum 16 R i := by
  intro R
  unfold nRowMargin
  have hlen16 : (nBlockRow d i).length = 16 := by
    have hchk : checkAllNat 4 (fun dd => checkAllNat 16 (fun ii => decide ((nBlockRow dd ii).length = 16))) = true := by
      decide
    exact of_decide_eq_true (checkAllNat_spec (checkAllNat_spec hchk d hd) i hi)
  -- Express `go j (drop j row) diag off` by reverse induction on remaining suffix!
  have hgo : ∀ (k : Nat) (diag off : Int), k ≤ 16 →
      nRowMargin.go d i (lBlockRow d i) k ((nBlockRow d i).drop k) diag off =
      (if i < k then diag else R i i) -
      (off + sumRange (16 - k) (fun t =>
        let j := k + t
        if j = i then 0 else Int.ofNat (R i j).natAbs)) := by
    intro k
    -- Induct on m = 16 - k
    suffices ∀ m k diag off, k + m = 16 →
        nRowMargin.go d i (lBlockRow d i) k ((nBlockRow d i).drop k) diag off =
        (if i < k then diag else R i i) -
        (off + sumRange m (fun t =>
          let j := k + t
          if j = i then 0 else Int.ofNat (R i j).natAbs)) by
      intro diag off hk; exact this (16 - k) k diag off (by omega)
    intro m
    induction m with
    | zero =>
      intro k diag off hkm
      have hk16 : k = 16 := by omega
      subst hk16
      have hdrop : (nBlockRow d i).drop 16 = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]; unfold nRowMargin.go
      simp [sumRange, hi]
    | succ m' ih =>
      intro k diag off hkm
      have hklt : k < (nBlockRow d i).length := by omega
      have hdrop : (nBlockRow d i).drop k = (nBlockRow d i).getD k 0 :: (nBlockRow d i).drop (k + 1) := by
        have hd1 := List.drop_eq_getElem_cons hklt
        rw [hd1]; congr 1
        simp [List.getD, List.getElem?_eq_getElem hklt]
      rw [hdrop]; unfold nRowMargin.go
      have hdot : Lasserre3CapSetPG3Data.dotList (lBlockRow d i) (lBlockRow d k) = sumRange 16 (fun t => lEntry d i t * lEntry d k t) :=
        dotList_eq_sumRange d i k hi (by omega)
      have hrij : (nBlockRow d i).getD k 0 - Lasserre3CapSetPG3Data.dotList (lBlockRow d i) (lBlockRow d k) = R i k := by
        dsimp only [R, nEntry]; rw [hdot]
      rw [hrij, sumRange_shift_split]
      by_cases hki : k = i
      · subst hki
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih (k + 1) (R k k) off (by omega)]
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        have hlt2 : ¬ k < k := Nat.lt_irrefl k
        simp only [ite_eq_left hlt1, ite_eq_right hlt2, Nat.add_zero, ↓reduceIte, Int.zero_add]
        have hshift : sumRange m' (fun t => if k + 1 + t = k then 0 else Int.ofNat (R k (k + 1 + t)).natAbs) =
            sumRange m' (fun t => if k + (t + 1) = k then 0 else Int.ofNat (R k (k + (t + 1))).natAbs) :=
          sumRange_congr (fun t _ => congrArg (fun x => if x = k then (0 : Int) else Int.ofNat (R k x).natAbs) (by omega))
        rw [hshift]
      · have hbf : (k == i) = false := beq_false_of_ne hki
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1) diag (off + Int.ofNat (R i k).natAbs) (by omega)]
        have hiff : (i < k + 1) ↔ (i < k) := by omega
        have hite : (if i < k + 1 then diag else R i i) = (if i < k then diag else R i i) := by
          by_cases h : i < k
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
        rw [hite]
        have h0 : (if k + 0 = i then (0 : Int) else Int.ofNat (R i (k + 0)).natAbs) = Int.ofNat (R i k).natAbs := by
          simp [hki]
        rw [h0]
        have hshift : sumRange m' (fun t => if k + 1 + t = i then 0 else Int.ofNat (R i (k + 1 + t)).natAbs) =
            sumRange m' (fun t => if k + (t + 1) = i then 0 else Int.ofNat (R i (k + (t + 1))).natAbs) :=
          sumRange_congr (fun t _ => congrArg (fun x => if x = i then (0 : Int) else Int.ofNat (R i x).natAbs) (by omega))
        rw [hshift]; omega
  have h0 := hgo 0 0 0 (by omega)
  simp only [List.drop_zero, Nat.not_lt_zero, ↓reduceIte, Int.zero_add, Nat.sub_zero, Nat.zero_add] at h0
  rw [h0]; rfl

theorem quadN_nonneg (d : Nat) (hd : d < 4) (x : Nat → Int) :
    0 ≤ sumRange 16 (fun i => sumRange 16 (fun j => x i * x j * nEntry d i j)) := by
  let G (i j : Nat) : Int := sumRange 16 (fun k => lEntry d i k * lEntry d j k)
  let R (i j : Nat) : Int := nEntry d i j - G i j
  have hsplit :
      sumRange 16 (fun i => sumRange 16 (fun j => x i * x j * nEntry d i j)) =
      sumRange 16 (fun i => sumRange 16 (fun j => x i * x j * G i j)) +
      sumRange 16 (fun i => sumRange 16 (fun j => x i * x j * R i j)) := by
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun i _ => ?_)
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun j _ => ?_)
    dsimp only [R]; grind
  rw [hsplit]
  have hG : 0 ≤ sumRange 16 (fun i => sumRange 16 (fun j => x i * x j * G i j)) :=
    quad_gram_nonneg 16 16 (lEntry d) x
  have hR : 0 ≤ sumRange 16 (fun i => sumRange 16 (fun j => x i * x j * R i j)) := by
    refine quad_diagDom_nonneg 16 R ?_ ?_ x
    · intro i j hi hj
      dsimp only [R, G]
      rw [nBlock_sym d i j hd hi hj]
      congr 1
      exact sumRange_congr (fun k _ => Int.mul_comm _ _)
    · intro i hi
      have hchk : nDiagDomCheck d = true := by
        match d with
        | 0 => exact nDiagDomCheck0_true
        | 1 => exact nDiagDomCheck1_true
        | 2 => exact nDiagDomCheck2_true
        | 3 => exact nDiagDomCheck3_true
        | _ + 4 => omega
      have hge : 0 ≤ nRowMargin d i := of_decide_eq_true (checkAllNat_spec hchk i hi)
      rw [nRowMargin_eq d i hd hi] at hge
      dsimp only [R, G] at *; omega
  omega

/-- Exact Parseval entry expansion on ALL `(o1, t1, o2, t2)` in `{0..7} x {0..8}`! -/
theorem parseval_entry_eq (o1 o2 t1 t2 : Nat) (ho1 : o1 < 8) (ho2 : o2 < 8) (ht1 : t1 < 9) (ht2 : t2 < 9) :
    36 * qConv o1 o2 (f3Sub2 t1 t2) =
    4 * m0Entry o1 o2 +
    3 * sumRange 4 (fun d =>
      f3Cos d t1 * f3Cos d t2 * nEntry d o1 o2 +
      f3Cos d t1 * f3Sin d t2 * nEntry d o1 (8 + o2) +
      f3Sin d t1 * f3Cos d t2 * nEntry d (8 + o1) o2 +
      f3Sin d t1 * f3Sin d t2 * nEntry d (8 + o1) (8 + o2)) := by
  have hdt : f3Sub2 t1 t2 < 9 := by
    unfold f3Sub2; dsimp only
    have hy : (t1 / 3 + 3 - t2 / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hz : (t1 % 3 + 3 - t2 % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  have hp : 36 * qConv o1 o2 (f3Sub2 t1 t2) =
      4 * m0Entry o1 o2 +
      6 * (f3Cos 0 (f3Sub2 t1 t2) * nEntry 0 o1 o2 + f3Sin 0 (f3Sub2 t1 t2) * nEntry 0 (8 + o1) o2) +
      6 * (f3Cos 1 (f3Sub2 t1 t2) * nEntry 1 o1 o2 + f3Sin 1 (f3Sub2 t1 t2) * nEntry 1 (8 + o1) o2) +
      6 * (f3Cos 2 (f3Sub2 t1 t2) * nEntry 2 o1 o2 + f3Sin 2 (f3Sub2 t1 t2) * nEntry 2 (8 + o1) o2) +
      6 * (f3Cos 3 (f3Sub2 t1 t2) * nEntry 3 o1 o2 + f3Sin 3 (f3Sub2 t1 t2) * nEntry 3 (8 + o1) o2) :=
    of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec parsevalConvCheck_true o1 ho1) o2 ho2) (f3Sub2 t1 t2) hdt)
  have hterm : ∀ d, d < 4 →
      f3Cos d t1 * f3Cos d t2 * nEntry d o1 o2 +
      f3Cos d t1 * f3Sin d t2 * nEntry d o1 (8 + o2) +
      f3Sin d t1 * f3Cos d t2 * nEntry d (8 + o1) o2 +
      f3Sin d t1 * f3Sin d t2 * nEntry d (8 + o1) (8 + o2) =
      2 * (f3Cos d (f3Sub2 t1 t2) * nEntry d o1 o2 + f3Sin d (f3Sub2 t1 t2) * nEntry d (8 + o1) o2) := by
    intro d hd
    have ht := Bool.and_eq_true _ _ |>.mp (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec f3TrigCheck_true d hd) t1 ht1) t2 ht2)
    have hcos : f3Cos d t1 * f3Cos d t2 + 3 * f3Sin d t1 * f3Sin d t2 = 2 * f3Cos d (f3Sub2 t1 t2) :=
      of_decide_eq_true ht.1
    have hsin : f3Sin d t1 * f3Cos d t2 - f3Cos d t1 * f3Sin d t2 = 2 * f3Sin d (f3Sub2 t1 t2) :=
      of_decide_eq_true ht.2
    have hh := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec nHermCheck_true d hd) o1 ho1) o2 ho2
    have hh1 := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hh).1).1
    have hS : nEntry d (8 + o1) (8 + o2) = 3 * nEntry d o1 o2 := of_decide_eq_true hh1.1
    have hB : nEntry d (8 + o1) o2 = -nEntry d o1 (8 + o2) := of_decide_eq_true hh1.2
    rw [hS]
    have hB' : nEntry d o1 (8 + o2) = -nEntry d (8 + o1) o2 := by omega
    rw [hB']
    grind
  rw [hp]
  have hsum4 : sumRange 4 (fun d =>
      f3Cos d t1 * f3Cos d t2 * nEntry d o1 o2 +
      f3Cos d t1 * f3Sin d t2 * nEntry d o1 (8 + o2) +
      f3Sin d t1 * f3Cos d t2 * nEntry d (8 + o1) o2 +
      f3Sin d t1 * f3Sin d t2 * nEntry d (8 + o1) (8 + o2)) =
      sumRange 4 (fun d => 2 * (f3Cos d (f3Sub2 t1 t2) * nEntry d o1 o2 + f3Sin d (f3Sub2 t1 t2) * nEntry d (8 + o1) o2)) :=
    sumRange_congr hterm
  rw [hsum4]
  simp only [sumRange]; grind

def quadQP72 (u : Nat → Nat → Int) : Int :=
  sumRange 8 (fun o1 => sumRange 9 (fun t1 =>
    sumRange 8 (fun o2 => sumRange 9 (fun t2 =>
      u o1 t1 * u o2 t2 * qConv o1 o2 (f3Sub2 t1 t2)))))

theorem quadQP72_nonneg (u : Nat → Nat → Int) : 0 ≤ quadQP72 u := by
  refine nonneg_of_pos_mul_nonneg (c := 36) (by decide) ?_
  let u0 (o : Nat) : Int := sumRange 9 (fun t => u o t)
  let ud (d i : Nat) : Int :=
    if i < 8 then sumRange 9 (fun t => u i t * f3Cos d t)
    else sumRange 9 (fun t => u (i - 8) t * f3Sin d t)
  have hId :
      36 * quadQP72 u =
      4 * sumRange 8 (fun o1 => sumRange 8 (fun o2 => u0 o1 * u0 o2 * m0Entry o1 o2)) +
      3 * sumRange 4 (fun d => sumRange 16 (fun i => sumRange 16 (fun j => ud d i * ud d j * nEntry d i j))) := by
    -- Helper: split sumRange 16 into 0..7 and 8..15
    have hsplit16 : ∀ (f : Nat → Int), sumRange 16 f = sumRange 8 f + sumRange 8 (fun k => f (8 + k)) := by
      intro f
      have h : ∀ m, sumRange (8 + m) f = sumRange 8 f + sumRange m (fun k => f (8 + k)) := by
        intro m; induction m with
        | zero => simp [sumRange]
        | succ m' ih => rw [← Nat.add_assoc, sumRange_succ, ih, Int.add_assoc]; rfl
      exact h 8
    -- Simplify RHS term 1: 4 * quadM0 u0
    have hM0 : sumRange 8 (fun o1 => sumRange 8 (fun o2 => u0 o1 * u0 o2 * m0Entry o1 o2)) =
        sumRange 8 (fun o1 => sumRange 9 (fun t1 => sumRange 8 (fun o2 => sumRange 9 (fun t2 =>
          u o1 t1 * u o2 t2 * m0Entry o1 o2)))) := by
      refine sumRange_congr (fun o1 _ => ?_)
      rw [sumRange_swap]
      refine sumRange_congr (fun o2 _ => ?_)
      dsimp only [u0]
      have h1 : ∀ t1, sumRange 9 (fun t2 => u o1 t1 * u o2 t2 * m0Entry o1 o2) =
          u o1 t1 * (sumRange 9 (fun t2 => u o2 t2) * m0Entry o1 o2) := by
        intro t1
        have h : ∀ t2, u o1 t1 * u o2 t2 * m0Entry o1 o2 = (u o1 t1 * m0Entry o1 o2) * u o2 t2 := by intro t2; grind
        rw [sumRange_congr (fun t2 _ => h t2), sumRange_mul_left]; grind
      rw [sumRange_congr (fun t1 _ => h1 t1), Int.mul_assoc, ← sumRange_mul_right]
    -- Simplify RHS term 2: for each d, expand 16x16 into 4 blocks of 8x8!
    have hNd : ∀ d, sumRange 16 (fun i => sumRange 16 (fun j => ud d i * ud d j * nEntry d i j)) =
        sumRange 8 (fun o1 => sumRange 9 (fun t1 => sumRange 8 (fun o2 => sumRange 9 (fun t2 =>
          u o1 t1 * u o2 t2 *
          (f3Cos d t1 * f3Cos d t2 * nEntry d o1 o2 +
           f3Cos d t1 * f3Sin d t2 * nEntry d o1 (8 + o2) +
           f3Sin d t1 * f3Cos d t2 * nEntry d (8 + o1) o2 +
           f3Sin d t1 * f3Sin d t2 * nEntry d (8 + o1) (8 + o2)))))) := by
      intro d
      rw [hsplit16]
      have hsub1 : ∀ i, sumRange 16 (fun j => ud d i * ud d j * nEntry d i j) =
          sumRange 8 (fun o2 => ud d i * ud d o2 * nEntry d i o2 + ud d i * ud d (8 + o2) * nEntry d i (8 + o2)) := by
        intro i; rw [hsplit16, ← sumRange_add_fn]
      rw [sumRange_congr (fun i _ => hsub1 i), sumRange_congr (fun i _ => hsub1 (8 + i)), ← sumRange_add_fn]
      refine sumRange_congr (fun o1 ho1 => ?_)
      rw [← sumRange_add_fn, sumRange_swap]
      refine sumRange_congr (fun o2 ho2 => ?_)
      have hud1 : ud d o1 = sumRange 9 (fun t => u o1 t * f3Cos d t) := by dsimp only [ud]; rw [ite_eq_left ho1]
      have hud2 : ud d o2 = sumRange 9 (fun t => u o2 t * f3Cos d t) := by dsimp only [ud]; rw [ite_eq_left ho2]
      have hud3 : ud d (8 + o1) = sumRange 9 (fun t => u o1 t * f3Sin d t) := by
        dsimp only [ud]; rw [ite_eq_right (by omega)]; simp only [Nat.add_sub_cancel_left]
      have hud4 : ud d (8 + o2) = sumRange 9 (fun t => u o2 t * f3Sin d t) := by
        dsimp only [ud]; rw [ite_eq_right (by omega)]; simp only [Nat.add_sub_cancel_left]
      rw [hud1, hud2, hud3, hud4]
      have hpair : ∀ (A B : Nat → Int) (c : Int),
          sumRange 9 A * sumRange 9 B * c =
          sumRange 9 (fun t1 => sumRange 9 (fun t2 => A t1 * B t2 * c)) := by
        intro A B c
        have h1 : ∀ t1, sumRange 9 (fun t2 => A t1 * B t2 * c) = A t1 * (sumRange 9 B * c) := by
          intro t1
          have h : ∀ t2, A t1 * B t2 * c = (A t1 * c) * B t2 := by intro t2; grind
          rw [sumRange_congr (fun t2 _ => h t2), sumRange_mul_left]; grind
        rw [sumRange_congr (fun t1 _ => h1 t1), Int.mul_assoc, ← sumRange_mul_right]
      rw [hpair _ _ (nEntry d o1 o2), hpair _ _ (nEntry d o1 (8 + o2)),
          hpair _ _ (nEntry d (8 + o1) o2), hpair _ _ (nEntry d (8 + o1) (8 + o2))]
      rw [← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]
      refine sumRange_congr (fun t1 _ => ?_)
      rw [← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]
      refine sumRange_congr (fun t2 _ => ?_)
      grind
    rw [hM0, sumRange_congr (fun d _ => hNd d)]
    -- Push 4, 3, and sumRange 4 inside the 4 nested loops cleanly!
    unfold quadQP72
    rw [sumRange_swap 4 8]
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fn]
    refine sumRange_congr (fun o1 ho1 => ?_)
    rw [sumRange_swap 4 9]
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fn]
    refine sumRange_congr (fun t1 ht1 => ?_)
    rw [sumRange_swap 4 8]
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fn]
    refine sumRange_congr (fun o2 ho2 => ?_)
    rw [sumRange_swap 4 9]
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fn]
    refine sumRange_congr (fun t2 ht2 => ?_)
    have hmul : 36 * (u o1 t1 * u o2 t2 * qConv o1 o2 (f3Sub2 t1 t2)) =
        u o1 t1 * u o2 t2 * (36 * qConv o1 o2 (f3Sub2 t1 t2)) := by grind
    rw [hmul, parseval_entry_eq o1 o2 t1 t2 ho1 ho2 ht1 ht2]
    rw [Int.mul_add]
    have hm1 : 4 * (u o1 t1 * u o2 t2 * m0Entry o1 o2) = u o1 t1 * u o2 t2 * (4 * m0Entry o1 o2) := by grind
    rw [hm1]; congr 1
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left]
    refine sumRange_congr (fun d _ => ?_)
    grind
  rw [hId]
  have h1 := quadM0_nonneg u0
  have h2 : 0 ≤ sumRange 4 (fun d => sumRange 16 (fun i => sumRange 16 (fun j => ud d i * ud d j * nEntry d i j))) :=
    sumRange_nonneg (fun d hd => quadN_nonneg d hd (ud d))
  omega

end Lasserre3CapSetPG3Blocks
