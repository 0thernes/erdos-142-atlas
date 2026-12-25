/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-8 Sovereign Crowns — Exact-Rational Fourier & L¹ Helpers (`Wave8Crowns/FourierHelpers.lean`):
Exact `QRat` absolute value, positive part, zero-square-root `L¹` concentration lemma,
unit-circle Bohr character alignment `Re(χ(x)) ≥ 3/4` for `distMod P x ≤ P / 64`, and
exact real-weighted `gSum` triangle inequality — ZERO Mathlib, ZERO `Real`, ZERO `Complex`.
-/
import Wave8Crowns.RationalDFT
import Wave8Crowns.BohrSets

namespace Wave8Crowns.FourierHelpers

open Wave8Crowns
open Wave8Crowns.RationalFourier
open Wave8Crowns.RationalDFT
open Wave8Crowns.BohrSets

/-! ### Section 1: Exact `QRat` Absolute Value, Positive Part & `L¹` Concentration -/

def qAbs (q : QRat) : QRat := if 0 ≤ q.num then q else -q
def qPos (q : QRat) : QRat := if 0 ≤ q.num then q else QRat.zero
def ofReal (g : Nat → QRat) : Nat → GaussRat := fun x => ⟨g x, QRat.zero⟩

theorem qAbs_nonneg (q : QRat) : QRat.zero ≤ qAbs q := by
  unfold qAbs QRat.zero
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; change (0 : Int) * (q.den : Int) ≤ q.num * 1; omega
  · simp only [h, ite_false]; change (0 : Int) * (q.den : Int) ≤ (-q.num) * 1; omega

theorem le_qAbs (q : QRat) : q ≤ qAbs q := by
  unfold qAbs
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; exact QRat.le_refl q
  · simp only [h, ite_false]; change q.num * (q.den : Int) ≤ (-q.num) * (q.den : Int)
    have hd := QRat.den_int_pos q
    have : q.num ≤ -q.num := by omega
    exact Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hd)

theorem neg_le_qAbs (q : QRat) : -q ≤ qAbs q := by
  unfold qAbs
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; change (-q.num) * (q.den : Int) ≤ q.num * (q.den : Int)
    have hd := QRat.den_int_pos q
    have : -q.num ≤ q.num := by omega
    exact Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hd)
  · simp only [h, ite_false]; exact QRat.le_refl (-q)

theorem qAbs_le_iff {q B : QRat} : qAbs q ≤ B ↔ -B ≤ q ∧ q ≤ B := by
  unfold qAbs
  have hqd := QRat.den_int_pos q
  have hBd := QRat.den_int_pos B
  constructor
  · intro h
    by_cases hn : 0 ≤ q.num
    · simp only [hn, ite_true] at h
      refine ⟨?_, h⟩
      change q.num * (B.den : Int) ≤ B.num * (q.den : Int) at h
      change (-B.num) * (q.den : Int) ≤ q.num * (B.den : Int)
      have h0 : (0 : Int) ≤ q.num * (B.den : Int) := Int.mul_nonneg hn (Int.le_of_lt hBd)
      grind
    · simp only [hn, ite_false] at h
      change (-q.num) * (B.den : Int) ≤ B.num * (q.den : Int) at h
      constructor
      · change (-B.num) * (q.den : Int) ≤ q.num * (B.den : Int); grind
      · change q.num * (B.den : Int) ≤ B.num * (q.den : Int)
        have h0 : q.num * (B.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hBd)
        grind
  · rintro ⟨h1, h2⟩
    by_cases hn : 0 ≤ q.num
    · simp only [hn, ite_true]; exact h2
    · simp only [hn, ite_false]
      change (-B.num) * (q.den : Int) ≤ q.num * (B.den : Int) at h1
      change (-q.num) * (B.den : Int) ≤ B.num * (q.den : Int); grind

theorem qrat_le_antisymm_eqv {a b : QRat} (h1 : a ≤ b) (h2 : b ≤ a) : a ≈q b := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (a.den : Int) ≤ a.num * (b.den : Int) at h2
  unfold QRat.eqv; omega

theorem qrat_lt_of_not_le {a b : QRat} (h : ¬ a ≤ b) : b < a := by
  change ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) at h
  change b.num * (a.den : Int) < a.num * (b.den : Int); omega

theorem qAbs_eqv_congr {a b : QRat} (h : a ≈q b) : qAbs a ≈q qAbs b := by
  have h1 : qAbs a ≤ qAbs b := qAbs_le_iff.mpr
    ⟨QRat.le_of_eqv_right (qAbs_le_iff.mp (QRat.le_refl (qAbs b))).1 (QRat.eqv_symm h),
     QRat.le_of_eqv_left h (le_qAbs b)⟩
  have h2 : qAbs b ≤ qAbs a := qAbs_le_iff.mpr
    ⟨QRat.le_of_eqv_right (qAbs_le_iff.mp (QRat.le_refl (qAbs a))).1 h,
     QRat.le_of_eqv_left (QRat.eqv_symm h) (le_qAbs a)⟩
  exact qrat_le_antisymm_eqv h1 h2

theorem qAbs_mul_eqv (a b : QRat) : qAbs (a * b) ≈q qAbs a * qAbs b := by
  unfold qAbs
  by_cases ha : 0 ≤ a.num <;> by_cases hb : 0 ≤ b.num
  · have hab : 0 ≤ (a * b).num := Int.mul_nonneg ha hb
    simp only [ha, hb, hab, ite_true]; exact QRat.eqv_refl _
  · simp only [ha, hb, ite_true, ite_false]
    by_cases ha0 : a.num = 0
    · have hab0 : (a * b).num = 0 := by change a.num * b.num = 0; rw [ha0, Int.zero_mul]
      have hab : 0 ≤ (a * b).num := by omega
      simp only [hab, ite_true]; unfold QRat.eqv
      change (a.num * b.num) * ((a.den * b.den : Nat) : Int) = (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int)
      rw [ha0]; grind
    · have hab : ¬ (0 ≤ (a * b).num) := by
        change ¬ (0 ≤ a.num * b.num)
        have : a.num * (-b.num) > 0 := Int.mul_pos (by omega) (by omega)
        grind
      simp only [hab, ite_false]; unfold QRat.eqv
      change (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int) = (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int)
      grind
  · simp only [ha, hb, ite_true, ite_false]
    by_cases hb0 : b.num = 0
    · have hab0 : (a * b).num = 0 := by change a.num * b.num = 0; rw [hb0, Int.mul_zero]
      have hab : 0 ≤ (a * b).num := by omega
      simp only [hab, ite_true]; unfold QRat.eqv
      change (a.num * b.num) * ((a.den * b.den : Nat) : Int) = ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int)
      rw [hb0]; grind
    · have hab : ¬ (0 ≤ (a * b).num) := by
        change ¬ (0 ≤ a.num * b.num)
        have : (-a.num) * b.num > 0 := Int.mul_pos (by omega) (by omega)
        grind
      simp only [hab, ite_false]; unfold QRat.eqv
      change (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int) = ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int)
      grind
  · have hab : 0 ≤ (a * b).num := by
      change 0 ≤ a.num * b.num
      have : (-a.num) * (-b.num) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      grind
    simp only [ha, hb, hab, ite_true, ite_false]; unfold QRat.eqv
    change (a.num * b.num) * ((a.den * b.den : Nat) : Int) = ((-a.num) * (-b.num)) * ((a.den * b.den : Nat) : Int)
    grind

theorem qAbs_add_le (a b : QRat) : qAbs (a + b) ≤ qAbs a + qAbs b := by
  apply qAbs_le_iff.mpr
  constructor
  · have h1 := (qAbs_le_iff.mp (QRat.le_refl (qAbs a))).1
    have h2 := (qAbs_le_iff.mp (QRat.le_refl (qAbs b))).1
    have hsum := QRat.add_le_add h1 h2
    have heq : -(qAbs a + qAbs b) ≈q (-qAbs a) + (-qAbs b) := by
      unfold QRat.eqv; let u := qAbs a; let v := qAbs b
      change (-(u.num * (v.den : Int) + v.num * (u.den : Int))) * ((u.den * v.den : Nat) : Int) =
        ((-u.num) * (v.den : Int) + (-v.num) * (u.den : Int)) * ((u.den * v.den : Nat) : Int)
      grind
    exact QRat.le_of_eqv_left heq hsum
  · exact QRat.add_le_add (le_qAbs a) (le_qAbs b)

theorem qAbs_sq_eqv (q : QRat) : qAbs q * qAbs q ≈q q * q := by
  unfold qAbs
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; exact QRat.eqv_refl _
  · simp only [h, ite_false]; unfold QRat.eqv
    change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) =
      (q.num * q.num) * ((q.den * q.den : Nat) : Int)
    grind

theorem qAbs_add_self_eq_two_qPos (q : QRat) : qAbs q + q ≈q QRat.ofInt 2 * qPos q := by
  unfold qAbs qPos QRat.ofInt QRat.zero
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; unfold QRat.eqv
    change (q.num * (q.den : Int) + q.num * (q.den : Int)) * ((1 * q.den : Nat) : Int) =
      (2 * q.num) * ((q.den * q.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  · simp only [h, ite_false]; unfold QRat.eqv
    change ((-q.num) * (q.den : Int) + q.num * (q.den : Int)) * ((1 * 1 : Nat) : Int) =
      (2 * 0) * ((q.den * q.den : Nat) : Int)
    grind

theorem qPos_nonneg (q : QRat) : QRat.zero ≤ qPos q := by
  unfold qPos QRat.zero
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; change (0 : Int) * (q.den : Int) ≤ q.num * 1; omega
  · simp only [h, ite_false]; exact QRat.le_refl _

theorem qPos_le_of_le {q U : QRat} (hU : QRat.zero ≤ U) (hq : q ≤ U) : qPos q ≤ U := by
  unfold qPos
  by_cases h : 0 ≤ q.num
  · simp only [h, ite_true]; exact hq
  · simp only [h, ite_false]; exact hU

theorem qrat_le_of_sq_le {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b)
    (hsq : a * a ≤ b * b) : a ≤ b := by
  change (0 : Int) * (a.den : Int) ≤ a.num * 1 at ha
  change (0 : Int) * (b.den : Int) ≤ b.num * 1 at hb
  change (a.num * a.num) * ((b.den * b.den : Nat) : Int) ≤ (b.num * b.num) * ((a.den * a.den : Nat) : Int) at hsq
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  simp only [Int.natCast_mul] at hsq
  have had := QRat.den_int_pos a; have hbd := QRat.den_int_pos b
  apply Classical.byContradiction; intro hgt
  have h1 : b.num * (a.den : Int) < a.num * (b.den : Int) := by omega
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt had)
  have h3 : (b.num * (a.den : Int)) * (b.num * (a.den : Int)) < (a.num * (b.den : Int)) * (a.num * (b.den : Int)) := by
    have ha1 := Int.mul_lt_mul_of_pos_right h1 (by omega : 0 < a.num * (b.den : Int))
    have ha2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1) h2
    omega
  grind

/-- **One-line `L¹` concentration lemma (`rSum_l1_concentration`):**
    If `v x ≤ U` (`0 ≤ U`) for all `x ∈ l` and `rSum l v + E ≥ 0`, then
    `rSum l (qAbs ∘ v) ≤ 2 * |l| * U + E`. -/
theorem rSum_l1_concentration {α : Type} (l : List α) (v : α → QRat) {U E : QRat}
    (hU : QRat.zero ≤ U) (hv : ∀ x ∈ l, v x ≤ U) (havg : QRat.zero ≤ rSum l v + E) :
    rSum l (fun x => qAbs (v x)) ≤ QRat.ofNat (2 * l.length) * U + E := by
  have hrel : rSum l (fun x => qAbs (v x)) + rSum l v ≈q QRat.ofInt 2 * rSum l (fun x => qPos (v x)) := by
    have s1 := QRat.eqv_symm (rSum_add l (fun x => qAbs (v x)) v)
    have s2 := rSum_eqv_congr l fun x _ => qAbs_add_self_eq_two_qPos (v x)
    have s3 := rSum_mul_left l (QRat.ofInt 2) (fun x => qPos (v x))
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
  have hpos_ub : rSum l (fun x => qPos (v x)) ≤ QRat.ofNat l.length * U :=
    rSum_le_of_le_const l (fun x hx => qPos_le_of_le hU (hv x hx))
  have h2pos := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hpos_ub
  have hcomb : rSum l (fun x => qAbs (v x)) + (rSum l v + E) ≤
      QRat.ofInt 2 * (QRat.ofNat l.length * U) + E := by
    have h1 := QRat.le_of_eqv_left hrel h2pos
    have h2 := QRat.add_le_add h1 (QRat.le_refl E)
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _)) h2
  have hdrop : rSum l (fun x => qAbs (v x)) ≤ rSum l (fun x => qAbs (v x)) + (rSum l v + E) :=
    QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) havg)
  have hre : QRat.ofInt 2 * (QRat.ofNat l.length * U) + E ≈q QRat.ofNat (2 * l.length) * U + E := by
    apply QRat.eqv_add_congr _ (QRat.eqv_refl E)
    unfold QRat.eqv QRat.ofInt QRat.ofNat
    change (2 * ((l.length : Int) * U.num)) * ((1 * U.den : Nat) : Int) =
      (((2 * l.length : Nat) : Int) * U.num) * ((1 * (1 * U.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right (QRat.le_trans hdrop hcomb) hre

theorem rSum_qAbs_ge_qAbs_rSum {α : Type} (l : List α) (f : α → QRat) :
    qAbs (rSum l f) ≤ rSum l (fun x => qAbs (f x)) := by
  induction l with
  | nil => simp [rSum, qAbs, QRat.zero]; exact QRat.le_refl _
  | cons a as ih =>
    simp only [rSum]
    exact QRat.le_trans (qAbs_add_le (f a) (rSum as f)) (QRat.add_le_add (QRat.le_refl _) ih)

/-! ### Section 2: Unit-Circle Character Alignment `Re(χ(γ y)) ≥ 3/4` & Real-Weighted `gSum` Bound -/

/-- Exact identity for unit-norm `z ∈ ℚ(i)`: `|z - 1|² = 2 * (1 - Re(z))`. -/
theorem unit_normSq_sub_one_eqv {z : GaussRat} (hz : z.normSq ≈q QRat.one) :
    (z - GaussRat.one).normSq ≈q QRat.ofInt 2 * (QRat.one - z.re) := by
  have h1 : (z - GaussRat.one).normSq ≈q z.normSq + QRat.one - QRat.ofInt 2 * z.re := by
    unfold GaussRat.normSq GaussRat.one QRat.one QRat.ofInt QRat.eqv
    let a := z.re; let b := z.im
    change (((a.num * 1 - 1 * (a.den : Int)) * (a.num * 1 - 1 * (a.den : Int))) * (((b.den * 1) * (b.den * 1) : Nat) : Int) +
        ((b.num * 1 - 0 * (b.den : Int)) * (b.num * 1 - 0 * (b.den : Int))) * (((a.den * 1) * (a.den * 1) : Nat) : Int)) *
        ((((a.den * a.den) * (b.den * b.den) * 1) * (1 * a.den) : Nat) : Int) =
      ((((a.num * a.num) * ((b.den * b.den : Nat) : Int) + (b.num * b.num) * ((a.den * a.den : Nat) : Int)) * 1 +
        1 * (((a.den * a.den) * (b.den * b.den) : Nat) : Int)) * ((1 * a.den : Nat) : Int) -
        (2 * a.num) * ((((a.den * a.den) * (b.den * b.den)) * 1 : Nat) : Int)) *
        ((((a.den * 1) * (a.den * 1)) * ((b.den * 1) * (b.den * 1)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have h2 : z.normSq + QRat.one - QRat.ofInt 2 * z.re ≈q QRat.one + QRat.one - QRat.ofInt 2 * z.re :=
    QRat.eqv_sub_congr (QRat.eqv_add_congr hz (QRat.eqv_refl _)) (QRat.eqv_refl _)
  have h3 : QRat.one + QRat.one - QRat.ofInt 2 * z.re ≈q QRat.ofInt 2 * (QRat.one - z.re) := by
    unfold QRat.eqv QRat.one QRat.ofInt; let a := z.re
    change ((1 * 1 + 1 * 1) * ((1 * a.den : Nat) : Int) - (2 * a.num) * ((1 * 1 : Nat) : Int)) * ((1 * (1 * a.den) : Nat) : Int) =
      (2 * (1 * (a.den : Int) - a.num * 1)) * (((1 * 1) * (1 * a.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)

/-- Exact telescopic power bound: for unit-norm `ω`, `|ω^k - 1|² ≤ k² * |ω - 1|²`. -/
theorem unit_pow_sub_one_normSq_le {ω : GaussRat} (hω : ω.normSq ≈q QRat.one) (k : Nat) :
    (ω.pow k - GaussRat.one).normSq ≤ QRat.ofNat (k * k) * (ω - GaussRat.one).normSq := by
  have htel : gSum (List.range k) (fun j => ω.pow j * (ω - GaussRat.one)) ≈g ω.pow k - GaussRat.one := by
    induction k with
    | zero =>
      simp only [List.range_zero, gSum, GaussRat.pow]
      exact GaussRat.eqv_symm (GaussRat.sub_self_eqv _)
    | succ m ih =>
      have hs := gSum_range_succ m (fun j => ω.pow j * (ω - GaussRat.one))
      have h1 := GaussRat.eqv_add_congr ih (GaussRat.eqv_refl (ω.pow m * (ω - GaussRat.one)))
      have h2 : (ω.pow m - GaussRat.one) + ω.pow m * (ω - GaussRat.one) ≈g ω.pow (m + 1) - GaussRat.one := by
        have hmul := GaussRat.mul_sub_eqv (ω.pow m) ω GaussRat.one
        have hm1 : ω.pow m * ω ≈g ω.pow (m + 1) := by
          simp only [GaussRat.pow]; exact GaussRat.mul_comm_eqv _ _
        have hm2 : ω.pow m * GaussRat.one ≈g ω.pow m := GaussRat.mul_one_eqv _
        have hsub := GaussRat.eqv_trans hmul (GaussRat.eqv_sub_congr hm1 hm2)
        have hstep := GaussRat.eqv_add_congr (GaussRat.eqv_refl (ω.pow m - GaussRat.one)) hsub
        have hcan : (ω.pow m - GaussRat.one) + (ω.pow (m + 1) - ω.pow m) ≈g ω.pow (m + 1) - GaussRat.one := by
          have hq : ∀ a b c : QRat, (a - b) + (c - a) ≈q c - b := by
            intro a b c; unfold QRat.eqv
            change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den * a.den : Nat) : Int) +
                (c.num * (a.den : Int) - a.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((c.den * b.den : Nat) : Int) =
              (c.num * (b.den : Int) - b.num * (c.den : Int)) * (((a.den * b.den) * (c.den * a.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact ⟨hq _ _ _, hq _ _ _⟩
        exact GaussRat.eqv_trans hstep hcan
      exact GaussRat.eqv_trans hs (GaussRat.eqv_trans h1 h2)
  have hcs := normSq_gSum_le_rSum (List.range k) (fun j => ω.pow j * (ω - GaussRat.one))
  rw [List.length_range] at hcs
  have hterm : ∀ j ∈ List.range k, (ω.pow j * (ω - GaussRat.one)).normSq ≤ (ω - GaussRat.one).normSq := by
    intro j _
    have hm := normSq_mul (ω.pow j) (ω - GaussRat.one)
    have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (normSq_pow_eq_one hω j) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
    exact QRat.le_of_eqv_left h1 (QRat.le_refl _)
  have hsum := rSum_le_of_le_const (List.range k) hterm
  rw [List.length_range] at hsum
  have hcomb := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg k) hsum)
  have hre : QRat.ofNat k * (QRat.ofNat k * (ω - GaussRat.one).normSq) ≈q
      QRat.ofNat (k * k) * (ω - GaussRat.one).normSq := by
    unfold QRat.eqv QRat.ofNat; let W := (ω - GaussRat.one).normSq
    change ((k : Int) * ((k : Int) * W.num)) * ((1 * W.den : Nat) : Int) =
      (((k * k : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_left (QRat.eqv_symm (GaussRat.normSq_eqv_congr htel)) (QRat.le_of_eqv_right hcomb hre)

/-- **Bohr Character Alignment (`χ_re_ge_three_quarters`):**
    For `P ≥ 128`, `E ≥ 4`, `R : RatRootOfUnity P E`, and `x` with `distMod P x ≤ P / 64`:
    `3 / 4 ≤ (χ R.ω P x).re`! -/
theorem χ_re_ge_three_quarters {P E : Nat} (hP : 128 ≤ P) (hE : 4 ≤ E)
    (R : RatRootOfUnity P E) {x : Nat} (hdist : distMod P x ≤ P / 64) :
    QRat.mkPos 3 4 (by decide) ≤ (χ R.ω P x).re := by
  have hstep := R.step_upper hP
  have hpow_bd : ∀ k : Nat, k ≤ P / 64 → (R.ω.pow k - GaussRat.one).normSq ≤ QRat.mkPos 1 16 (by decide) := by
    intro k hk
    have h1 := unit_pow_sub_one_normSq_le R.unit k
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) h1
    have h2 : QRat.ofNat (P * P) * (QRat.ofNat (k * k) * (R.ω - GaussRat.one).normSq) ≈q
        QRat.ofNat (k * k) * (QRat.ofNat (P * P) * (R.ω - GaussRat.one).normSq) := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω - GaussRat.one).normSq
      change (((P * P : Nat) : Int) * (((k * k : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
        (((k * k : Nat) : Int) * (((P * P : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h3 := QRat.le_trans (QRat.le_of_eqv_right hmul h2)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (k * k)) hstep)
    let W := (R.ω.pow k - GaussRat.one).normSq
    change (((P * P : Nat) : Int) * W.num) * ((1 * 1 : Nat) : Int) ≤
      (((k * k : Nat) : Int) * 256) * ((1 * W.den : Nat) : Int) at h3
    change W.num * 16 ≤ 1 * (W.den : Int)
    have hkk : 16 * (k * k * 256) ≤ P * P := by
      have h64 : 64 * k ≤ P := by omega
      have hsq : (64 * k) * (64 * k) ≤ P * P := Nat.mul_le_mul h64 h64
      grind
    simp only [Int.natCast_mul, Int.natCast_one] at h3
    have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    have hWd := QRat.den_int_pos W
    have h4 : ((P : Int) * (P : Int)) * (W.num * 16) ≤ ((P : Int) * (P : Int)) * (W.den : Int) := by
      have ha : ((16 * (k * k * 256) : Nat) : Int) ≤ ((P * P : Nat) : Int) := Int.ofNat_le.mpr hkk
      simp only [Int.natCast_mul] at ha
      have hb := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hWd)
      grind
    have h5 := Int.le_of_mul_le_mul_left h4 hP2_pos
    omega
  have hnorm_le_quarter : (χ R.ω P x - GaussRat.one).normSq ≤ QRat.mkPos 1 4 (by decide) := by
    unfold χ
    unfold distMod at hdist
    have hxlt : x % P < P := Nat.mod_lt x (by omega)
    by_cases hle : x % P ≤ P - x % P
    · have hk : x % P ≤ P / 64 := by omega
      exact QRat.le_trans (hpow_bd (x % P) hk) (by decide)
    · let k := P - x % P
      have hk : k ≤ P / 64 := by omega
      have hsum : x % P + k = P := by omega
      have hmul_pow : R.ω.pow (x % P) * R.ω.pow k ≈g R.ω.pow P := by
        have h1 := GaussRat.eqv_symm (GaussRat.pow_add_eqv R.ω (x % P) k)
        rwa [hsum] at h1
      have hdecomp : R.ω.pow (x % P) - GaussRat.one ≈g
          R.ω.pow (x % P) * (GaussRat.one - R.ω.pow k) + (R.ω.pow P - GaussRat.one) := by
        have h1 := GaussRat.mul_sub_eqv (R.ω.pow (x % P)) GaussRat.one (R.ω.pow k)
        have h2 := GaussRat.eqv_sub_congr (GaussRat.mul_one_eqv (R.ω.pow (x % P))) hmul_pow
        have h3 := GaussRat.eqv_add_congr (GaussRat.eqv_trans h1 h2) (GaussRat.eqv_refl (R.ω.pow P - GaussRat.one))
        have h4 : (R.ω.pow (x % P) - R.ω.pow P) + (R.ω.pow P - GaussRat.one) ≈g R.ω.pow (x % P) - GaussRat.one := by
          have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := by
            intro a b c; unfold QRat.eqv
            change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
                (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
              (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact ⟨hq _ _ _, hq _ _ _⟩
        exact GaussRat.eqv_symm (GaussRat.eqv_trans h3 h4)
      have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdecomp)
        (normSq_add_le_two (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow k)) (R.ω.pow P - GaussRat.one))
      have ht1 : (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow k)).normSq ≤ QRat.mkPos 1 16 (by decide) := by
        have hm := normSq_mul (R.ω.pow (x % P)) (GaussRat.one - R.ω.pow k)
        have hsym : (GaussRat.one - R.ω.pow k).normSq ≈q (R.ω.pow k - GaussRat.one).normSq := by
          have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
            intro u v; unfold QRat.eqv
            change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
                (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
              ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
                (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (normSq_pow_eq_one R.unit (x % P)) hsym) (QRat.one_mul_eqv _))
        exact QRat.le_of_eqv_left h1 (hpow_bd k hk)
      have ht2 : (R.ω.pow P - GaussRat.one).normSq ≤ QRat.mkPos 1 16 (by decide) := by
        have hcl := R.pow_P_close
        let W := (R.ω.pow P - GaussRat.one).normSq
        change (((E * E : Nat) : Int) * W.num) * 1 ≤ 1 * ((1 * W.den : Nat) : Int) at hcl
        change W.num * 16 ≤ 1 * (W.den : Int)
        have hnn := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one)
        change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hnn
        have h16 : (16 : Int) ≤ ((E * E : Nat) : Int) := by
          have : 16 ≤ E * E := Nat.mul_le_mul hE hE
          exact Int.ofNat_le.mpr this
        have h1 : W.num * 16 ≤ ((E * E : Nat) : Int) * W.num := by
          have := Int.mul_le_mul_of_nonneg_right h16 (by omega : 0 ≤ W.num); grind
        simp only [Int.natCast_mul, Int.natCast_one] at hcl h1; grind
      have hcomb := QRat.add_le_add
        (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) ht1)
        (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) ht2)
      exact QRat.le_trans htri (QRat.le_trans hcomb (by decide))
  have hid := unit_normSq_sub_one_eqv (χ_normSq R.unit P x)
  have h2 := QRat.le_of_eqv_left (QRat.eqv_symm hid) hnorm_le_quarter
  let r := (χ R.ω P x).re
  change (2 * (1 * (r.den : Int) - r.num * 1)) * 4 ≤ 1 * ((1 * (1 * r.den) : Nat) : Int) at h2
  change 3 * (r.den : Int) ≤ r.num * 4
  simp only [Int.natCast_mul, Int.natCast_one] at h2; omega

/-- **Exact Real-Weighted `gSum` Triangle Bound (`normSq_gSum_real_unit_le`):**
    For any real weights `h : α → QRat` and unit-norm phases `u : α → GaussRat`,
    `|∑_{x ∈ l} h(x) u(x)|² ≤ (∑_{x ∈ l} |h(x)|)²` — zero square roots! -/
theorem normSq_gSum_real_unit_le {α : Type} (l : List α) (h : α → QRat) (u : α → GaussRat)
    (hu : ∀ x ∈ l, (u x).normSq ≈q QRat.one) :
    (gSum l (fun x => ⟨h x, QRat.zero⟩ * u x)).normSq ≤
    rSum l (fun x => qAbs (h x)) * rSum l (fun x => qAbs (h x)) := by
  have hexp := normSq_gSum_expand l (fun x => ⟨h x, QRat.zero⟩ * u x)
  have hterm : ∀ x ∈ l, ∀ y ∈ l,
      ((⟨h x, QRat.zero⟩ * u x) * (⟨h y, QRat.zero⟩ * u y).conj).re ≤ qAbs (h x) * qAbs (h y) := by
    intro x hx y hy
    let p := u x * (u y).conj
    have hp_unit : p.normSq ≈q QRat.one := by
      have hm := normSq_mul (u x) (u y).conj
      have hc : (u y).conj.normSq ≈q (u y).normSq := by
        unfold GaussRat.conj GaussRat.normSq
        have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
          intro q; unfold QRat.eqv
          change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) =
            (q.num * q.num) * ((q.den * q.den : Nat) : Int)
          grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
      exact QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (hu x hx) (QRat.eqv_trans hc (hu y hy))) (by decide))
    have hre_sq : p.re * p.re ≤ QRat.one * QRat.one := by
      have h1 : p.re * p.re ≤ p.normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      exact QRat.le_of_eqv_right h1 (QRat.eqv_trans hp_unit (by decide))
    have hp_abs : qAbs p.re ≤ QRat.one :=
      qAbs_le_iff.mpr (qrat_abs_le_of_sq_le (by decide) (QRat.le_of_eqv_right hre_sq (by decide)))
    have hprod_re : ((⟨h x, QRat.zero⟩ * u x) * (⟨h y, QRat.zero⟩ * u y).conj).re ≈q h x * h y * p.re := by
      unfold GaussRat.conj QRat.zero QRat.eqv
      let hx_ := h x; let hy_ := h y; let a := (u x).re; let b := (u x).im; let c := (u y).re; let d := (u y).im
      change ((((hx_.num * a.num) * ((1 * b.den : Nat) : Int) - (0 * b.num) * ((hx_.den * a.den : Nat) : Int)) *
          ((hy_.num * c.num) * ((1 * d.den : Nat) : Int) - (0 * d.num) * ((hy_.den * c.den : Nat) : Int))) *
          ((((hx_.den * b.den) * (1 * a.den)) * ((hy_.den * d.den) * (1 * c.den)) : Nat) : Int) -
          (((hx_.num * b.num) * ((1 * a.den : Nat) : Int) + (0 * a.num) * ((hx_.den * b.den : Nat) : Int)) *
          (-((hy_.num * d.num) * ((1 * c.den : Nat) : Int) + (0 * c.num) * ((hy_.den * d.den : Nat) : Int)))) *
          ((((hx_.den * a.den) * (1 * b.den)) * ((hy_.den * c.den) * (1 * d.den)) : Nat) : Int)) *
          (((hx_.den * hy_.den) * ((a.den * c.den) * (b.den * d.den)) : Nat) : Int) =
        ((hx_.num * hy_.num) * ((a.num * c.num) * ((b.den * d.den : Nat) : Int) - (b.num * (-d.num)) * ((a.den * c.den : Nat) : Int))) *
          ((((((hx_.den * a.den) * (1 * b.den)) * ((hy_.den * c.den) * (1 * d.den))) *
            (((hx_.den * b.den) * (1 * a.den)) * ((hy_.den * d.den) * (1 * c.den)))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hle1 : h x * h y * p.re ≤ qAbs (h x * h y * p.re) := le_qAbs _
    have hle2 : qAbs (h x * h y * p.re) ≈q qAbs (h x) * qAbs (h y) * qAbs p.re :=
      QRat.eqv_trans (qAbs_mul_eqv _ _) (QRat.eqv_mul_congr (qAbs_mul_eqv _ _) (QRat.eqv_refl _))
    have hnn : QRat.zero ≤ qAbs (h x) * qAbs (h y) := by
      have ha := qAbs_nonneg (h x); have hb := qAbs_nonneg (h y)
      change (0 : Int) * ((qAbs (h x)).den : Int) ≤ (qAbs (h x)).num * 1 at ha
      change (0 : Int) * ((qAbs (h y)).den : Int) ≤ (qAbs (h y)).num * 1 at hb
      change (0 : Int) * (((qAbs (h x)).den * (qAbs (h y)).den : Nat) : Int) ≤ ((qAbs (h x)).num * (qAbs (h y)).num) * 1
      have := Int.mul_nonneg (by omega : 0 ≤ (qAbs (h x)).num) (by omega : 0 ≤ (qAbs (h y)).num); omega
    have hle3 := QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn hp_abs) (QRat.mul_one_eqv _)
    exact QRat.le_of_eqv_left hprod_re (QRat.le_trans (QRat.le_of_eqv_right hle1 hle2) hle3)
  have hsum := rSum_le_rSum l fun x hx => rSum_le_rSum l fun y hy => hterm x hx y hy
  have hprod : rSum l (fun x => rSum l (fun y => qAbs (h x) * qAbs (h y))) ≈q
      rSum l (fun x => qAbs (h x)) * rSum l (fun x => qAbs (h x)) := by
    have s1 := rSum_eqv_congr l fun x _ => rSum_mul_left l (qAbs (h x)) (fun y => qAbs (h y))
    have s2 : rSum l (fun x => qAbs (h x) * rSum l (fun y => qAbs (h y))) ≈q
        rSum l (fun y => qAbs (h y)) * rSum l (fun x => qAbs (h x)) :=
      QRat.eqv_trans (rSum_eqv_congr l fun x _ => QRat.mul_comm_eqv _ _) (rSum_mul_left l _ _)
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.mul_comm_eqv _ _))
  exact QRat.le_of_eqv_left hexp (QRat.le_of_eqv_right hsum hprod)

/-- **Exact-rational character tightness (`χ_sub_one_normSq_le_of_dist`):**
    For `P ≥ 128`, `E ≥ 4`, `R : RatRootOfUnity P E`, and ANY `k : Nat` with `distMod P x ≤ k`:
    `P² * |χ(x) - 1|² ≤ 512 * k² + 2 * P² / E²`! -/
theorem χ_sub_one_normSq_le {P E : Nat} (hP : 128 ≤ P) (R : RatRootOfUnity P E)
    {x k : Nat} (hdist : distMod P x ≤ k) :
    QRat.ofNat (P * P) * (χ R.ω P x - GaussRat.one).normSq ≤
    QRat.ofNat (512 * k * k) + QRat.ofNat (2 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
  have hstep := R.step_upper hP
  have hpow_bd : ∀ j : Nat, j ≤ k →
      QRat.ofNat (P * P) * (R.ω.pow j - GaussRat.one).normSq ≤ QRat.ofNat (256 * k * k) := by
    intro j hj
    have h1 := unit_pow_sub_one_normSq_le R.unit j
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) h1
    have h2 : QRat.ofNat (P * P) * (QRat.ofNat (j * j) * (R.ω - GaussRat.one).normSq) ≈q
        QRat.ofNat (j * j) * (QRat.ofNat (P * P) * (R.ω - GaussRat.one).normSq) := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω - GaussRat.one).normSq
      change (((P * P : Nat) : Int) * (((j * j : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
        (((j * j : Nat) : Int) * (((P * P : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h3 := QRat.le_trans (QRat.le_of_eqv_right hmul h2)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (j * j)) hstep)
    have hjj : j * j * 256 ≤ 256 * k * k := by
      have := Nat.mul_le_mul hj hj; grind
    exact QRat.le_trans h3 (by
      change (((j * j : Nat) : Int) * 256) * 1 ≤ ((256 * k * k : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have h' : ((j * j * 256 : Nat) : Int) ≤ ((256 * k * k : Nat) : Int) := Int.ofNat_le.mpr hjj
      simp only [Int.natCast_mul] at h'; grind)
  unfold χ
  unfold distMod at hdist
  have hxlt : x % P < P := Nat.mod_lt x (by omega)
  by_cases hle : x % P ≤ P - x % P
  · have hj : x % P ≤ k := by omega
    have h1 := hpow_bd (x % P) hj
    have hnn : QRat.zero ≤ QRat.ofNat (2 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      have h0 := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one)
      let W := (R.ω.pow P - GaussRat.one).normSq
      change (0 : Int) * (W.den : Int) ≤ W.num * 1 at h0
      change (0 : Int) * ((1 * W.den : Nat) : Int) ≤ (((2 * P * P : Nat) : Int) * W.num) * 1
      have := Int.mul_nonneg (Int.natCast_nonneg (2 * P * P)) (by omega : 0 ≤ W.num); omega
    have h256 : QRat.ofNat (256 * k * k) ≤ QRat.ofNat (512 * k * k) := by
      change ((256 * k * k : Nat) : Int) * 1 ≤ ((512 * k * k : Nat) : Int) * 1
      have : 256 * k * k ≤ 512 * k * k := by grind
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr this) (by omega)
    exact QRat.le_trans (QRat.le_trans h1 h256)
      (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) hnn))
  · let j := P - x % P
    have hj : j ≤ k := by omega
    have hsum : x % P + j = P := by omega
    have hmul_pow : R.ω.pow (x % P) * R.ω.pow j ≈g R.ω.pow P := by
      have h1 := GaussRat.eqv_symm (GaussRat.pow_add_eqv R.ω (x % P) j)
      rwa [hsum] at h1
    have hdecomp : R.ω.pow (x % P) - GaussRat.one ≈g
        R.ω.pow (x % P) * (GaussRat.one - R.ω.pow j) + (R.ω.pow P - GaussRat.one) := by
      have h1 := GaussRat.mul_sub_eqv (R.ω.pow (x % P)) GaussRat.one (R.ω.pow j)
      have h2 := GaussRat.eqv_sub_congr (GaussRat.mul_one_eqv (R.ω.pow (x % P))) hmul_pow
      have h3 := GaussRat.eqv_add_congr (GaussRat.eqv_trans h1 h2) (GaussRat.eqv_refl (R.ω.pow P - GaussRat.one))
      have h4 : (R.ω.pow (x % P) - R.ω.pow P) + (R.ω.pow P - GaussRat.one) ≈g R.ω.pow (x % P) - GaussRat.one := by
        have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := by
          intro a b c; unfold QRat.eqv
          change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
              (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
            (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq _ _ _, hq _ _ _⟩
      exact GaussRat.eqv_symm (GaussRat.eqv_trans h3 h4)
    have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdecomp)
      (normSq_add_le_two (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow j)) (R.ω.pow P - GaussRat.one))
    have ht1 : (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow j)).normSq ≈q (R.ω.pow j - GaussRat.one).normSq := by
      have hm := normSq_mul (R.ω.pow (x % P)) (GaussRat.one - R.ω.pow j)
      have hsym : (GaussRat.one - R.ω.pow j).normSq ≈q (R.ω.pow j - GaussRat.one).normSq := by
        have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
          intro u v; unfold QRat.eqv
          change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
              (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
            ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
              (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
      exact QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (normSq_pow_eq_one R.unit (x % P)) hsym) (QRat.one_mul_eqv _))
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) htri
    have hdist_r : QRat.ofNat (P * P) * (QRat.ofInt 2 * (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow j)).normSq +
        QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq) ≈q
        QRat.ofInt 2 * (QRat.ofNat (P * P) * (R.ω.pow j - GaussRat.one).normSq) +
        QRat.ofNat (2 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      have s1 := QRat.mul_add_eqv (QRat.ofNat (P * P))
        (QRat.ofInt 2 * (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow j)).normSq)
        (QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq)
      have s2 : QRat.ofNat (P * P) * (QRat.ofInt 2 * (R.ω.pow (x % P) * (GaussRat.one - R.ω.pow j)).normSq) ≈q
          QRat.ofInt 2 * (QRat.ofNat (P * P) * (R.ω.pow j - GaussRat.one).normSq) := by
        have m1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (P * P))) (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofInt 2)) ht1)
        have m2 : QRat.ofNat (P * P) * (QRat.ofInt 2 * (R.ω.pow j - GaussRat.one).normSq) ≈q
            QRat.ofInt 2 * (QRat.ofNat (P * P) * (R.ω.pow j - GaussRat.one).normSq) := by
          unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := (R.ω.pow j - GaussRat.one).normSq
          change (((P * P : Nat) : Int) * (2 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (2 * (((P * P : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans m1 m2
      have s3 : QRat.ofNat (P * P) * (QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq) ≈q
          QRat.ofNat (2 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
        unfold QRat.eqv QRat.ofNat QRat.ofInt; let W := (R.ω.pow P - GaussRat.one).normSq
        change (((P * P : Nat) : Int) * (2 * W.num)) * ((1 * W.den : Nat) : Int) =
          (((2 * P * P : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s1 (QRat.eqv_add_congr s2 s3)
    have hbd1 := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) (hpow_bd j hj)
    have hbd1' : QRat.ofInt 2 * QRat.ofNat (256 * k * k) ≤ QRat.ofNat (512 * k * k) := by
      change (2 * ((256 * k * k : Nat) : Int)) * 1 ≤ ((512 * k * k : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_trans (QRat.le_of_eqv_right hmul hdist_r)
      (QRat.add_le_add (QRat.le_trans hbd1 hbd1') (QRat.le_refl _))

end Wave8Crowns.FourierHelpers
