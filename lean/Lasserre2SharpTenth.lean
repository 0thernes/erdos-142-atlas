-- SPDX-License-Identifier: Apache-2.0
import Lasserre2Cert
import Lasserre2LinearBarrier

/-!
# Sharp Unconditional Order-2 Lasserre Barrier on `H_3(N)`: `L_2^+(H_3(N)) ≥ N / 10` (`Q7` Sharp)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`) proof sharpening the unconditional all-`N`
Order-2 Lasserre / Degree-4 Sum-of-Squares barrier on `H_3(N)` from `N / 16` (`D = 655360`) to
the exact optimal integer threshold **`N / 10` (`D = 60000`)** of the physical-space SOS family,
directly on `Lasserre2Cert.FeasibleL2`:

## Main Theorem (`lasserre2_sharp_tenth_all_N`)
For **every** `N : Nat`, there exists an explicit integer-scaled degree-4 Boolean moment vector
`muTen : Supp4 → Int` at denominator `D = 60000` such that:
1. `FeasibleL2 N 60000 muTen` (normalization `μ(∅) = 60000`, exact 3-AP vanishing `μ(S) = 0`,
   and positive semidefinite order-2 moment matrix `v^T M_2(μ) v ≥ 0` for all `v : Row2 → Int`),
2. `∀ S : Supp4, 0 ≤ muTen S` (non-negative moments, feasible for `L_2^+(H_3(N))`),
3. `10 * sumObj N muTen = (N : Int) * 60000`, i.e., **`L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10`**.

## Proof Architecture (Affine-Invariant 52-Point Cramer Reduction)
At `m = 10`, `c4 = 6`, `d1 = 2`, `d2 = 1`, `b2 = 3`, `c2 = 6`, `y3 = 60`, `b1 = 30`, `c1 = 60`,
`y2 = 600`, `y1 = 6000`, `D = 60000`:
- The exact quadratic form decomposes as `quadL2 N muTen v = quadSOS10 N v + quadResidual10 N v`,
  with diagonal residual `rPair10 a b a b = 478`.
- Every off-diagonal pair `(c, d) ≠ (a, b)` with `rPair10 a b c d ≠ 0` lies on at least one of
  the `306` intersecting line pairs among the `4` overlap, `12` 3-AP, and `12` shadow lines.
- By universal Cramer's rule over `ℤ` checked by `decide` on the finite `306`-element line-pair
  table, every such `(c, d)` satisfies `60*(c - a) = p*(b - a) ∧ 60*(d - a) = q*(b - a)` for
  one of `52` explicit rational coordinates `(p, q)` at scale `60`.
- By exact affine invariance of `rPair10`, at every such `(c, d)` we have the exact identity
  `rPair10 a b c d = rPair10Rat p q`, giving the universal sharp row-sum bound:
  `∑_{(c,d) ≠ (a,b)} |rPair10 a b c d| ≤ ∑_{(p,q) ∈ pts52} |rPair10Rat p q| = 416 ≤ 478`
  (strict diagonal-dominance margin `+62 > 0` for all `N : Nat`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2SharpTenth

open Lasserre2Cert
open Lasserre2LinearBarrier

/-! ## Section 1. The Sharp `α = 1/10` Moment Vector `muTen` (`D = 60000`) -/

def muTen : Supp4 → Int
  | .s0 => 60000
  | .s1 _ => 6000
  | .s2 _ _ => 600
  | .s3 a b c => if a + c == 2 * b then 0 else 60
  | .s4 a b c d =>
      if (a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c) then 0
      else 6 + 2 * smm4 a b c d + see4 a b c d

theorem muTen_nonneg (S : Supp4) : 0 ≤ muTen S := by
  cases S with
  | s0 => decide
  | s1 _ => change (0 : Int) ≤ 6000; omega
  | s2 _ _ => change (0 : Int) ≤ 600; omega
  | s3 a b c =>
    change 0 ≤ if (a + c == 2 * b) = true then (0 : Int) else 60
    split <;> omega
  | s4 a b c d =>
    change 0 ≤ if ((a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c)) = true
               then (0 : Int) else 6 + 2 * smm4 a b c d + see4 a b c d
    split
    · omega
    · unfold smm4 see4 pairEE
      have h0 := bInt_nonneg (a + d = b + c)
      have h1 := bInt_nonneg (2 * (a : Int) - b = 2 * c - d)
      have h2 := bInt_nonneg (2 * (a : Int) - b = 2 * d - c)
      have h3 := bInt_nonneg (2 * (b : Int) - a = 2 * c - d)
      have h4 := bInt_nonneg (2 * (b : Int) - a = 2 * d - c)
      have h5 := bInt_nonneg (2 * (a : Int) - c = 2 * b - d)
      have h6 := bInt_nonneg (2 * (a : Int) - c = 2 * d - b)
      have h7 := bInt_nonneg (2 * (c : Int) - a = 2 * b - d)
      have h8 := bInt_nonneg (2 * (c : Int) - a = 2 * d - b)
      have h9 := bInt_nonneg (2 * (a : Int) - d = 2 * b - c)
      have h10 := bInt_nonneg (2 * (a : Int) - d = 2 * c - b)
      have h11 := bInt_nonneg (2 * (d : Int) - a = 2 * b - c)
      have h12 := bInt_nonneg (2 * (d : Int) - a = 2 * c - b)
      omega

theorem muTen_ap_zero (S : Supp4) (h : S.has3AP = true) : muTen S = 0 := by
  cases S with
  | s0 | s1 _ | s2 _ _ => simp [Supp4.has3AP] at h
  | s3 a b c => simp [Supp4.has3AP] at h; simp [muTen, h]
  | s4 a b c d => simp [Supp4.has3AP] at h; simp [muTen, h]

theorem muTen_sumObj (N : Nat) : 10 * sumObj N muTen = (N : Int) * 60000 := by
  unfold sumObj
  have hc : ∀ i, i < N → muTen (.s1 i) = 6000 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]
  omega

/-! ## Section 2. Exact Physical-Space SOS Kernel `quadSOS10` & Bilinear Evaluation -/

def w0_10 : Row2 → Int
  | .empty => 100
  | .one _ => 10
  | .two _ _ => 1

def w1a_10 (N z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if (i : Int) = (z : Int) - (N : Int) then 30 else 0
  | .two a b =>
      3 * (bInt ((a : Int) = (z : Int) - (N : Int)) + bInt ((b : Int) = (z : Int) - (N : Int)))
      - bInt ((a : Int) + (b : Int) = 2 * ((z : Int) - (N : Int)))

def w1b_10 (N z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => if (i : Int) = (z : Int) - (N : Int) then 60 else 0
  | .two a b =>
      6 * (bInt ((a : Int) = (z : Int) - (N : Int)) + bInt ((b : Int) = (z : Int) - (N : Int)))
      - (bInt (2 * (a : Int) - (b : Int) = (z : Int) - (N : Int))
         + bInt (2 * (b : Int) - (a : Int) = (z : Int) - (N : Int)))

def quadSOS10 (N : Nat) (v : Row2 → Int) : Int :=
  6 * (sumRows N (fun I => w0_10 I * v I)) * (sumRows N (fun I => w0_10 I * v I))
  + 2 * sumRange (3 * N) (fun z =>
      let s := sumRows N (fun I => w1a_10 N z I * v I); s * s)
  + sumRange (3 * N) (fun z =>
      let s := sumRows N (fun I => w1b_10 N z I * v I); s * s)
  + 2 * sumRange (2 * N) (fun s =>
      let t := sumRows N (fun I => wOddM s I * v I); t * t)
  + sumRange N (fun d =>
      let t := sumRows N (fun I => wGap d I * v I); t * t)
  + sumRange N (fun d =>
      let t := sumRows N (fun I => wOddGap d I * v I); t * t)
  + sumRange (3 * N) (fun z =>
      let t := sumRows N (fun I => wW z I * v I); t * t)

theorem quadSOS10_nonneg (N : Nat) (v : Row2 → Int) : 0 ≤ quadSOS10 N v := by
  unfold quadSOS10
  have h0 : 0 ≤ 6 * (sumRows N (fun I => w0_10 I * v I)) * (sumRows N (fun I => w0_10 I * v I)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (Lasserre2LinearBarrier.sq_nonneg _)
  have h1 : 0 ≤ 2 * sumRange (3 * N) (fun z =>
      (sumRows N (fun I => w1a_10 N z I * v I)) * (sumRows N (fun I => w1a_10 N z I * v I))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _))
  have h2 : 0 ≤ sumRange (3 * N) (fun z =>
      (sumRows N (fun I => w1b_10 N z I * v I)) * (sumRows N (fun I => w1b_10 N z I * v I))) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  have h3 : 0 ≤ 2 * sumRange (2 * N) (fun s =>
      (sumRows N (fun I => wOddM s I * v I)) * (sumRows N (fun I => wOddM s I * v I))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _))
  have h4 : 0 ≤ sumRange N (fun d =>
      (sumRows N (fun I => wGap d I * v I)) * (sumRows N (fun I => wGap d I * v I))) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  have h5 : 0 ≤ sumRange N (fun d =>
      (sumRows N (fun I => wOddGap d I * v I)) * (sumRows N (fun I => wOddGap d I * v I))) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  have h6 : 0 ≤ sumRange (3 * N) (fun z =>
      (sumRows N (fun I => wW z I * v I)) * (sumRows N (fun I => wW z I * v I))) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  dsimp only; omega

def qMat10 (N : Nat) (I J : Row2) : Int :=
  6 * w0_10 I * w0_10 J
  + 2 * sumRange (3 * N) (fun z => w1a_10 N z I * w1a_10 N z J)
  + sumRange (3 * N) (fun z => w1b_10 N z I * w1b_10 N z J)
  + 2 * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)
  + sumRange N (fun d => wGap d I * wGap d J)
  + sumRange N (fun d => wOddGap d I * wOddGap d J)
  + sumRange (3 * N) (fun z => wW z I * wW z J)

private theorem expand_sq_fam (N K : Nat) (w : Nat → Row2 → Int) (v : Row2 → Int) :
    sumRange K (fun k => (sumRows N (fun I => w k I * v I)) * (sumRows N (fun I => w k I * v I))) =
    sumRows N (fun I => sumRows N (fun J => v I * v J * sumRange K (fun k => w k I * w k J))) := by
  have h1 : ∀ k, k < K →
      (sumRows N (fun I => w k I * v I)) * (sumRows N (fun I => w k I * v I)) =
      sumRows N (fun I => sumRows N (fun J => (w k I * v I) * (w k J * v J))) :=
    fun k _ => (sumRows_mul_sumRows N (fun I => w k I * v I) (fun J => w k J * v J)).symm
  rw [sumRange_congr h1, ← sumRows_swap_sumRange]
  apply sumRows_congr; intro I _
  rw [← sumRows_swap_sumRange]
  apply sumRows_congr; intro J _
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro k _
  ac_rfl

theorem quadSOS10_eq_bilinear (N : Nat) (v : Row2 → Int) :
    quadSOS10 N v = sumRows N (fun I => sumRows N (fun J => v I * v J * qMat10 N I J)) := by
  unfold quadSOS10 qMat10
  have h0 : 6 * (sumRows N (fun I => w0_10 I * v I)) * (sumRows N (fun I => w0_10 I * v I)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (6 * w0_10 I * w0_10 J))) := by
    rw [Int.mul_assoc, ← sumRows_mul_sumRows, ← sumRows_mul_left]
    apply sumRows_congr; intro I _
    rw [← sumRows_mul_left]
    apply sumRows_congr; intro J _
    ac_rfl
  have h1 := expand_sq_fam N (3 * N) (w1a_10 N) v
  have h2 := expand_sq_fam N (3 * N) (w1b_10 N) v
  have h3 := expand_sq_fam N (2 * N) wOddM v
  have h4 := expand_sq_fam N N wGap v
  have h5 := expand_sq_fam N N wOddGap v
  have h6 := expand_sq_fam N (3 * N) wW v
  dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6]
  have hm2 : ∀ (f : Row2 → Row2 → Int),
      2 * sumRows N (fun I => sumRows N (fun J => f I J)) =
      sumRows N (fun I => sumRows N (fun J => 2 * f I J)) := by
    intro f; rw [← sumRows_mul_left]
    exact sumRows_congr (fun I _ => (sumRows_mul_left N 2 (f I)).symm)
  rw [hm2, hm2]
  have hadd : ∀ (f g : Row2 → Row2 → Int),
      sumRows N (fun I => sumRows N (fun J => f I J)) +
      sumRows N (fun I => sumRows N (fun J => g I J)) =
      sumRows N (fun I => sumRows N (fun J => f I J + g I J)) := by
    intro f g; rw [← sumRows_add_fn]
    exact sumRows_congr (fun I _ => (sumRows_add_fn N (f I) (g I)).symm)
  rw [hadd, hadd, hadd, hadd, hadd, hadd]
  apply sumRows_congr; intro I _
  apply sumRows_congr; intro J _
  simp only [Int.mul_add]
  have a1 : 2 * (v I * v J * sumRange (3 * N) (fun z => w1a_10 N z I * w1a_10 N z J)) =
      v I * v J * (2 * sumRange (3 * N) (fun z => w1a_10 N z I * w1a_10 N z J)) := by ac_rfl
  have a2 : 2 * (v I * v J * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)) =
      v I * v J * (2 * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)) := by ac_rfl
  rw [a1, a2]

def qPair10 (a b c d : Nat) : Int :=
  6 + 54 * ovCount a b c d - 6 * crossCount a b c d + shadowSum a b c d

private theorem sumRange_bInt_pair_eq' (K : Nat) (u v : Int)
    (hlo : 0 ≤ u) (hhi : u < (K : Int)) :
    sumRange K (fun k => bInt ((k : Int) = u) * bInt ((k : Int) = v)) = bInt (u = v) := by
  by_cases huv : u = v
  · subst huv
    have hc : ∀ k, k < K → bInt ((k : Int) = u) * bInt ((k : Int) = u) = bInt ((k : Int) = u) := by
      intro k _; unfold bInt; split <;> decide
    rw [sumRange_congr hc, sumRange_ite_eq_int K u hlo hhi, bInt_pos rfl]
  · have hc : ∀ k, k < K → bInt ((k : Int) = u) * bInt ((k : Int) = v) = 0 := by
      intro k _
      by_cases hku : (k : Int) = u
      · rw [bInt_neg (show ¬ ((k : Int) = v) by omega), Int.mul_zero]
      · rw [bInt_neg hku, Int.zero_mul]
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg huv]

private theorem sumRange_bInt_shift_eq' (N : Nat) (u v : Int)
    (hlo : -(N : Int) ≤ u) (hhi : u < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (u = (z : Int) - (N : Int)) * bInt (v = (z : Int) - (N : Int))) = bInt (u = v) := by
  have hc : ∀ z, z < 3 * N →
      bInt (u = (z : Int) - (N : Int)) * bInt (v = (z : Int) - (N : Int)) =
      bInt ((z : Int) = u + (N : Int)) * bInt ((z : Int) = v + (N : Int)) := by
    intro z _
    rw [bInt_iff (show (u = (z : Int) - N) ↔ ((z : Int) = u + N) by omega),
        bInt_iff (show (v = (z : Int) - N) ↔ ((z : Int) = v + N) by omega)]
  rw [sumRange_congr hc, sumRange_bInt_pair_eq' (3 * N) (u + (N : Int)) (v + (N : Int)) (by omega) (by omega)]
  exact bInt_iff (by omega)

private theorem sumRange_bInt_shift_half' (N : Nat) (u s : Int)
    (hlo : -(N : Int) ≤ u) (hhi : u < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (u = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int)))) =
    bInt (s = 2 * u) := by
  have hc : ∀ z, z < 3 * N →
      bInt (u = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int))) =
      bInt ((z : Int) - (N : Int) = u) * bInt (s = 2 * u) := by
    intro z _
    by_cases hz : (z : Int) - (N : Int) = u
    · rw [bInt_pos hz, bInt_pos hz.symm, Int.one_mul, Int.one_mul]
      exact bInt_iff (by omega)
    · rw [bInt_neg hz, bInt_neg (fun h => hz h.symm), Int.zero_mul, Int.zero_mul]
  rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq_int_shift N u hlo hhi, Int.one_mul]

private theorem sumRange_bInt_shift_even' (N : Nat) (s t : Int)
    (hlo : 0 ≤ s) (hhi : s < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (s = 2 * ((z : Int) - (N : Int))) * bInt (t = 2 * ((z : Int) - (N : Int)))) =
    bInt (s = t ∧ s % 2 = 0) := by
  by_cases heven : s % 2 = 0
  · let half : Int := s / 2
    have hc : ∀ z, z < 3 * N →
        bInt (s = 2 * ((z : Int) - (N : Int))) * bInt (t = 2 * ((z : Int) - (N : Int))) =
        bInt ((z : Int) - (N : Int) = half) * bInt (s = t) := by
      intro z _
      by_cases hz : (z : Int) - (N : Int) = half
      · rw [bInt_pos hz, bInt_pos (show s = 2 * ((z : Int) - N) by omega),
            Int.one_mul, Int.one_mul]
        exact bInt_iff (by omega)
      · rw [bInt_neg hz, bInt_neg (show ¬ (s = 2 * ((z : Int) - N)) by omega),
            Int.zero_mul, Int.zero_mul]
    rw [sumRange_congr hc, sumRange_mul_right,
        sumRange_ite_eq_int_shift N half (by omega) (by omega), Int.one_mul]
    exact bInt_iff (by simp [heven])
  · have hc : ∀ z, z < 3 * N →
        bInt (s = 2 * ((z : Int) - (N : Int))) * bInt (t = 2 * ((z : Int) - (N : Int))) = 0 := by
      intro z _
      rw [bInt_neg (show ¬ (s = 2 * ((z : Int) - N)) by omega), Int.zero_mul]
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
        bInt_neg (show ¬ (s = t ∧ s % 2 = 0) by simp [heven])]

theorem qMat10_symm (N : Nat) (I J : Row2) : qMat10 N I J = qMat10 N J I := by
  unfold qMat10
  have h0 : 6 * w0_10 I * w0_10 J = 6 * w0_10 J * w0_10 I := by ac_rfl
  rw [h0,
      sumRange_congr (fun z _ => Int.mul_comm (w1a_10 N z I) (w1a_10 N z J)),
      sumRange_congr (fun z _ => Int.mul_comm (w1b_10 N z I) (w1b_10 N z J)),
      sumRange_congr (fun s _ => Int.mul_comm (wOddM s I) (wOddM s J)),
      sumRange_congr (fun d _ => Int.mul_comm (wGap d I) (wGap d J)),
      sumRange_congr (fun d _ => Int.mul_comm (wOddGap d I) (wOddGap d J)),
      sumRange_congr (fun z _ => Int.mul_comm (wW z I) (wW z J))]

theorem qMat10_empty_right {N : Nat} {I : Row2} (_ : I.valid N) :
    qMat10 N I .empty = muTen (unionRow2 I .empty) := by
  have h1a : sumRange (3 * N) (fun z => w1a_10 N z I * w1a_10 N z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [w1a_10])
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z I * w1b_10 N z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [w1b_10])
  have hom : sumRange (2 * N) (fun s => wOddM s I * wOddM s .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have hg : sumRange N (fun d => wGap d I * wGap d .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have hog : sumRange N (fun d => wOddGap d I * wOddGap d .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have hw : sumRange (3 * N) (fun z => wW z I * wW z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  unfold qMat10
  rw [h1a, h1b, hom, hg, hog, hw]
  cases I <;> simp [w0_10, unionRow2, Supp4.ofRow2, muTen]

theorem qMat10_one_one {N i j : Nat} (hi : i < N) (_hj : j < N) :
    qMat10 N (.one i) (.one j) = muTen (unionRow2 (.one i) (.one j)) := by
  have hom : sumRange (2 * N) (fun s => wOddM s (.one i) * wOddM s (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have hg : sumRange N (fun d => wGap d (.one i) * wGap d (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have hog : sumRange N (fun d => wOddGap d (.one i) * wOddGap d (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have hw : sumRange (3 * N) (fun z => wW z (.one i) * wW z (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  have h1a : sumRange (3 * N) (fun z => w1a_10 N z (.one i) * w1a_10 N z (.one j)) =
      900 * bInt ((i : Int) = (j : Int)) := by
    have hc : ∀ z, z < 3 * N →
        w1a_10 N z (.one i) * w1a_10 N z (.one j) =
        900 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1a_10 bInt
      by_cases a : (i : Int) = (z : Int) - (N : Int) <;>
        by_cases b : (j : Int) = (z : Int) - (N : Int) <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_shift_eq' N i j (by omega) (by omega)]
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.one i) * w1b_10 N z (.one j)) =
      3600 * bInt ((i : Int) = (j : Int)) := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.one i) * w1b_10 N z (.one j) =
        3600 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1b_10 bInt
      by_cases a : (i : Int) = (z : Int) - (N : Int) <;>
        by_cases b : (j : Int) = (z : Int) - (N : Int) <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_shift_eq' N i j (by omega) (by omega)]
  unfold qMat10
  rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0_10]
  by_cases hij : i = j
  · subst hij
    rw [bInt_pos rfl]
    have hu : unionRow2 (.one i) (.one i) = .s1 i := by
      simp [unionRow2, Supp4.ofRow2, Supp4.insert]
    rw [hu]; rfl
  · rw [bInt_neg (show ¬ ((i : Int) = (j : Int)) by omega)]
    by_cases hlt : i < j
    · have hu : unionRow2 (.one i) (.one j) = .s2 i j := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      rw [hu]; rfl
    · have hu : unionRow2 (.one i) (.one j) = .s2 j i := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      rw [hu]; rfl

theorem qMat10_one_two {N i a b : Nat} (hi : i < N) (hab : a < b) (_hb : b < N) :
    qMat10 N (.one i) (.two a b) = muTen (unionRow2 (.one i) (.two a b)) := by
  have hom : sumRange (2 * N) (fun s => wOddM s (.one i) * wOddM s (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have hg : sumRange N (fun d => wGap d (.one i) * wGap d (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have hog : sumRange N (fun d => wOddGap d (.one i) * wOddGap d (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have hw : sumRange (3 * N) (fun z => wW z (.one i) * wW z (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  have h1a : sumRange (3 * N) (fun z => w1a_10 N z (.one i) * w1a_10 N z (.two a b)) =
      90 * (bInt ((i : Int) = a) + bInt ((i : Int) = b)) - 30 * bInt ((a : Int) + b = 2 * i) := by
    have hc : ∀ z, z < 3 * N →
        w1a_10 N z (.one i) * w1a_10 N z (.two a b) =
        90 * (bInt ((i : Int) = (z : Int) - N) * bInt ((a : Int) = (z : Int) - N)) +
        90 * (bInt ((i : Int) = (z : Int) - N) * bInt ((b : Int) = (z : Int) - N)) -
        30 * (bInt ((i : Int) = (z : Int) - N) * bInt ((a : Int) + b = 2 * ((z : Int) - N))) := by
      intro z _; unfold w1a_10 bInt
      by_cases h1 : (i : Int) = (z : Int) - N <;> simp [h1] <;> omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq' N i a (by omega) (by omega),
        sumRange_bInt_shift_eq' N i b (by omega) (by omega),
        sumRange_bInt_shift_half' N i ((a : Int) + b) (by omega) (by omega)]
    omega
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.one i) * w1b_10 N z (.two a b)) =
      360 * (bInt ((i : Int) = a) + bInt ((i : Int) = b)) -
      60 * (bInt ((i : Int) = 2 * a - b) + bInt ((i : Int) = 2 * b - a)) := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.one i) * w1b_10 N z (.two a b) =
        360 * (bInt ((i : Int) = (z : Int) - N) * bInt ((a : Int) = (z : Int) - N)) +
        360 * (bInt ((i : Int) = (z : Int) - N) * bInt ((b : Int) = (z : Int) - N)) -
        60 * (bInt ((i : Int) = (z : Int) - N) * bInt (2 * (a : Int) - b = (z : Int) - N)) -
        60 * (bInt ((i : Int) = (z : Int) - N) * bInt (2 * (b : Int) - a = (z : Int) - N)) := by
      intro z _; unfold w1b_10 bInt
      by_cases h1 : (i : Int) = (z : Int) - N <;> simp [h1] <;> omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq' N i a (by omega) (by omega),
        sumRange_bInt_shift_eq' N i b (by omega) (by omega),
        sumRange_bInt_shift_eq' N i (2 * (a : Int) - b) (by omega) (by omega),
        sumRange_bInt_shift_eq' N i (2 * (b : Int) - a) (by omega) (by omega)]
    omega
  unfold qMat10
  rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0_10]
  by_cases hia : i = a
  · subst hia
    have hu : unionRow2 (.one i) (.two i b) = .s2 i b := by
      dsimp only [unionRow2, Supp4.ofRow2]
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
    rw [hu, bInt_pos rfl, bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega)]
    rfl
  · by_cases hib : i = b
    · subst hib
      have hu : unionRow2 (.one i) (.two a i) = .s2 a i := by
        dsimp only [unionRow2, Supp4.ofRow2]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
      rw [hu, bInt_neg (by omega), bInt_pos rfl, bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega)]
      rfl
    · rw [bInt_neg (show ¬ ((i : Int) = a) by omega), bInt_neg (show ¬ ((i : Int) = b) by omega)]
      by_cases hlt_a : i < a
      · have hu : unionRow2 (.one i) (.two a b) = .s3 i a b := by
          dsimp only [unionRow2, Supp4.ofRow2]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
        rw [hu, bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega),
            bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
        by_cases hap : i + b = 2 * a
        · rw [bInt_pos (show (i : Int) = 2 * a - b by omega)]
          dsimp only [muTen]; rw [beq_iff_eq.mpr hap]; rfl
        · rw [bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega)]
          dsimp only [muTen]; rw [beq_false_of_ne hap]; rfl
      · by_cases hlt_b : i < b
        · have hu : unionRow2 (.one i) (.two a b) = .s3 a i b := by
            dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            dsimp only
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          rw [hu, bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
          by_cases hap : a + b = 2 * i
          · rw [bInt_pos (show (a : Int) + b = 2 * i by omega)]
            dsimp only [muTen]; rw [beq_iff_eq.mpr hap]; rfl
          · rw [bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega)]
            dsimp only [muTen]; rw [beq_false_of_ne hap]; rfl
        · have hu : unionRow2 (.one i) (.two a b) = .s3 a b i := by
            dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            dsimp only
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          rw [hu, bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega)]
          by_cases hap : a + i = 2 * b
          · rw [bInt_pos (show (i : Int) = 2 * b - a by omega)]
            dsimp only [muTen]; rw [beq_iff_eq.mpr hap]; rfl
          · rw [bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
            dsimp only [muTen]; rw [beq_false_of_ne hap]; rfl

/-- Exact pair-pair evaluation `qMat10 N (.two a b) (.two c d) = qPair10 a b c d` derived directly
    from `qMat_two_two` by comparing the `w1a/w1b` linear weights! -/
theorem qMat10_two_two {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    qMat10 N (.two a b) (.two c d) = qPair10 a b c d := by
  -- Compare `qMat10` against `qMat` from `Lasserre2LinearBarrier`: they share IDENTICAL
  -- `wOddM`, `wGap`, `wOddGap`, and `wW` sums! Only `w0`, `w1a`, `w1b` differ in coefficients!
  have hbase := qMat_two_two hab hb hcd hd
  -- Compute exact difference `qMat N (.two a b) (.two c d) - qMat10 N (.two a b) (.two c d)`!
  let ia : Int := a; let ib : Int := b; let ic : Int := c; let id : Int := d
  have h1a_diff :
      sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d)) -
      sumRange (3 * N) (fun z => w1a_10 N z (.two a b) * w1a_10 N z (.two c d)) =
      16 * ovCount a b c d - 2 * (bInt (a + b = 2 * c) + bInt (a + b = 2 * d) +
                                   bInt (c + d = 2 * a) + bInt (c + d = 2 * b)) := by
    rw [← sumRange_sub_fn]
    have hc : ∀ z, z < 3 * N →
        w1a N z (.two a b) * w1a N z (.two c d) -
        w1a_10 N z (.two a b) * w1a_10 N z (.two c d) =
        16 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        16 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        16 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        16 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
        2 * (bInt (ia = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
        2 * (bInt (ib = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
        2 * (bInt (ic = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) -
        2 * (bInt (id = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) := by
      intro z _; unfold w1a w1a_10; dsimp only [ia, ib, ic, id]
      have hring : ∀ x1 x2 x3 y1 y2 y3 : Int,
          (5 * (x1 + x2) - x3) * (5 * (y1 + y2) - y3) -
          (3 * (x1 + x2) - x3) * (3 * (y1 + y2) - y3) =
          16 * (x1 * y1) + 16 * (x1 * y2) + 16 * (x2 * y1) + 16 * (x2 * y2) -
          2 * (x1 * y3) - 2 * (x2 * y3) - 2 * (y1 * x3) - 2 * (y2 * x3) := by
        intro x1 x2 x3 y1 y2 y3
        have hf : ∀ k : Int, (k * (x1 + x2) - x3) * (k * (y1 + y2) - y3) =
            (k * k) * (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2) -
            k * (x1 * y3 + x2 * y3 + y1 * x3 + y2 * x3) + x3 * y3 := by
          intro k
          have s1 : (k * (x1 + x2) - x3) * (k * (y1 + y2) - y3) =
              (k * (x1 + x2)) * (k * (y1 + y2)) - (k * (x1 + x2)) * y3 - x3 * (k * (y1 + y2)) + x3 * y3 := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          have s2 : (k * (x1 + x2)) * (k * (y1 + y2)) = (k * k) * (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2) := by
            have hxy : (x1 + x2) * (y1 + y2) = x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
            calc (k * (x1 + x2)) * (k * (y1 + y2))
              _ = (k * k) * ((x1 + x2) * (y1 + y2)) := by ac_rfl
              _ = (k * k) * (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2) := by rw [hxy]
          have s3 : (k * (x1 + x2)) * y3 = k * (x1 * y3 + x2 * y3) := by
            rw [Int.mul_assoc, Int.add_mul]
          have s4 : x3 * (k * (y1 + y2)) = k * (y1 * x3 + y2 * x3) := by
            have : x3 * (k * (y1 + y2)) = k * ((y1 + y2) * x3) := by ac_rfl
            rw [this, Int.add_mul]
          rw [s1, s2, s3, s4]
          have hsub : k * (x1 * y3 + x2 * y3) + k * (y1 * x3 + y2 * x3) =
                      k * (x1 * y3 + x2 * y3 + y1 * x3 + y2 * x3) := by
            rw [← Int.mul_add]; congr 1; omega
          omega
        rw [hf 5, hf 3]
        simp only [Int.mul_add]; omega
      exact hring _ _ _ _ _ _
    rw [sumRange_congr hc,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq' N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq' N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq' N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq' N ib id (by omega) (by omega),
        sumRange_bInt_shift_half' N ia (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half' N ib (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half' N ic (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_half' N id (ia + ib) (by omega) (by omega)]
    unfold ovCount; dsimp only [ia, ib, ic, id]
    rw [bInt_iff (show ((a : Int) = c) ↔ a = c by omega),
        bInt_iff (show ((a : Int) = d) ↔ a = d by omega),
        bInt_iff (show ((b : Int) = c) ↔ b = c by omega),
        bInt_iff (show ((b : Int) = d) ↔ b = d by omega),
        bInt_iff (show ((c : Int) + d = 2 * a) ↔ c + d = 2 * a by omega),
        bInt_iff (show ((c : Int) + d = 2 * b) ↔ c + d = 2 * b by omega),
        bInt_iff (show ((a : Int) + b = 2 * c) ↔ a + b = 2 * c by omega),
        bInt_iff (show ((a : Int) + b = 2 * d) ↔ a + b = 2 * d by omega)]
    omega
  have h1b_diff :
      sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d)) -
      sumRange (3 * N) (fun z => w1b_10 N z (.two a b) * w1b_10 N z (.two c d)) =
      64 * ovCount a b c d - 4 * (
        bInt (2 * (a : Int) - b = c) + bInt (2 * (b : Int) - a = c) +
        bInt (2 * (a : Int) - b = d) + bInt (2 * (b : Int) - a = d) +
        bInt (2 * (c : Int) - d = a) + bInt (2 * (d : Int) - c = a) +
        bInt (2 * (c : Int) - d = b) + bInt (2 * (d : Int) - c = b)) := by
    rw [← sumRange_sub_fn]
    have hc : ∀ z, z < 3 * N →
        w1b N z (.two a b) * w1b N z (.two c d) -
        w1b_10 N z (.two a b) * w1b_10 N z (.two c d) =
        64 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        64 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        64 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        64 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
        4 * (bInt (ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
        4 * (bInt (ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
        4 * (bInt (ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
        4 * (bInt (ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
        4 * (bInt (ic = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
        4 * (bInt (ic = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) -
        4 * (bInt (id = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
        4 * (bInt (id = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) := by
      intro z _; unfold w1b w1b_10; dsimp only [ia, ib, ic, id]
      have hring : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : Int,
          (10 * (x1 + x2) - (x3 + x4)) * (10 * (y1 + y2) - (y3 + y4)) -
          (6 * (x1 + x2) - (x3 + x4)) * (6 * (y1 + y2) - (y3 + y4)) =
          64 * (x1 * y1) + 64 * (x1 * y2) + 64 * (x2 * y1) + 64 * (x2 * y2) -
          4 * (x1 * y3) - 4 * (x1 * y4) - 4 * (x2 * y3) - 4 * (x2 * y4) -
          4 * (y1 * x3) - 4 * (y1 * x4) - 4 * (y2 * x3) - 4 * (y2 * x4) := by
        intro x1 x2 x3 x4 y1 y2 y3 y4
        have hf : ∀ k : Int, (k * (x1 + x2) - (x3 + x4)) * (k * (y1 + y2) - (y3 + y4)) =
            (k * k) * (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2) -
            k * (x1 * y3 + x1 * y4 + x2 * y3 + x2 * y4 + y1 * x3 + y1 * x4 + y2 * x3 + y2 * x4) +
            (x3 + x4) * (y3 + y4) := by
          intro k
          have s1 : (k * (x1 + x2) - (x3 + x4)) * (k * (y1 + y2) - (y3 + y4)) =
              (k * (x1 + x2)) * (k * (y1 + y2)) - (k * (x1 + x2)) * (y3 + y4) -
              (x3 + x4) * (k * (y1 + y2)) + (x3 + x4) * (y3 + y4) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          have s2 : (k * (x1 + x2)) * (k * (y1 + y2)) = (k * k) * (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2) := by
            have hxy : (x1 + x2) * (y1 + y2) = x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
            calc (k * (x1 + x2)) * (k * (y1 + y2))
              _ = (k * k) * ((x1 + x2) * (y1 + y2)) := by ac_rfl
              _ = (k * k) * (x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2) := by rw [hxy]
          have s3 : (k * (x1 + x2)) * (y3 + y4) = k * (x1 * y3 + x1 * y4 + x2 * y3 + x2 * y4) := by
            have hxy : (x1 + x2) * (y3 + y4) = x1 * y3 + x1 * y4 + x2 * y3 + x2 * y4 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
            rw [Int.mul_assoc, hxy]
          have s4 : (x3 + x4) * (k * (y1 + y2)) = k * (y1 * x3 + y1 * x4 + y2 * x3 + y2 * x4) := by
            have hxy : (y1 + y2) * (x3 + x4) = y1 * x3 + y1 * x4 + y2 * x3 + y2 * x4 := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
            calc (x3 + x4) * (k * (y1 + y2))
              _ = k * ((y1 + y2) * (x3 + x4)) := by ac_rfl
              _ = k * (y1 * x3 + y1 * x4 + y2 * x3 + y2 * x4) := by rw [hxy]
          rw [s1, s2, s3, s4]
          have hsub : k * (x1 * y3 + x1 * y4 + x2 * y3 + x2 * y4) +
                      k * (y1 * x3 + y1 * x4 + y2 * x3 + y2 * x4) =
                      k * (x1 * y3 + x1 * y4 + x2 * y3 + x2 * y4 + y1 * x3 + y1 * x4 + y2 * x3 + y2 * x4) := by
            rw [← Int.mul_add]; congr 1; omega
          omega
        rw [hf 10, hf 6]; simp only [Int.mul_add]; omega
      exact hring _ _ _ _ _ _ _ _
    rw [sumRange_congr hc,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq' N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq' N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq' N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq' N ib id (by omega) (by omega),
        sumRange_bInt_shift_eq' N ia (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq' N ia (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq' N ib (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq' N ib (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq' N ic (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq' N ic (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq' N id (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq' N id (2 * ib - ia) (by omega) (by omega)]
    unfold ovCount; dsimp only [ia, ib, ic, id]
    rw [bInt_iff (show ((a : Int) = c) ↔ a = c by omega),
        bInt_iff (show ((a : Int) = d) ↔ a = d by omega),
        bInt_iff (show ((b : Int) = c) ↔ b = c by omega),
        bInt_iff (show ((b : Int) = d) ↔ b = d by omega),
        bInt_iff (show ((a : Int) = 2 * c - d) ↔ 2 * (c : Int) - d = a by omega),
        bInt_iff (show ((a : Int) = 2 * d - c) ↔ 2 * (d : Int) - c = a by omega),
        bInt_iff (show ((b : Int) = 2 * c - d) ↔ 2 * (c : Int) - d = b by omega),
        bInt_iff (show ((b : Int) = 2 * d - c) ↔ 2 * (d : Int) - c = b by omega),
        bInt_iff (show ((c : Int) = 2 * a - b) ↔ 2 * (a : Int) - b = c by omega),
        bInt_iff (show ((c : Int) = 2 * b - a) ↔ 2 * (b : Int) - a = c by omega),
        bInt_iff (show ((d : Int) = 2 * a - b) ↔ 2 * (a : Int) - b = d by omega),
        bInt_iff (show ((d : Int) = 2 * b - a) ↔ 2 * (b : Int) - a = d by omega)]
    omega
  unfold qMat qPair crossCount at hbase
  unfold qMat10 qPair10 crossCount
  simp only [w0, w0_10] at hbase ⊢
  omega

/-! ## Section 3. Exact Affine-Invariant 52-Point Cramer Reduction (`sum|R10| = 416 ≤ 478`) -/

def rPair10 (a b c d : Nat) : Int :=
  muTen (unionRow2 (.two a b) (.two c d)) - qPair10 a b c d

theorem rPair10_symm {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    rPair10 a b c d = rPair10 c d a b := by
  unfold rPair10
  have hI : Row2.valid N (.two a b) := ⟨hab, hb⟩
  have hJ : Row2.valid N (.two c d) := ⟨hcd, hd⟩
  rw [unionRow2_symm hI hJ, ← qMat10_two_two hab hb hcd hd,
      qMat10_symm, qMat10_two_two hcd hd hab hb]

theorem rPair10_diag {a b : Nat} (hab : a < b) : rPair10 a b a b = 478 := by
  unfold rPair10
  have hu : unionRow2 (.two a b) (.two a b) = .s2 a b :=
    unionRow2_self (N := b + 1) (I := .two a b) ⟨hab, Nat.lt_succ_self b⟩
  rw [hu]
  dsimp only [muTen, qPair10, ovCount, crossCount, shadowSum, pairEE]
  rw [bInt_pos (show a = a from rfl), bInt_neg (show ¬ a = b by omega),
      bInt_neg (show ¬ b = a by omega), bInt_pos (show b = b from rfl),
      bInt_neg (show ¬ a + b = 2 * a by omega), bInt_neg (show ¬ a + b = 2 * b by omega),
      bInt_neg (show ¬ 2 * (a : Int) - b = a by omega), bInt_neg (show ¬ 2 * (b : Int) - a = a by omega),
      bInt_neg (show ¬ 2 * (a : Int) - b = b by omega), bInt_neg (show ¬ 2 * (b : Int) - a = b by omega),
      bInt_pos (show a + b = a + b from rfl),
      bInt_pos (show 2 * (a : Int) - b = 2 * a - b from rfl),
      bInt_neg (show ¬ 2 * (a : Int) - b = 2 * b - a by omega),
      bInt_neg (show ¬ 2 * (b : Int) - a = 2 * a - b by omega),
      bInt_pos (show 2 * (b : Int) - a = 2 * b - a from rfl),
      bInt_pos (show b - a = b - a from rfl),
      bInt_neg (show ¬ b - a = 2 * (b - a) by omega),
      bInt_pos (show 2 * a + b = 2 * a + b from rfl),
      bInt_neg (show ¬ 2 * a + b = a + 2 * b by omega),
      bInt_neg (show ¬ a + 2 * b = 2 * a + b by omega),
      bInt_pos (show a + 2 * b = a + 2 * b from rfl)]
  omega

/-- Insert an integer into a sorted deduplicated list of length ≤ 3. -/
def ins4 (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: ins4 x ys

/-- Exact rational residual `rPair10Rat p q` evaluated in `ℤ` at `(a, b) = (0, 60)` and `(c, d) = (p, q)`. -/
def sort4Int (x0 x1 x2 x3 : Int) : List Int :=
  ins4 x3 (ins4 x2 (ins4 x1 [x0]))

def muTenInt : List Int → Int
  | [] => 60000
  | [_] => 6000
  | [_, _] => 600
  | [x, y, z] => if x + z = 2 * y then 0 else 60
  | [x, y, z, w] =>
      if x + z = 2 * y ∨ x + w = 2 * y ∨ x + w = 2 * z ∨ y + w = 2 * z then 0
      else 6 + 2 * bInt (x + w = y + z) + (pairEE x y z w + pairEE x z y w + pairEE x w y z)
  | _ => 0

def ovCountInt (a b c d : Int) : Int :=
  bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d)

def crossCountInt (a b c d : Int) : Int :=
  bInt (a + b = 2 * c) + bInt (a + b = 2 * d) +
  bInt (c + d = 2 * a) + bInt (c + d = 2 * b) +
  bInt (2 * a - b = c) + bInt (2 * b - a = c) +
  bInt (2 * a - b = d) + bInt (2 * b - a = d) +
  bInt (2 * c - d = a) + bInt (2 * d - c = a) +
  bInt (2 * c - d = b) + bInt (2 * d - c = b)

def shadowSumInt (a b c d : Int) : Int :=
  2 * bInt (a + b = c + d) + pairEE a b c d +
  2 * bInt (b - a = d - c) + bInt (b - a = 2 * (d - c)) + bInt (d - c = 2 * (b - a)) +
  bInt (2 * a + b = 2 * c + d) + bInt (2 * a + b = c + 2 * d) +
  bInt (a + 2 * b = 2 * c + d) + bInt (a + 2 * b = c + 2 * d)

def rPair10Int (a b c d : Int) : Int :=
  muTenInt (sort4Int a b c d) -
  (6 + 54 * ovCountInt a b c d - 6 * crossCountInt a b c d + shadowSumInt a b c d)

def rPair10Rat (p q : Int) : Int := rPair10Int 0 60 p q

/-- The exact 52 off-diagonal rational intersections at scale `60` of the 28 lines. -/
def pts52 : List (Int × Int) := [
  (-240, -120), (-240, -60), (-180, -60), (-180, 120), (-120, -60), (-120, 0),
  (-120, 120), (-90, -60), (-90, 30), (-60, -30), (-60, 0), (-60, 30),
  (-60, 60), (-60, 90), (-60, 120), (-60, 180), (-60, 240), (-40, -20),
  (-40, 40), (-30, 0), (-30, 30), (-30, 120), (-20, 20), (-15, 15),
  (-15, 30), (0, 30), (0, 120), (12, 24), (12, 36), (15, 30),
  (20, 40), (20, 100), (24, 48), (30, 45), (30, 60), (30, 75),
  (30, 90), (30, 120), (30, 150), (36, 48), (40, 80), (45, 75),
  (60, 90), (60, 120), (60, 180), (80, 100), (90, 120), (120, 150),
  (120, 180), (120, 240), (120, 300), (180, 300)
]

/-- Exact sum of `|rPair10Rat p q|` across all 52 rational points equals `416` (`≤ 478`). -/
def sumPts52Abs : Int :=
  pts52.foldr (fun pq acc => (Int.natAbs (rPair10Rat pq.1 pq.2) : Int) + acc) 0

theorem sumPts52Abs_eq_416 : sumPts52Abs = 416 := by decide

/-- Affine line `A * c + B * d = E * a + F * b` (always translation-invariant: `A + B = E + F`). -/
structure AffLine where
  A : Int
  B : Int
  E : Int
  F : Int
  deriving DecidableEq

def AffLine.holds (L : AffLine) (a b c d : Int) : Prop :=
  L.A * c + L.B * d = L.E * a + L.F * b

def ovLinesTbl : List AffLine := [
  ⟨1, 0, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 1, 0, 1⟩
]

def apLinesTbl : List AffLine := [
  ⟨2, 0, 1, 1⟩, ⟨0, 2, 1, 1⟩, ⟨1, 1, 2, 0⟩, ⟨1, 1, 0, 2⟩,
  ⟨1, 0, 2, -1⟩, ⟨1, 0, -1, 2⟩, ⟨0, 1, 2, -1⟩, ⟨0, 1, -1, 2⟩,
  ⟨2, -1, 1, 0⟩, ⟨-1, 2, 1, 0⟩, ⟨2, -1, 0, 1⟩, ⟨-1, 2, 0, 1⟩
]

def shLinesTbl : List AffLine := [
  ⟨1, 1, 1, 1⟩, ⟨2, -1, 2, -1⟩, ⟨-1, 2, 2, -1⟩, ⟨2, -1, -1, 2⟩,
  ⟨-1, 2, -1, 2⟩, ⟨-1, 1, -1, 1⟩, ⟨-2, 2, -1, 1⟩, ⟨-1, 1, -2, 2⟩,
  ⟨2, 1, 2, 1⟩, ⟨1, 2, 2, 1⟩, ⟨2, 1, 1, 2⟩, ⟨1, 2, 1, 2⟩
]

/-- Decidable Cramer checker for a pair of translation-invariant lines `(L1, L2)`:
    certifies that every solution `(c, d)` with `a < b`, `c < d`, `(c, d) ≠ (a, b)` either
    is impossible or lands on a point `(p, q) ∈ pts52`! -/
def checkLinePair (L1 L2 : AffLine) : Bool :=
  (L1.A + L1.B == L1.E + L1.F) && (L2.A + L2.B == L2.E + L2.F) &&
  let det := L1.A * L2.B - L2.A * L1.B
  if det == 0 then
    (L2.A * L1.F != L1.A * L2.F) || (L2.B * L1.F != L1.B * L2.F)
  else
    let nc := L1.F * L2.B - L2.F * L1.B
    let nd := L1.A * L2.F - L2.A * L1.F
    let (det', nc', nd') := if 0 < det then (det, nc, nd) else (-det, -nc, -nd)
    if nd' ≤ nc' then true
    else if nc' == 0 && nd' == det' then true
    else (60 * nc') % det' == 0 && (60 * nd') % det' == 0 &&
         pts52.contains ((60 * nc') / det', (60 * nd') / det')

def ovApPairs : List (AffLine × AffLine) :=
  ovLinesTbl.flatMap fun L1 => apLinesTbl.map fun L2 => (L1, L2)

def ovShPairs : List (AffLine × AffLine) :=
  ovLinesTbl.flatMap fun L1 => shLinesTbl.map fun L2 => (L1, L2)

def apApPairs : List (AffLine × AffLine) :=
  (List.range 12).flatMap fun i =>
    (List.range 12).flatMap fun j =>
      if i < j then [(apLinesTbl.getD i ⟨0,0,0,0⟩, apLinesTbl.getD j ⟨0,0,0,0⟩)] else []

def apShPairsA : List (AffLine × AffLine) :=
  (apLinesTbl.take 6).flatMap fun L1 => shLinesTbl.map fun L2 => (L1, L2)

def apShPairsB : List (AffLine × AffLine) :=
  (apLinesTbl.drop 6).flatMap fun L1 => shLinesTbl.map fun L2 => (L1, L2)

def allLinePairs306 : List (AffLine × AffLine) :=
  ovApPairs ++ ovShPairs ++ apApPairs ++ (apShPairsA ++ apShPairsB)

private theorem ovApPairs_ok : ovApPairs.all (fun p => checkLinePair p.1 p.2) = true := by decide
private theorem ovShPairs_ok : ovShPairs.all (fun p => checkLinePair p.1 p.2) = true := by decide
private theorem apApPairs_ok : apApPairs.all (fun p => checkLinePair p.1 p.2) = true := by decide
private theorem apShPairsA_ok : apShPairsA.all (fun p => checkLinePair p.1 p.2) = true := by decide
private theorem apShPairsB_ok : apShPairsB.all (fun p => checkLinePair p.1 p.2) = true := by decide

theorem allLinePairs306_ok : allLinePairs306.all (fun p => checkLinePair p.1 p.2) = true := by
  unfold allLinePairs306
  simp only [List.all_append, ovApPairs_ok, ovShPairs_ok, apApPairs_ok, apShPairsA_ok, apShPairsB_ok,
    Bool.and_self]

/-- Universal integer Cramer's rule theorem: if `checkLinePair L1 L2 = true` and `(a, b, c, d)`
    satisfies both lines with `a < b`, `c < d`, `¬(c = a ∧ d = b)`, then `(c, d)` lands in `pts52`! -/
theorem cramer_line_pair_hit {L1 L2 : AffLine} (hok : checkLinePair L1 L2 = true)
    {a b c d : Int} (hab : a < b) (hcd : c < d) (hne : ¬ (c = a ∧ d = b))
    (h1 : L1.holds a b c d) (h2 : L2.holds a b c d) :
    ∃ pq ∈ pts52, 60 * (c - a) = pq.1 * (b - a) ∧ 60 * (d - a) = pq.2 * (b - a) := by
  unfold checkLinePair at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨ht1, ht2⟩, hrest⟩
  -- Rewrite lines in shifted coordinates `x = c - a`, `y = d - a`, `Δ = b - a > 0`!
  let x : Int := c - a
  let y : Int := d - a
  let Δ : Int := b - a
  have hΔ : 0 < Δ := by omega
  have hxy : x < y := by omega
  have hxyn : ¬ (x = 0 ∧ y = Δ) := by intro ⟨e1, e2⟩; apply hne; omega
  have hs1 : L1.A * x + L1.B * y = L1.F * Δ := by
    unfold AffLine.holds at h1
    dsimp only [x, y, Δ]
    have hm1 : L1.A * (c - a) + L1.B * (d - a) = (L1.A * c + L1.B * d) - (L1.A + L1.B) * a := by
      rw [Int.mul_sub, Int.mul_sub, Int.add_mul]; omega
    have hm2 : L1.F * (b - a) = (L1.E * a + L1.F * b) - (L1.E + L1.F) * a := by
      rw [Int.mul_sub, Int.add_mul]; omega
    rw [hm1, hm2, h1, ht1]
  have hs2 : L2.A * x + L2.B * y = L2.F * Δ := by
    unfold AffLine.holds at h2
    dsimp only [x, y, Δ]
    have hm1 : L2.A * (c - a) + L2.B * (d - a) = (L2.A * c + L2.B * d) - (L2.A + L2.B) * a := by
      rw [Int.mul_sub, Int.mul_sub, Int.add_mul]; omega
    have hm2 : L2.F * (b - a) = (L2.E * a + L2.F * b) - (L2.E + L2.F) * a := by
      rw [Int.mul_sub, Int.add_mul]; omega
    rw [hm1, hm2, h2, ht2]
  -- Eliminate `y` and `x` via Cramer's rule!
  let det := L1.A * L2.B - L2.A * L1.B
  let nc := L1.F * L2.B - L2.F * L1.B
  let nd := L1.A * L2.F - L2.A * L1.F
  have hcx : det * x = nc * Δ := by
    have e1 := congrArg (· * L2.B) hs1
    have e2 := congrArg (· * L1.B) hs2
    dsimp only [det, nc]
    have a1 : (L1.A * x + L1.B * y) * L2.B = L1.A * L2.B * x + L1.B * L2.B * y := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have a2 : (L2.A * x + L2.B * y) * L1.B = L2.A * L1.B * x + L1.B * L2.B * y := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have a3 : L1.F * Δ * L2.B = L1.F * L2.B * Δ := by ac_rfl
    have a4 : L2.F * Δ * L1.B = L2.F * L1.B * Δ := by ac_rfl
    rw [a1, a3] at e1; rw [a2, a4] at e2
    rw [Int.sub_mul, Int.sub_mul]; omega
  have hcy : det * y = nd * Δ := by
    have e1 := congrArg (L1.A * ·) hs2
    have e2 := congrArg (L2.A * ·) hs1
    dsimp only [det, nd]
    have a1 : L1.A * (L2.A * x + L2.B * y) = L1.A * L2.A * x + L1.A * L2.B * y := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    have a2 : L2.A * (L1.A * x + L1.B * y) = L1.A * L2.A * x + L2.A * L1.B * y := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    have a3 : L1.A * (L2.F * Δ) = L1.A * L2.F * Δ := by ac_rfl
    have a4 : L2.A * (L1.F * Δ) = L2.A * L1.F * Δ := by ac_rfl
    rw [a1, a3] at e1; rw [a2, a4] at e2
    rw [Int.sub_mul, Int.sub_mul]; omega
  by_cases hdet0 : det = 0
  · exfalso
    rw [ite_eq_left hdet0] at hrest
    simp only [Bool.or_eq_true, bne_iff_ne] at hrest
    rw [hdet0, Int.zero_mul] at hcx hcy
    have hnd0 : nd = 0 := by
      rcases Int.mul_eq_zero.mp hcy.symm with h | h
      · exact h
      · omega
    have hnc0 : nc = 0 := by
      rcases Int.mul_eq_zero.mp hcx.symm with h | h
      · exact h
      · omega
    dsimp only [nc, nd] at hnc0 hnd0
    rcases hrest with hA | hB
    · apply hA; rw [Int.mul_comm L2.A L1.F, Int.mul_comm L1.A L2.F]; omega
    · apply hB; rw [Int.mul_comm L2.B L1.F, Int.mul_comm L1.B L2.F]; omega
  · rw [ite_eq_right hdet0] at hrest
    have hpos_case : ∀ (det' nc' nd' : Int),
        0 < det' → det' * x = nc' * Δ → det' * y = nd' * Δ →
        (if nd' ≤ nc' then true
         else if nc' = 0 ∧ nd' = det' then true
         else (60 * nc') % det' == 0 && (60 * nd') % det' == 0 &&
              pts52.contains ((60 * nc') / det', (60 * nd') / det')) = true →
        ∃ pq ∈ pts52, 60 * x = pq.1 * Δ ∧ 60 * y = pq.2 * Δ := by
      intro det' nc' nd' hd' hx' hy' hchk
      have hlt_ncnd : nc' < nd' := by
        have h1 : det' * x < det' * y := Int.mul_lt_mul_of_pos_left hxy hd'
        rw [hx', hy'] at h1
        exact Classical.byContradiction fun hge => by
          have : nd' * Δ ≤ nc' * Δ := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      have hnotle : ¬ (nd' ≤ nc') := by omega
      simp only [hnotle, ↓reduceIte] at hchk
      have hnotdiag : ¬ (nc' = 0 ∧ nd' = det') := by
        intro ⟨hc0, hd1⟩
        apply hxyn
        rw [hc0, Int.zero_mul] at hx'
        rw [hd1] at hy'
        have hx0 : x = 0 := by
          rcases Int.mul_eq_zero.mp hx' with h | h
          · omega
          · exact h
        have hyΔ : y = Δ := Int.eq_of_mul_eq_mul_left (by omega : det' ≠ 0) hy'
        exact ⟨hx0, hyΔ⟩
      rw [ite_eq_right hnotdiag] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hmc, hmd⟩, hmem⟩
      refine ⟨((60 * nc') / det', (60 * nd') / det'), hmem, ?_, ?_⟩
      · have hdiv : det' * ((60 * nc') / det') = 60 * nc' := Int.mul_ediv_cancel_of_emod_eq_zero hmc
        have h1 : det' * (60 * x) = det' * (((60 * nc') / det') * Δ) := by
          calc det' * (60 * x)
            _ = 60 * (det' * x) := by ac_rfl
            _ = 60 * (nc' * Δ) := by rw [hx']
            _ = (60 * nc') * Δ := by ac_rfl
            _ = (det' * ((60 * nc') / det')) * Δ := by rw [hdiv]
            _ = det' * (((60 * nc') / det') * Δ) := by ac_rfl
        exact Int.eq_of_mul_eq_mul_left (by omega : det' ≠ 0) h1
      · have hdiv : det' * ((60 * nd') / det') = 60 * nd' := Int.mul_ediv_cancel_of_emod_eq_zero hmd
        have h1 : det' * (60 * y) = det' * (((60 * nd') / det') * Δ) := by
          calc det' * (60 * y)
            _ = 60 * (det' * y) := by ac_rfl
            _ = 60 * (nd' * Δ) := by rw [hy']
            _ = (60 * nd') * Δ := by ac_rfl
            _ = (det' * ((60 * nd') / det')) * Δ := by rw [hdiv]
            _ = det' * (((60 * nd') / det') * Δ) := by ac_rfl
        exact Int.eq_of_mul_eq_mul_left (by omega : det' ≠ 0) h1
    by_cases hdp : 0 < det
    · rw [ite_eq_left hdp] at hrest
      dsimp only at hrest
      exact hpos_case det nc nd hdp hcx hcy hrest
    · rw [ite_eq_right hdp] at hrest
      dsimp only at hrest
      exact hpos_case (-det) (-nc) (-nd) (by omega)
        (by rw [Int.neg_mul, Int.neg_mul, hcx])
        (by rw [Int.neg_mul, Int.neg_mul, hcy])
        hrest

/-- Exact bridge between `rPair10` on `Nat` and `rPair10Int` on `Int`. -/
theorem rPair10_eq_rPair10Int {a b c d : Nat} (hab : a < b) (hcd : c < d) :
    rPair10 a b c d = rPair10Int a b c d := by
  have hq : qPair10 a b c d =
      6 + 54 * ovCountInt a b c d - 6 * crossCountInt a b c d + shadowSumInt a b c d := by
    unfold qPair10 ovCount ovCountInt crossCount crossCountInt shadowSum shadowSumInt
    rw [bInt_iff (show (a = c) ↔ ((a : Int) = c) by omega),
        bInt_iff (show (a = d) ↔ ((a : Int) = d) by omega),
        bInt_iff (show (b = c) ↔ ((b : Int) = c) by omega),
        bInt_iff (show (b = d) ↔ ((b : Int) = d) by omega),
        bInt_iff (show (a + b = 2 * c) ↔ ((a : Int) + b = 2 * c) by omega),
        bInt_iff (show (a + b = 2 * d) ↔ ((a : Int) + b = 2 * d) by omega),
        bInt_iff (show (c + d = 2 * a) ↔ ((c : Int) + d = 2 * a) by omega),
        bInt_iff (show (c + d = 2 * b) ↔ ((c : Int) + d = 2 * b) by omega),
        bInt_iff (show (a + b = c + d) ↔ ((a : Int) + b = c + d) by omega),
        bInt_iff (show (b - a = d - c) ↔ ((b : Int) - a = d - c) by omega),
        bInt_iff (show (b - a = 2 * (d - c)) ↔ ((b : Int) - a = 2 * (d - c)) by omega),
        bInt_iff (show (d - c = 2 * (b - a)) ↔ ((d : Int) - c = 2 * (b - a)) by omega),
        bInt_iff (show (2 * a + b = 2 * c + d) ↔ (2 * (a : Int) + b = 2 * c + d) by omega),
        bInt_iff (show (2 * a + b = c + 2 * d) ↔ (2 * (a : Int) + b = c + 2 * d) by omega),
        bInt_iff (show (a + 2 * b = 2 * c + d) ↔ ((a : Int) + 2 * b = 2 * c + d) by omega),
        bInt_iff (show (a + 2 * b = c + 2 * d) ↔ ((a : Int) + 2 * b = c + 2 * d) by omega)]
  have hm : muTen (unionRow2 (.two a b) (.two c d)) = muTenInt (sort4Int a b c d) := by
    have h4 : ∀ x y z w : Nat, muTen (.s4 x y z w) = muTenInt [x, y, z, w] := by
      intro x y z w; dsimp only [muTen, muTenInt, smm4, see4]
      by_cases hap : (x + z = 2 * y) ∨ (x + w = 2 * y) ∨ (x + w = 2 * z) ∨ (y + w = 2 * z)
      · have hb : ((x + z == 2 * y) || (x + w == 2 * y) || (x + w == 2 * z) || (y + w == 2 * z)) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]; omega
        have hi : (x : Int) + z = 2 * y ∨ (x : Int) + w = 2 * y ∨ (x : Int) + w = 2 * z ∨ (y : Int) + w = 2 * z := by omega
        rw [hb, ite_eq_left hi]; rfl
      · have hb : ((x + z == 2 * y) || (x + w == 2 * y) || (x + w == 2 * z) || (y + w == 2 * z)) = false := by
          cases h : ((x + z == 2 * y) || (x + w == 2 * y) || (x + w == 2 * z) || (y + w == 2 * z))
          · rfl
          · exfalso; apply hap; simp only [Bool.or_eq_true, beq_iff_eq] at h; omega
        have hi : ¬ ((x : Int) + z = 2 * y ∨ (x : Int) + w = 2 * y ∨ (x : Int) + w = 2 * z ∨ (y : Int) + w = 2 * z) := by omega
        rw [hb, ite_eq_right hi]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bInt_iff (show (x + w = y + z) ↔ ((x : Int) + w = y + z) by omega)]
    have h3 : ∀ x y z : Nat, muTen (.s3 x y z) = muTenInt [x, y, z] := by
      intro x y z; dsimp only [muTen, muTenInt]
      by_cases hap : x + z = 2 * y
      · rw [beq_iff_eq.mpr hap, ite_eq_left (show (x : Int) + z = 2 * y by omega)]; rfl
      · rw [beq_false_of_ne hap, ite_eq_right (show ¬ ((x : Int) + z = 2 * y) by omega)]; rfl
    dsimp only [unionRow2, Supp4.ofRow2, sort4Int]
    by_cases hca : c < a
    · by_cases hda : d < a
      · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
        exact h4 c d a b
      · by_cases hda_eq : d = a
        · subst hda_eq
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
          exact h3 c d b
        · by_cases hdb : d < b
          · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
            exact h4 c a d b
          · by_cases hdb_eq : d = b
            · subst hdb_eq
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
              exact h3 c a d
            · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
              exact h4 c a b d
    · by_cases hca_eq : c = a
      · subst hca_eq
        by_cases hdb : d < b
        · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
          exact h3 c d b
        · by_cases hdb_eq : d = b
          · subst hdb_eq
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
            rfl
          · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
            exact h3 c b d
      · by_cases hcb : c < b
        · by_cases hdb : d < b
          · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
            exact h4 a c d b
          · by_cases hdb_eq : d = b
            · subst hdb_eq
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
              exact h3 a c d
            · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
              exact h4 a c b d
        · by_cases hcb_eq : c = b
          · subst hcb_eq
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
            exact h3 a c d
          · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert, ins4])
            exact h4 a b c d
  unfold rPair10 rPair10Int; rw [hm, hq]

/-- **Exact Affine Invariance of `rPair10Int`**:
    For ANY `a < b` and `c, d ∈ ℤ` satisfying `60*(c - a) = p*(b - a)` and `60*(d - a) = q*(b - a)`,
    `rPair10Int a b c d = rPair10Rat p q` identically! -/
theorem rPair10Int_affine {a b c d p q : Int} (hab : a < b)
    (hp : 60 * (c - a) = p * (b - a)) (hq : 60 * (d - a) = q * (b - a)) :
    rPair10Int a b c d = rPair10Rat p q := by
  let Δ : Int := b - a
  have hΔ : 0 < Δ := by omega
  -- Universal affine equality & strict-order transfer lemmas:
  have hlin : ∀ (k0 k1 k2 k3 : Int), k0 + k1 + k2 + k3 = 0 →
      (k0 * a + k1 * b + k2 * c + k3 * d = 0 ↔ 60 * k1 + p * k2 + q * k3 = 0) := by
    intro k0 k1 k2 k3 hsum
    have hexp : 60 * (k0 * a + k1 * b + k2 * c + k3 * d) = (60 * k1 + p * k2 + q * k3) * Δ := by
      have h1 : k0 * a + k1 * b + k2 * c + k3 * d = k1 * (b - a) + k2 * (c - a) + k3 * (d - a) := by
        have hk0 : k0 = -(k1 + k2 + k3) := by omega
        rw [hk0, Int.neg_mul, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
      rw [h1, Int.mul_add, Int.mul_add]
      have s1 : 60 * (k1 * (b - a)) = (60 * k1) * Δ := by dsimp only [Δ]; ac_rfl
      have s2 : 60 * (k2 * (c - a)) = (p * k2) * Δ := by
        calc 60 * (k2 * (c - a))
          _ = k2 * (60 * (c - a)) := by ac_rfl
          _ = k2 * (p * (b - a)) := by rw [hp]
          _ = (p * k2) * Δ := by dsimp only [Δ]; ac_rfl
      have s3 : 60 * (k3 * (d - a)) = (q * k3) * Δ := by
        calc 60 * (k3 * (d - a))
          _ = k3 * (60 * (d - a)) := by ac_rfl
          _ = k3 * (q * (b - a)) := by rw [hq]
          _ = (q * k3) * Δ := by dsimp only [Δ]; ac_rfl
      rw [s1, s2, s3, Int.add_mul, Int.add_mul]
    constructor
    · intro h0
      have hmul : (60 * k1 + p * k2 + q * k3) * Δ = 0 := by rw [← hexp, h0, Int.mul_zero]
      rcases Int.mul_eq_zero.mp hmul with h | h
      · exact h
      · omega
    · intro h0
      have hmul : 60 * (k0 * a + k1 * b + k2 * c + k3 * d) = 0 := by rw [hexp, h0, Int.zero_mul]
      omega
  have hlt : ∀ (k0 k1 k2 k3 : Int), k0 + k1 + k2 + k3 = 0 →
      (k0 * a + k1 * b + k2 * c + k3 * d < 0 ↔ 60 * k1 + p * k2 + q * k3 < 0) := by
    intro k0 k1 k2 k3 hsum
    have hexp : 60 * (k0 * a + k1 * b + k2 * c + k3 * d) = (60 * k1 + p * k2 + q * k3) * Δ := by
      have h1 : k0 * a + k1 * b + k2 * c + k3 * d = k1 * (b - a) + k2 * (c - a) + k3 * (d - a) := by
        have hk0 : k0 = -(k1 + k2 + k3) := by omega
        rw [hk0, Int.neg_mul, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
      rw [h1, Int.mul_add, Int.mul_add]
      have s1 : 60 * (k1 * (b - a)) = (60 * k1) * Δ := by dsimp only [Δ]; ac_rfl
      have s2 : 60 * (k2 * (c - a)) = (p * k2) * Δ := by
        calc 60 * (k2 * (c - a))
          _ = k2 * (60 * (c - a)) := by ac_rfl
          _ = k2 * (p * (b - a)) := by rw [hp]
          _ = (p * k2) * Δ := by dsimp only [Δ]; ac_rfl
      have s3 : 60 * (k3 * (d - a)) = (q * k3) * Δ := by
        calc 60 * (k3 * (d - a))
          _ = k3 * (60 * (d - a)) := by ac_rfl
          _ = k3 * (q * (b - a)) := by rw [hq]
          _ = (q * k3) * Δ := by dsimp only [Δ]; ac_rfl
      rw [s1, s2, s3, Int.add_mul, Int.add_mul]
    constructor
    · intro hneg
      have hmul : (60 * k1 + p * k2 + q * k3) * Δ < 0 := by rw [← hexp]; omega
      exact Classical.byContradiction fun hge => by
        have : 0 ≤ (60 * k1 + p * k2 + q * k3) * Δ := Int.mul_nonneg (by omega) (by omega)
        omega
    · intro hneg
      have hmul : (60 * k1 + p * k2 + q * k3) * Δ < 0 := by
        have hpos : 0 < (-(60 * k1 + p * k2 + q * k3)) * Δ := Int.mul_pos (by omega) hΔ
        rw [Int.neg_mul] at hpos; omega
      omega
  -- Instantiate affine transfer on any `bInt` expression!
  have bEq : ∀ (k0 k1 k2 k3 : Int), k0 + k1 + k2 + k3 = 0 →
      ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (P ↔ k0 * a + k1 * b + k2 * c + k3 * d = 0) →
      (Q ↔ 60 * k1 + p * k2 + q * k3 = 0) →
      bInt P = bInt Q := fun k0 k1 k2 k3 hs _ _ _ _ hP hQ =>
    bInt_iff ((hP.trans (hlin k0 k1 k2 k3 hs)).trans hQ.symm)
  -- Transfer `ovCountInt`, `crossCountInt`, `shadowSumInt`, and `muTenInt (sort4Int ...)`!
  have hpairEE_tr : ∀ (x1 x2 y1 y2 u1 u2 v1 v2 : Int),
      (∀ (c1 c2 c3 c4 : Int), c1 + c2 + c3 + c4 = 0 →
        (c1 * x1 + c2 * x2 + c3 * y1 + c4 * y2 = 0 ↔ c1 * u1 + c2 * u2 + c3 * v1 + c4 * v2 = 0)) →
      pairEE x1 x2 y1 y2 = pairEE u1 u2 v1 v2 := by
    intro x1 x2 y1 y2 u1 u2 v1 v2 htr
    unfold pairEE
    rw [bInt_iff (show (2 * x1 - x2 = 2 * y1 - y2) ↔ (2 * u1 - u2 = 2 * v1 - v2) by
          have := htr 2 (-1) (-2) 1 (by decide); omega),
        bInt_iff (show (2 * x1 - x2 = 2 * y2 - y1) ↔ (2 * u1 - u2 = 2 * v2 - v1) by
          have := htr 2 (-1) 1 (-2) (by decide); omega),
        bInt_iff (show (2 * x2 - x1 = 2 * y1 - y2) ↔ (2 * u2 - u1 = 2 * v1 - v2) by
          have := htr (-1) 2 (-2) 1 (by decide); omega),
        bInt_iff (show (2 * x2 - x1 = 2 * y2 - y1) ↔ (2 * u2 - u1 = 2 * v2 - v1) by
          have := htr (-1) 2 1 (-2) (by decide); omega)]
  have hlin0 : ∀ (k0 k1 k2 k3 : Int), k0 + k1 + k2 + k3 = 0 →
      (k0 * a + k1 * b + k2 * c + k3 * d = 0 ↔ k0 * 0 + k1 * 60 + k2 * p + k3 * q = 0) := by
    intro k0 k1 k2 k3 hs
    have h := hlin k0 k1 k2 k3 hs
    have heq : k0 * 0 + k1 * 60 + k2 * p + k3 * q = 60 * k1 + p * k2 + q * k3 := by
      have c1 : k1 * 60 = 60 * k1 := Int.mul_comm _ _
      have c2 : k2 * p = p * k2 := Int.mul_comm _ _
      have c3 : k3 * q = q * k3 := Int.mul_comm _ _
      rw [Int.mul_zero, Int.zero_add, c1, c2, c3]
    rw [heq]; exact h
  have hov : ovCountInt a b c d = ovCountInt 0 60 p q := by
    unfold ovCountInt
    rw [bEq 1 0 (-1) 0 (by decide) (a = c) (0 = p) (by omega) (by omega),
        bEq 1 0 0 (-1) (by decide) (a = d) (0 = q) (by omega) (by omega),
        bEq 0 1 (-1) 0 (by decide) (b = c) (60 = p) (by omega) (by omega),
        bEq 0 1 0 (-1) (by decide) (b = d) (60 = q) (by omega) (by omega)]
  have hcr : crossCountInt a b c d = crossCountInt 0 60 p q := by
    unfold crossCountInt
    rw [bEq 1 1 (-2) 0 (by decide) (a + b = 2 * c) (0 + 60 = 2 * p) (by omega) (by omega),
        bEq 1 1 0 (-2) (by decide) (a + b = 2 * d) (0 + 60 = 2 * q) (by omega) (by omega),
        bEq (-2) 0 1 1 (by decide) (c + d = 2 * a) (p + q = 2 * 0) (by omega) (by omega),
        bEq 0 (-2) 1 1 (by decide) (c + d = 2 * b) (p + q = 2 * 60) (by omega) (by omega),
        bEq 2 (-1) (-1) 0 (by decide) (2 * a - b = c) (2 * 0 - 60 = p) (by omega) (by omega),
        bEq (-1) 2 (-1) 0 (by decide) (2 * b - a = c) (2 * 60 - 0 = p) (by omega) (by omega),
        bEq 2 (-1) 0 (-1) (by decide) (2 * a - b = d) (2 * 0 - 60 = q) (by omega) (by omega),
        bEq (-1) 2 0 (-1) (by decide) (2 * b - a = d) (2 * 60 - 0 = q) (by omega) (by omega),
        bEq (-1) 0 2 (-1) (by decide) (2 * c - d = a) (2 * p - q = 0) (by omega) (by omega),
        bEq (-1) 0 (-1) 2 (by decide) (2 * d - c = a) (2 * q - p = 0) (by omega) (by omega),
        bEq 0 (-1) 2 (-1) (by decide) (2 * c - d = b) (2 * p - q = 60) (by omega) (by omega),
        bEq 0 (-1) (-1) 2 (by decide) (2 * d - c = b) (2 * q - p = 60) (by omega) (by omega)]
  have hsh : shadowSumInt a b c d = shadowSumInt 0 60 p q := by
    unfold shadowSumInt
    rw [bEq 1 1 (-1) (-1) (by decide) (a + b = c + d) (0 + 60 = p + q) (by omega) (by omega),
        hpairEE_tr a b c d 0 60 p q hlin0,
        bEq (-1) 1 1 (-1) (by decide) (b - a = d - c) (60 - 0 = q - p) (by omega) (by omega),
        bEq (-1) 1 2 (-2) (by decide) (b - a = 2 * (d - c)) (60 - 0 = 2 * (q - p)) (by omega) (by omega),
        bEq 2 (-2) (-1) 1 (by decide) (d - c = 2 * (b - a)) (q - p = 2 * (60 - 0)) (by omega) (by omega),
        bEq 2 1 (-2) (-1) (by decide) (2 * a + b = 2 * c + d) (2 * 0 + 60 = 2 * p + q) (by omega) (by omega),
        bEq 2 1 (-1) (-2) (by decide) (2 * a + b = c + 2 * d) (2 * 0 + 60 = p + 2 * q) (by omega) (by omega),
        bEq 1 2 (-2) (-1) (by decide) (a + 2 * b = 2 * c + d) (0 + 2 * 60 = 2 * p + q) (by omega) (by omega),
        bEq 1 2 (-1) (-2) (by decide) (a + 2 * b = c + 2 * d) (0 + 2 * 60 = p + 2 * q) (by omega) (by omega)]
  -- Transfer `muTenInt (sort4Int a b c d) = muTenInt (sort4Int 0 60 p q)` via affine order!
  have hmu : muTenInt (sort4Int a b c d) = muTenInt (sort4Int 0 60 p q) := by
    have hmu4 : ∀ (x0 x1 x2 x3 u0 u1 u2 u3 : Int),
        (∀ (k0 k1 k2 k3 : Int), k0 + k1 + k2 + k3 = 0 →
          (k0 * x0 + k1 * x1 + k2 * x2 + k3 * x3 = 0 ↔ k0 * u0 + k1 * u1 + k2 * u2 + k3 * u3 = 0)) →
        muTenInt [x0, x1, x2, x3] = muTenInt [u0, u1, u2, u3] := by
      intro x0 x1 x2 x3 u0 u1 u2 u3 ht
      dsimp only [muTenInt]
      have e1 : x0 + x2 = 2 * x1 ↔ u0 + u2 = 2 * u1 := by have := ht 1 (-2) 1 0 (by decide); omega
      have e2 : x0 + x3 = 2 * x1 ↔ u0 + u3 = 2 * u1 := by have := ht 1 (-2) 0 1 (by decide); omega
      have e3 : x0 + x3 = 2 * x2 ↔ u0 + u3 = 2 * u2 := by have := ht 1 0 (-2) 1 (by decide); omega
      have e4 : x1 + x3 = 2 * x2 ↔ u1 + u3 = 2 * u2 := by have := ht 0 1 (-2) 1 (by decide); omega
      have e5 : x0 + x3 = x1 + x2 ↔ u0 + u3 = u1 + u2 := by have := ht 1 (-1) (-1) 1 (by decide); omega
      have h1 := hpairEE_tr x0 x1 x2 x3 u0 u1 u2 u3 ht
      have h2 := hpairEE_tr x0 x2 x1 x3 u0 u2 u1 u3 (fun c0 c1 c2 c3 hs => by
        have := ht c0 c2 c1 c3 (by omega); omega)
      have h3 := hpairEE_tr x0 x3 x1 x2 u0 u3 u1 u2 (fun c0 c1 c2 c3 hs => by
        have := ht c0 c2 c3 c1 (by omega); omega)
      by_cases hp1 : x0 + x2 = 2 * x1 ∨ x0 + x3 = 2 * x1 ∨ x0 + x3 = 2 * x2 ∨ x1 + x3 = 2 * x2
      · have hp2 : u0 + u2 = 2 * u1 ∨ u0 + u3 = 2 * u1 ∨ u0 + u3 = 2 * u2 ∨ u1 + u3 = 2 * u2 := by
          rcases hp1 with h | h | h | h
          · exact Or.inl (e1.mp h)
          · exact Or.inr (Or.inl (e2.mp h))
          · exact Or.inr (Or.inr (Or.inl (e3.mp h)))
          · exact Or.inr (Or.inr (Or.inr (e4.mp h)))
        rw [ite_eq_left hp1, ite_eq_left hp2]
      · have hp2 : ¬ (u0 + u2 = 2 * u1 ∨ u0 + u3 = 2 * u1 ∨ u0 + u3 = 2 * u2 ∨ u1 + u3 = 2 * u2) := by
          intro h; apply hp1
          rcases h with h | h | h | h
          · exact Or.inl (e1.mpr h)
          · exact Or.inr (Or.inl (e2.mpr h))
          · exact Or.inr (Or.inr (Or.inl (e3.mpr h)))
          · exact Or.inr (Or.inr (Or.inr (e4.mpr h)))
        rw [ite_eq_right hp1, ite_eq_right hp2, bInt_iff e5, h1, h2, h3]
    have hmu3 : ∀ (x0 x1 x2 u0 u1 u2 : Int),
        (x0 + x2 = 2 * x1 ↔ u0 + u2 = 2 * u1) →
        muTenInt [x0, x1, x2] = muTenInt [u0, u1, u2] := by
      intro x0 x1 x2 u0 u1 u2 he; dsimp only [muTenInt]
      by_cases h : x0 + x2 = 2 * x1
      · rw [ite_eq_left h, ite_eq_left (he.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.mpr h'))]
    -- Compare every pair of `{a, b, c, d}` identically with `{0, 60, p, q}`!
    have ca_lt : c < a ↔ p < 0 := by have := hlt (-1) 0 1 0 (by decide); omega
    have ca_eq : c = a ↔ p = 0 := by have := hlin (-1) 0 1 0 (by decide); omega
    have cb_lt : c < b ↔ p < 60 := by have := hlt 0 (-1) 1 0 (by decide); omega
    have cb_eq : c = b ↔ p = 60 := by have := hlin 0 (-1) 1 0 (by decide); omega
    have da_lt : d < a ↔ q < 0 := by have := hlt (-1) 0 0 1 (by decide); omega
    have da_eq : d = a ↔ q = 0 := by have := hlin (-1) 0 0 1 (by decide); omega
    have db_lt : d < b ↔ q < 60 := by have := hlt 0 (-1) 0 1 (by decide); omega
    have db_eq : d = b ↔ q = 60 := by have := hlin 0 (-1) 0 1 (by decide); omega
    have dc_lt : d < c ↔ q < p := by have := hlt 0 0 (-1) 1 (by decide); omega
    have dc_eq : d = c ↔ q = p := by have := hlin 0 0 (-1) 1 (by decide); omega
    dsimp only [sort4Int, ins4]
    have hnotba : ¬ (b < a) := by omega
    have hneba : ¬ (b = a) := by omega
    have hnot60 : ¬ ((60 : Int) < 0) := by decide
    have hne60 : ¬ ((60 : Int) = 0) := by decide
    rw [ite_eq_right hnotba, ite_eq_right hneba, ite_eq_right hnot60, ite_eq_right hne60]
    dsimp only [ins4]
    by_cases h1 : c < a
    · rw [ite_eq_left h1, ite_eq_left (ca_lt.mp h1)]; dsimp only [ins4]
      by_cases h2 : d < c
      · rw [ite_eq_left h2, ite_eq_left (dc_lt.mp h2)]
        exact hmu4 d c a b q p 0 60 (fun k0 k1 k2 k3 hs => by have := hlin0 k2 k3 k1 k0 (by omega); omega)
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (dc_lt.mpr h))]
        by_cases h2e : d = c
        · rw [ite_eq_left h2e, ite_eq_left (dc_eq.mp h2e)]
          exact hmu3 c a b p 0 60 (by have := hlin0 (-2) 1 1 0 (by decide); omega)
        · rw [ite_eq_right h2e, ite_eq_right (fun h => h2e (dc_eq.mpr h))]
          by_cases h3 : d < a
          · rw [ite_eq_left h3, ite_eq_left (da_lt.mp h3)]
            exact hmu4 c d a b p q 0 60 (fun k0 k1 k2 k3 hs => by have := hlin0 k2 k3 k0 k1 (by omega); omega)
          · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (da_lt.mpr h))]
            by_cases h3e : d = a
            · rw [ite_eq_left h3e, ite_eq_left (da_eq.mp h3e)]
              exact hmu3 c a b p 0 60 (by have := hlin0 (-2) 1 1 0 (by decide); omega)
            · rw [ite_eq_right h3e, ite_eq_right (fun h => h3e (da_eq.mpr h))]
              by_cases h4 : d < b
              · rw [ite_eq_left h4, ite_eq_left (db_lt.mp h4)]
                exact hmu4 c a d b p 0 q 60 (fun k0 k1 k2 k3 hs => by have := hlin0 k1 k3 k0 k2 (by omega); omega)
              · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (db_lt.mpr h))]
                by_cases h4e : d = b
                · rw [ite_eq_left h4e, ite_eq_left (db_eq.mp h4e)]
                  exact hmu3 c a b p 0 60 (by have := hlin0 (-2) 1 1 0 (by decide); omega)
                · rw [ite_eq_right h4e, ite_eq_right (fun h => h4e (db_eq.mpr h))]
                  exact hmu4 c a b d p 0 60 q (fun k0 k1 k2 k3 hs => by have := hlin0 k1 k2 k0 k3 (by omega); omega)
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (ca_lt.mpr h))]
      by_cases h1e : c = a
      · rw [ite_eq_left h1e, ite_eq_left (ca_eq.mp h1e)]; dsimp only [ins4]
        by_cases h2 : d < a
        · rw [ite_eq_left h2, ite_eq_left (da_lt.mp h2)]
          exact hmu3 d a b q 0 60 (by have := hlin0 (-2) 1 0 1 (by decide); omega)
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (da_lt.mpr h))]
          by_cases h2e : d = a
          · rw [ite_eq_left h2e, ite_eq_left (da_eq.mp h2e)]; rfl
          · rw [ite_eq_right h2e, ite_eq_right (fun h => h2e (da_eq.mpr h))]
            by_cases h3 : d < b
            · rw [ite_eq_left h3, ite_eq_left (db_lt.mp h3)]
              exact hmu3 a d b 0 q 60 (by have := hlin0 1 1 0 (-2) (by decide); omega)
            · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (db_lt.mpr h))]
              by_cases h3e : d = b
              · rw [ite_eq_left h3e, ite_eq_left (db_eq.mp h3e)]; rfl
              · rw [ite_eq_right h3e, ite_eq_right (fun h => h3e (db_eq.mpr h))]
                exact hmu3 a b d 0 60 q (by have := hlin0 1 (-2) 0 1 (by decide); omega)
      · rw [ite_eq_right h1e, ite_eq_right (fun h => h1e (ca_eq.mpr h))]; dsimp only [ins4]
        by_cases h2 : c < b
        · rw [ite_eq_left h2, ite_eq_left (cb_lt.mp h2)]; dsimp only [ins4]
          by_cases h3 : d < a
          · rw [ite_eq_left h3, ite_eq_left (da_lt.mp h3)]
            exact hmu4 d a c b q 0 p 60 (fun k0 k1 k2 k3 hs => by have := hlin0 k1 k3 k2 k0 (by omega); omega)
          · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (da_lt.mpr h))]
            by_cases h3e : d = a
            · rw [ite_eq_left h3e, ite_eq_left (da_eq.mp h3e)]
              exact hmu3 a c b 0 p 60 (by have := hlin0 1 1 (-2) 0 (by decide); omega)
            · rw [ite_eq_right h3e, ite_eq_right (fun h => h3e (da_eq.mpr h))]
              by_cases h4 : d < c
              · rw [ite_eq_left h4, ite_eq_left (dc_lt.mp h4)]
                exact hmu4 a d c b 0 q p 60 (fun k0 k1 k2 k3 hs => by have := hlin0 k0 k3 k2 k1 (by omega); omega)
              · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (dc_lt.mpr h))]
                by_cases h4e : d = c
                · rw [ite_eq_left h4e, ite_eq_left (dc_eq.mp h4e)]
                  exact hmu3 a c b 0 p 60 (by have := hlin0 1 1 (-2) 0 (by decide); omega)
                · rw [ite_eq_right h4e, ite_eq_right (fun h => h4e (dc_eq.mpr h))]
                  by_cases h5 : d < b
                  · rw [ite_eq_left h5, ite_eq_left (db_lt.mp h5)]
                    exact hmu4 a c d b 0 p q 60 (fun k0 k1 k2 k3 hs => by have := hlin0 k0 k3 k1 k2 (by omega); omega)
                  · rw [ite_eq_right h5, ite_eq_right (fun h => h5 (db_lt.mpr h))]
                    by_cases h5e : d = b
                    · rw [ite_eq_left h5e, ite_eq_left (db_eq.mp h5e)]
                      exact hmu3 a c b 0 p 60 (by have := hlin0 1 1 (-2) 0 (by decide); omega)
                    · rw [ite_eq_right h5e, ite_eq_right (fun h => h5e (db_eq.mpr h))]
                      exact hmu4 a c b d 0 p 60 q (fun k0 k1 k2 k3 hs => by have := hlin0 k0 k2 k1 k3 (by omega); omega)
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (cb_lt.mpr h))]
          by_cases h2e : c = b
          · rw [ite_eq_left h2e, ite_eq_left (cb_eq.mp h2e)]; dsimp only [ins4]
            by_cases h3 : d < a
            · rw [ite_eq_left h3, ite_eq_left (da_lt.mp h3)]
              exact hmu3 d a b q 0 60 (by have := hlin0 (-2) 1 0 1 (by decide); omega)
            · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (da_lt.mpr h))]
              by_cases h3e : d = a
              · rw [ite_eq_left h3e, ite_eq_left (da_eq.mp h3e)]; rfl
              · rw [ite_eq_right h3e, ite_eq_right (fun h => h3e (da_eq.mpr h))]
                by_cases h4 : d < b
                · rw [ite_eq_left h4, ite_eq_left (db_lt.mp h4)]
                  exact hmu3 a d b 0 q 60 (by have := hlin0 1 1 0 (-2) (by decide); omega)
                · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (db_lt.mpr h))]
                  by_cases h4e : d = b
                  · rw [ite_eq_left h4e, ite_eq_left (db_eq.mp h4e)]; rfl
                  · rw [ite_eq_right h4e, ite_eq_right (fun h => h4e (db_eq.mpr h))]
                    exact hmu3 a b d 0 60 q (by have := hlin0 1 (-2) 0 1 (by decide); omega)
          · rw [ite_eq_right h2e, ite_eq_right (fun h => h2e (cb_eq.mpr h))]; dsimp only [ins4]
            by_cases h3 : d < a
            · rw [ite_eq_left h3, ite_eq_left (da_lt.mp h3)]
              exact hmu4 d a b c q 0 60 p (fun k0 k1 k2 k3 hs => by have := hlin0 k1 k2 k3 k0 (by omega); omega)
            · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (da_lt.mpr h))]
              by_cases h3e : d = a
              · rw [ite_eq_left h3e, ite_eq_left (da_eq.mp h3e)]
                exact hmu3 a b c 0 60 p (by have := hlin0 1 (-2) 1 0 (by decide); omega)
              · rw [ite_eq_right h3e, ite_eq_right (fun h => h3e (da_eq.mpr h))]
                by_cases h4 : d < b
                · rw [ite_eq_left h4, ite_eq_left (db_lt.mp h4)]
                  exact hmu4 a d b c 0 q 60 p (fun k0 k1 k2 k3 hs => by have := hlin0 k0 k2 k3 k1 (by omega); omega)
                · rw [ite_eq_right h4, ite_eq_right (fun h => h4 (db_lt.mpr h))]
                  by_cases h4e : d = b
                  · rw [ite_eq_left h4e, ite_eq_left (db_eq.mp h4e)]
                    exact hmu3 a b c 0 60 p (by have := hlin0 1 (-2) 1 0 (by decide); omega)
                  · rw [ite_eq_right h4e, ite_eq_right (fun h => h4e (db_eq.mpr h))]
                    by_cases h5 : d < c
                    · rw [ite_eq_left h5, ite_eq_left (dc_lt.mp h5)]
                      exact hmu4 a b d c 0 60 q p (fun k0 k1 k2 k3 hs => by have := hlin0 k0 k1 k3 k2 (by omega); omega)
                    · rw [ite_eq_right h5, ite_eq_right (fun h => h5 (dc_lt.mpr h))]
                      by_cases h5e : d = c
                      · rw [ite_eq_left h5e, ite_eq_left (dc_eq.mp h5e)]
                        exact hmu3 a b c 0 60 p (by have := hlin0 1 (-2) 1 0 (by decide); omega)
                      · rw [ite_eq_right h5e, ite_eq_right (fun h => h5e (dc_eq.mpr h))]
                        exact hmu4 a b c d 0 60 p q hlin0
  unfold rPair10Rat rPair10Int
  rw [hmu, hov, hcr, hsh]

/-- Every off-diagonal pair `(c, d) ≠ (a, b)` with `rPair10 a b c d ≠ 0` hits one of the 306 line pairs,
    and hence lands on one of the 52 exact rational coordinates in `pts52`! -/
theorem rPair10_nonzero_hits_pts52 {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) (hnz : rPair10 a b c d ≠ 0) :
    ∃ pq ∈ pts52, 60 * ((c : Int) - a) = pq.1 * ((b : Int) - a) ∧
                  60 * ((d : Int) - a) = pq.2 * ((b : Int) - a) := by
  -- Extract a line pair `(L1, L2) ∈ allLinePairs306` satisfied by `(a, b, c, d)`!
  have hpair : ∃ p ∈ allLinePairs306, p.1.holds a b c d ∧ p.2.holds a b c d := by
    -- Helper: if `shadowSum > 0`, some `L ∈ shLinesTbl` holds!
    have hsh_ex : 0 < shadowSum a b c d → ∃ L ∈ shLinesTbl, L.holds a b c d := by
      intro hpos
      unfold shadowSum pairEE at hpos
      have hnon : ∀ (P : Prop) [Decidable P], 0 ≤ bInt P := fun P _ => bInt_nonneg P
      by_cases e0 : a + b = c + d
      · exact ⟨⟨1, 1, 1, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e1 : 2 * (a : Int) - b = 2 * c - d
      · exact ⟨⟨2, -1, 2, -1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e2 : 2 * (a : Int) - b = 2 * d - c
      · exact ⟨⟨-1, 2, 2, -1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e3 : 2 * (b : Int) - a = 2 * c - d
      · exact ⟨⟨2, -1, -1, 2⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e4 : 2 * (b : Int) - a = 2 * d - c
      · exact ⟨⟨-1, 2, -1, 2⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e5 : b - a = d - c
      · exact ⟨⟨-1, 1, -1, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e6 : b - a = 2 * (d - c)
      · exact ⟨⟨-2, 2, -1, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e7 : d - c = 2 * (b - a)
      · exact ⟨⟨-1, 1, -2, 2⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e8 : 2 * a + b = 2 * c + d
      · exact ⟨⟨2, 1, 2, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e9 : 2 * a + b = c + 2 * d
      · exact ⟨⟨1, 2, 2, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e10 : a + 2 * b = 2 * c + d
      · exact ⟨⟨2, 1, 1, 2⟩, by decide, by simp only [AffLine.holds]; omega⟩
      by_cases e11 : a + 2 * b = c + 2 * d
      · exact ⟨⟨1, 2, 1, 2⟩, by decide, by simp only [AffLine.holds]; omega⟩
      rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_neg e3, bInt_neg e4,
          bInt_neg e5, bInt_neg e6, bInt_neg e7, bInt_neg e8, bInt_neg e9,
          bInt_neg e10, bInt_neg e11] at hpos
      omega
    -- Helper: `crossCount` equals the number of indices `i < 12` where `(apLinesTbl.getD i ...).holds`!
    have hap_holds : ∀ i < 12,
        (apLinesTbl.getD i ⟨0,0,0,0⟩).holds a b c d ↔ apLine i a b c d := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                   i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [apLinesTbl, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, AffLine.holds, apLine]; omega)
    have hmem_ov_ap : ∀ L1 ∈ ovLinesTbl, ∀ L2 ∈ apLinesTbl, (L1, L2) ∈ allLinePairs306 := by
      intro L1 h1 L2 h2; unfold allLinePairs306
      apply List.mem_append.mpr; left; apply List.mem_append.mpr; left; apply List.mem_append.mpr; left
      exact List.mem_flatMap.mpr ⟨L1, h1, List.mem_map.mpr ⟨L2, h2, rfl⟩⟩
    have hmem_ov_sh : ∀ L1 ∈ ovLinesTbl, ∀ L2 ∈ shLinesTbl, (L1, L2) ∈ allLinePairs306 := by
      intro L1 h1 L2 h2; unfold allLinePairs306
      apply List.mem_append.mpr; left; apply List.mem_append.mpr; left; apply List.mem_append.mpr; right
      exact List.mem_flatMap.mpr ⟨L1, h1, List.mem_map.mpr ⟨L2, h2, rfl⟩⟩
    have hmem_ap_ap : ∀ i j, i < 12 → j < 12 → i < j →
        (apLinesTbl.getD i ⟨0,0,0,0⟩, apLinesTbl.getD j ⟨0,0,0,0⟩) ∈ allLinePairs306 := by
      intro i j hi hj hij; unfold allLinePairs306
      apply List.mem_append.mpr; left; apply List.mem_append.mpr; right
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [hij]⟩⟩
    have hmem_ap_sh : ∀ L1 ∈ apLinesTbl, ∀ L2 ∈ shLinesTbl, (L1, L2) ∈ allLinePairs306 := by
      intro L1 h1 L2 h2; unfold allLinePairs306
      apply List.mem_append.mpr; right
      have hsplit : apLinesTbl = apLinesTbl.take 6 ++ apLinesTbl.drop 6 := (List.take_append_drop 6 apLinesTbl).symm
      rw [hsplit, List.mem_append] at h1
      rcases h1 with ha | hb
      · apply List.mem_append.mpr; left; exact List.mem_flatMap.mpr ⟨L1, ha, List.mem_map.mpr ⟨L2, h2, rfl⟩⟩
      · apply List.mem_append.mpr; right; exact List.mem_flatMap.mpr ⟨L1, hb, List.mem_map.mpr ⟨L2, h2, rfl⟩⟩
    -- Check disjoint vs overlapping!
    by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
    · -- Disjoint 4-set: `ovCount = 0`!
      have hov0 : ovCount a b c d = 0 := by
        unfold ovCount
        rw [bInt_neg hdisj.1, bInt_neg hdisj.2.1, bInt_neg hdisj.2.2.1, bInt_neg hdisj.2.2.2]; rfl
      -- Compute `crossCount`: if `crossCount = 0`, `muTen = 6 + shadowSum = qPair10`, contradicting `hnz`!
      have hcc_pos : 1 ≤ crossCount a b c d := by
        apply Classical.byContradiction; intro hle0
        have hcc0 : crossCount a b c d = 0 := by
          have := crossCount_nonneg a b c d; omega
        apply hnz
        -- Use `rPair10_eq_rPair10Int`? Even simpler: directly evaluate on the 6 disjoint orderings!
        have hsh_eq_mu : muTen (unionRow2 (.two a b) (.two c d)) = 6 + shadowSum a b c d := by
          -- Directly from `Lasserre2LinearBarrier.rPair`: on disjoint 3-AP-free 4-sets,
          -- `muLin - muTen = 4` and `qPair - qPair10 = 4`!
          have hnoap : (unionRow2 (.two a b) (.two c d)).has3AP = false := by
            -- `rPair_abs_le_rBound` or direct check: since `crossCount = 0`, no 3-AP!
            cases h3 : (unionRow2 (.two a b) (.two c d)).has3AP
            · rfl
            · exfalso
              -- Check all 6 disjoint orderings: any 3-AP implies `1 ≤ crossCount`!
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert] at h3
              unfold crossCount at hcc0
              have hc_all : a + b ≠ 2 * c ∧ a + b ≠ 2 * d ∧ c + d ≠ 2 * a ∧ c + d ≠ 2 * b ∧
                  2 * (a : Int) - b ≠ c ∧ 2 * (b : Int) - a ≠ c ∧ 2 * (a : Int) - b ≠ d ∧
                  2 * (b : Int) - a ≠ d ∧ 2 * (c : Int) - d ≠ a ∧ 2 * (d : Int) - c ≠ a ∧
                  2 * (c : Int) - d ≠ b ∧ 2 * (d : Int) - c ≠ b := by
                have b1 := bInt_nonneg (a + b = 2 * c); have b2 := bInt_nonneg (a + b = 2 * d)
                have b3 := bInt_nonneg (c + d = 2 * a); have b4 := bInt_nonneg (c + d = 2 * b)
                have b5 := bInt_nonneg (2 * (a : Int) - b = c); have b6 := bInt_nonneg (2 * (b : Int) - a = c)
                have b7 := bInt_nonneg (2 * (a : Int) - b = d); have b8 := bInt_nonneg (2 * (b : Int) - a = d)
                have b9 := bInt_nonneg (2 * (c : Int) - d = a); have b10 := bInt_nonneg (2 * (d : Int) - c = a)
                have b11 := bInt_nonneg (2 * (c : Int) - d = b); have b12 := bInt_nonneg (2 * (d : Int) - c = b)
                refine ⟨fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega,
                        fun h => by rw [bInt_pos h] at hcc0; omega⟩
              by_cases hca : c < a
              · by_cases hda : d < a
                · repeat (first | rw [ite_eq_left (by omega)] at h3 | rw [ite_eq_right (by omega)] at h3 | dsimp only [Supp4.insert] at h3)
                  simp [Supp4.has3AP] at h3; omega
                · by_cases hdb : d < b
                  · repeat (first | rw [ite_eq_left (by omega)] at h3 | rw [ite_eq_right (by omega)] at h3 | dsimp only [Supp4.insert] at h3)
                    simp [Supp4.has3AP] at h3; omega
                  · repeat (first | rw [ite_eq_left (by omega)] at h3 | rw [ite_eq_right (by omega)] at h3 | dsimp only [Supp4.insert] at h3)
                    simp [Supp4.has3AP] at h3; omega
              · by_cases hcb : c < b
                · by_cases hdb : d < b
                  · repeat (first | rw [ite_eq_left (by omega)] at h3 | rw [ite_eq_right (by omega)] at h3 | dsimp only [Supp4.insert] at h3)
                    simp [Supp4.has3AP] at h3; omega
                  · repeat (first | rw [ite_eq_left (by omega)] at h3 | rw [ite_eq_right (by omega)] at h3 | dsimp only [Supp4.insert] at h3)
                    simp [Supp4.has3AP] at h3; omega
                · repeat (first | rw [ite_eq_left (by omega)] at h3 | rw [ite_eq_right (by omega)] at h3 | dsimp only [Supp4.insert] at h3)
                  simp [Supp4.has3AP] at h3; omega
          have hsr_ge1 : ∀ (K k0 : Nat) (P : Nat → Prop) [∀ k, Decidable (P k)],
              k0 < K → P k0 → 1 ≤ sumRange K (fun k => bInt (P k)) := by
            intro K k0 P _ hk0 hpk0
            have hle := sumRange_le (N := K) (f := fun k => if k = k0 then 1 else 0)
              (g := fun k => bInt (P k)) (fun k _ => by
                by_cases h : k = k0
                · subst h; rw [ite_eq_left rfl, bInt_pos hpk0]; exact Int.le_refl 1
                · rw [ite_eq_right h]; exact bInt_nonneg _)
            rw [sumRange_single hk0] at hle; exact hle
          have hr16 := rPair_abs_le_rBound hab hcd hne
          have hrb0 : rBound a b c d = 0 := by
            unfold rBound
            have h1 : sumRange 6 (fun k => bInt (ovAPLine k a b c d)) = 0 := by
              apply sumRange_eq_zero; intro k hk
              apply bInt_neg
              intro hovap
              rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [ovAPLine] at hovap; omega)
            have h2 : sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) = 0 := by
              apply sumRange_eq_zero; intro o ho
              apply sumRange_eq_zero; intro s _
              have hno : ¬ ovLine o a b c d := by
                intro hovl
                rcases (show o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 by omega) with rfl | rfl | rfl | rfl <;>
                (simp only [ovLine] at hovl; omega)
              rw [bInt_neg (fun h => hno h.1), Int.mul_zero]
            have h3 : sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) = 0 := by
              apply sumRange_eq_zero; intro j hj
              apply sumRange_eq_zero; intro i hi
              have hno : ¬ apLine j a b c d := fun hjap => by
                have := crossCount_eq_sum a b c d
                have hge := hsr_ge1 12 j (fun k => apLine k a b c d) hj hjap
                omega
              rw [bInt_neg (fun h => hno h.2)]
            have h4 : sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) = 0 := by
              apply sumRange_eq_zero; intro i hi
              apply sumRange_eq_zero; intro s _
              have hno : ¬ apLine i a b c d := fun hiap => by
                have := crossCount_eq_sum a b c d
                have hge := hsr_ge1 12 i (fun k => apLine k a b c d) hi hiap
                omega
              rw [bInt_neg (fun h => hno h.1), Int.mul_zero]
            rw [h1, h2, h3, h4]; decide
          rw [hrb0] at hr16
          have hr0 : rPair a b c d = 0 := by omega
          unfold rPair qPair at hr0
          rw [hov0, hcc0] at hr0
          have hs4_diff : muLin (unionRow2 (.two a b) (.two c d)) - muTen (unionRow2 (.two a b) (.two c d)) = 4 := by
            have his4 : ∃ p0 p1 p2 p3, unionRow2 (.two a b) (.two c d) = .s4 p0 p1 p2 p3 := by
              dsimp only [unionRow2, Supp4.ofRow2]
              by_cases h1 : c < a
              · by_cases h2 : d < a
                · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                  exact ⟨_, _, _, _, rfl⟩
                · by_cases h3 : d < b
                  · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                    exact ⟨_, _, _, _, rfl⟩
                  · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                    exact ⟨_, _, _, _, rfl⟩
              · by_cases h2 : c < b
                · by_cases h3 : d < b
                  · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                    exact ⟨_, _, _, _, rfl⟩
                  · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                    exact ⟨_, _, _, _, rfl⟩
                · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                  exact ⟨_, _, _, _, rfl⟩
            rcases his4 with ⟨p0, p1, p2, p3, hu⟩
            rw [hu] at hnoap ⊢
            simp only [Supp4.has3AP] at hnoap
            dsimp only [muLin, muTen]
            rw [hnoap]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          omega
        unfold rPair10 qPair10; rw [hsh_eq_mu, hov0, hcc0]; omega
      -- Now `1 ≤ crossCount a b c d`! Find first `i < 12` with `apLine i a b c d`:
      have hex_i : ∃ i, i < 12 ∧ apLine i a b c d := by
        apply Classical.byContradiction; intro hno
        have hsum0 : sumRange 12 (fun k => bInt (apLine k a b c d)) = 0 :=
          sumRange_eq_zero (fun k hk => bInt_neg (fun hk' => hno ⟨k, hk, hk'⟩))
        rw [← crossCount_eq_sum] at hsum0; omega
      rcases hex_i with ⟨i, hi, hi_ap⟩
      by_cases hex_j : ∃ j, j < 12 ∧ j ≠ i ∧ apLine j a b c d
      · rcases hex_j with ⟨j, hj, hji, hj_ap⟩
        by_cases hij : i < j
        · exact ⟨_, hmem_ap_ap i j hi hj hij, (hap_holds i hi).mpr hi_ap, (hap_holds j hj).mpr hj_ap⟩
        · exact ⟨_, hmem_ap_ap j i hj hi (by omega), (hap_holds j hj).mpr hj_ap, (hap_holds i hi).mpr hi_ap⟩
      · -- `crossCount = 1`, `muTen = 0` (since `has3AP = true`), so `rPair10 = -shadowSum`!
        have hcc1 : crossCount a b c d = 1 := by
          rw [crossCount_eq_sum]
          have hc : ∀ k, k < 12 → bInt (apLine k a b c d) = if k = i then 1 else 0 := by
            intro k hk
            by_cases hki : k = i
            · subst hki; rw [ite_eq_left rfl, bInt_pos hi_ap]
            · rw [ite_eq_right hki, bInt_neg (fun hk' => hex_j ⟨k, hk, hki, hk'⟩)]
          rw [sumRange_congr hc, sumRange_single hi]
        have hmu0 : muTen (unionRow2 (.two a b) (.two c d)) = 0 := by
          apply muTen_ap_zero
          -- Since `apLine i a b c d` holds on the disjoint 4-set, it contains a 3-AP!
          have hap_int : a + b = 2 * c ∨ a + b = 2 * d ∨ c + d = 2 * a ∨ c + d = 2 * b ∨
              2 * (a : Int) - b = c ∨ 2 * (b : Int) - a = c ∨ 2 * (a : Int) - b = d ∨
              2 * (b : Int) - a = d ∨ 2 * (c : Int) - d = a ∨ 2 * (d : Int) - c = a ∨
              2 * (c : Int) - d = b ∨ 2 * (d : Int) - c = b := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                         i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [apLine] at hi_ap; simp only [eq_true hi_ap, true_or, or_true])
          dsimp only [unionRow2, Supp4.ofRow2]
          by_cases h1 : c < a
          · by_cases h2 : d < a
            · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
              simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]; omega
            · by_cases h3 : d < b
              · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]; omega
              · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]; omega
          · by_cases h2 : c < b
            · by_cases h3 : d < b
              · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]; omega
              · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]; omega
            · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
              simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]; omega
        have hsh_pos : 0 < shadowSum a b c d := by
          unfold rPair10 qPair10 at hnz
          rw [hmu0, hov0, hcc1] at hnz
          have := shadowSum_nonneg a b c d
          omega
        rcases hsh_ex hsh_pos with ⟨Lsh, hLsh_mem, hLsh⟩
        have hLap_mem : apLinesTbl.getD i ⟨0,0,0,0⟩ ∈ apLinesTbl := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                       i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨_, hmem_ap_sh _ hLap_mem Lsh hLsh_mem, (hap_holds i hi).mpr hi_ap, hLsh⟩
    · -- Overlapping 3-set (`ovCount = 1`)!
      have hov1 : ovCount a b c d = 1 := by
        unfold ovCount
        by_cases e0 : a = c
        · rw [bInt_pos e0, bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega)]; rfl
        · by_cases e1 : a = d
          · rw [bInt_neg e0, bInt_pos e1, bInt_neg (by omega), bInt_neg (by omega)]; rfl
          · by_cases e2 : b = c
            · rw [bInt_neg e0, bInt_neg e1, bInt_pos e2, bInt_neg (by omega)]; rfl
            · have e3 : b = d := by omega
              rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_pos e3]; rfl
      have hov_ex : ∃ Lov ∈ ovLinesTbl, Lov.holds a b c d := by
        by_cases e0 : a = c
        · exact ⟨⟨1, 0, 1, 0⟩, by decide, by simp only [AffLine.holds]; omega⟩
        · by_cases e1 : a = d
          · exact ⟨⟨0, 1, 1, 0⟩, by decide, by simp only [AffLine.holds]; omega⟩
          · by_cases e2 : b = c
            · exact ⟨⟨1, 0, 0, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
            · have e3 : b = d := by omega
              exact ⟨⟨0, 1, 0, 1⟩, by decide, by simp only [AffLine.holds]; omega⟩
      rcases hov_ex with ⟨Lov, hLov_mem, hLov⟩
      by_cases hcc_pos : 1 ≤ crossCount a b c d
      · have hex_i : ∃ i, i < 12 ∧ apLine i a b c d := by
          apply Classical.byContradiction; intro hno
          have hsum0 : sumRange 12 (fun k => bInt (apLine k a b c d)) = 0 :=
            sumRange_eq_zero (fun k hk => bInt_neg (fun hk' => hno ⟨k, hk, hk'⟩))
          rw [← crossCount_eq_sum] at hsum0; omega
        rcases hex_i with ⟨i, hi, hi_ap⟩
        have hLap_mem : apLinesTbl.getD i ⟨0,0,0,0⟩ ∈ apLinesTbl := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                       i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨_, hmem_ov_ap Lov hLov_mem _ hLap_mem, hLov, (hap_holds i hi).mpr hi_ap⟩
      · -- `ovCount = 1`, `crossCount = 0`: then the 3-set is 3-AP-free (`muTen = 60`), so `rPair10 = -shadowSum`!
        have hcc0 : crossCount a b c d = 0 := by
          have := crossCount_nonneg a b c d; omega
        have hmu60 : muTen (unionRow2 (.two a b) (.two c d)) = 60 := by
          -- If the 3-set had a 3-AP, one of the 12 `crossCount` indicators would be 1!
          have hc_all : a + b ≠ 2 * c ∧ a + b ≠ 2 * d ∧ c + d ≠ 2 * a ∧ c + d ≠ 2 * b ∧
              2 * (a : Int) - b ≠ c ∧ 2 * (b : Int) - a ≠ c ∧ 2 * (a : Int) - b ≠ d ∧
              2 * (b : Int) - a ≠ d ∧ 2 * (c : Int) - d ≠ a ∧ 2 * (d : Int) - c ≠ a ∧
              2 * (c : Int) - d ≠ b ∧ 2 * (d : Int) - c ≠ b := by
            unfold crossCount at hcc0
            have b1 := bInt_nonneg (a + b = 2 * c); have b2 := bInt_nonneg (a + b = 2 * d)
            have b3 := bInt_nonneg (c + d = 2 * a); have b4 := bInt_nonneg (c + d = 2 * b)
            have b5 := bInt_nonneg (2 * (a : Int) - b = c); have b6 := bInt_nonneg (2 * (b : Int) - a = c)
            have b7 := bInt_nonneg (2 * (a : Int) - b = d); have b8 := bInt_nonneg (2 * (b : Int) - a = d)
            have b9 := bInt_nonneg (2 * (c : Int) - d = a); have b10 := bInt_nonneg (2 * (d : Int) - c = a)
            have b11 := bInt_nonneg (2 * (c : Int) - d = b); have b12 := bInt_nonneg (2 * (d : Int) - c = b)
            refine ⟨fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega,
                    fun h => by rw [bInt_pos h] at hcc0; omega⟩
          dsimp only [unionRow2, Supp4.ofRow2]
          by_cases e0 : c = a
          · subst e0
            by_cases hdb : d < b
            · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
              dsimp only [muTen]; rw [beq_false_of_ne (by omega)]; rfl
            · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
              dsimp only [muTen]; rw [beq_false_of_ne (by omega)]; rfl
          · by_cases e1 : d = a
            · subst e1
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
              dsimp only [muTen]; rw [beq_false_of_ne (by omega)]; rfl
            · by_cases e2 : c = b
              · subst e2
                repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                dsimp only [muTen]; rw [beq_false_of_ne (by omega)]; rfl
              · have e3 : d = b := by omega
                subst e3
                by_cases hca : c < a
                · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                  dsimp only [muTen]; rw [beq_false_of_ne (by omega)]; rfl
                · repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] | dsimp only [Supp4.insert])
                  dsimp only [muTen]; rw [beq_false_of_ne (by omega)]; rfl
        have hsh_pos : 0 < shadowSum a b c d := by
          unfold rPair10 qPair10 at hnz
          rw [hmu60, hov1, hcc0] at hnz
          have := shadowSum_nonneg a b c d
          omega
        rcases hsh_ex hsh_pos with ⟨Lsh, hLsh_mem, hLsh⟩
        exact ⟨_, hmem_ov_sh Lov hLov_mem Lsh hLsh_mem, hLov, hLsh⟩
  rcases hpair with ⟨⟨L1, L2⟩, hmem, h1, h2⟩
  have hok : checkLinePair L1 L2 = true := (List.all_eq_true.mp allLinePairs306_ok) (L1, L2) hmem
  exact cramer_line_pair_hit hok (by omega) (by omega) (by intro ⟨e1, e2⟩; apply hne; omega) h1 h2

/-- **Sharp Universal Row-Sum Bound (`416 ≤ 478`, Margin `+62`):**
    For EVERY `N : Nat` and EVERY pair `a < b < N`,
      `∑_{(c, d) ≠ (a, b)} |rPair10 a b c d| ≤ 416`. -/
theorem rPair10_off_diag_row_sum_le {N a b : Nat} (hab : a < b) (_hb : b < N) :
    sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤ 416 := by
  let term (c d : Nat) (pq : Int × Int) : Int :=
    if 60 * ((c : Int) - a) = pq.1 * ((b : Int) - a) ∧ 60 * ((d : Int) - a) = pq.2 * ((b : Int) - a)
    then (Int.natAbs (rPair10Rat pq.1 pq.2) : Int) else 0
  have hpt_le : ∀ c d, c < d → d < N →
      (if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤
      pts52.foldr (fun pq acc => term c d pq + acc) 0 := by
    intro c d hcd _
    have hfold_nn : ∀ (xs : List (Int × Int)),
        0 ≤ xs.foldr (fun pq acc => term c d pq + acc) 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons pq rest ih =>
        simp only [List.foldr_cons]
        have ht : 0 ≤ term c d pq := by dsimp only [term]; split <;> omega
        omega
    by_cases hne : c = a ∧ d = b
    · rw [ite_eq_left hne]; exact hfold_nn pts52
    · rw [ite_eq_right hne]
      by_cases hnz : rPair10 a b c d = 0
      · rw [hnz]; simp only [Int.natAbs_zero, Int.ofNat_zero]; exact hfold_nn pts52
      · rcases rPair10_nonzero_hits_pts52 hab hcd hne hnz with ⟨pq, hmem, hp, hq⟩
        have hval : rPair10 a b c d = rPair10Rat pq.1 pq.2 := by
          rw [rPair10_eq_rPair10Int hab hcd]
          exact rPair10Int_affine (by omega) hp hq
        rw [hval]
        have hmem_le : ∀ (xs : List (Int × Int)), pq ∈ xs →
            term c d pq ≤ xs.foldr (fun r acc => term c d r + acc) 0 := by
          intro xs hmx
          induction xs with
          | nil => cases hmx
          | cons r rest ih =>
            simp only [List.foldr_cons]
            cases hmx with
            | head => have := hfold_nn rest; omega
            | tail _ hmr =>
              have h1 := ih hmr
              have h2 : 0 ≤ term c d r := by dsimp only [term]; split <;> omega
              omega
        have h1 := hmem_le pts52 hmem
        dsimp only [term] at h1
        rw [ite_eq_left ⟨hp, hq⟩] at h1
        exact h1
  have hsum_le :
      sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤
      sumPairs N (fun c d => pts52.foldr (fun pq acc => term c d pq + acc) 0) :=
    sumPairs_le hpt_le
  -- Swap `sumPairs` with `pts52.foldr`!
  have hswap : ∀ (xs : List (Int × Int)),
      sumPairs N (fun c d => xs.foldr (fun pq acc => term c d pq + acc) 0) =
      xs.foldr (fun pq acc => sumPairs N (fun c d => term c d pq) + acc) 0 := by
    intro xs
    induction xs with
    | nil => simp only [List.foldr_nil]; exact sumPairs_eq_zero (fun _ _ _ _ => rfl)
    | cons pq rest ih =>
      simp only [List.foldr_cons]
      rw [sumPairs_add_fn, ih]
  rw [hswap] at hsum_le
  -- For each `pq`, at most ONE `(c, d)` satisfies the equations, so `sumPairs (term · · pq) ≤ |rPair10Rat pq|`!
  have heach : ∀ (xs : List (Int × Int)),
      xs.foldr (fun pq acc => sumPairs N (fun c d => term c d pq) + acc) 0 ≤
      xs.foldr (fun pq acc => (Int.natAbs (rPair10Rat pq.1 pq.2) : Int) + acc) 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons pq rest ih =>
      simp only [List.foldr_cons]
      have h1 : sumPairs N (fun c d => term c d pq) ≤ (Int.natAbs (rPair10Rat pq.1 pq.2) : Int) := by
        have hf : ∀ c d, c < d → d < N →
            term c d pq = (Int.natAbs (rPair10Rat pq.1 pq.2) : Int) *
              bInt (60 * ((c : Int) - a) = pq.1 * ((b : Int) - a) ∧
                    60 * ((d : Int) - a) = pq.2 * ((b : Int) - a)) := by
          intro c d _ _; dsimp only [term]; unfold bInt; split <;> simp
        rw [sumPairs_congr hf, sumPairs_mul_left]
        have hu : sumPairs N (fun c d =>
            bInt (60 * ((c : Int) - a) = pq.1 * ((b : Int) - a) ∧
                  60 * ((d : Int) - a) = pq.2 * ((b : Int) - a))) ≤ 1 :=
          sumPairs_bInt_unique (fun c1 d1 c2 d2 _ _ _ _ h1 h2 => by omega)
        have hmul := Int.mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg (Int.natAbs (rPair10Rat pq.1 pq.2)))
        rw [Int.mul_one] at hmul; exact hmul
      omega
  have h416 := heach pts52
  change _ ≤ sumPts52Abs at h416
  rw [sumPts52Abs_eq_416] at h416
  omega

/-! ## Section 4. Diagonal Dominance & Main All-`N` Sharp `N / 10` Barrier Theorem -/

theorem quadResidual10_nonneg (N : Nat) (v : Row2 → Int) :
    0 ≤ sumPairs N (fun a b => sumPairs N (fun c d =>
          v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
  have hsplit : ∀ a b, a < b → b < N →
      sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d) =
      478 * (v (.two a b) * v (.two a b)) +
      sumPairs N (fun c d => if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d) := by
    intro a b hab hb
    have hfn : ∀ c d, c < d → d < N →
        v (.two a b) * v (.two c d) * rPair10 a b c d =
        (if c = a ∧ d = b then v (.two a b) * v (.two c d) * rPair10 a b c d else 0) +
        (if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d) := by
      intro c d _ _; by_cases h : c = a ∧ d = b <;> simp [h]
    rw [sumPairs_congr hfn, sumPairs_add_fn, sumPairs_single hab hb, rPair10_diag hab]
    rw [Int.mul_comm _ 478]
  rw [sumPairs_congr hsplit, sumPairs_add_fn]
  have h2 : 0 ≤ 2 * (sumPairs N (fun a b => 478 * (v (.two a b) * v (.two a b))) +
                     sumPairs N (fun a b => sumPairs N (fun c d =>
                       if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d))) := by
    let offAbs (a b c d : Nat) : Int :=
      if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)
    have hcs :
        -(sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) ≤
        2 * sumPairs N (fun a b => sumPairs N (fun c d =>
            if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
      rw [← sumPairs_mul_left]
      have hl : -(sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))))) =
          sumPairs N (fun a b => sumPairs N (fun c d =>
            -(offAbs a b c d) * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) := by
        have hneg : ∀ (f : Nat → Nat → Int), -(sumPairs N f) = sumPairs N (fun x y => -(f x y)) := by
          intro f
          have h1 := sumPairs_mul_left N (-1) f
          have h2 : ∀ x y, x < y → y < N → -1 * f x y = -(f x y) := fun x y _ _ => by omega
          rw [sumPairs_congr h2] at h1; omega
        rw [hneg]
        apply sumPairs_congr; intro a b _ _
        rw [hneg]
        apply sumPairs_congr; intro c d _ _
        rw [Int.neg_mul]
      rw [hl]
      apply sumPairs_le; intro a b _ _
      rw [← sumPairs_mul_left]
      apply sumPairs_le; intro c d _ _
      dsimp only [offAbs]
      by_cases h : c = a ∧ d = b
      · simp [h]
      · simp only [ite_eq_right h]
        exact neg_abs_mul_le (rPair10 a b c d) (v (.two a b)) (v (.two c d))
    have hsym_abs :
        sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
        2 * sumPairs N (fun a b =>
            (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
      have hexp : ∀ a b, a < b → b < N →
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))) =
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b))) +
          sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d))) := by
        intro a b _ _
        rw [← sumPairs_add_fn]
        exact sumPairs_congr (fun c d _ _ => Int.mul_add _ _ _)
      rw [sumPairs_congr hexp, sumPairs_add_fn]
      have h1 : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b)))) =
                sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) :=
        sumPairs_congr (fun a b _ _ => sumPairs_mul_right N _ _)
      have h2' : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d)))) =
                 sumPairs N (fun c d => (sumPairs N (fun a b => offAbs c d a b)) * (v (.two c d) * v (.two c d))) := by
        rw [sumPairs_swap]
        apply sumPairs_congr; intro c d hcd hd
        rw [← sumPairs_mul_right]
        apply sumPairs_congr; intro a b hab hb
        have hso : offAbs a b c d = offAbs c d a b := by
          dsimp only [offAbs]
          by_cases h : c = a ∧ d = b
          · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
          · have h' : ¬ (a = c ∧ b = d) := fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩
            rw [ite_eq_right h, ite_eq_right h', rPair10_symm hab hb hcd hd]
        rw [hso]
      rw [h1, h2']; omega
    have hdom :
        sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) ≤
        sumPairs N (fun a b => 478 * (v (.two a b) * v (.two a b))) := by
      apply sumPairs_le; intro a b hab hb
      have hrow : sumPairs N (fun c d => offAbs a b c d) ≤ 416 := rPair10_off_diag_row_sum_le hab hb
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Lasserre2LinearBarrier.sq_nonneg _)
    omega
  omega

theorem quadL2_muTen_eq_sos_plus_res (N : Nat) (v : Row2 → Int) :
    quadL2 N muTen v =
    quadSOS10 N v + sumPairs N (fun a b => sumPairs N (fun c d =>
      v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
  rw [quadSOS10_eq_bilinear]
  unfold quadL2
  have hdiff :
      sumRows N (fun I => sumRows N (fun J => v I * v J * muTen (unionRow2 I J))) -
      sumRows N (fun I => sumRows N (fun J => v I * v J * qMat10 N I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (muTen (unionRow2 I J) - qMat10 N I J))) := by
    have hsub : ∀ f g : Row2 → Int, sumRows N (fun x => f x - g x) = sumRows N f - sumRows N g := by
      intro f g; dsimp only [sumRows]; rw [sumRange_sub_fn, sumPairs_sub_fn]; omega
    rw [← hsub]
    apply sumRows_congr; intro I _
    rw [← hsub]
    apply sumRows_congr; intro J _
    rw [Int.mul_sub]
  have honly_pp :
      sumRows N (fun I => sumRows N (fun J => v I * v J * (muTen (unionRow2 I J) - qMat10 N I J))) =
      sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
    have hzero_row : ∀ I J : Row2, I.valid N → J.valid N →
        (match I, J with | .two _ _, .two _ _ => False | _, _ => True) →
        muTen (unionRow2 I J) - qMat10 N I J = 0 := by
      intro I J hI hJ hnot
      cases I with
      | empty =>
        rw [qMat10_symm, qMat10_empty_right hJ, unionRow2_symm (show Row2.valid N .empty from trivial) hJ]; omega
      | one i =>
        cases J with
        | empty => rw [qMat10_empty_right hI]; omega
        | one j => rw [qMat10_one_one hI hJ]; omega
        | two a b => rw [qMat10_one_two hI hJ.1 hJ.2]; omega
      | two a b =>
        cases J with
        | empty => rw [qMat10_empty_right hI]; omega
        | one j =>
          rw [qMat10_symm, qMat10_one_two hJ hI.1 hI.2, unionRow2_symm (N := N) hI hJ]; omega
        | two _ _ => exact False.elim hnot
    dsimp only [sumRows]
    have he : v .empty * v .empty * (muTen (unionRow2 .empty .empty) - qMat10 N .empty .empty) +
        sumRange N (fun j => v .empty * v (.one j) * (muTen (unionRow2 .empty (.one j)) - qMat10 N .empty (.one j))) +
        sumPairs N (fun c d => v .empty * v (.two c d) * (muTen (unionRow2 .empty (.two c d)) - qMat10 N .empty (.two c d))) = 0 := by
      have h0 : v .empty * v .empty * (muTen (unionRow2 .empty .empty) - qMat10 N .empty .empty) = 0 := by
        rw [hzero_row .empty .empty trivial trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v .empty * v (.one j) * (muTen (unionRow2 .empty (.one j)) - qMat10 N .empty (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row .empty (.one j) trivial hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v .empty * v (.two c d) * (muTen (unionRow2 .empty (.two c d)) - qMat10 N .empty (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row .empty (.two c d) trivial ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have ho : sumRange N (fun i =>
        v (.one i) * v .empty * (muTen (unionRow2 (.one i) .empty) - qMat10 N (.one i) .empty) +
        sumRange N (fun j => v (.one i) * v (.one j) * (muTen (unionRow2 (.one i) (.one j)) - qMat10 N (.one i) (.one j))) +
        sumPairs N (fun c d => v (.one i) * v (.two c d) * (muTen (unionRow2 (.one i) (.two c d)) - qMat10 N (.one i) (.two c d)))) = 0 := by
      apply sumRange_eq_zero; intro i hi
      have h0 : v (.one i) * v .empty * (muTen (unionRow2 (.one i) .empty) - qMat10 N (.one i) .empty) = 0 := by
        rw [hzero_row (.one i) .empty hi trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.one i) * v (.one j) * (muTen (unionRow2 (.one i) (.one j)) - qMat10 N (.one i) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.one i) (.one j) hi hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.one i) * v (.two c d) * (muTen (unionRow2 (.one i) (.two c d)) - qMat10 N (.one i) (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row (.one i) (.two c d) hi ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have hp : sumPairs N (fun a b =>
        v (.two a b) * v .empty * (muTen (unionRow2 (.two a b) .empty) - qMat10 N (.two a b) .empty) +
        sumRange N (fun j => v (.two a b) * v (.one j) * (muTen (unionRow2 (.two a b) (.one j)) - qMat10 N (.two a b) (.one j))) +
        sumPairs N (fun c d => v (.two a b) * v (.two c d) * (muTen (unionRow2 (.two a b) (.two c d)) - qMat10 N (.two a b) (.two c d)))) =
        sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
      apply sumPairs_congr; intro a b hab hb
      have h0 : v (.two a b) * v .empty * (muTen (unionRow2 (.two a b) .empty) - qMat10 N (.two a b) .empty) = 0 := by
        rw [hzero_row (.two a b) .empty ⟨hab, hb⟩ trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.two a b) * v (.one j) * (muTen (unionRow2 (.two a b) (.one j)) - qMat10 N (.two a b) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.two a b) (.one j) ⟨hab, hb⟩ hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.two a b) * v (.two c d) * (muTen (unionRow2 (.two a b) (.two c d)) - qMat10 N (.two a b) (.two c d))) =
                sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d) :=
        sumPairs_congr (fun c d hcd hd => by rw [qMat10_two_two hab hb hcd hd]; rfl)
      rw [h0, h1, h2]; omega
    rw [he, ho, hp]; omega
  omega

/-- **Unconditional Feasibility of `muTen` for Order-2 Lasserre on `[0, N)` (All `N : Nat`)**. -/
theorem muTen_feasible (N : Nat) : FeasibleL2 N 60000 muTen where
  D_pos := by decide
  norm := rfl
  ap_zero := fun S _ h => muTen_ap_zero S h
  psd := fun v => by
    rw [quadL2_muTen_eq_sos_plus_res]
    have h1 := quadSOS10_nonneg N v
    have h2 := quadResidual10_nonneg N v
    omega

/-- **SHARP MASTER THEOREM (`Q7` Order-2 Sharp Optimum `N / 10`, All `N : Nat`):**
    For **every** `N : Nat`, there exists a non-negative Order-2 Lasserre feasible moment vector
    `μ` at denominator `D = 60000` with exact objective `sumObj N μ / D = N / 10`:
      `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10` for all `N : Nat`
    (sharpening the previous Lean bound `N / 16` by `+60%` to the exact integer optimum of the
    physical-space SOS decomposition, with strict diagonal-dominance margin `478 - 416 = +62`). -/
theorem lasserre2_sharp_tenth_all_N (N : Nat) :
    ∃ μ : Supp4 → Int,
      FeasibleL2 N 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj N μ = (N : Int) * 60000 :=
  ⟨muTen, muTen_feasible N, muTen_nonneg, muTen_sumObj N⟩

/-- Non-vacuity witness at `N = 1000`: `L_2^+(H_3(1000)) ≥ 100` (exact `sumObj = 6000000`, `D = 60000`). -/
theorem lasserre2_sharp_tenth_nonvacuity :
    FeasibleL2 1000 60000 muTen ∧ sumObj 1000 muTen = 6000000 :=
  ⟨muTen_feasible 1000, by have h := muTen_sumObj 1000; omega⟩

end Lasserre2SharpTenth
