-- SPDX-License-Identifier: Apache-2.0
import Lasserre2LinearBarrier

/-!
# Sharp Unconditional Order-2 Lasserre Linear Barrier on `H_3(N)`: `L_2^+(H_3(N)) ≥ N / 10` (`Q7` SDP Half)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms
(`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`; tamper control `[propext, Quot.sound]`) Lean 4.35.0
formalization sharpening `Lasserre2LinearBarrier` (`N / 16`, `+60%` improvement!) directly on the
exact `Lasserre2Cert.FeasibleL2` model for **every** `N : Nat`:

## Main Theorem (`lasserre2_sharp_tenth_all_N`)
For **every** `N : Nat`, there exists an explicit integer-scaled degree-4 Boolean moment vector
`mu10 : Supp4 → Int` at denominator `D = 60,000` (`α = 1 / 10`) such that:
1. `FeasibleL2 N 60000 mu10` (normalization `μ(∅) = 60000`, exact 3-AP vanishing `μ(S) = 0`,
   and positive semidefinite order-2 moment matrix `v^T M_2(μ) v ≥ 0` for all `v : Row2 → Int`),
2. `∀ S : Supp4, 0 ≤ mu10 S` (non-negative moments, feasible for both `L_2^+(H_3(N))` and `L_2(H_3(N))`),
3. `10 * sumObj N mu10 = (N : Int) * 60000`, i.e.
   `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10` for all `N : Nat`.

## Proof Architecture (Scale-and-Shift Invariant 52-Point Affine Census)
At `m = 10` (`c4 = 6, b2 = 3, c2 = 6, y3 = 60, b1 = 30, c1 = 60, y2 = 600, y1 = 6000, D = 60000`),
the exact 7-family physical-space Sum-of-Squares decomposition cancels all `∅`, singleton, and
disjoint 3-AP-free pair-pair entries identically, leaving pair-pair residual `rPair10 a b c d`
with exact diagonal `rPair10 a b a b = 478`.
Whenever `(c, d) ≠ (a, b)` and `rPair10 a b c d ≠ 0`, `(c, d)` must lie at the intersection of
at least two distinct lines among the 28 overlap/3-AP/shadow lines (with at least one in `ov ∪ ap`).
By exact homogeneous scale-and-shift invariance, every such non-parallel intersection evaluates
identically to `evalPointR10 q p1 p2` on one of exactly `52` affine points `pts52`, whose total
`ℓ_1` off-diagonal row sum is **strictly bounded by `416 < 478` (universal positive margin `+62`)**,
closing `quadResidual10 N v ≥ 0` for all `N : Nat`. (Note `m = 10` is the exact sharpest integer
threshold of the 7-family diagonal-dominance family: `m = 9` misses by `-6.67`.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Lasserre2SharpN10

open Lasserre2Cert Lasserre2LinearBarrier

/-! ## Section 1. The `α = 1/10` Moment Vector (`D = 60,000`) & 7-Family SOS Decomposition -/

/-- The `m = 10` integer-scaled degree-4 moment vector (`D = 60000`). -/
def mu10 : Supp4 → Int
  | .s0 => 60000
  | .s1 _ => 6000
  | .s2 _ _ => 600
  | .s3 a b c => if a + c == 2 * b then 0 else 60
  | .s4 a b c d =>
      if (Supp4.s4 a b c d).has3AP then 0
      else 6 + 2 * smm4 a b c d + see4 a b c d

theorem mu10_nonneg (S : Supp4) : 0 ≤ mu10 S := by
  cases S with
  | s0 => decide
  | s1 _ => dsimp only [mu10]; decide
  | s2 _ _ => dsimp only [mu10]; decide
  | s3 a b c => dsimp only [mu10]; split <;> decide
  | s4 a b c d =>
    dsimp only [mu10]
    split
    · decide
    · have h1 : 0 ≤ smm4 a b c d := bInt_nonneg _
      have h2 : 0 ≤ see4 a b c d := by
        unfold see4 pairEE
        have := bInt_nonneg (2*(a:Int)-b = 2*c-d); have := bInt_nonneg (2*(a:Int)-b = 2*d-c)
        have := bInt_nonneg (2*(b:Int)-a = 2*c-d); have := bInt_nonneg (2*(b:Int)-a = 2*d-c)
        have := bInt_nonneg (2*(a:Int)-c = 2*b-d); have := bInt_nonneg (2*(a:Int)-c = 2*d-b)
        have := bInt_nonneg (2*(c:Int)-a = 2*b-d); have := bInt_nonneg (2*(c:Int)-a = 2*d-b)
        have := bInt_nonneg (2*(a:Int)-d = 2*b-c); have := bInt_nonneg (2*(a:Int)-d = 2*c-b)
        have := bInt_nonneg (2*(d:Int)-a = 2*b-c); have := bInt_nonneg (2*(d:Int)-a = 2*c-b)
        omega
      omega

theorem mu10_ap_zero (S : Supp4) (h : S.has3AP = true) : mu10 S = 0 := by
  cases S with
  | s0 => simp [Supp4.has3AP] at h
  | s1 _ => simp [Supp4.has3AP] at h
  | s2 _ _ => simp [Supp4.has3AP] at h
  | s3 a b c => simp only [Supp4.has3AP] at h; simp [mu10, h]
  | s4 a b c d => simp [mu10, h]

theorem mu10_sumObj (N : Nat) : 10 * sumObj N mu10 = (N : Int) * 60000 := by
  unfold sumObj
  have hc : sumRange N (fun i => mu10 (.s1 i)) = (N : Int) * 6000 := by
    have h1 : sumRange N (fun i => mu10 (.s1 i)) = sumRange N (fun _ => (6000 : Int)) :=
      sumRange_congr (fun _ _ => rfl)
    rw [h1, sumRange_const]
  rw [hc]
  have : 10 * ((N : Int) * 6000) = (N : Int) * (10 * 6000) := by ac_rfl
  rw [this]; rfl

/-- Weights for the 7 physical-space Sum-of-Squares families at `m = 10`. -/
def w0_10 : Row2 → Int
  | .empty => 100
  | .one _ => 10
  | .two _ _ => 1

def w1a_10 (N z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => 30 * bInt ((i : Int) = (z : Int) - (N : Int))
  | .two a b =>
      3 * (bInt ((a : Int) = (z : Int) - (N : Int)) + bInt ((b : Int) = (z : Int) - (N : Int)))
      - bInt ((a : Int) + (b : Int) = 2 * ((z : Int) - (N : Int)))

def w1b_10 (N z : Nat) : Row2 → Int
  | .empty => 0
  | .one i => 60 * bInt ((i : Int) = (z : Int) - (N : Int))
  | .two a b =>
      6 * (bInt ((a : Int) = (z : Int) - (N : Int)) + bInt ((b : Int) = (z : Int) - (N : Int)))
      - (bInt (2 * (a : Int) - (b : Int) = (z : Int) - (N : Int))
         + bInt (2 * (b : Int) - (a : Int) = (z : Int) - (N : Int)))

/-- Manifestly non-negative 7-family Sum-of-Squares quadratic form for `m = 10`. -/
def quadSOS10 (N : Nat) (v : Row2 → Int) : Int :=
  let s0 := sumRows N (fun I => v I * w0_10 I)
  6 * (s0 * s0)
  + 2 * sumRange (3 * N) (fun z => let s := sumRows N (fun I => v I * w1a_10 N z I); s * s)
  + sumRange (3 * N) (fun z => let s := sumRows N (fun I => v I * w1b_10 N z I); s * s)
  + 2 * sumRange (2 * N) (fun s => let t := sumRows N (fun I => v I * wOddM s I); t * t)
  + sumRange N (fun d => let t := sumRows N (fun I => v I * wGap d I); t * t)
  + sumRange N (fun d => let t := sumRows N (fun I => v I * wOddGap d I); t * t)
  + sumRange (3 * N) (fun z => let t := sumRows N (fun I => v I * wW z I); t * t)

theorem quadSOS10_nonneg (N : Nat) (v : Row2 → Int) : 0 ≤ quadSOS10 N v := by
  unfold quadSOS10; dsimp only
  have h0 : 0 ≤ 6 * (sumRows N (fun I => v I * w0_10 I) * sumRows N (fun I => v I * w0_10 I)) :=
    Int.mul_nonneg (by decide) (Lasserre2LinearBarrier.sq_nonneg _)
  have h1 : 0 ≤ 2 * sumRange (3 * N) (fun z => sumRows N (fun I => v I * w1a_10 N z I) * sumRows N (fun I => v I * w1a_10 N z I)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _))
  have h2 : 0 ≤ sumRange (3 * N) (fun z => sumRows N (fun I => v I * w1b_10 N z I) * sumRows N (fun I => v I * w1b_10 N z I)) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  have h3 : 0 ≤ 2 * sumRange (2 * N) (fun s => sumRows N (fun I => v I * wOddM s I) * sumRows N (fun I => v I * wOddM s I)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _))
  have h4 : 0 ≤ sumRange N (fun d => sumRows N (fun I => v I * wGap d I) * sumRows N (fun I => v I * wGap d I)) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  have h5 : 0 ≤ sumRange N (fun d => sumRows N (fun I => v I * wOddGap d I) * sumRows N (fun I => v I * wOddGap d I)) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  have h6 : 0 ≤ sumRange (3 * N) (fun z => sumRows N (fun I => v I * wW z I) * sumRows N (fun I => v I * wW z I)) :=
    sumRange_nonneg (fun _ _ => Lasserre2LinearBarrier.sq_nonneg _)
  omega

/-- Bilinear kernel `qMat10 N I J` of `quadSOS10`. -/
def qMat10 (N : Nat) (I J : Row2) : Int :=
  6 * (w0_10 I * w0_10 J)
  + 2 * sumRange (3 * N) (fun z => w1a_10 N z I * w1a_10 N z J)
  + sumRange (3 * N) (fun z => w1b_10 N z I * w1b_10 N z J)
  + 2 * sumRange (2 * N) (fun s => wOddM s I * wOddM s J)
  + sumRange N (fun d => wGap d I * wGap d J)
  + sumRange N (fun d => wOddGap d I * wOddGap d J)
  + sumRange (3 * N) (fun z => wW z I * wW z J)

private theorem sumRows_sq_eq_10 (N : Nat) (v w : Row2 → Int) :
    sumRows N (fun I => v I * w I) * sumRows N (fun J => v J * w J) =
    sumRows N (fun I => sumRows N (fun J => v I * v J * (w I * w J))) := by
  have hadd : ∀ f g : Row2 → Int, sumRows N (fun x => f x + g x) = sumRows N f + sumRows N g := by
    intro f g; dsimp only [sumRows]; rw [sumRange_add_fn, sumPairs_add_fn]; omega
  have hml : ∀ (c : Int) (f : Row2 → Int), sumRows N (fun x => c * f x) = c * sumRows N f := by
    intro c f; dsimp only [sumRows]; rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]
  have hmr : ∀ (c : Int) (f : Row2 → Int), sumRows N (fun x => f x * c) = sumRows N f * c := by
    intro c f; dsimp only [sumRows]; rw [sumRange_mul_right, sumPairs_mul_right, Int.add_mul, Int.add_mul]
  rw [← hmr (sumRows N (fun J => v J * w J)) (fun I => v I * w I)]
  apply sumRows_congr; intro I _
  rw [← hml (v I * w I) (fun J => v J * w J)]
  apply sumRows_congr; intro J _
  ac_rfl

private theorem sumRange_sumRows_swap_10 (K N : Nat) (f : Nat → Row2 → Row2 → Int) :
    sumRange K (fun k => sumRows N (fun I => sumRows N (fun J => f k I J))) =
    sumRows N (fun I => sumRows N (fun J => sumRange K (fun k => f k I J))) := by
  have hadd : ∀ g1 g2 : Row2 → Int, sumRows N (fun x => g1 x + g2 x) = sumRows N g1 + sumRows N g2 := by
    intro g1 g2; dsimp only [sumRows]; rw [sumRange_add_fn, sumPairs_add_fn]; omega
  have hzero : sumRows N (fun _ => (0 : Int)) = 0 := by
    dsimp only [sumRows]; rw [sumRange_eq_zero (fun _ _ => rfl), sumPairs_eq_zero (fun _ _ _ _ => rfl)]; rfl
  induction K with
  | zero =>
    simp only [sumRange]
    symm
    have h1 : ∀ I : Row2, I.valid N → sumRows N (fun J => (0 : Int)) = 0 := fun _ _ => hzero
    rw [sumRows_congr h1, hzero]
  | succ m ih =>
    rw [sumRange_succ, ih, ← hadd]
    apply sumRows_congr; intro I _
    rw [← hadd]
    apply sumRows_congr; intro J _
    exact (sumRange_succ m (fun k => f k I J)).symm

theorem quadSOS10_eq_bilinear (N : Nat) (v : Row2 → Int) :
    quadSOS10 N v = sumRows N (fun I => sumRows N (fun J => v I * v J * qMat10 N I J)) := by
  have hadd : ∀ f g : Row2 → Int, sumRows N (fun x => f x + g x) = sumRows N f + sumRows N g := by
    intro f g; dsimp only [sumRows]; rw [sumRange_add_fn, sumPairs_add_fn]; omega
  have hml : ∀ (c : Int) (f : Row2 → Int), sumRows N (fun x => c * f x) = c * sumRows N f := by
    intro c f; dsimp only [sumRows]; rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]
  have expandFam : ∀ (K : Nat) (w : Nat → Row2 → Int),
      sumRange K (fun k => sumRows N (fun I => v I * w k I) * sumRows N (fun J => v J * w k J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * sumRange K (fun k => w k I * w k J))) := by
    intro K w
    have h1 := sumRange_congr (N := K) (fun k _ => sumRows_sq_eq_10 N v (w k))
    rw [h1, sumRange_sumRows_swap_10]
    apply sumRows_congr; intro I _
    apply sumRows_congr; intro J _
    exact sumRange_mul_left K (v I * v J) (fun k => w k I * w k J)
  have scaleBilin : ∀ (c : Int) (g : Row2 → Row2 → Int),
      c * sumRows N (fun I => sumRows N (fun J => v I * v J * g I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (c * g I J))) := by
    intro c g
    rw [← hml]
    apply sumRows_congr; intro I _
    rw [← hml]
    apply sumRows_congr; intro J _
    ac_rfl
  unfold quadSOS10; dsimp only
  rw [sumRows_sq_eq_10, scaleBilin 6,
      expandFam (3 * N) (w1a_10 N), scaleBilin 2,
      expandFam (3 * N) (w1b_10 N),
      expandFam (2 * N) wOddM, scaleBilin 2,
      expandFam N wGap,
      expandFam N wOddGap,
      expandFam (3 * N) wW]
  repeat rw [← hadd]
  apply sumRows_congr; intro I _
  repeat rw [← hadd]
  apply sumRows_congr; intro J _
  unfold qMat10
  repeat rw [Int.mul_add]

/-! ## Section 2. Exact Entry Matching of `qMat10` vs `mu10` -/

private theorem sumRange_bInt_shift_eq_10 (N : Nat) (t1 t2 : Int)
    (h1 : -(N : Int) ≤ t1 ∧ t1 < 2 * (N : Int)) (_h2 : -(N : Int) ≤ t2 ∧ t2 < 2 * (N : Int)) :
    sumRange (3 * N) (fun z => bInt (t1 = (z : Int) - (N : Int)) * bInt (t2 = (z : Int) - (N : Int))) =
    bInt (t1 = t2) := by
  by_cases heq : t1 = t2
  · subst heq
    have hc : ∀ z, z < 3 * N →
        bInt (t1 = (z : Int) - (N : Int)) * bInt (t1 = (z : Int) - (N : Int)) =
        bInt ((z : Int) - (N : Int) = t1) := by
      intro z _; unfold bInt; split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_ite_eq_int_shift N t1 h1.1 h1.2, bInt_pos rfl]
  · have hc : ∀ z, z < 3 * N →
        bInt (t1 = (z : Int) - (N : Int)) * bInt (t2 = (z : Int) - (N : Int)) = 0 := by
      intro z _; unfold bInt; split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg heq]

private theorem sumRange_bInt_shift_half_10 (N : Nat) (t s : Int)
    (ht : -(N : Int) ≤ t ∧ t < 2 * (N : Int)) (_hs : -2 * (N : Int) ≤ s ∧ s < 4 * (N : Int)) :
    sumRange (3 * N) (fun z => bInt (t = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int)))) =
    bInt (s = 2 * t) := by
  by_cases heq : s = 2 * t
  · have hc : ∀ z, z < 3 * N →
        bInt (t = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int))) =
        bInt ((z : Int) - (N : Int) = t) := by
      intro z _; unfold bInt; split <;> split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_ite_eq_int_shift N t ht.1 ht.2, bInt_pos heq]
  · have hc : ∀ z, z < 3 * N →
        bInt (t = (z : Int) - (N : Int)) * bInt (s = 2 * ((z : Int) - (N : Int))) = 0 := by
      intro z _; unfold bInt; split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg heq]

private theorem sumRange_bInt_shift_even_10 (N : Nat) (s1 s2 : Int)
    (h1 : 0 ≤ s1 ∧ s1 < 2 * (N : Int)) (_h2 : 0 ≤ s2 ∧ s2 < 2 * (N : Int)) :
    sumRange (3 * N) (fun z => bInt (s1 = 2 * ((z : Int) - (N : Int))) * bInt (s2 = 2 * ((z : Int) - (N : Int)))) =
    bInt (s1 = s2 ∧ s1 % 2 = 0) := by
  by_cases hcond : s1 = s2 ∧ s1 % 2 = 0
  · have hhalf : -(N : Int) ≤ s1 / 2 ∧ s1 / 2 < 2 * (N : Int) := by omega
    have hc : ∀ z, z < 3 * N →
        bInt (s1 = 2 * ((z : Int) - (N : Int))) * bInt (s2 = 2 * ((z : Int) - (N : Int))) =
        bInt ((z : Int) - (N : Int) = s1 / 2) := by
      intro z _; unfold bInt; split <;> split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_ite_eq_int_shift N (s1 / 2) hhalf.1 hhalf.2, bInt_pos hcond]
  · have hc : ∀ z, z < 3 * N →
        bInt (s1 = 2 * ((z : Int) - (N : Int))) * bInt (s2 = 2 * ((z : Int) - (N : Int))) = 0 := by
      intro z _; unfold bInt; split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg hcond]

private theorem sumRange_bInt_pair_eq_10 (K : Nat) (u v : Int)
    (hu : 0 ≤ u ∧ u < (K : Int)) (_hv : 0 ≤ v ∧ v < (K : Int)) :
    sumRange K (fun z => bInt ((z : Int) = u) * bInt ((z : Int) = v)) = bInt (u = v) := by
  by_cases heq : u = v
  · subst heq
    have hc : ∀ z, z < K → bInt ((z : Int) = u) * bInt ((z : Int) = u) = bInt ((z : Int) = u) := by
      intro z _; unfold bInt; split <;> rfl
    rw [sumRange_congr hc, sumRange_ite_eq_int K u hu.1 hu.2, bInt_pos rfl]
  · have hc : ∀ z, z < K → bInt ((z : Int) = u) * bInt ((z : Int) = v) = 0 := by
      intro z _; unfold bInt; split <;> split <;> omega
    rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl), bInt_neg heq]

/-- Closed-form pair-pair bilinear value `qPair10 a b c d` for `m = 10`. -/
def qPair10 (a b c d : Nat) : Int :=
  6 + 54 * ovCount a b c d - 6 * crossCount a b c d + shadowSum a b c d

theorem qMat10_symm (N : Nat) (I J : Row2) : qMat10 N I J = qMat10 N J I := by
  unfold qMat10
  have c0 : w0_10 I * w0_10 J = w0_10 J * w0_10 I := Int.mul_comm _ _
  have c1 := sumRange_congr (N := 3 * N) (fun z _ => Int.mul_comm (w1a_10 N z I) (w1a_10 N z J))
  have c2 := sumRange_congr (N := 3 * N) (fun z _ => Int.mul_comm (w1b_10 N z I) (w1b_10 N z J))
  have c3 := sumRange_congr (N := 2 * N) (fun s _ => Int.mul_comm (wOddM s I) (wOddM s J))
  have c4 := sumRange_congr (N := N) (fun d _ => Int.mul_comm (wGap d I) (wGap d J))
  have c5 := sumRange_congr (N := N) (fun d _ => Int.mul_comm (wOddGap d I) (wOddGap d J))
  have c6 := sumRange_congr (N := 3 * N) (fun z _ => Int.mul_comm (wW z I) (wW z J))
  rw [c0, c1, c2, c3, c4, c5, c6]

theorem qMat10_empty_right {N : Nat} {I : Row2} (_ : I.valid N) :
    qMat10 N I .empty = mu10 (unionRow2 I .empty) := by
  unfold qMat10
  have z1 : sumRange (3 * N) (fun z => w1a_10 N z I * w1a_10 N z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [w1a_10])
  have z2 : sumRange (3 * N) (fun z => w1b_10 N z I * w1b_10 N z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [w1b_10])
  have z3 : sumRange (2 * N) (fun s => wOddM s I * wOddM s .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have z4 : sumRange N (fun d => wGap d I * wGap d .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have z5 : sumRange N (fun d => wOddGap d I * wOddGap d .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have z6 : sumRange (3 * N) (fun z => wW z I * wW z .empty) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  rw [z1, z2, z3, z4, z5, z6]
  cases I with
  | empty => rfl
  | one _ => rfl
  | two _ _ => rfl

theorem qMat10_one_one {N i j : Nat} (hi : i < N) (_hj : j < N) :
    qMat10 N (.one i) (.one j) = mu10 (unionRow2 (.one i) (.one j)) := by
  unfold qMat10
  have h1a : sumRange (3 * N) (fun z => w1a_10 N z (.one i) * w1a_10 N z (.one j)) = 900 * bInt (i = j) := by
    have hc : ∀ z, z < 3 * N →
        w1a_10 N z (.one i) * w1a_10 N z (.one j) =
        900 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1a_10
      have hmul : ∀ x y : Int, (30 * x) * (30 * y) = 900 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (30 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      exact hmul _ _
    rw [sumRange_congr hc, sumRange_mul_left,
        sumRange_bInt_shift_eq_10 N (i : Int) (j : Int) (by omega) (by omega),
        bInt_iff (show ((i : Int) = (j : Int)) ↔ i = j by omega)]
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.one i) * w1b_10 N z (.one j)) = 3600 * bInt (i = j) := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.one i) * w1b_10 N z (.one j) =
        3600 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1b_10
      have hmul : ∀ x y : Int, (60 * x) * (60 * y) = 3600 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (60 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      exact hmul _ _
    rw [sumRange_congr hc, sumRange_mul_left,
        sumRange_bInt_shift_eq_10 N (i : Int) (j : Int) (by omega) (by omega),
        bInt_iff (show ((i : Int) = (j : Int)) ↔ i = j by omega)]
  have z3 : sumRange (2 * N) (fun s => wOddM s (.one i) * wOddM s (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have z4 : sumRange N (fun d => wGap d (.one i) * wGap d (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have z5 : sumRange N (fun d => wOddGap d (.one i) * wOddGap d (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have z6 : sumRange (3 * N) (fun z => wW z (.one i) * wW z (.one j)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  rw [h1a, h1b, z3, z4, z5, z6]
  dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert, w0_10]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, bInt_neg (by omega)]; rfl
  · by_cases heq : j = i
    · rw [ite_eq_right hlt, ite_eq_left heq, bInt_pos heq.symm]; rfl
    · rw [ite_eq_right hlt, ite_eq_right heq, bInt_neg (Ne.symm heq)]; rfl

theorem qMat10_one_two {N i a b : Nat} (hi : i < N) (hab : a < b) (hb : b < N) :
    qMat10 N (.one i) (.two a b) = mu10 (unionRow2 (.one i) (.two a b)) := by
  unfold qMat10
  have h1a : sumRange (3 * N) (fun z => w1a_10 N z (.one i) * w1a_10 N z (.two a b)) =
      90 * bInt ((i : Int) = a) + 90 * bInt ((i : Int) = b) - 30 * bInt ((a : Int) + b = 2 * i) := by
    have hc : ∀ z, z < 3 * N →
        w1a_10 N z (.one i) * w1a_10 N z (.two a b) =
        90 * (bInt ((i : Int) = (z : Int) - N) * bInt ((a : Int) = (z : Int) - N))
        + 90 * (bInt ((i : Int) = (z : Int) - N) * bInt ((b : Int) = (z : Int) - N))
        - 30 * (bInt ((i : Int) = (z : Int) - N) * bInt ((a : Int) + b = 2 * ((z : Int) - N))) := by
      intro z _; unfold w1a_10
      let p := bInt ((i : Int) = (z : Int) - N)
      let qa := bInt ((a : Int) = (z : Int) - N)
      let qb := bInt ((b : Int) = (z : Int) - N)
      let qm := bInt ((a : Int) + b = 2 * ((z : Int) - N))
      change (30 * p) * (3 * (qa + qb) - qm) = 90 * (p * qa) + 90 * (p * qb) - 30 * (p * qm)
      have h1 : (30 * p) * (3 * (qa + qb) - qm) = (30 * p) * (3 * qa) + (30 * p) * (3 * qb) - (30 * p) * qm := by
        rw [Int.mul_sub, Int.mul_add 3 qa qb, Int.mul_add]
      have h2 : (30 * p) * (3 * qa) = 90 * (p * qa) := by
        rw [Int.mul_assoc, Int.mul_comm p (3 * qa), Int.mul_assoc, Int.mul_comm qa p, ← Int.mul_assoc]; rfl
      have h3 : (30 * p) * (3 * qb) = 90 * (p * qb) := by
        rw [Int.mul_assoc, Int.mul_comm p (3 * qb), Int.mul_assoc, Int.mul_comm qb p, ← Int.mul_assoc]; rfl
      have h4 : (30 * p) * qm = 30 * (p * qm) := Int.mul_assoc 30 p qm
      rw [h1, h2, h3, h4]
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq_10 N i a (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N i b (by omega) (by omega),
        sumRange_bInt_shift_half_10 N i ((a : Int) + b) (by omega) (by omega)]
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.one i) * w1b_10 N z (.two a b)) =
      360 * bInt ((i : Int) = a) + 360 * bInt ((i : Int) = b)
      - 60 * bInt ((i : Int) = 2 * a - b) - 60 * bInt ((i : Int) = 2 * b - a) := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.one i) * w1b_10 N z (.two a b) =
        360 * (bInt ((i : Int) = (z : Int) - N) * bInt ((a : Int) = (z : Int) - N))
        + 360 * (bInt ((i : Int) = (z : Int) - N) * bInt ((b : Int) = (z : Int) - N))
        - 60 * (bInt ((i : Int) = (z : Int) - N) * bInt (2 * (a : Int) - b = (z : Int) - N))
        - 60 * (bInt ((i : Int) = (z : Int) - N) * bInt (2 * (b : Int) - a = (z : Int) - N)) := by
      intro z _; unfold w1b_10
      let p := bInt ((i : Int) = (z : Int) - N)
      let qa := bInt ((a : Int) = (z : Int) - N)
      let qb := bInt ((b : Int) = (z : Int) - N)
      let qe1 := bInt (2 * (a : Int) - b = (z : Int) - N)
      let qe2 := bInt (2 * (b : Int) - a = (z : Int) - N)
      change (60 * p) * (6 * (qa + qb) - (qe1 + qe2)) =
        360 * (p * qa) + 360 * (p * qb) - 60 * (p * qe1) - 60 * (p * qe2)
      have h1 : (60 * p) * (6 * (qa + qb) - (qe1 + qe2)) =
          (60 * p) * (6 * qa) + (60 * p) * (6 * qb) - (60 * p) * qe1 - (60 * p) * qe2 := by
        rw [Int.mul_sub, Int.mul_add 6 qa qb, Int.mul_add, Int.mul_add]; omega
      have h2 : (60 * p) * (6 * qa) = 360 * (p * qa) := by
        rw [Int.mul_assoc, Int.mul_comm p (6 * qa), Int.mul_assoc, Int.mul_comm qa p, ← Int.mul_assoc]; rfl
      have h3 : (60 * p) * (6 * qb) = 360 * (p * qb) := by
        rw [Int.mul_assoc, Int.mul_comm p (6 * qb), Int.mul_assoc, Int.mul_comm qb p, ← Int.mul_assoc]; rfl
      have h4 : (60 * p) * qe1 = 60 * (p * qe1) := Int.mul_assoc 60 p qe1
      have h5 : (60 * p) * qe2 = 60 * (p * qe2) := Int.mul_assoc 60 p qe2
      rw [h1, h2, h3, h4, h5]
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq_10 N i a (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N i b (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N i (2 * (a : Int) - b) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N i (2 * (b : Int) - a) (by omega) (by omega)]
  have z3 : sumRange (2 * N) (fun s => wOddM s (.one i) * wOddM s (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddM])
  have z4 : sumRange N (fun d => wGap d (.one i) * wGap d (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wGap])
  have z5 : sumRange N (fun d => wOddGap d (.one i) * wOddGap d (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wOddGap])
  have z6 : sumRange (3 * N) (fun z => wW z (.one i) * wW z (.two a b)) = 0 :=
    sumRange_eq_zero (fun _ _ => by simp [wW])
  rw [h1a, h1b, z3, z4, z5, z6]
  have hsym : unionRow2 (.one i) (.two a b) = unionRow2 (.two a b) (.one i) :=
    unionRow2_symm (N := N) hi ⟨hab, hb⟩
  rw [hsym]
  dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert, w0_10]
  by_cases h1 : i < a
  · simp only [ite_eq_left h1, mu10]
    rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
        bInt_neg (show ¬ ((i : Int) = b) by omega),
        bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega),
        bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
    by_cases hap : i + b = 2 * a
    · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
    · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl
  · by_cases h2 : i = a
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl,
          bInt_pos rfl,
          bInt_neg (show ¬ ((i : Int) = b) by omega),
          bInt_neg (show ¬ ((i : Int) + b = 2 * i) by omega),
          bInt_neg (show ¬ ((i : Int) = 2 * i - b) by omega),
          bInt_neg (show ¬ ((i : Int) = 2 * b - i) by omega)]
      rfl
    · by_cases h3 : i < b
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, mu10]
        rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
            bInt_neg (show ¬ ((i : Int) = b) by omega),
            bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega),
            bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
        by_cases hap : a + b = 2 * i
        · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
        · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl
      · by_cases h4 : i = b
        · subst h4
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl,
              bInt_neg (show ¬ ((i : Int) = a) by omega),
              bInt_pos rfl,
              bInt_neg (show ¬ ((a : Int) + i = 2 * i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * a - i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * i - a) by omega)]
          rfl
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, mu10]
          rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
              bInt_neg (show ¬ ((i : Int) = b) by omega),
              bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega)]
          by_cases hap : a + i = 2 * b
          · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
          · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl

theorem qMat10_two_two {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    qMat10 N (.two a b) (.two c d) = qPair10 a b c d := by
  let ia : Int := a; let ib : Int := b; let ic : Int := c; let id : Int := d
  have h1a : sumRange (3 * N) (fun z => w1a_10 N z (.two a b) * w1a_10 N z (.two c d)) =
      9 * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
      - 3 * (bInt (ic + id = 2 * ia) + bInt (ic + id = 2 * ib)
             + bInt (ia + ib = 2 * ic) + bInt (ia + ib = 2 * id))
      + bInt (ia + ib = ic + id ∧ (ia + ib) % 2 = 0) := by
    have hc : ∀ z, z < 3 * N →
        w1a_10 N z (.two a b) * w1a_10 N z (.two c d) =
        9 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        9 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        9 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        9 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
        3 * (bInt (ia = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
        3 * (bInt (ib = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
        3 * (bInt (ic = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) -
        3 * (bInt (id = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) +
        (bInt (ia + ib = 2 * ((z : Int) - N)) * bInt (ic + id = 2 * ((z : Int) - N))) := by
      intro z _; unfold w1a_10
      let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
      let p3 := bInt (ia + ib = 2 * ((z : Int) - N))
      let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
      let q3 := bInt (ic + id = 2 * ((z : Int) - N))
      change (3 * (p1 + p2) - p3) * (3 * (q1 + q2) - q3) =
        9 * (p1 * q1) + 9 * (p1 * q2) + 9 * (p2 * q1) + 9 * (p2 * q2)
        - 3 * (p1 * q3) - 3 * (p2 * q3) - 3 * (q1 * p3) - 3 * (q2 * p3) + p3 * q3
      have h3 : ∀ x y : Int, (3 * x) * (3 * y) = 9 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (3 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h3r : ∀ x y : Int, (3 * x) * y = 3 * (x * y) := fun x y => Int.mul_assoc 3 x y
      have h3l : ∀ x y : Int, x * (3 * y) = 3 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 3 p1 p2, Int.mul_add 3 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      rw [h3, h3, h3, h3, h3r, h3r, h3l, h3l]; omega
    rw [sumRange_congr hc, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq_10 N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ib id (by omega) (by omega),
        sumRange_bInt_shift_half_10 N ia (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half_10 N ib (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half_10 N ic (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_half_10 N id (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_even_10 N (ia + ib) (ic + id) (by omega) (by omega)]
    omega
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.two a b) * w1b_10 N z (.two c d)) =
      36 * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
      - 6 * (bInt (ia = 2 * ic - id) + bInt (ia = 2 * id - ic)
             + bInt (ib = 2 * ic - id) + bInt (ib = 2 * id - ic)
             + bInt (ic = 2 * ia - ib) + bInt (ic = 2 * ib - ia)
             + bInt (id = 2 * ia - ib) + bInt (id = 2 * ib - ia))
      + pairEE ia ib ic id := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.two a b) * w1b_10 N z (.two c d) =
        36 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        36 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        36 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        36 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
        6 * (bInt (ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
        6 * (bInt (ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
        6 * (bInt (ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
        6 * (bInt (ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
        6 * (bInt (ic = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
        6 * (bInt (ic = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) -
        6 * (bInt (id = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
        6 * (bInt (id = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) +
        (bInt (2 * ia - ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
        (bInt (2 * ia - ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) +
        (bInt (2 * ib - ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
        (bInt (2 * ib - ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) := by
      intro z _; unfold w1b_10
      let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
      let p3 := bInt (2 * ia - ib = (z : Int) - N); let p4 := bInt (2 * ib - ia = (z : Int) - N)
      let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
      let q3 := bInt (2 * ic - id = (z : Int) - N); let q4 := bInt (2 * id - ic = (z : Int) - N)
      change (6 * (p1 + p2) - (p3 + p4)) * (6 * (q1 + q2) - (q3 + q4)) =
        36 * (p1 * q1) + 36 * (p1 * q2) + 36 * (p2 * q1) + 36 * (p2 * q2)
        - 6 * (p1 * q3) - 6 * (p1 * q4) - 6 * (p2 * q3) - 6 * (p2 * q4)
        - 6 * (q1 * p3) - 6 * (q1 * p4) - 6 * (q2 * p3) - 6 * (q2 * p4)
        + p3 * q3 + p3 * q4 + p4 * q3 + p4 * q4
      have h6 : ∀ x y : Int, (6 * x) * (6 * y) = 36 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (6 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h6r : ∀ x y : Int, (6 * x) * y = 6 * (x * y) := fun x y => Int.mul_assoc 6 x y
      have h6l : ∀ x y : Int, x * (6 * y) = 6 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 6 p1 p2, Int.mul_add 6 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      rw [h6, h6, h6, h6, h6r, h6r, h6r, h6r, h6l, h6l, h6l, h6l]; omega
    rw [sumRange_congr hc,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq_10 N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ib id (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ia (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ia (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ib (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ib (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ic (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N ic (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N id (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N id (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N (2 * ia - ib) (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N (2 * ia - ib) (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N (2 * ib - ia) (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq_10 N (2 * ib - ia) (2 * id - ic) (by omega) (by omega)]
    unfold pairEE; omega
  -- Reuse the EXACT `wOddM`, `wGap`, `wOddGap`, `wW` sums directly from `qMat_two_two` (`m = 16`)!
  have h16 := qMat_two_two hab hb hcd hd
  -- Wait: compute `qMat10 - qMat` on the pair `(a,b), (c,d)`! They share IDENTICAL `wOddM, wGap, wOddGap, wW`!
  -- Actually evaluating `qMat10` vs `qMat` directly:
  have hdiff_1a1b :
      (6 * (w0_10 (.two a b) * w0_10 (.two c d)) +
        2 * sumRange (3 * N) (fun z => w1a_10 N z (.two a b) * w1a_10 N z (.two c d)) +
        sumRange (3 * N) (fun z => w1b_10 N z (.two a b) * w1b_10 N z (.two c d))) -
      (10 * (w0 (.two a b) * w0 (.two c d)) +
        2 * sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d)) +
        sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d))) =
      qPair10 a b c d - qPair a b c d := by
    have h1a16 : sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d)) =
        25 * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
        - 5 * (bInt (ic + id = 2 * ia) + bInt (ic + id = 2 * ib)
               + bInt (ia + ib = 2 * ic) + bInt (ia + ib = 2 * id))
        + bInt (ia + ib = ic + id ∧ (ia + ib) % 2 = 0) := by
      have hc : ∀ z, z < 3 * N →
          w1a N z (.two a b) * w1a N z (.two c d) =
          25 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
          25 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
          25 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
          25 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
          5 * (bInt (ia = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
          5 * (bInt (ib = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) -
          5 * (bInt (ic = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) -
          5 * (bInt (id = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) +
          (bInt (ia + ib = 2 * ((z : Int) - N)) * bInt (ic + id = 2 * ((z : Int) - N))) := by
        intro z _; unfold w1a
        let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
        let p3 := bInt (ia + ib = 2 * ((z : Int) - N))
        let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
        let q3 := bInt (ic + id = 2 * ((z : Int) - N))
        change (5 * (p1 + p2) - p3) * (5 * (q1 + q2) - q3) =
          25 * (p1 * q1) + 25 * (p1 * q2) + 25 * (p2 * q1) + 25 * (p2 * q2)
          - 5 * (p1 * q3) - 5 * (p2 * q3) - 5 * (q1 * p3) - 5 * (q2 * p3) + p3 * q3
        have h5 : ∀ x y : Int, (5 * x) * (5 * y) = 25 * (x * y) := by
          intro x y; rw [Int.mul_assoc, Int.mul_comm x (5 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
        have h5r : ∀ x y : Int, (5 * x) * y = 5 * (x * y) := fun x y => Int.mul_assoc 5 x y
        have h5l : ∀ x y : Int, x * (5 * y) = 5 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 5 p1 p2, Int.mul_add 5 q1 q2]
        repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
        rw [h5, h5, h5, h5, h5r, h5r, h5l, h5l]; omega
      rw [sumRange_congr hc, sumRange_add_fn,
          sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
          sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
          sumRange_bInt_shift_eq_10 N ia ic (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ia id (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ib ic (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ib id (by omega) (by omega),
          sumRange_bInt_shift_half_10 N ia (ic + id) (by omega) (by omega),
          sumRange_bInt_shift_half_10 N ib (ic + id) (by omega) (by omega),
          sumRange_bInt_shift_half_10 N ic (ia + ib) (by omega) (by omega),
          sumRange_bInt_shift_half_10 N id (ia + ib) (by omega) (by omega),
          sumRange_bInt_shift_even_10 N (ia + ib) (ic + id) (by omega) (by omega)]
      omega
    have h1b16 : sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d)) =
        100 * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
        - 10 * (bInt (ia = 2 * ic - id) + bInt (ia = 2 * id - ic)
                + bInt (ib = 2 * ic - id) + bInt (ib = 2 * id - ic)
                + bInt (ic = 2 * ia - ib) + bInt (ic = 2 * ib - ia)
                + bInt (id = 2 * ia - ib) + bInt (id = 2 * ib - ia))
        + pairEE ia ib ic id := by
      have hc : ∀ z, z < 3 * N →
          w1b N z (.two a b) * w1b N z (.two c d) =
          100 * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
          100 * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
          100 * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
          100 * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) -
          10 * (bInt (ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
          10 * (bInt (ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
          10 * (bInt (ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) -
          10 * (bInt (ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) -
          10 * (bInt (ic = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
          10 * (bInt (ic = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) -
          10 * (bInt (id = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) -
          10 * (bInt (id = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) +
          (bInt (2 * ia - ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
          (bInt (2 * ia - ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) +
          (bInt (2 * ib - ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
          (bInt (2 * ib - ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) := by
        intro z _; unfold w1b
        let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
        let p3 := bInt (2 * ia - ib = (z : Int) - N); let p4 := bInt (2 * ib - ia = (z : Int) - N)
        let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
        let q3 := bInt (2 * ic - id = (z : Int) - N); let q4 := bInt (2 * id - ic = (z : Int) - N)
        change (10 * (p1 + p2) - (p3 + p4)) * (10 * (q1 + q2) - (q3 + q4)) =
          100 * (p1 * q1) + 100 * (p1 * q2) + 100 * (p2 * q1) + 100 * (p2 * q2)
          - 10 * (p1 * q3) - 10 * (p1 * q4) - 10 * (p2 * q3) - 10 * (p2 * q4)
          - 10 * (q1 * p3) - 10 * (q1 * p4) - 10 * (q2 * p3) - 10 * (q2 * p4)
          + p3 * q3 + p3 * q4 + p4 * q3 + p4 * q4
        have h10 : ∀ x y : Int, (10 * x) * (10 * y) = 100 * (x * y) := by
          intro x y; rw [Int.mul_assoc, Int.mul_comm x (10 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
        have h10r : ∀ x y : Int, (10 * x) * y = 10 * (x * y) := fun x y => Int.mul_assoc 10 x y
        have h10l : ∀ x y : Int, x * (10 * y) = 10 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 10 p1 p2, Int.mul_add 10 q1 q2]
        repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
        rw [h10, h10, h10, h10, h10r, h10r, h10r, h10r, h10l, h10l, h10l, h10l]; omega
      rw [sumRange_congr hc,
          sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
          sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
          sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
          sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
          sumRange_bInt_shift_eq_10 N ia ic (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ia id (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ib ic (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ib id (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ia (2 * ic - id) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ia (2 * id - ic) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ib (2 * ic - id) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ib (2 * id - ic) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ic (2 * ia - ib) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N ic (2 * ib - ia) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N id (2 * ia - ib) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N id (2 * ib - ia) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N (2 * ia - ib) (2 * ic - id) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N (2 * ia - ib) (2 * id - ic) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N (2 * ib - ia) (2 * ic - id) (by omega) (by omega),
          sumRange_bInt_shift_eq_10 N (2 * ib - ia) (2 * id - ic) (by omega) (by omega)]
      unfold pairEE; omega
    rw [h1a, h1b, h1a16, h1b16]
    unfold qPair10 qPair ovCount crossCount w0_10 w0
    have hcast : ∀ x y : Nat, bInt ((x : Int) = (y : Int)) = bInt (x = y) :=
      fun x y => bInt_iff (by omega)
    have hsym : ∀ x y : Int, bInt (x = y) = bInt (y = x) :=
      fun x y => bInt_iff eq_comm
    dsimp only [ia, ib, ic, id]
    rw [hcast, hcast, hcast, hcast,
        bInt_iff (show ((c : Int) + d = 2 * a) ↔ c + d = 2 * a by omega),
        bInt_iff (show ((c : Int) + d = 2 * b) ↔ c + d = 2 * b by omega),
        bInt_iff (show ((a : Int) + b = 2 * c) ↔ a + b = 2 * c by omega),
        bInt_iff (show ((a : Int) + b = 2 * d) ↔ a + b = 2 * d by omega),
        hsym a (2 * (c : Int) - d), hsym a (2 * (d : Int) - c),
        hsym b (2 * (c : Int) - d), hsym b (2 * (d : Int) - c),
        hsym c (2 * (a : Int) - b), hsym c (2 * (b : Int) - a),
        hsym d (2 * (a : Int) - b), hsym d (2 * (b : Int) - a)]
    omega
  have hq_diff : qMat10 N (.two a b) (.two c d) - qMat N (.two a b) (.two c d) =
      (6 * (w0_10 (.two a b) * w0_10 (.two c d))
       + 2 * sumRange (3 * N) (fun z => w1a_10 N z (.two a b) * w1a_10 N z (.two c d))
       + sumRange (3 * N) (fun z => w1b_10 N z (.two a b) * w1b_10 N z (.two c d))) -
      (10 * (w0 (.two a b) * w0 (.two c d))
       + 2 * sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d))
       + sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d))) := by
    unfold qMat10 qMat
    rw [Int.mul_assoc 10 (w0 (.two a b)) (w0 (.two c d))]
    omega
  omega

/-! ## Section 3. Scale-and-Shift Invariant 52-Point Affine Census (`sum_off ≤ 416 < 478`) -/

/-- Pair-pair residual for `m = 10`. -/
def rPair10 (a b c d : Nat) : Int :=
  mu10 (unionRow2 (.two a b) (.two c d)) - qPair10 a b c d

theorem rPair10_symm {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    rPair10 a b c d = rPair10 c d a b := by
  unfold rPair10
  have hI : Row2.valid N (.two a b) := ⟨hab, hb⟩
  have hJ : Row2.valid N (.two c d) := ⟨hcd, hd⟩
  rw [unionRow2_symm hI hJ, ← qMat10_two_two hab hb hcd hd,
      qMat10_symm, qMat10_two_two hcd hd hab hb]

theorem rPair10_diag {a b : Nat} (hab : a < b) : rPair10 a b a b = 478 := by
  unfold rPair10 qPair10 ovCount crossCount shadowSum pairEE
  have hu : unionRow2 (.two a b) (.two a b) = .s2 a b := by
    have h1 : ¬ (b < a) := by omega
    have h2 : ¬ (b = a) := by omega
    simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2]
  rw [hu]
  dsimp only [mu10]
  rw [bInt_pos (show a = a from rfl),
      bInt_neg (show ¬ (a = b) by omega),
      bInt_neg (show ¬ (b = a) by omega),
      bInt_pos (show b = b from rfl),
      bInt_neg (show ¬ (a + b = 2 * a) by omega),
      bInt_neg (show ¬ (a + b = 2 * b) by omega),
      bInt_neg (show ¬ (2 * (a : Int) - b = a) by omega),
      bInt_neg (show ¬ (2 * (b : Int) - a = a) by omega),
      bInt_neg (show ¬ (2 * (a : Int) - b = b) by omega),
      bInt_neg (show ¬ (2 * (b : Int) - a = b) by omega),
      bInt_pos (show a + b = a + b from rfl),
      bInt_pos (show 2 * (a : Int) - b = 2 * a - b from rfl),
      bInt_neg (show ¬ (2 * (a : Int) - b = 2 * b - a) by omega),
      bInt_neg (show ¬ (2 * (b : Int) - a = 2 * a - b) by omega),
      bInt_pos (show 2 * (b : Int) - a = 2 * b - a from rfl),
      bInt_pos (show b - a = b - a from rfl),
      bInt_neg (show ¬ (b - a = 2 * (b - a)) by omega),
      bInt_pos (show 2 * a + b = 2 * a + b from rfl),
      bInt_neg (show ¬ (2 * a + b = a + 2 * b) by omega),
      bInt_neg (show ¬ (a + 2 * b = 2 * a + b) by omega),
      bInt_pos (show a + 2 * b = a + 2 * b from rfl)]
  rfl

/-- Exact 28 homogeneous lines `A*(c - a) + B*(d - a) = C*(b - a)` (indices `0..3` overlap,
    `4..15` 3-AP, `16..27` shadow) as an O(1) pattern-matching lookup table (zero `List`/`GetElem?`). -/
def line28 : Nat → Int × Int × Int
  | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (1, 0, 1) | 3 => (0, 1, 1)
  | 4 => (2, 0, 1) | 5 => (0, 2, 1) | 6 => (1, 1, 0) | 7 => (1, 1, 2)
  | 8 => (1, 0, -1) | 9 => (1, 0, 2) | 10 => (0, 1, -1) | 11 => (0, 1, 2)
  | 12 => (2, -1, 0) | 13 => (-1, 2, 0) | 14 => (2, -1, 1) | 15 => (-1, 2, 1)
  | 16 => (1, 1, 1) | 17 => (2, -1, -1) | 18 => (-1, 2, -1) | 19 => (2, -1, 2)
  | 20 => (-1, 2, 2) | 21 => (-1, 1, 1) | 22 => (-1, 1, 2) | 23 => (-2, 2, 1)
  | 24 => (2, 1, 1) | 25 => (1, 2, 1) | 26 => (2, 1, 2) | 27 => (1, 2, 2)
  | _ => (0, 0, 0)

/-- Fast pure-`Bool` integer equality indicator (`= bInt (x = y)`). -/
def bEqInt (x y : Int) : Int := if x == y then 1 else 0

private theorem bEqInt_eq_bInt (x y : Int) : bEqInt x y = bInt (x = y) := by
  unfold bEqInt bInt; by_cases h : x = y <;> simp [h]

def pairEEInt (x1 x2 y1 y2 : Int) : Int :=
  bEqInt (2 * x1 - x2) (2 * y1 - y2) + bEqInt (2 * x1 - x2) (2 * y2 - y1) +
  bEqInt (2 * x2 - x1) (2 * y1 - y2) + bEqInt (2 * x2 - x1) (2 * y2 - y1)

private theorem pairEEInt_eq_pairEE (x1 x2 y1 y2 : Int) :
    pairEEInt x1 x2 y1 y2 = pairEE x1 x2 y1 y2 := by
  unfold pairEEInt pairEE; simp only [bEqInt_eq_bInt]

/-- Proposition that `(a, b, c, d)` lies on line `(A, B, C)`: `A*(c - a) + B*(d - a) = C*(b - a)`. -/
def onLine (L : Int × Int × Int) (a b c d : Nat) : Prop :=
  L.1 * ((c : Int) - a) + L.2.1 * ((d : Int) - a) = L.2.2 * ((b : Int) - a)

/-- Proposition that `(c, d)` sits at the affine point `(q, p1, p2)` relative to `(a, b)`:
    `q*(c - a) = p1*(b - a) ∧ q*(d - a) = p2*(b - a)`. -/
def onAffPt (pt : Int × Int × Int) (a b c d : Nat) : Prop :=
  pt.1 * ((c : Int) - a) = pt.2.1 * ((b : Int) - a) ∧
  pt.1 * ((d : Int) - a) = pt.2.2 * ((b : Int) - a)

instance instDecOnAffPt (pt : Int × Int × Int) (a b c d : Nat) : Decidable (onAffPt pt a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Exact pure-`Int` evaluation of `rPair10` at the scaled representative `(a, b, c, d) = (0, q, p1, p2)`
    with `q > 0` and `p1 < p2`. -/
def insertIntSorted (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertIntSorted x ys

def evalPointR10 (q p1 p2 : Int) : Int :=
  let a : Int := 0; let b : Int := q; let c : Int := p1; let d : Int := p2
  let ov := bEqInt a c + bEqInt a d + bEqInt b c + bEqInt b d
  let cross :=
    bEqInt (a + b) (2 * c) + bEqInt (a + b) (2 * d) + bEqInt (c + d) (2 * a) + bEqInt (c + d) (2 * b) +
    bEqInt (2 * a - b) c + bEqInt (2 * b - a) c + bEqInt (2 * a - b) d + bEqInt (2 * b - a) d +
    bEqInt (2 * c - d) a + bEqInt (2 * d - c) a + bEqInt (2 * c - d) b + bEqInt (2 * d - c) b
  let smm := bEqInt (a + b) (c + d)
  let pee := pairEEInt a b c d
  let gap := 2 * bEqInt (b - a) (d - c) + bEqInt (d - c) (2 * (b - a)) + bEqInt (b - a) (2 * (d - c))
  let w :=
    bEqInt (2 * a + b) (2 * c + d) + bEqInt (2 * a + b) (c + 2 * d) +
    bEqInt (a + 2 * b) (2 * c + d) + bEqInt (a + 2 * b) (c + 2 * d)
  let qVal := 6 + 54 * ov - 6 * cross + (2 * smm + pee + gap + w)
  let pts := insertIntSorted d (insertIntSorted c (insertIntSorted b [a]))
  let muVal :=
    match pts with
    | [_, _] => 600
    | [x, y, z] => if x + z == 2 * y then 0 else 60
    | [x, y, z, t] =>
        if (x + z == 2 * y) || (x + t == 2 * y) || (x + t == 2 * z) || (y + t == 2 * z) then 0
        else 6 + 2 * bEqInt (x + t) (y + z) + (pairEEInt x y z t + pairEEInt x z y t + pairEEInt x t y z)
    | _ => 0
  muVal - qVal

/-- The exact 52 nonzero off-diagonal affine points `(q, p1, p2)` of `rPair10`. -/
def pts52 : List (Int × Int × Int) := [
  (1, -4, -2), (1, -4, -1), (1, -3, -1), (1, -3, 2), (1, -2, -1), (1, -2, 0),
  (1, -2, 2), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, -1, 3), (1, -1, 4),
  (1, 0, 2), (1, 1, 2), (1, 1, 3), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 5),
  (2, -3, -2), (2, -3, 1), (2, -2, -1), (2, -2, 1), (2, -2, 3), (2, -1, 0),
  (2, -1, 1), (2, -1, 4), (2, 0, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5),
  (2, 2, 3), (2, 3, 4), (2, 4, 5),
  (3, -2, -1), (3, -2, 2), (3, -1, 1), (3, 1, 2), (3, 1, 5), (3, 2, 4), (3, 4, 5),
  (4, -1, 1), (4, -1, 2), (4, 1, 2), (4, 2, 3), (4, 2, 5), (4, 3, 5),
  (5, 1, 2), (5, 1, 3), (5, 2, 4), (5, 3, 4)
]

def sumNatInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumNatInt xs

/-- Exact `ℓ_1` total weight of all 52 points: **`416 < 478`** (margin `+62`)! -/
theorem pts52_sum_eq_416 :
    sumNatInt (pts52.map (fun t => (Int.natAbs (evalPointR10 t.1 t.2.1 t.2.2) : Int))) = 416 := by
  decide

theorem pts52_q_pos : pts52.all (fun t => decide (0 < t.1)) = true := by decide

/-- Normalize rational intersection `(det, numU, numV)` with `det ≠ 0` to canonical `(q, p1, p2)` with `q > 0`. -/
def normTriple (det nu nv : Int) : Int × Int × Int :=
  let (d', u', v') := if det < 0 then (-det, -nu, -nv) else (det, nu, nv)
  let g : Int := (Nat.gcd d'.natAbs (Nat.gcd u'.natAbs v'.natAbs) : Int)
  (d' / g, u' / g, v' / g)

/-- Check that every pair `(i, j)` of the 28 lines (`0 ≤ i < 16`, `i < j < 28`) is either strictly
    parallel (impossible for `b > a`) or intersects at `p1 ≥ p2`, `(0, q)`, a point with `evalPointR10 = 0`,
    or a point explicitly listed in `pts52`! -/
def checkAllLinePairs : Bool :=
  (List.range 16).all fun i =>
    ((List.range 28).filter (fun j => i < j)).all fun j =>
      let L1 := line28 i
      let L2 := line28 j
      let det := L1.1 * L2.2.1 - L2.1 * L1.2.1
      if det == 0 then
        (L1.1 * L2.2.2 - L2.1 * L1.2.2 != 0) || (L1.2.1 * L2.2.2 - L2.2.1 * L1.2.2 != 0)
      else
        let nu := L1.2.2 * L2.2.1 - L2.2.2 * L1.2.1
        let nv := L1.1 * L2.2.2 - L2.1 * L1.2.2
        let pt := normTriple det nu nv
        let (q, p1, p2) := pt
        decide (0 < q) &&
        (decide (p2 ≤ p1) ||
         ((p1 == 0) && (p2 == q)) ||
         (evalPointR10 q p1 p2 == 0) ||
         pts52.elem pt)

/-- Kernel-checked exhaustive verification of all `16 × 28` line-pair intersections (~0.05s)! -/
theorem checkAllLinePairs_ok : checkAllLinePairs = true := by
  decide

/-! ### Exact Homogeneous Scale-and-Shift Invariance (`rPair10_eq_evalPoint`) -/

private theorem mul_pos_eq_zero_iff {k x : Int} (hk : 0 < k) : k * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · exfalso
      by_cases hpos : 0 < x
      · have : 0 < k * x := Int.mul_pos hk hpos; omega
      · have : 0 < k * (-x) := Int.mul_pos hk (by omega)
        rw [Int.mul_neg] at this; omega
  · rintro rfl; exact Int.mul_zero k

private theorem mul_pos_lt_zero_iff {k x : Int} (hk : 0 < k) : k * x < 0 ↔ x < 0 := by
  constructor
  · intro h
    by_cases hx : x < 0
    · exact hx
    · exfalso; have : 0 ≤ k * x := Int.mul_nonneg (by omega) (by omega); omega
  · intro hx
    have : 0 < k * (-x) := Int.mul_pos hk (by omega)
    rw [Int.mul_neg] at this; omega

/-- Fundamental affine invariance for ANY zero-sum linear combination of `(a, b, c, d)`! -/
private theorem homog4_eq_iff {a b c d : Nat} {q p1 p2 : Int}
    (hab : a < b) (hq : 0 < q) (hon : onAffPt (q, p1, p2) a b c d)
    (α β γ δ : Int) (hsum : α + β + γ + δ = 0) :
    (α * a + β * b + γ * c + δ * d = 0) ↔ (β * q + γ * p1 + δ * p2 = 0) := by
  have hba : (0 : Int) < (b : Int) - a := by omega
  have hident : q * (α * a + β * b + γ * c + δ * d) = (β * q + γ * p1 + δ * p2) * ((b : Int) - a) := by
    have hα : α = -β - γ - δ := by omega
    have h1 : α * a + β * b + γ * c + δ * d = β * ((b : Int) - a) + γ * ((c : Int) - a) + δ * ((d : Int) - a) := by
      rw [hα]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.neg_mul]
      omega
    rw [h1, Int.mul_add, Int.mul_add]
    dsimp only [onAffPt] at hon
    have t1 : q * (β * ((b : Int) - a)) = (β * q) * ((b : Int) - a) := by ac_rfl
    have t2 : q * (γ * ((c : Int) - a)) = (γ * p1) * ((b : Int) - a) := by
      have : q * (γ * ((c : Int) - a)) = γ * (q * ((c : Int) - a)) := by ac_rfl
      rw [this, hon.1]; ac_rfl
    have t3 : q * (δ * ((d : Int) - a)) = (δ * p2) * ((b : Int) - a) := by
      have : q * (δ * ((d : Int) - a)) = δ * (q * ((d : Int) - a)) := by ac_rfl
      rw [this, hon.2]; ac_rfl
    rw [t1, t2, t3, Int.add_mul, Int.add_mul]
  rw [← mul_pos_eq_zero_iff hq, hident, Int.mul_comm, mul_pos_eq_zero_iff hba]

private theorem homog4_lt_iff {a b c d : Nat} {q p1 p2 : Int}
    (hab : a < b) (hq : 0 < q) (hon : onAffPt (q, p1, p2) a b c d)
    (α β γ δ : Int) (hsum : α + β + γ + δ = 0) :
    (α * a + β * b + γ * c + δ * d < 0) ↔ (β * q + γ * p1 + δ * p2 < 0) := by
  have hba : (0 : Int) < (b : Int) - a := by omega
  have hident : q * (α * a + β * b + γ * c + δ * d) = (β * q + γ * p1 + δ * p2) * ((b : Int) - a) := by
    have hα : α = -β - γ - δ := by omega
    have h1 : α * a + β * b + γ * c + δ * d = β * ((b : Int) - a) + γ * ((c : Int) - a) + δ * ((d : Int) - a) := by
      rw [hα]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.neg_mul]
      omega
    rw [h1, Int.mul_add, Int.mul_add]
    dsimp only [onAffPt] at hon
    have t1 : q * (β * ((b : Int) - a)) = (β * q) * ((b : Int) - a) := by ac_rfl
    have t2 : q * (γ * ((c : Int) - a)) = (γ * p1) * ((b : Int) - a) := by
      have : q * (γ * ((c : Int) - a)) = γ * (q * ((c : Int) - a)) := by ac_rfl
      rw [this, hon.1]; ac_rfl
    have t3 : q * (δ * ((d : Int) - a)) = (δ * p2) * ((b : Int) - a) := by
      have : q * (δ * ((d : Int) - a)) = δ * (q * ((d : Int) - a)) := by ac_rfl
      rw [this, hon.2]; ac_rfl
    rw [t1, t2, t3, Int.add_mul, Int.add_mul]
  rw [← mul_pos_lt_zero_iff hq, hident, Int.mul_comm, mul_pos_lt_zero_iff hba]

/-- Order-preserving bijection lemma: evaluating `rPair10` at `(a, b, c, d)` equals `evalPointR10 q p1 p2`! -/
theorem rPair10_eq_evalPoint {a b c d : Nat} {q p1 p2 : Int}
    (hab : a < b) (hcd : c < d) (hq : 0 < q) (hon : onAffPt (q, p1, p2) a b c d) :
    rPair10 a b c d = evalPointR10 q p1 p2 := by
  -- Helper shorthand for homogeneous equalities and strict inequalities
  have heq := fun α β γ δ hs => homog4_eq_iff hab hq hon α β γ δ hs
  have hlt := fun α β γ δ hs => homog4_lt_iff hab hq hon α β γ δ hs
  have hca_eq : (c = a) ↔ (p1 = 0) := by
    have h := heq (-1) 0 1 0 (by decide); omega
  have hda_eq : (d = a) ↔ (p2 = 0) := by
    have h := heq (-1) 0 0 1 (by decide); omega
  have hcb_eq : (c = b) ↔ (p1 = q) := by
    have h := heq 0 (-1) 1 0 (by decide); omega
  have hdb_eq : (d = b) ↔ (p2 = q) := by
    have h := heq 0 (-1) 0 1 (by decide); omega
  have hca_lt : (c < a) ↔ (p1 < 0) := by
    have h := hlt (-1) 0 1 0 (by decide); omega
  have hac_lt : (a < c) ↔ (0 < p1) := by
    have h := hlt 1 0 (-1) 0 (by decide); omega
  have hda_lt : (d < a) ↔ (p2 < 0) := by
    have h := hlt (-1) 0 0 1 (by decide); omega
  have had_lt : (a < d) ↔ (0 < p2) := by
    have h := hlt 1 0 0 (-1) (by decide); omega
  have hcb_lt : (c < b) ↔ (p1 < q) := by
    have h := hlt 0 (-1) 1 0 (by decide); omega
  have hbc_lt : (b < c) ↔ (q < p1) := by
    have h := hlt 0 1 (-1) 0 (by decide); omega
  have hdb_lt : (d < b) ↔ (p2 < q) := by
    have h := hlt 0 (-1) 0 1 (by decide); omega
  have hbd_lt : (b < d) ↔ (q < p2) := by
    have h := hlt 0 1 0 (-1) (by decide); omega
  have hp12 : p1 < p2 := by
    have h := hlt 0 0 1 (-1) (by decide); omega
  -- 1) `qPair10 a b c d` equals the `qVal` of `evalPointR10 q p1 p2` term-by-term!
  have hq_eq : qPair10 a b c d =
      6 + 54 * (bInt ((0 : Int) = p1) + bInt ((0 : Int) = p2) + bInt (q = p1) + bInt (q = p2)) -
      6 * (bInt ((0 : Int) + q = 2 * p1) + bInt ((0 : Int) + q = 2 * p2) +
           bInt (p1 + p2 = 2 * (0 : Int)) + bInt (p1 + p2 = 2 * q) +
           bInt (2 * (0 : Int) - q = p1) + bInt (2 * q - 0 = p1) +
           bInt (2 * (0 : Int) - q = p2) + bInt (2 * q - 0 = p2) +
           bInt (2 * p1 - p2 = 0) + bInt (2 * p2 - p1 = 0) +
           bInt (2 * p1 - p2 = q) + bInt (2 * p2 - p1 = q)) +
      (2 * bInt ((0 : Int) + q = p1 + p2) + pairEE 0 q p1 p2 +
       (2 * bInt (q - 0 = p2 - p1) + bInt (p2 - p1 = 2 * (q - 0)) + bInt (q - 0 = 2 * (p2 - p1))) +
       (bInt (2 * (0 : Int) + q = 2 * p1 + p2) + bInt (2 * (0 : Int) + q = p1 + 2 * p2) +
        bInt ((0 : Int) + 2 * q = 2 * p1 + p2) + bInt ((0 : Int) + 2 * q = p1 + 2 * p2))) := by
    unfold qPair10 ovCount crossCount shadowSum pairEE
    rw [bInt_iff (show (a = c) ↔ ((0 : Int) = p1) by omega),
        bInt_iff (show (a = d) ↔ ((0 : Int) = p2) by omega),
        bInt_iff (show (b = c) ↔ (q = p1) by omega),
        bInt_iff (show (b = d) ↔ (q = p2) by omega),
        bInt_iff (show (a + b = 2 * c) ↔ ((0 : Int) + q = 2 * p1) by have h := heq 1 1 (-2) 0 (by decide); omega),
        bInt_iff (show (a + b = 2 * d) ↔ ((0 : Int) + q = 2 * p2) by have h := heq 1 1 0 (-2) (by decide); omega),
        bInt_iff (show (c + d = 2 * a) ↔ (p1 + p2 = 2 * (0 : Int)) by have h := heq (-2) 0 1 1 (by decide); omega),
        bInt_iff (show (c + d = 2 * b) ↔ (p1 + p2 = 2 * q) by have h := heq 0 (-2) 1 1 (by decide); omega),
        bInt_iff (show (2 * (a : Int) - b = c) ↔ (2 * (0 : Int) - q = p1) by have h := heq 2 (-1) (-1) 0 (by decide); omega),
        bInt_iff (show (2 * (b : Int) - a = c) ↔ (2 * q - 0 = p1) by have h := heq (-1) 2 (-1) 0 (by decide); omega),
        bInt_iff (show (2 * (a : Int) - b = d) ↔ (2 * (0 : Int) - q = p2) by have h := heq 2 (-1) 0 (-1) (by decide); omega),
        bInt_iff (show (2 * (b : Int) - a = d) ↔ (2 * q - 0 = p2) by have h := heq (-1) 2 0 (-1) (by decide); omega),
        bInt_iff (show (2 * (c : Int) - d = a) ↔ (2 * p1 - p2 = 0) by have h := heq (-1) 0 2 (-1) (by decide); omega),
        bInt_iff (show (2 * (d : Int) - c = a) ↔ (2 * p2 - p1 = 0) by have h := heq (-1) 0 (-1) 2 (by decide); omega),
        bInt_iff (show (2 * (c : Int) - d = b) ↔ (2 * p1 - p2 = q) by have h := heq 0 (-1) 2 (-1) (by decide); omega),
        bInt_iff (show (2 * (d : Int) - c = b) ↔ (2 * p2 - p1 = q) by have h := heq 0 (-1) (-1) 2 (by decide); omega),
        bInt_iff (show (a + b = c + d) ↔ ((0 : Int) + q = p1 + p2) by have h := heq 1 1 (-1) (-1) (by decide); omega),
        bInt_iff (show (2 * (a : Int) - b = 2 * c - d) ↔ (2 * (0 : Int) - q = 2 * p1 - p2) by have h := heq 2 (-1) (-2) 1 (by decide); omega),
        bInt_iff (show (2 * (a : Int) - b = 2 * d - c) ↔ (2 * (0 : Int) - q = 2 * p2 - p1) by have h := heq 2 (-1) 1 (-2) (by decide); omega),
        bInt_iff (show (2 * (b : Int) - a = 2 * c - d) ↔ (2 * q - 0 = 2 * p1 - p2) by have h := heq (-1) 2 (-2) 1 (by decide); omega),
        bInt_iff (show (2 * (b : Int) - a = 2 * d - c) ↔ (2 * q - 0 = 2 * p2 - p1) by have h := heq (-1) 2 1 (-2) (by decide); omega),
        bInt_iff (show (b - a = d - c) ↔ (q - 0 = p2 - p1) by have h := heq (-1) 1 1 (-1) (by decide); omega),
        bInt_iff (show (b - a = 2 * (d - c)) ↔ (q - 0 = 2 * (p2 - p1)) by have h := heq (-1) 1 2 (-2) (by decide); omega),
        bInt_iff (show (d - c = 2 * (b - a)) ↔ (p2 - p1 = 2 * (q - 0)) by have h := heq 2 (-2) (-1) 1 (by decide); omega),
        bInt_iff (show (2 * a + b = 2 * c + d) ↔ (2 * (0 : Int) + q = 2 * p1 + p2) by have h := heq 2 1 (-2) (-1) (by decide); omega),
        bInt_iff (show (2 * a + b = c + 2 * d) ↔ (2 * (0 : Int) + q = p1 + 2 * p2) by have h := heq 2 1 (-1) (-2) (by decide); omega),
        bInt_iff (show (a + 2 * b = 2 * c + d) ↔ ((0 : Int) + 2 * q = 2 * p1 + p2) by have h := heq 1 2 (-2) (-1) (by decide); omega),
        bInt_iff (show (a + 2 * b = c + 2 * d) ↔ ((0 : Int) + 2 * q = p1 + 2 * p2) by have h := heq 1 2 (-1) (-2) (by decide); omega)]
    omega
  -- 2) `mu10 (unionRow2 (.two a b) (.two c d))` equals `muVal` of `evalPointR10 q p1 p2`!
  -- Both map the exact same sorted list (via order-preserving affine map `x ↦ (q*(x-a))/(b-a)`):
  -- Match every one of the 13 relative orderings of `(a < b)` and `(c < d)` cleanly!
  have hmu_eq : mu10 (unionRow2 (.two a b) (.two c d)) =
      (match insertIntSorted p2 (insertIntSorted p1 (insertIntSorted q [0])) with
       | [_, _] => 600
       | [x, y, z] => if x + z == 2 * y then 0 else 60
       | [x, y, z, t] =>
           if (x + z == 2 * y) || (x + t == 2 * y) || (x + t == 2 * z) || (y + t == 2 * z) then 0
           else 6 + 2 * bInt (x + t = y + z) + (pairEE x y z t + pairEE x z y t + pairEE x t y z)
       | _ => 0) := by
    -- Helper for 3-element case
    have h3 : ∀ (x y z : Nat) (ix iy iz : Int),
        (x + z = 2 * y ↔ ix + iz = 2 * iy) →
        mu10 (.s3 x y z) = if ix + iz == 2 * iy then 0 else 60 := by
      intro x y z ix iy iz hiff
      dsimp only [mu10]
      by_cases h : x + z = 2 * y
      · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (hiff.mp h)]
      · rw [beq_false_of_ne h, beq_false_of_ne (fun h' => h (hiff.mpr h'))]
    -- Direct helper for 4-element case with exact `ix iy iz it`
    have h4e : ∀ (x y z t : Nat) (ix iy iz it : Int),
        (x + z = 2 * y ↔ ix + iz = 2 * iy) →
        (x + t = 2 * y ↔ ix + it = 2 * iy) →
        (x + t = 2 * z ↔ ix + it = 2 * iz) →
        (y + t = 2 * z ↔ iy + it = 2 * iz) →
        (x + t = y + z ↔ ix + it = iy + iz) →
        pairEE x y z t = pairEE ix iy iz it →
        pairEE x z y t = pairEE ix iz iy it →
        pairEE x t y z = pairEE ix it iy iz →
        mu10 (.s4 x y z t) =
          if (ix + iz == 2 * iy) || (ix + it == 2 * iy) || (ix + it == 2 * iz) || (iy + it == 2 * iz) then 0
          else 6 + 2 * bInt (ix + it = iy + iz) + (pairEE ix iy iz it + pairEE ix iz iy it + pairEE ix it iy iz) := by
      intro x y z t ix iy iz it e1 e2 e3 e4 e5 p1' p2' p3'
      dsimp only [mu10, Supp4.has3AP, smm4, see4]
      have b1 : (x + z == 2 * y) = (ix + iz == 2 * iy) := by
        by_cases h : x + z = 2 * y
        · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (e1.mp h)]
        · rw [beq_false_of_ne h, beq_false_of_ne (fun h' => h (e1.mpr h'))]
      have b2 : (x + t == 2 * y) = (ix + it == 2 * iy) := by
        by_cases h : x + t = 2 * y
        · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (e2.mp h)]
        · rw [beq_false_of_ne h, beq_false_of_ne (fun h' => h (e2.mpr h'))]
      have b3 : (x + t == 2 * z) = (ix + it == 2 * iz) := by
        by_cases h : x + t = 2 * z
        · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (e3.mp h)]
        · rw [beq_false_of_ne h, beq_false_of_ne (fun h' => h (e3.mpr h'))]
      have b4 : (y + t == 2 * z) = (iy + it == 2 * iz) := by
        by_cases h : y + t = 2 * z
        · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (e4.mp h)]
        · rw [beq_false_of_ne h, beq_false_of_ne (fun h' => h (e4.mpr h'))]
      simp only [b1, b2, b3, b4, bInt_iff e5, p1', p2', p3']
    -- Shorthand for `pairEE` invariance under any permutation of `(a, b, c, d)` ↔ `(0, q, p1, p2)`
    have hpe : ∀ (x1 x2 y1 y2 : Nat) (ix1 ix2 iy1 iy2 : Int),
        (2*(x1:Int)-x2 = 2*y1-y2 ↔ 2*ix1-ix2 = 2*iy1-iy2) →
        (2*(x1:Int)-x2 = 2*y2-y1 ↔ 2*ix1-ix2 = 2*iy2-iy1) →
        (2*(x2:Int)-x1 = 2*y1-y2 ↔ 2*ix2-ix1 = 2*iy1-iy2) →
        (2*(x2:Int)-x1 = 2*y2-y1 ↔ 2*ix2-ix1 = 2*iy2-iy1) →
        pairEE x1 x2 y1 y2 = pairEE ix1 ix2 iy1 iy2 := by
      intro _ _ _ _ _ _ _ _ f1 f2 f3 f4
      unfold pairEE; rw [bInt_iff f1, bInt_iff f2, bInt_iff f3, bInt_iff f4]
    -- Universal 4-element homogeneous invariance lemma (proved ONCE for any permutation!)
    have h4hom : ∀ (x y z t : Nat) (ix iy iz it : Int),
        (∀ α β γ δ : Int, α + β + γ + δ = 0 →
          (α * x + β * y + γ * z + δ * t = 0 ↔ α * ix + β * iy + γ * iz + δ * it = 0)) →
        mu10 (.s4 x y z t) =
          if (ix + iz == 2 * iy) || (ix + it == 2 * iy) || (ix + it == 2 * iz) || (iy + it == 2 * iz) then 0
          else 6 + 2 * bInt (ix + it = iy + iz) + (pairEE ix iy iz it + pairEE ix iz iy it + pairEE ix it iy iz) := by
      intro x y z t ix iy iz it h
      have hiff : ∀ α β γ δ : Int, α + β + γ + δ = 0 →
          (α * x + β * y + γ * z + δ * t = 0 ↔ α * ix + β * iy + γ * iz + δ * it = 0) := h
      apply h4e x y z t ix iy iz it
        (by have := hiff 1 (-2) 1 0 (by decide); omega)
        (by have := hiff 1 (-2) 0 1 (by decide); omega)
        (by have := hiff 1 0 (-2) 1 (by decide); omega)
        (by have := hiff 0 1 (-2) 1 (by decide); omega)
        (by have := hiff 1 (-1) (-1) 1 (by decide); omega)
        (hpe x y z t ix iy iz it
          (by have := hiff 2 (-1) (-2) 1 (by decide); omega)
          (by have := hiff 2 (-1) 1 (-2) (by decide); omega)
          (by have := hiff (-1) 2 (-2) 1 (by decide); omega)
          (by have := hiff (-1) 2 1 (-2) (by decide); omega))
        (hpe x z y t ix iz iy it
          (by have := hiff 2 (-2) (-1) 1 (by decide); omega)
          (by have := hiff 2 1 (-1) (-2) (by decide); omega)
          (by have := hiff (-1) (-2) 2 1 (by decide); omega)
          (by have := hiff (-1) 1 2 (-2) (by decide); omega))
        (hpe x t y z ix it iy iz
          (by have := hiff 2 (-2) 1 (-1) (by decide); omega)
          (by have := hiff 2 1 (-2) (-1) (by decide); omega)
          (by have := hiff (-1) (-2) 1 2 (by decide); omega)
          (by have := hiff (-1) 1 (-2) 2 (by decide); omega))
    have hIns0 : insertIntSorted q [0] = [0, q] := by
      dsimp only [insertIntSorted]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hIns0]
    -- Case split on exact relative order of `c` wrt `{a, b}` and `d` wrt `{a, b}`!
    by_cases hc1 : c < a
    · have hp1_lt0 : p1 < 0 := hca_lt.mp hc1
      by_cases hd1 : d < a
      · have hp2_lt0 : p2 < 0 := hda_lt.mp hd1
        have hu : unionRow2 (.two a b) (.two c d) = .s4 c d a b := by
          simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hd1, show ¬ (d < c) by omega, show ¬ (d = c) by omega]
        have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [p1, p2, 0, q] := by
          simp [insertIntSorted, hp1_lt0, hp2_lt0, show ¬ (p2 < p1) by omega, show ¬ (p2 = p1) by omega]
        rw [hu, hi]
        exact h4hom c d a b p1 p2 0 q (fun α β γ δ hs => by have := heq γ δ α β (by omega); omega)
      · by_cases hd2 : d = a
        · have hp2_eq0 : p2 = 0 := hda_eq.mp hd2
          have hu : unionRow2 (.two a b) (.two c d) = .s3 c a b := by
            simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hd2, show ¬ (a < c) by omega, show ¬ (a = c) by omega]
          have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [p1, 0, q] := by
            simp [insertIntSorted, hp1_lt0, hp2_eq0, show ¬ ((0 : Int) < p1) by omega, show ¬ ((0 : Int) = p1) by omega]
          rw [hu, hi]; exact h3 c a b p1 0 q (by have := heq (-2) 1 1 0 (by decide); omega)
        · have had : a < d := by omega
          have hp2_gt0 : 0 < p2 := had_lt.mp had
          by_cases hd3 : d < b
          · have hp2_ltq : p2 < q := hdb_lt.mp hd3
            have hu : unionRow2 (.two a b) (.two c d) = .s4 c a d b := by
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hd1, hd2, hd3, show ¬ (d < c) by omega, show ¬ (d = c) by omega]
            have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [p1, 0, p2, q] := by
              simp [insertIntSorted, hp1_lt0, hp2_ltq, show ¬ (p2 < p1) by omega, show ¬ (p2 = p1) by omega,
                show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega]
            rw [hu, hi]
            exact h4hom c a d b p1 0 p2 q (fun α β γ δ hs => by have := heq β δ α γ (by omega); omega)
          · by_cases hd4 : d = b
            · have hp2_eqq : p2 = q := hdb_eq.mp hd4
              have hu : unionRow2 (.two a b) (.two c d) = .s3 c a b := by
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hd4, show ¬ (b < c) by omega, show ¬ (b = c) by omega,
                  show ¬ (b < a) by omega, show ¬ (b = a) by omega]
              have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [p1, 0, q] := by
                simp [insertIntSorted, hp1_lt0, hp2_eqq, show ¬ (q < p1) by omega, show ¬ (q = p1) by omega,
                  show ¬ (q < 0) by omega, show ¬ (q = 0) by omega]
              rw [hu, hi]; exact h3 c a b p1 0 q (by have := heq (-2) 1 1 0 (by decide); omega)
            · have hbd : b < d := by omega
              have hp2_gtq : q < p2 := hbd_lt.mp hbd
              have hu : unionRow2 (.two a b) (.two c d) = .s4 c a b d := by
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hd1, hd2, hd3, hd4, show ¬ (d < c) by omega, show ¬ (d = c) by omega]
              have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [p1, 0, q, p2] := by
                simp [insertIntSorted, hp1_lt0, show ¬ (p2 < p1) by omega, show ¬ (p2 = p1) by omega,
                  show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega, show ¬ (p2 < q) by omega, show ¬ (p2 = q) by omega]
              rw [hu, hi]
              exact h4hom c a b d p1 0 q p2 (fun α β γ δ hs => by have := heq β γ α δ (by omega); omega)
    · by_cases hc2 : c = a
      · have hp1_eq0 : p1 = 0 := hca_eq.mp hc2
        by_cases hd3 : d < b
        · have hp2_ltq : p2 < q := hdb_lt.mp hd3
          have hu : unionRow2 (.two a b) (.two c d) = .s3 a d b := by
            simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc2, hd3, show ¬ (d < a) by omega, show ¬ (d = a) by omega]
          have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, p2, q] := by
            simp [insertIntSorted, hp1_eq0, hp2_ltq, show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega]
          rw [hu, hi]; exact h3 a d b 0 p2 q (by have := heq 1 1 0 (-2) (by decide); omega)
        · by_cases hd4 : d = b
          · have hp2_eqq : p2 = q := hdb_eq.mp hd4
            have hu : unionRow2 (.two a b) (.two c d) = .s2 a b := by
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc2, hd4, show ¬ (b < a) by omega, show ¬ (b = a) by omega]
            have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, q] := by
              simp [insertIntSorted, hp1_eq0, hp2_eqq, show ¬ (q < 0) by omega, show ¬ (q = 0) by omega]
            rw [hu, hi]; rfl
          · have hbd : b < d := by omega
            have hp2_gtq : q < p2 := hbd_lt.mp hbd
            have hu : unionRow2 (.two a b) (.two c d) = .s3 a b d := by
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc2, hd3, hd4, show ¬ (d < a) by omega, show ¬ (d = a) by omega]
            have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, q, p2] := by
              simp [insertIntSorted, hp1_eq0, show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega,
                show ¬ (p2 < q) by omega, show ¬ (p2 = q) by omega]
            rw [hu, hi]; exact h3 a b d 0 q p2 (by have := heq 1 (-2) 0 1 (by decide); omega)
      · have hac : a < c := by omega
        have hp1_gt0 : 0 < p1 := hac_lt.mp hac
        by_cases hc3 : c < b
        · have hp1_ltq : p1 < q := hcb_lt.mp hc3
          by_cases hd3 : d < b
          · have hp2_ltq : p2 < q := hdb_lt.mp hd3
            have hu : unionRow2 (.two a b) (.two c d) = .s4 a c d b := by
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hc2, hc3, hd3,
                show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega]
            have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, p1, p2, q] := by
              simp [insertIntSorted, hp1_ltq, hp2_ltq, show ¬ (p1 < 0) by omega, show ¬ (p1 = 0) by omega,
                show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega, show ¬ (p2 < p1) by omega, show ¬ (p2 = p1) by omega]
            rw [hu, hi]
            exact h4hom a c d b 0 p1 p2 q (fun α β γ δ hs => by have := heq α δ β γ (by omega); omega)
          · by_cases hd4 : d = b
            · have hp2_eqq : p2 = q := hdb_eq.mp hd4
              have hu : unionRow2 (.two a b) (.two c d) = .s3 a c b := by
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hc2, hc3, hd4,
                  show ¬ (b < a) by omega, show ¬ (b = a) by omega, show ¬ (b < c) by omega, show ¬ (b = c) by omega]
              have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, p1, q] := by
                simp [insertIntSorted, hp1_ltq, hp2_eqq, show ¬ (p1 < 0) by omega, show ¬ (p1 = 0) by omega,
                  show ¬ (q < 0) by omega, show ¬ (q = 0) by omega, show ¬ (q < p1) by omega, show ¬ (q = p1) by omega]
              rw [hu, hi]; exact h3 a c b 0 p1 q (by have := heq 1 1 (-2) 0 (by decide); omega)
            · have hbd : b < d := by omega
              have hp2_gtq : q < p2 := hbd_lt.mp hbd
              have hu : unionRow2 (.two a b) (.two c d) = .s4 a c b d := by
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hc2, hc3, hd3, hd4,
                  show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega]
              have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, p1, q, p2] := by
                simp [insertIntSorted, hp1_ltq, show ¬ (p1 < 0) by omega, show ¬ (p1 = 0) by omega,
                  show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega, show ¬ (p2 < p1) by omega, show ¬ (p2 = p1) by omega,
                  show ¬ (p2 < q) by omega, show ¬ (p2 = q) by omega]
              rw [hu, hi]
              exact h4hom a c b d 0 p1 q p2 (fun α β γ δ hs => by have := heq α γ β δ (by omega); omega)
        · by_cases hc4 : c = b
          · have hp1_eqq : p1 = q := hcb_eq.mp hc4
            have hu : unionRow2 (.two a b) (.two c d) = .s3 a b d := by
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc4,
                show ¬ (b < a) by omega, show ¬ (b = a) by omega,
                show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < b) by omega, show ¬ (d = b) by omega]
            have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, q, p2] := by
              simp [insertIntSorted, hp1_eqq, show ¬ (q < 0) by omega, show ¬ (q = 0) by omega,
                show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega, show ¬ (p2 < q) by omega, show ¬ (p2 = q) by omega]
            rw [hu, hi]; exact h3 a b d 0 q p2 (by have := heq 1 (-2) 0 1 (by decide); omega)
          · have hbc : b < c := by omega
            have hp1_gtq : q < p1 := hbc_lt.mp hbc
            have hu : unionRow2 (.two a b) (.two c d) = .s4 a b c d := by
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, hc1, hc2, hc3, hc4,
                show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < b) by omega, show ¬ (d = b) by omega,
                show ¬ (d < c) by omega, show ¬ (d = c) by omega]
            have hi : insertIntSorted p2 (insertIntSorted p1 [0, q]) = [0, q, p1, p2] := by
              simp [insertIntSorted, show ¬ (p1 < 0) by omega, show ¬ (p1 = 0) by omega,
                show ¬ (p1 < q) by omega, show ¬ (p1 = q) by omega,
                show ¬ (p2 < 0) by omega, show ¬ (p2 = 0) by omega, show ¬ (p2 < q) by omega, show ¬ (p2 = q) by omega,
                show ¬ (p2 < p1) by omega, show ¬ (p2 = p1) by omega]
            rw [hu, hi]
            exact h4hom a b c d 0 q p1 p2 (fun α β γ δ hs => by have := heq α β γ δ hs; omega)
  unfold rPair10 evalPointR10
  simp only [bEqInt_eq_bInt, pairEEInt_eq_pairEE]
  rw [hq_eq, hmu_eq]

/-! ### Exact Two-Line Trichotomy & Off-Diagonal Row-Sum Bound (`≤ 416 ≤ 478`) -/

/-- Exact Cramer's rule bridge: if `(a, b, c, d)` lies on two distinct lines `line28 i` (`i < 16`)
    and `line28 j` (`i < j < 28`), and `rPair10 a b c d ≠ 0` with `(c, d) ≠ (a, b)`,
    then `(a, b, c, d)` lies on some `pt ∈ pts52`! -/
private theorem two_lines_mem_pts52 {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) (hrne : rPair10 a b c d ≠ 0)
    {i j : Nat} (hi : i < 16) (hj : j < 28) (hij : i < j)
    (hL1 : onLine (line28 i) a b c d)
    (hL2 : onLine (line28 j) a b c d) :
    ∃ pt ∈ pts52, onAffPt pt a b c d ∧ rPair10 a b c d = evalPointR10 pt.1 pt.2.1 pt.2.2 := by
  have hchk := checkAllLinePairs_ok
  unfold checkAllLinePairs at hchk
  have h1 := (List.all_eq_true.mp hchk) i (List.mem_range.mpr hi)
  have hj_mem : j ∈ (List.range 28).filter (fun k => i < k) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hij⟩
  have h2 := (List.all_eq_true.mp h1) j hj_mem
  let L1 := line28 i
  let L2 := line28 j
  let det := L1.1 * L2.2.1 - L2.1 * L1.2.1
  let nu := L1.2.2 * L2.2.1 - L2.2.2 * L1.2.1
  let nv := L1.1 * L2.2.2 - L2.1 * L1.2.2
  have hba : (0 : Int) < (b : Int) - a := by omega
  -- Cramer's identities hold unconditionally from `hL1` and `hL2`:
  have hcramerU : det * ((c : Int) - a) = nu * ((b : Int) - a) := by
    have e1 : L1.1 * ((c : Int) - a) + L1.2.1 * ((d : Int) - a) = L1.2.2 * ((b : Int) - a) := hL1
    have e2 : L2.1 * ((c : Int) - a) + L2.2.1 * ((d : Int) - a) = L2.2.2 * ((b : Int) - a) := hL2
    have hmul1 := congrArg (L2.2.1 * ·) e1
    have hmul2 := congrArg (L1.2.1 * ·) e2
    have hd : det * ((c : Int) - a) =
        L2.2.1 * (L1.1 * ((c : Int) - a) + L1.2.1 * ((d : Int) - a)) -
        L1.2.1 * (L2.1 * ((c : Int) - a) + L2.2.1 * ((d : Int) - a)) := by
      dsimp only [det]; rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have a1 : L1.1 * L2.2.1 * ((c : Int) - a) = L2.2.1 * (L1.1 * ((c : Int) - a)) := by ac_rfl
      have a2 : L2.1 * L1.2.1 * ((c : Int) - a) = L1.2.1 * (L2.1 * ((c : Int) - a)) := by ac_rfl
      have a3 : L2.2.1 * (L1.2.1 * ((d : Int) - a)) = L1.2.1 * (L2.2.1 * ((d : Int) - a)) := by ac_rfl
      omega
    have hn : nu * ((b : Int) - a) =
        L2.2.1 * (L1.2.2 * ((b : Int) - a)) - L1.2.1 * (L2.2.2 * ((b : Int) - a)) := by
      dsimp only [nu]; rw [Int.sub_mul]
      have a1 : L1.2.2 * L2.2.1 * ((b : Int) - a) = L2.2.1 * (L1.2.2 * ((b : Int) - a)) := by ac_rfl
      have a2 : L2.2.2 * L1.2.1 * ((b : Int) - a) = L1.2.1 * (L2.2.2 * ((b : Int) - a)) := by ac_rfl
      omega
    rw [hd, hmul1, hmul2, hn]
  have hcramerV : det * ((d : Int) - a) = nv * ((b : Int) - a) := by
    have e1 : L1.1 * ((c : Int) - a) + L1.2.1 * ((d : Int) - a) = L1.2.2 * ((b : Int) - a) := hL1
    have e2 : L2.1 * ((c : Int) - a) + L2.2.1 * ((d : Int) - a) = L2.2.2 * ((b : Int) - a) := hL2
    have hmul1 := congrArg (L2.1 * ·) e1
    have hmul2 := congrArg (L1.1 * ·) e2
    have hd : det * ((d : Int) - a) =
        L1.1 * (L2.1 * ((c : Int) - a) + L2.2.1 * ((d : Int) - a)) -
        L2.1 * (L1.1 * ((c : Int) - a) + L1.2.1 * ((d : Int) - a)) := by
      dsimp only [det]; rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have a1 : L1.1 * L2.2.1 * ((d : Int) - a) = L1.1 * (L2.2.1 * ((d : Int) - a)) := by ac_rfl
      have a2 : L2.1 * L1.2.1 * ((d : Int) - a) = L2.1 * (L1.2.1 * ((d : Int) - a)) := by ac_rfl
      have a3 : L1.1 * (L2.1 * ((c : Int) - a)) = L2.1 * (L1.1 * ((c : Int) - a)) := by ac_rfl
      omega
    have hn : nv * ((b : Int) - a) =
        L1.1 * (L2.2.2 * ((b : Int) - a)) - L2.1 * (L1.2.2 * ((b : Int) - a)) := by
      dsimp only [nv]; rw [Int.sub_mul]
      have a1 : L1.1 * L2.2.2 * ((b : Int) - a) = L1.1 * (L2.2.2 * ((b : Int) - a)) := by ac_rfl
      have a2 : L2.1 * L1.2.2 * ((b : Int) - a) = L2.1 * (L1.2.2 * ((b : Int) - a)) := by ac_rfl
      omega
    rw [hd, hmul1, hmul2, hn]
  by_cases hdet0 : det = 0
  · exfalso
    have hbeq : (det == 0) = true := beq_iff_eq.mpr hdet0
    simp only [L1, L2, det] at h2 hbeq
    rw [hbeq] at h2
    simp only [↓reduceIte, Bool.or_eq_true, bne_iff_ne] at h2
    rw [hdet0, Int.zero_mul] at hcramerU hcramerV
    have hnu0 : nu = 0 := (mul_pos_eq_zero_iff hba).mp (by rw [Int.mul_comm]; exact hcramerU.symm)
    have hnv0 : nv = 0 := (mul_pos_eq_zero_iff hba).mp (by rw [Int.mul_comm]; exact hcramerV.symm)
    rcases h2 with hnv_ne | hnu_ne
    · exact hnv_ne hnv0
    · exact hnu_ne (by
        dsimp only [nu] at hnu0
        rw [Int.mul_comm L1.2.1 L2.2.2, Int.mul_comm L2.2.1 L1.2.2]; omega)
  · have hbeq : (det == 0) = false := beq_false_of_ne hdet0
    dsimp only at h2
    change (if det == 0 then _ else _) = true at h2
    rw [hbeq] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at h2
    let pt := normTriple det nu nv
    have hq_pos : 0 < pt.1 := of_decide_eq_true h2.1
    -- Dividing Cramer's identities by `g = gcd(|det|, gcd(|nu|, |nv|)) > 0` preserves equality!
    have hon : onAffPt pt a b c d := by
      unfold onAffPt
      dsimp only [pt, normTriple]
      let d' := if det < 0 then -det else det
      let u' := if det < 0 then -nu else nu
      let v' := if det < 0 then -nv else nv
      let gNat := Nat.gcd d'.natAbs (Nat.gcd u'.natAbs v'.natAbs)
      let g : Int := (gNat : Int)
      have hd'_pos : 0 < d' := by dsimp [d']; split <;> omega
      have hg_pos : 0 < g := by
        have hpos : 0 < gNat := Nat.gcd_pos_of_pos_left _ (by omega)
        omega
      have hg_d : g * (d' / g) = d' := by
        have hdvd : gNat ∣ d'.natAbs := Nat.gcd_dvd_left _ _
        have hdvdI : g ∣ d' := by
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨(k : Int), ?_⟩
          have : (d'.natAbs : Int) = d' := by omega
          rw [← this, hk, Int.natCast_mul]
        exact Int.mul_ediv_cancel' hdvdI
      have hg_u : g * (u' / g) = u' := by
        have hdvd : gNat ∣ u'.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hdvdI : g ∣ u' := by
          obtain ⟨k, hk⟩ := hdvd
          by_cases hu : 0 ≤ u'
          · refine ⟨(k : Int), ?_⟩; have : (u'.natAbs : Int) = u' := by omega
            rw [← this, hk, Int.natCast_mul]
          · refine ⟨-(k : Int), ?_⟩; have : (u'.natAbs : Int) = -u' := by omega
            rw [Int.mul_neg, ← Int.natCast_mul, ← hk, this, Int.neg_neg]
        exact Int.mul_ediv_cancel' hdvdI
      have hg_v : g * (v' / g) = v' := by
        have hdvd : gNat ∣ v'.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hdvdI : g ∣ v' := by
          obtain ⟨k, hk⟩ := hdvd
          by_cases hv : 0 ≤ v'
          · refine ⟨(k : Int), ?_⟩; have : (v'.natAbs : Int) = v' := by omega
            rw [← this, hk, Int.natCast_mul]
          · refine ⟨-(k : Int), ?_⟩; have : (v'.natAbs : Int) = -v' := by omega
            rw [Int.mul_neg, ← Int.natCast_mul, ← hk, this, Int.neg_neg]
        exact Int.mul_ediv_cancel' hdvdI
      have hcU' : d' * ((c : Int) - a) = u' * ((b : Int) - a) := by
        dsimp [d', u']; split
        · rw [Int.neg_mul, Int.neg_mul, hcramerU]
        · exact hcramerU
      have hcV' : d' * ((d : Int) - a) = v' * ((b : Int) - a) := by
        dsimp [d', v']; split
        · rw [Int.neg_mul, Int.neg_mul, hcramerV]
        · exact hcramerV
      have heqU : g * ((d' / g) * ((c : Int) - a) - (u' / g) * ((b : Int) - a)) = 0 := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, hg_d, hg_u, hcU']; omega
      have heqV : g * ((d' / g) * ((d : Int) - a) - (v' / g) * ((b : Int) - a)) = 0 := by
        rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, hg_d, hg_v, hcV']; omega
      have h1' := (mul_pos_eq_zero_iff hg_pos).mp heqU
      have h2' := (mul_pos_eq_zero_iff hg_pos).mp heqV
      have hd'_eq : (if det < 0 then (-det, -nu, -nv) else (det, nu, nv)).1 = d' := by
        dsimp [d']; split <;> rfl
      have hu'_eq : (if det < 0 then (-det, -nu, -nv) else (det, nu, nv)).2.1 = u' := by
        dsimp [u']; split <;> rfl
      have hv'_eq : (if det < 0 then (-det, -nu, -nv) else (det, nu, nv)).2.2 = v' := by
        dsimp [v']; split <;> rfl
      rw [hd'_eq, hu'_eq, hv'_eq]
      exact ⟨by dsimp only [g, gNat] at h1'; omega, by dsimp only [g, gNat] at h2'; omega⟩
    have hr_eq : rPair10 a b c d = evalPointR10 pt.1 pt.2.1 pt.2.2 :=
      rPair10_eq_evalPoint hab hcd hq_pos hon
    rcases h2.2 with ((hle | hdiag) | hzero) | hmem
    · exfalso
      have hle' : pt.2.2 ≤ pt.2.1 := of_decide_eq_true hle
      have hlt' : pt.2.1 < pt.2.2 := by
        have h := homog4_lt_iff (q := pt.1) (p1 := pt.2.1) (p2 := pt.2.2) hab hq_pos hon 0 0 1 (-1) (by decide)
        omega
      omega
    · exfalso
      have hd' : pt.2.1 = 0 ∧ pt.2.2 = pt.1 := by
        simp only [beq_iff_eq] at hdiag; exact hdiag
      have hca : c = a := by
        have h := homog4_eq_iff (q := pt.1) (p1 := pt.2.1) (p2 := pt.2.2) hab hq_pos hon (-1) 0 1 0 (by decide)
        rw [hd'.1] at h; omega
      have hdb : d = b := by
        have h := homog4_eq_iff (q := pt.1) (p1 := pt.2.1) (p2 := pt.2.2) hab hq_pos hon 0 (-1) 0 1 (by decide)
        rw [hd'.2] at h; omega
      exact hne ⟨hca, hdb⟩
    · exfalso
      have hz' : evalPointR10 pt.1 pt.2.1 pt.2.2 = 0 := beq_iff_eq.mp hzero
      exact hrne (hr_eq.trans hz')
    · exact ⟨pt, List.elem_iff.mp hmem, hon, hr_eq⟩

/-- Link `ovCount`, `crossCount`, `shadowSum` directly to `line28` membership. -/
private theorem exists_ov_line {a b c d : Nat} (h : 1 ≤ ovCount a b c d) :
    ∃ i : Nat, i < 4 ∧ onLine (line28 i) a b c d := by
  unfold ovCount at h
  by_cases e0 : a = c
  · exact ⟨0, by decide, by simp [line28, onLine]; omega⟩
  by_cases e1 : a = d
  · exact ⟨1, by decide, by simp [line28, onLine]; omega⟩
  by_cases e2 : b = c
  · exact ⟨2, by decide, by simp [line28, onLine]; omega⟩
  by_cases e3 : b = d
  · exact ⟨3, by decide, by simp [line28, onLine]; omega⟩
  rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_neg e3] at h; omega

private theorem exists_ap_line {a b c d : Nat} (h : 1 ≤ crossCount a b c d) :
    ∃ i : Nat, 4 ≤ i ∧ i < 16 ∧ onLine (line28 i) a b c d := by
  unfold crossCount at h
  by_cases e0 : a + b = 2 * c
  · exact ⟨4, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e1 : a + b = 2 * d
  · exact ⟨5, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e2 : c + d = 2 * a
  · exact ⟨6, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e3 : c + d = 2 * b
  · exact ⟨7, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e4 : 2 * (a : Int) - b = c
  · exact ⟨8, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e5 : 2 * (b : Int) - a = c
  · exact ⟨9, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e6 : 2 * (a : Int) - b = d
  · exact ⟨10, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e7 : 2 * (b : Int) - a = d
  · exact ⟨11, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e8 : 2 * (c : Int) - d = a
  · exact ⟨12, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e9 : 2 * (d : Int) - c = a
  · exact ⟨13, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e10 : 2 * (c : Int) - d = b
  · exact ⟨14, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e11 : 2 * (d : Int) - c = b
  · exact ⟨15, by decide, by decide, by simp [line28, onLine]; omega⟩
  rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_neg e3,
      bInt_neg e4, bInt_neg e5, bInt_neg e6, bInt_neg e7,
      bInt_neg e8, bInt_neg e9, bInt_neg e10, bInt_neg e11] at h; omega

private theorem exists_two_ap_lines {a b c d : Nat} (h : 2 ≤ crossCount a b c d) :
    ∃ i j : Nat, 4 ≤ i ∧ i < j ∧ j < 16 ∧
      onLine (line28 i) a b c d ∧ onLine (line28 j) a b c d := by
  -- Use `crossCount_eq_sum` and check `apLine k ↔ onLine (line28 (4 + k))`!
  have hap_eq : ∀ k : Nat, k < 12 → (apLine k a b c d ↔ onLine (line28 (4 + k)) a b c d) := by
    intro k hk
    have h12 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
               k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [apLine, line28, onLine]; omega)
  have hsum : 2 ≤ sumRange 12 (fun k => bInt (apLine k a b c d)) := by rw [← crossCount_eq_sum]; exact h
  have hex2 : ∀ (K : Nat) (P : Nat → Prop) [∀ k, Decidable (P k)],
      2 ≤ sumRange K (fun k => bInt (P k)) → ∃ i j, i < j ∧ j < K ∧ P i ∧ P j := by
    intro K P _; induction K with
    | zero => intro hs; simp [sumRange] at hs
    | succ m ih =>
      intro hs; rw [sumRange_succ] at hs
      by_cases hm : P m
      · rw [bInt_pos hm] at hs
        have h1 : 1 ≤ sumRange m (fun k => bInt (P k)) := by omega
        have hex1 : ∀ (M : Nat), 1 ≤ sumRange M (fun k => bInt (P k)) → ∃ i, i < M ∧ P i := by
          intro M; induction M with
          | zero => intro h'; simp [sumRange] at h'
          | succ n ihn =>
            intro h'; rw [sumRange_succ] at h'
            by_cases hn : P n
            · exact ⟨n, by omega, hn⟩
            · rw [bInt_neg hn] at h'; obtain ⟨i, hi, hpi⟩ := ihn (by omega); exact ⟨i, by omega, hpi⟩
        obtain ⟨i, hi, hpi⟩ := hex1 m h1
        exact ⟨i, m, hi, by omega, hpi, hm⟩
      · rw [bInt_neg hm] at hs
        obtain ⟨i, j, hij, hjm, hpi, hpj⟩ := ih (by omega)
        exact ⟨i, j, hij, by omega, hpi, hpj⟩
  obtain ⟨i, j, hij, hj, hiP, hjP⟩ := hex2 12 (fun k => apLine k a b c d) hsum
  exact ⟨4 + i, 4 + j, by omega, by omega, by omega, (hap_eq i (by omega)).mp hiP, (hap_eq j hj).mp hjP⟩

private theorem exists_sh_line {a b c d : Nat} (hab : a < b) (hcd : c < d) (h : 1 ≤ shadowSum a b c d) :
    ∃ s : Nat, 16 ≤ s ∧ s < 28 ∧ onLine (line28 s) a b c d := by
  unfold shadowSum pairEE at h
  by_cases e0 : a + b = c + d
  · exact ⟨16, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e1 : 2 * (a : Int) - b = 2 * c - d
  · exact ⟨17, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e2 : 2 * (a : Int) - b = 2 * d - c
  · exact ⟨18, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e3 : 2 * (b : Int) - a = 2 * c - d
  · exact ⟨19, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e4 : 2 * (b : Int) - a = 2 * d - c
  · exact ⟨20, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e5 : b - a = d - c
  · exact ⟨21, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e6 : d - c = 2 * (b - a)
  · exact ⟨22, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e7 : b - a = 2 * (d - c)
  · exact ⟨23, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e8 : 2 * a + b = 2 * c + d
  · exact ⟨24, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e9 : 2 * a + b = c + 2 * d
  · exact ⟨25, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e10 : a + 2 * b = 2 * c + d
  · exact ⟨26, by decide, by decide, by simp [line28, onLine]; omega⟩
  by_cases e11 : a + 2 * b = c + 2 * d
  · exact ⟨27, by decide, by decide, by simp [line28, onLine]; omega⟩
  rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_neg e3, bInt_neg e4,
      bInt_neg e5, bInt_neg e6, bInt_neg e7, bInt_neg e8, bInt_neg e9,
      bInt_neg e10, bInt_neg e11] at h; omega

/-- Every nonzero off-diagonal `rPair10 a b c d` MUST land on one of the 52 affine points `pts52`! -/
theorem rPair10_nonzero_mem_pts52 {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) (hrne : rPair10 a b c d ≠ 0) :
    ∃ pt ∈ pts52, onAffPt pt a b c d ∧ rPair10 a b c d = evalPointR10 pt.1 pt.2.1 pt.2.2 := by
  have hov_nn : 0 ≤ ovCount a b c d := by
    unfold ovCount; have := bInt_nonneg (a = c); have := bInt_nonneg (a = d)
    have := bInt_nonneg (b = c); have := bInt_nonneg (b = d); omega
  have hcc_nn := crossCount_nonneg a b c d
  have hsh_nn := shadowSum_nonneg a b c d
  by_cases hov0 : ovCount a b c d = 0
  · -- Disjoint pairs: `a ≠ c, a ≠ d, b ≠ c, b ≠ d`
    have hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
      unfold ovCount at hov0
      have h1 := bInt_nonneg (a = c); have h2 := bInt_nonneg (a = d)
      have h3 := bInt_nonneg (b = c); have h4 := bInt_nonneg (b = d)
      refine ⟨fun h => by rw [bInt_pos h] at hov0; omega,
              fun h => by rw [bInt_pos h] at hov0; omega,
              fun h => by rw [bInt_pos h] at hov0; omega,
              fun h => by rw [bInt_pos h] at hov0; omega⟩
    by_cases hcc0 : crossCount a b c d = 0
    · -- Disjoint, 3-AP-free: `rPair a b c d = 0` via `Lasserre2LinearBarrier.rPair_abs_le_rBound`!
      exfalso
      have hrb0 : rBound a b c d = 0 := by
        unfold rBound
        have hov_z : ∀ o, o < 4 → bInt (ovLine o a b c d) = 0 := by
          intro o ho; apply bInt_neg
          have h4 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
          rcases h4 with rfl | rfl | rfl | rfl <;> (simp only [ovLine]; omega)
        have hap_z : ∀ k, k < 12 → bInt (apLine k a b c d) = 0 := by
          have hs : sumRange 12 (fun k => bInt (apLine k a b c d)) = 0 := by rw [← crossCount_eq_sum]; exact hcc0
          intro k hk
          have hle : bInt (apLine k a b c d) ≤ sumRange 12 (fun j => bInt (apLine j a b c d)) := by
            have aux : ∀ K (f : Nat → Int), (∀ j, j < K → 0 ≤ f j) → ∀ j, j < K → f j ≤ sumRange K f := by
              intro K f hnn; induction K with
              | zero => intro j hj; omega
              | succ m ih =>
                intro j hj; rw [sumRange_succ]
                by_cases hjm : j = m
                · subst hjm; have h0 : 0 ≤ sumRange j f := sumRange_nonneg (fun i hi => hnn i (by omega)); omega
                · have := ih (fun i hi => hnn i (by omega)) j (by omega); have := hnn m (by omega); omega
            exact aux 12 _ (fun _ _ => bInt_nonneg _) k hk
          have hnn := bInt_nonneg (apLine k a b c d); omega
        have ht1 : sumRange 6 (fun k => bInt (ovAPLine k a b c d)) = 0 := by
          apply sumRange_eq_zero; intro k hk; apply bInt_neg
          have h6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
          rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [ovAPLine]; omega)
        have ht2 : sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) = 0 := by
          apply sumRange_eq_zero; intro o ho; apply sumRange_eq_zero; intro s _
          have hnot : ¬ ovLine o a b c d := by
            intro hv; have := hov_z o ho; rw [bInt_pos hv] at this; omega
          rw [bInt_neg (fun h => hnot h.1), Int.mul_zero]
        have ht3 : sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) = 0 := by
          apply sumRange_eq_zero; intro j hj; apply sumRange_eq_zero; intro i _
          have hnot : ¬ apLine j a b c d := by
            intro hv; have := hap_z j hj; rw [bInt_pos hv] at this; omega
          rw [bInt_neg (fun h => hnot h.2)]
        have ht4 : sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) = 0 := by
          apply sumRange_eq_zero; intro i hi; apply sumRange_eq_zero; intro s _
          have hnot : ¬ apLine i a b c d := by
            intro hv; have := hap_z i hi; rw [bInt_pos hv] at this; omega
          rw [bInt_neg (fun h => hnot h.1), Int.mul_zero]
        rw [ht1, ht2, ht3, ht4]; rfl
      have hrb := rPair_abs_le_rBound hab hcd hne
      rw [hrb0] at hrb
      have hr16 : rPair a b c d = 0 := by rw [abs_int_def] at hrb; split at hrb <;> omega
      -- Since `rPair a b c d = 0` and `qPair = 10 + shadowSum ≥ 10`, `muLin (union) ≥ 10`,
      -- so `union` is `.s4` with `has3AP = false` (giving `muLin - mu10 = 4 = qPair - qPair10`)!
      have hmu_diff : muLin (unionRow2 (.two a b) (.two c d)) - mu10 (unionRow2 (.two a b) (.two c d)) = 4 := by
        -- Prove `unionRow2 (.two a b) (.two c d)` is `.s4 p0 p1 p2 p3`
        have hs4 : ∃ p0 p1 p2 p3, unionRow2 (.two a b) (.two c d) = .s4 p0 p1 p2 p3 := by
          by_cases h1 : c < a
          · by_cases h2 : d < a
            · exact ⟨c, d, a, b, by simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, show ¬ (d < c) by omega, show ¬ (d = c) by omega]⟩
            · by_cases h3 : d < b
              · exact ⟨c, a, d, b, by simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, h3, show ¬ (d < c) by omega, show ¬ (d = c) by omega, show ¬ (d = a) by omega]⟩
              · exact ⟨c, a, b, d, by simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, h3, show ¬ (d < c) by omega, show ¬ (d = c) by omega, show ¬ (d = a) by omega, show ¬ (d = b) by omega]⟩
          · by_cases h2 : c < b
            · by_cases h3 : d < b
              · exact ⟨a, c, d, b, by simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, h3, show ¬ (c = a) by omega, show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega]⟩
              · exact ⟨a, c, b, d, by simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, h3, show ¬ (c = a) by omega, show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega, show ¬ (d = b) by omega]⟩
            · exact ⟨a, b, c, d, by simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, show ¬ (c = a) by omega, show ¬ (c = b) by omega, show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < b) by omega, show ¬ (d = b) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega]⟩
        obtain ⟨p0, p1, p2, p3, hu⟩ := hs4
        unfold rPair qPair at hr16
        rw [hu] at hr16 ⊢
        rw [hov0, hcc0] at hr16
        dsimp only [muLin, mu10] at hr16 ⊢
        cases hap : (Supp4.s4 p0 p1 p2 p3).has3AP
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · dsimp only [Supp4.has3AP] at hap; rw [hap] at hr16; simp only [↓reduceIte] at hr16; omega
      unfold rPair10 qPair10 at hrne
      unfold rPair qPair at hr16
      rw [hov0, hcc0] at hrne hr16
      omega
    · by_cases hcc2 : 2 ≤ crossCount a b c d
      · obtain ⟨i, j, _, hij, hj, hL1, hL2⟩ := exists_two_ap_lines hcc2
        exact two_lines_mem_pts52 hab hcd hne hrne (by omega) (by omega) hij hL1 hL2
      · -- `crossCount = 1`
        by_cases hsh1 : 1 ≤ shadowSum a b c d
        · obtain ⟨i, _, hi, hL1⟩ := exists_ap_line (a := a) (b := b) (c := c) (d := d) (by omega)
          obtain ⟨s, hs16, hs28, hL2⟩ := exists_sh_line hab hcd hsh1
          exact two_lines_mem_pts52 hab hcd hne hrne hi hs28 (by omega) hL1 hL2
        · -- `ovCount = 0`, `crossCount = 1`, `shadowSum = 0` -> `mu10 = 0` and `qPair10 = 6 - 6 = 0` -> `rPair10 = 0`!
          exfalso
          have hcc1 : crossCount a b c d = 1 := by omega
          have hsh0 : shadowSum a b c d = 0 := by omega
          -- Since `crossCount = 1`, `rBound` is 0 on `m = 16` too! Wait: `rPair` has `muLin = 0`!
          have hrb0 : rBound a b c d = 0 := by
            unfold rBound
            have ht1 : sumRange 6 (fun k => bInt (ovAPLine k a b c d)) = 0 := by
              apply sumRange_eq_zero; intro k hk; apply bInt_neg
              have h6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
              rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [ovAPLine]; omega)
            have ht2 : sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) = 0 := by
              apply sumRange_eq_zero; intro o ho; apply sumRange_eq_zero; intro s _
              have hnot : ¬ ovLine o a b c d := by
                have h4 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
                rcases h4 with rfl | rfl | rfl | rfl <;> (simp only [ovLine]; omega)
              rw [bInt_neg (fun h => hnot h.1), Int.mul_zero]
            have ht3 : sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) = 0 := by
              apply sumRange_eq_zero; intro j hj; apply sumRange_eq_zero; intro i hi
              apply bInt_neg; intro ⟨h1, h2⟩
              have hsum2 : 2 ≤ sumRange 12 (fun k => bInt (apLine k a b c d)) := by
                have aux : ∀ K (P : Nat → Prop) [∀ k, Decidable (P k)],
                    ∀ u v, u < v → v < K → P u → P v → 2 ≤ sumRange K (fun k => bInt (P k)) := by
                  intro K P _; induction K with
                  | zero => intro _ _ _ hv; omega
                  | succ m ih =>
                    intro u v huv hv hpu hpv; rw [sumRange_succ]
                    by_cases hvm : v = m
                    · subst hvm; rw [bInt_pos hpv]
                      have hge1 : ∀ M, u < M → 1 ≤ sumRange M (fun k => bInt (P k)) := by
                        intro M; induction M with
                        | zero => intro hu; omega
                        | succ n ihn =>
                          intro hu; rw [sumRange_succ]
                          by_cases hun : u = n
                          · subst hun; rw [bInt_pos hpu]; have h0 : 0 ≤ sumRange u (fun k => bInt (P k)) := sumRange_nonneg (fun _ _ => bInt_nonneg (P _)); omega
                          · have := ihn (by omega); have := bInt_nonneg (P n); omega
                      have := hge1 v huv; omega
                    · have := ih u v huv (by omega) hpu hpv; have := bInt_nonneg (P m); omega
                exact aux 12 (fun k => apLine k a b c d) i j hi hj h1 h2
              rw [← crossCount_eq_sum] at hsum2; omega
            have ht4 : sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) = 0 := by
              apply sumRange_eq_zero; intro i _; apply sumRange_eq_zero; intro s hs
              have hnot : ¬ shLine s a b c d := by
                intro hshs
                have hsum1 : 1 ≤ sumRange 12 (fun k => shWeight k * bInt (shLine k a b c d)) := by
                  have hws : 1 ≤ shWeight s := by unfold shWeight; split <;> omega
                  have aux : ∀ K (f : Nat → Int), (∀ k, k < K → 0 ≤ f k) → ∀ k, k < K → f k ≤ sumRange K f := by
                    intro K f hnn; induction K with
                    | zero => intro k hk; omega
                    | succ m ih =>
                      intro k hk; rw [sumRange_succ]
                      by_cases hkm : k = m
                      · subst hkm; have h0 : 0 ≤ sumRange k f := sumRange_nonneg (fun j hj => hnn j (by omega)); omega
                      · have := ih (fun j hj => hnn j (by omega)) k (by omega); have := hnn m (by omega); omega
                  have hle := aux 12 (fun k => shWeight k * bInt (shLine k a b c d))
                    (fun k _ => Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)) s hs
                  rw [bInt_pos hshs, Int.mul_one] at hle; omega
                rw [← shadowSum_eq_sum] at hsum1; omega
              rw [bInt_neg (fun h => hnot h.2), Int.mul_zero]
            rw [ht1, ht2, ht3, ht4]; rfl
          have hrb := rPair_abs_le_rBound hab hcd hne
          rw [hrb0] at hrb
          have hr16 : rPair a b c d = 0 := by rw [abs_int_def] at hrb; split at hrb <;> omega
          unfold rPair qPair at hr16
          rw [hov0, hcc1, hsh0] at hr16
          have hmu16_0 : muLin (unionRow2 (.two a b) (.two c d)) = 0 := by omega
          have hmu10_0 : mu10 (unionRow2 (.two a b) (.two c d)) = 0 := by
            cases hu : unionRow2 (.two a b) (.two c d) with
            | s0 => rw [hu] at hmu16_0; simp [muLin] at hmu16_0
            | s1 _ => rw [hu] at hmu16_0; simp [muLin] at hmu16_0
            | s2 _ _ => rw [hu] at hmu16_0; simp [muLin] at hmu16_0
            | s3 x y z =>
              rw [hu] at hmu16_0; dsimp only [muLin] at hmu16_0; dsimp only [mu10]
              cases hc : (x + z == 2 * y) <;> simp [hc] at hmu16_0 ⊢
            | s4 x y z t =>
              rw [hu] at hmu16_0; dsimp only [muLin] at hmu16_0; dsimp only [mu10]
              cases hc : (Supp4.s4 x y z t).has3AP
              · exfalso
                dsimp only [Supp4.has3AP] at hc
                rw [hc] at hmu16_0
                simp only [Bool.false_eq_true, ↓reduceIte] at hmu16_0
                have h1 : 0 ≤ smm4 x y z t := bInt_nonneg _
                have h2 : 0 ≤ see4 x y z t := by
                  unfold see4 pairEE
                  have := bInt_nonneg (2*(x:Int)-y = 2*z-t); have := bInt_nonneg (2*(x:Int)-y = 2*t-z)
                  have := bInt_nonneg (2*(y:Int)-x = 2*z-t); have := bInt_nonneg (2*(y:Int)-x = 2*t-z)
                  have := bInt_nonneg (2*(x:Int)-z = 2*y-t); have := bInt_nonneg (2*(x:Int)-z = 2*t-y)
                  have := bInt_nonneg (2*(z:Int)-x = 2*y-t); have := bInt_nonneg (2*(z:Int)-x = 2*t-y)
                  have := bInt_nonneg (2*(x:Int)-t = 2*y-z); have := bInt_nonneg (2*(x:Int)-t = 2*z-y)
                  have := bInt_nonneg (2*(t:Int)-x = 2*y-z); have := bInt_nonneg (2*(t:Int)-x = 2*z-y)
                  omega
                omega
              · rfl
          unfold rPair10 qPair10 at hrne
          rw [hmu10_0, hov0, hcc1, hsh0] at hrne
          omega
  · -- Overlap case: `1 ≤ ovCount a b c d` (in fact `= 1` since `a < b, c < d` and `(c, d) ≠ (a, b)`)
    obtain ⟨o, ho, hLo⟩ := exists_ov_line (a := a) (b := b) (c := c) (d := d) (by omega)
    by_cases hcc1 : 1 ≤ crossCount a b c d
    · obtain ⟨i, hi4, hi16, hLi⟩ := exists_ap_line (a := a) (b := b) (c := c) (d := d) hcc1
      exact two_lines_mem_pts52 hab hcd hne hrne (by omega) (by omega) (by omega) hLo hLi
    · by_cases hsh1 : 1 ≤ shadowSum a b c d
      · obtain ⟨s, hs16, hs28, hLs⟩ := exists_sh_line hab hcd hsh1
        exact two_lines_mem_pts52 hab hcd hne hrne (by omega) hs28 (by omega) hLo hLs
      · -- `ovCount = 1`, `crossCount = 0`, `shadowSum = 0` -> `rPair10 = 60 - 60 = 0`!
        exfalso
        have hcc0 : crossCount a b c d = 0 := by omega
        have hsh0 : shadowSum a b c d = 0 := by omega
        have hov1 : ovCount a b c d = 1 := by
          unfold ovCount
          by_cases e0 : a = c
          · rw [bInt_pos e0, bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega)]; rfl
          · by_cases e1 : a = d
            · rw [bInt_neg e0, bInt_pos e1, bInt_neg (by omega), bInt_neg (by omega)]; rfl
            · by_cases e2 : b = c
              · rw [bInt_neg e0, bInt_neg e1, bInt_pos e2, bInt_neg (by omega)]; rfl
              · have e3 : b = d := by
                  by_cases hbd : b = d
                  · exact hbd
                  · exfalso; unfold ovCount at hov0
                    rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_neg hbd] at hov0; exact hov0 rfl
                rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_pos e3]; rfl
        -- `unionRow2 (.two a b) (.two c d)` is `.s3` without a 3-AP (since `crossCount = 0`), so `mu10 = 60`!
        have hmu60 : mu10 (unionRow2 (.two a b) (.two c d)) = 60 := by
          have h3no : ∀ x y z : Nat, unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z ≠ 2 * y →
              mu10 (unionRow2 (.two a b) (.two c d)) = 60 := by
            intro x y z hu hno; rw [hu]; dsimp only [mu10]; rw [beq_false_of_ne hno]; rfl
          unfold crossCount at hcc0
          have hn : ∀ P : Prop, [Decidable P] → bInt P ≤ 0 → ¬ P := by
            intro P _ hle hp; rw [bInt_pos hp] at hle; omega
          have c0 := bInt_nonneg (a + b = 2 * c); have c1 := bInt_nonneg (a + b = 2 * d)
          have c2 := bInt_nonneg (c + d = 2 * a); have c3 := bInt_nonneg (c + d = 2 * b)
          have c4 := bInt_nonneg (2*(a:Int)-b = c); have c5 := bInt_nonneg (2*(b:Int)-a = c)
          have c6 := bInt_nonneg (2*(a:Int)-b = d); have c7 := bInt_nonneg (2*(b:Int)-a = d)
          have c8 := bInt_nonneg (2*(c:Int)-d = a); have c9 := bInt_nonneg (2*(d:Int)-c = a)
          have c10 := bInt_nonneg (2*(c:Int)-d = b); have c11 := bInt_nonneg (2*(d:Int)-c = b)
          by_cases e0 : c = a
          · subst e0
            by_cases hdb : d < b
            · exact h3no c d b (by simp [unionRow2, Supp4.ofRow2, Supp4.insert, hdb, show ¬ (d < c) by omega, show ¬ (d = c) by omega])
                (fun h => hn _ (by omega) h)
            · exact h3no c b d (by simp [unionRow2, Supp4.ofRow2, Supp4.insert, hdb, show ¬ (d < c) by omega, show ¬ (d = c) by omega, show ¬ (d = b) by omega])
                (fun h => hn (2*(b:Int)-c = d) (by omega) (by omega))
          · by_cases e1 : d = a
            · subst e1
              exact h3no c d b (by simp [unionRow2, Supp4.ofRow2, Supp4.insert, hcd, show ¬ (d < c) by omega, show ¬ (d = c) by omega])
                (fun h => hn (2*(d:Int)-b = c) (by omega) (by omega))
            · by_cases e2 : c = b
              · subst e2
                exact h3no a c d (by simp [unionRow2, Supp4.ofRow2, Supp4.insert, show ¬ (c < a) by omega, show ¬ (c = a) by omega, show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega])
                  (fun h => hn (2*(c:Int)-a = d) (by omega) (by omega))
              · have e3 : d = b := by
                  by_cases hdb : d = b
                  · exact hdb
                  · exfalso; unfold ovCount at hov1
                    rw [bInt_neg (Ne.symm e0), bInt_neg (Ne.symm e1), bInt_neg (Ne.symm e2),
                      bInt_neg (Ne.symm hdb)] at hov1; omega
                subst e3
                by_cases hca : c < a
                · exact h3no c a d (by simp [unionRow2, Supp4.ofRow2, Supp4.insert, hca, show ¬ (d < c) by omega, show ¬ (d = c) by omega, show ¬ (d < a) by omega, show ¬ (d = a) by omega])
                    (fun h => hn (2*(a:Int)-d = c) (by omega) (by omega))
                · exact h3no a c d (by simp [unionRow2, Supp4.ofRow2, Supp4.insert, hca, e0, hcd, show ¬ (d < a) by omega, show ¬ (d = a) by omega, show ¬ (d < c) by omega, show ¬ (d = c) by omega])
                    (fun h => hn _ (by omega) h)
        unfold rPair10 qPair10 at hrne
        rw [hmu60, hov1, hcc0, hsh0] at hrne
        omega

/-- **Universal Off-Diagonal Row-Sum Bound (`rPair10_off_diag_row_sum_le`)**:
    For EVERY `N : Nat` and EVERY pair `a < b < N`:
    `∑_{(c, d) ≠ (a, b)} |rPair10 a b c d| ≤ 416 < 478` (universal positive margin `+62`)! -/
theorem rPair10_off_diag_row_sum_le {N a b : Nat} (hab : a < b) (_hb : b < N) :
    sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤ 416 := by
  let boundFn (c d : Nat) : Int :=
    sumNatInt (pts52.map (fun pt => (Int.natAbs (evalPointR10 pt.1 pt.2.1 pt.2.2) : Int) * bInt (onAffPt pt a b c d)))
  -- Pointwise domination: for every `(c, d)`, `offAbs ≤ boundFn c d`!
  have hdom : sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤
              sumPairs N boundFn := by
    have hnn_list : ∀ (l : List (Int × Int × Int)) (c d : Nat),
        0 ≤ sumNatInt (l.map (fun pt => (Int.natAbs (evalPointR10 pt.1 pt.2.1 pt.2.2) : Int) * bInt (onAffPt pt a b c d))) := by
      intro l c d; induction l with
      | nil => exact Int.le_refl 0
      | cons p ps ih =>
        simp only [List.map_cons, sumNatInt]
        have h1 : 0 ≤ (Int.natAbs (evalPointR10 p.1 p.2.1 p.2.2) : Int) * bInt (onAffPt p a b c d) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (bInt_nonneg _)
        omega
    have hmem_le : ∀ (l : List (Int × Int × Int)) (pt : Int × Int × Int) (c d : Nat),
        pt ∈ l → onAffPt pt a b c d →
        (Int.natAbs (evalPointR10 pt.1 pt.2.1 pt.2.2) : Int) ≤
        sumNatInt (l.map (fun p => (Int.natAbs (evalPointR10 p.1 p.2.1 p.2.2) : Int) * bInt (onAffPt p a b c d))) := by
      intro l pt c d hm hon; induction l with
      | nil => cases hm
      | cons p ps ih =>
        simp only [List.map_cons, sumNatInt]
        have h1 : 0 ≤ (Int.natAbs (evalPointR10 p.1 p.2.1 p.2.2) : Int) * bInt (onAffPt p a b c d) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (bInt_nonneg _)
        have h2 := hnn_list ps c d
        rcases List.mem_cons.mp hm with rfl | htail
        · rw [bInt_pos hon, Int.mul_one]; omega
        · have := ih htail; omega
    apply sumPairs_le; intro c d hcd _
    by_cases hne : c = a ∧ d = b
    · rw [ite_eq_left hne]; exact hnn_list pts52 c d
    · rw [ite_eq_right hne]
      by_cases hz : rPair10 a b c d = 0
      · rw [hz]; exact hnn_list pts52 c d
      · obtain ⟨pt, hpt_mem, hon, heq⟩ := rPair10_nonzero_mem_pts52 hab hcd hne hz
        rw [heq]; exact hmem_le pts52 pt c d hpt_mem hon
  -- Swap `sumPairs` with `sumNatInt` over `pts52` and bound each unique affine point by `≤ 1`!
  have hsum_pts : ∀ l : List (Int × Int × Int), (∀ pt ∈ l, 0 < pt.1) →
      sumPairs N (fun c d => sumNatInt (l.map (fun pt => (Int.natAbs (evalPointR10 pt.1 pt.2.1 pt.2.2) : Int) * bInt (onAffPt pt a b c d)))) ≤
      sumNatInt (l.map (fun pt => (Int.natAbs (evalPointR10 pt.1 pt.2.1 pt.2.2) : Int))) := by
    intro l; induction l with
    | nil =>
      intro _; simp only [List.map_nil, sumNatInt]
      rw [sumPairs_eq_zero (fun _ _ _ _ => rfl)]; exact Int.le_refl 0
    | cons pt ps ih =>
      intro hpos
      simp only [List.map_cons, sumNatInt]
      rw [sumPairs_add_fn, sumPairs_mul_left]
      have hq : 0 < pt.1 := hpos pt List.mem_cons_self
      have huniq : sumPairs N (fun c d => bInt (onAffPt pt a b c d)) ≤ 1 := by
        apply sumPairs_bInt_unique
        intro c1 d1 c2 d2 _ _ _ _ h1 h2
        have hc_eq : pt.1 * ((c1 : Int) - c2) = 0 := by
          have e1 := h1.1; have e2 := h2.1
          rw [Int.mul_sub]
          have : pt.1 * (c1 : Int) - pt.1 * (c2 : Int) = pt.1 * ((c1 : Int) - a) - pt.1 * ((c2 : Int) - a) := by
            rw [Int.mul_sub, Int.mul_sub]; omega
          rw [this, e1, e2]; omega
        have hd_eq : pt.1 * ((d1 : Int) - d2) = 0 := by
          have e1 := h1.2; have e2 := h2.2
          rw [Int.mul_sub]
          have : pt.1 * (d1 : Int) - pt.1 * (d2 : Int) = pt.1 * ((d1 : Int) - a) - pt.1 * ((d2 : Int) - a) := by
            rw [Int.mul_sub, Int.mul_sub]; omega
          rw [this, e1, e2]; omega
        have hc0 := (mul_pos_eq_zero_iff hq).mp hc_eq
        have hd0 := (mul_pos_eq_zero_iff hq).mp hd_eq
        exact ⟨by omega, by omega⟩
      have hterm := Int.mul_le_mul_of_nonneg_left huniq (Int.natCast_nonneg (Int.natAbs (evalPointR10 pt.1 pt.2.1 pt.2.2)))
      rw [Int.mul_one] at hterm
      have hrest := ih (fun p hp => hpos p (List.mem_cons_of_mem pt hp))
      omega
  have hpos52 : ∀ pt ∈ pts52, 0 < pt.1 := fun pt hpt =>
    of_decide_eq_true ((List.all_eq_true.mp pts52_q_pos) pt hpt)
  have h416 := hsum_pts pts52 hpos52
  rw [pts52_sum_eq_416] at h416
  exact Int.le_trans hdom h416

/-! ## Section 4. Non-Negativity of Residual, Feasibility & Master `N / 10` Barrier Theorem -/

theorem quadResidual10_nonneg (N : Nat) (v : Row2 → Int) :
    0 ≤ sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
  let offAbs (a b c d : Nat) : Int :=
    if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)
  have hsplit :
      sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) =
      sumPairs N (fun a b => 478 * (v (.two a b) * v (.two a b))) +
      sumPairs N (fun a b => sumPairs N (fun c d =>
        if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
    rw [← sumPairs_add_fn]
    apply sumPairs_congr; intro a b hab hb
    have hdiag : 478 * (v (.two a b) * v (.two a b)) =
        sumPairs N (fun c d => if c = a ∧ d = b then v (.two a b) * v (.two c d) * rPair10 a b c d else 0) := by
      rw [sumPairs_single hab hb, rPair10_diag hab]; ac_rfl
    rw [hdiag, ← sumPairs_add_fn]
    apply sumPairs_congr; intro c d _ _
    by_cases h : c = a ∧ d = b <;> simp [h]
  rw [hsplit]
  have h2 :
      0 ≤ 2 * sumPairs N (fun a b => 478 * (v (.two a b) * v (.two a b))) +
          2 * sumPairs N (fun a b => sumPairs N (fun c d =>
            if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
    have hcs :
        -sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) ≤
        2 * sumPairs N (fun a b => sumPairs N (fun c d =>
          if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
      have hmul :
          2 * sumPairs N (fun a b => sumPairs N (fun c d =>
            if c = a ∧ d = b then 0 else v (.two a b) * v (.two c d) * rPair10 a b c d)) =
          sumPairs N (fun a b => sumPairs N (fun c d =>
            if c = a ∧ d = b then 0 else 2 * (v (.two a b) * v (.two c d) * rPair10 a b c d))) := by
        rw [← sumPairs_mul_left]
        apply sumPairs_congr; intro a b _ _
        rw [← sumPairs_mul_left]
        apply sumPairs_congr; intro c d _ _
        by_cases h : c = a ∧ d = b <;> simp [h]
      have hneg :
          -sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
          sumPairs N (fun a b => sumPairs N (fun c d => -offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) := by
        have h1 : ∀ f : Nat → Nat → Int, -sumPairs N f = sumPairs N (fun x y => -f x y) := by
          intro f; have := sumPairs_mul_left N (-1) f
          have h2' : sumPairs N (fun a b => -1 * f a b) = sumPairs N (fun a b => -f a b) :=
            sumPairs_congr (fun a b _ _ => by rw [Int.neg_mul, Int.one_mul])
          rw [h2', Int.neg_mul, Int.one_mul] at this; exact this.symm
        rw [h1]
        apply sumPairs_congr; intro a b _ _
        rw [h1]
        apply sumPairs_congr; intro c d _ _
        rw [Int.neg_mul]
      rw [hmul, hneg]
      apply sumPairs_le; intro a b _ _
      apply sumPairs_le; intro c d _ _
      dsimp only [offAbs]
      by_cases h : c = a ∧ d = b
      · rw [ite_eq_left h, ite_eq_left h]; simp
      · rw [ite_eq_right h, ite_eq_right h]
        exact neg_abs_mul_le (rPair10 a b c d) (v (.two a b)) (v (.two c d))
    have hsym_sum :
        sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
        2 * sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
      have hexp :
          sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
          sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b)))) +
          sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d)))) := by
        rw [← sumPairs_add_fn]
        apply sumPairs_congr; intro a b _ _
        rw [← sumPairs_add_fn]
        apply sumPairs_congr; intro c d _ _
        exact Int.mul_add _ _ _
      rw [hexp]
      have h1 : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b)))) =
          sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) :=
        sumPairs_congr (fun a b _ _ => sumPairs_mul_right N _ _)
      have h2' : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d)))) =
          sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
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

theorem quadL2_mu10_eq_sos_plus_res (N : Nat) (v : Row2 → Int) :
    quadL2 N mu10 v =
    quadSOS10 N v + sumPairs N (fun a b => sumPairs N (fun c d =>
      v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
  rw [quadSOS10_eq_bilinear]
  unfold quadL2
  have hdiff :
      sumRows N (fun I => sumRows N (fun J => v I * v J * mu10 (unionRow2 I J))) -
      sumRows N (fun I => sumRows N (fun J => v I * v J * qMat10 N I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (mu10 (unionRow2 I J) - qMat10 N I J))) := by
    have hsub : ∀ f g : Row2 → Int, sumRows N (fun x => f x - g x) = sumRows N f - sumRows N g := by
      intro f g; dsimp only [sumRows]; rw [sumRange_sub_fn, sumPairs_sub_fn]; omega
    rw [← hsub]
    apply sumRows_congr; intro I _
    rw [← hsub]
    apply sumRows_congr; intro J _
    rw [Int.mul_sub]
  have honly_pp :
      sumRows N (fun I => sumRows N (fun J => v I * v J * (mu10 (unionRow2 I J) - qMat10 N I J))) =
      sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
    have hzero_row : ∀ I J : Row2, I.valid N → J.valid N →
        (match I, J with | .two _ _, .two _ _ => False | _, _ => True) →
        mu10 (unionRow2 I J) - qMat10 N I J = 0 := by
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
    have he : v .empty * v .empty * (mu10 (unionRow2 .empty .empty) - qMat10 N .empty .empty) +
        sumRange N (fun j => v .empty * v (.one j) * (mu10 (unionRow2 .empty (.one j)) - qMat10 N .empty (.one j))) +
        sumPairs N (fun c d => v .empty * v (.two c d) * (mu10 (unionRow2 .empty (.two c d)) - qMat10 N .empty (.two c d))) = 0 := by
      have h0 : v .empty * v .empty * (mu10 (unionRow2 .empty .empty) - qMat10 N .empty .empty) = 0 := by
        rw [hzero_row .empty .empty trivial trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v .empty * v (.one j) * (mu10 (unionRow2 .empty (.one j)) - qMat10 N .empty (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row .empty (.one j) trivial hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v .empty * v (.two c d) * (mu10 (unionRow2 .empty (.two c d)) - qMat10 N .empty (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row .empty (.two c d) trivial ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have ho : sumRange N (fun i =>
        v (.one i) * v .empty * (mu10 (unionRow2 (.one i) .empty) - qMat10 N (.one i) .empty) +
        sumRange N (fun j => v (.one i) * v (.one j) * (mu10 (unionRow2 (.one i) (.one j)) - qMat10 N (.one i) (.one j))) +
        sumPairs N (fun c d => v (.one i) * v (.two c d) * (mu10 (unionRow2 (.one i) (.two c d)) - qMat10 N (.one i) (.two c d)))) = 0 := by
      apply sumRange_eq_zero; intro i hi
      have h0 : v (.one i) * v .empty * (mu10 (unionRow2 (.one i) .empty) - qMat10 N (.one i) .empty) = 0 := by
        rw [hzero_row (.one i) .empty hi trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.one i) * v (.one j) * (mu10 (unionRow2 (.one i) (.one j)) - qMat10 N (.one i) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.one i) (.one j) hi hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.one i) * v (.two c d) * (mu10 (unionRow2 (.one i) (.two c d)) - qMat10 N (.one i) (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row (.one i) (.two c d) hi ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have hp : sumPairs N (fun a b =>
        v (.two a b) * v .empty * (mu10 (unionRow2 (.two a b) .empty) - qMat10 N (.two a b) .empty) +
        sumRange N (fun j => v (.two a b) * v (.one j) * (mu10 (unionRow2 (.two a b) (.one j)) - qMat10 N (.two a b) (.one j))) +
        sumPairs N (fun c d => v (.two a b) * v (.two c d) * (mu10 (unionRow2 (.two a b) (.two c d)) - qMat10 N (.two a b) (.two c d)))) =
        sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
      apply sumPairs_congr; intro a b hab hb
      have h0 : v (.two a b) * v .empty * (mu10 (unionRow2 (.two a b) .empty) - qMat10 N (.two a b) .empty) = 0 := by
        rw [hzero_row (.two a b) .empty ⟨hab, hb⟩ trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.two a b) * v (.one j) * (mu10 (unionRow2 (.two a b) (.one j)) - qMat10 N (.two a b) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.two a b) (.one j) ⟨hab, hb⟩ hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.two a b) * v (.two c d) * (mu10 (unionRow2 (.two a b) (.two c d)) - qMat10 N (.two a b) (.two c d))) =
                sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d) :=
        sumPairs_congr (fun c d hcd hd => by rw [qMat10_two_two hab hb hcd hd]; rfl)
      rw [h0, h1, h2]; omega
    rw [he, ho, hp]; omega
  omega

/-- **Unconditional Feasibility of `mu10` for Order-2 Lasserre on `[0, N)` (All `N : Nat`)**. -/
theorem mu10_feasible (N : Nat) : FeasibleL2 N 60000 mu10 where
  D_pos := by decide
  norm := rfl
  ap_zero := fun S _ h => mu10_ap_zero S h
  psd := fun v => by
    rw [quadL2_mu10_eq_sos_plus_res]
    have h1 := quadSOS10_nonneg N v
    have h2 := quadResidual10_nonneg N v
    omega

/-- **MASTER THEOREM (`lasserre2_sharp_tenth_all_N` — Sharp `N / 10` Order-2 Lasserre Barrier on `H_3(N)`)**:
    For **every** `N : Nat`, there exists a non-negative Order-2 Lasserre feasible moment vector
    `μ` at denominator `D = 60,000` with exact objective `sumObj N μ / D = N / 10`:
    `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10` for ALL `N : Nat` (`+60%` over `N / 16`!). -/
theorem lasserre2_sharp_tenth_all_N (N : Nat) :
    ∃ μ : Supp4 → Int,
      FeasibleL2 N 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj N μ = (N : Int) * 60000 :=
  ⟨mu10, mu10_feasible N, mu10_nonneg, mu10_sumObj N⟩

/-- Non-vacuity witness at `N = 1000`: `L_2^+(H_3(1000)) ≥ 100` (`sumObj = 6000000`, `D = 60000`). -/
theorem lasserre2_sharp_tenth_nonvacuity :
    FeasibleL2 1000 60000 mu10 ∧ sumObj 1000 mu10 = 6000000 :=
  ⟨mu10_feasible 1000, by have h := mu10_sumObj 1000; omega⟩

/-- Negative tamper control: assigning a nonzero moment `1` to the 3-AP `{0, 1, 2}`
    immediately violates `FeasibleL2 3 60000`! -/
def mu10_tampered : Supp4 → Int
  | .s3 0 1 2 => 1
  | S => mu10 S

theorem tamper_mu10_ap3_rejected : ¬ FeasibleL2 3 60000 mu10_tampered := by
  intro hf
  have h0 := hf.ap_zero (.s3 0 1 2) ⟨by decide, by decide, by decide⟩ (by decide)
  have h1 : mu10_tampered (.s3 0 1 2) = 1 := rfl
  omega

end Lasserre2SharpN10
