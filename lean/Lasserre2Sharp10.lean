import Lasserre2LinearBarrier

/-!
# Sharp Physical-Space Order-2 Lasserre Linear Barrier: `L_2^+(H_3(N)) ≥ N / 10` (`Q7` Sharpening)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`, with `mu10_nonneg`, `mu10_sumObj`, and
`quadSOS10_eq_bilinear` strictly `[propext, Quot.sound]`) formalization sharpening the
unconditional Order-2 Lasserre linear barrier directly on `Lasserre2Cert.FeasibleL2` from
`N / 16` (`Lasserre2LinearBarrier.lean`) by **+60%** to the exact sharp integer threshold
of the 7-family physical-space SoS decomposition:

## Main Theorem (`lasserre2_sharp_10_all_N`)
For **every** `N : Nat`, there exists an explicit integer-scaled degree-4 Boolean moment vector
`mu10 : Supp4 → Int` at denominator `D = 60000` such that:
1. `FeasibleL2 N 60000 mu10` (exact normalization `μ(∅) = 60000`, exact 3-AP vanishing
   `μ(S) = 0`, and positive semidefinite order-2 moment matrix `v^T M_2(μ) v ≥ 0` for all
   `v : Row2 → Int`),
2. `∀ S : Supp4, 0 ≤ mu10 S` (non-negative moments, hence feasible for the stronger
   non-negative Lasserre relaxation `L_2^+(H_3(N))` as well as `L_2(H_3(N))`),
3. `10 * sumObj N mu10 = (N : Int) * 60000`, i.e., `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10`.

## Tightness & Exact Line-Intersection Accounting
At `m = 10`, `D = 60000`:
- `μ(∅) = 60000`, `μ({i}) = 6000`, `μ({i, j}) = 600`,
- `μ({a, b, c}) = 60` if 3-AP-free else `0`,
- `μ({a, b, c, d}) = 6 + 2 * smm4 + see4` if 3-AP-free else `0`.
The 7-family physical-space SoS kernel cancels all `∅`, singleton, and disjoint 3-AP-free
pair-pair entries identically, leaving diagonal residual `rPair10(a, b, a, b) = 478`.
Eliminating algebraically infeasible line intersections (`a < b`, `c < d`) and separating
`crossCount = 1` from `crossCount ≥ 2` (using `shadowSum ≤ 12` off-diagonal) yields the
uniform off-diagonal row-sum bound:
```
  ∑_{f ≠ e} |rPair10(e, f)| ≤ 300 + 8 + 108 + 24 = 440 ≤ 478   (+38 margin, ∀ N : Nat).
```
(The exact rational row sum for generic `(a, b)` is `416`, with `m = 9` failing diagonal
dominance by `-20/3`, making `m = 10` the exact sharp integer threshold of this 7-family SoS.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2Sharp10

open Lasserre2Cert Lasserre2LinearBarrier

/-! ## Section 1. Local Helper Lemmas -/

private theorem expand_sq_family10 (N K : Nat) (w : Nat → Row2 → Int) (v : Row2 → Int) :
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

private theorem sumRange_bInt_pair_eq10 (K : Nat) (u v : Int)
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

private theorem sumRange_bInt_shift_eq10 (N : Nat) (u v : Int)
    (hlo : -(N : Int) ≤ u) (hhi : u < 2 * (N : Int)) :
    sumRange (3 * N) (fun z =>
      bInt (u = (z : Int) - (N : Int)) * bInt (v = (z : Int) - (N : Int))) = bInt (u = v) := by
  have hc : ∀ z, z < 3 * N →
      bInt (u = (z : Int) - (N : Int)) * bInt (v = (z : Int) - (N : Int)) =
      bInt ((z : Int) = u + (N : Int)) * bInt ((z : Int) = v + (N : Int)) := by
    intro z _
    rw [bInt_iff (show (u = (z : Int) - N) ↔ ((z : Int) = u + N) by omega),
        bInt_iff (show (v = (z : Int) - N) ↔ ((z : Int) = v + N) by omega)]
  rw [sumRange_congr hc, sumRange_bInt_pair_eq10 (3 * N) (u + (N : Int)) (v + (N : Int)) (by omega) (by omega)]
  exact bInt_iff (by omega)

private theorem sumRange_bInt_shift_even10 (N : Nat) (s t : Int)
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

private theorem sumRange_bInt_shift_half10 (N : Nat) (u s : Int)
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

private theorem sumRange_sub_one_le_pairs10 (K : Nat) (P : Nat → Prop) [∀ i, Decidable (P i)]
    (hpos : 1 ≤ sumRange K (fun i => bInt (P i))) :
    sumRange K (fun i => bInt (P i)) - 1 ≤
    sumRange K (fun j => sumRange j (fun i => bInt (P i ∧ P j))) := by
  induction K with
  | zero => simp [sumRange] at hpos
  | succ m ih =>
    rw [sumRange_succ] at hpos
    rw [sumRange_succ, sumRange_succ]
    by_cases hm : P m
    · rw [bInt_pos hm]
      have hc : ∀ i, i < m → bInt (P i ∧ P m) = bInt (P i) :=
        fun i _ => bInt_iff (by simp [hm])
      rw [sumRange_congr hc]
      have hnn : 0 ≤ sumRange m (fun j => sumRange j (fun i => bInt (P i ∧ P j))) :=
        sumRange_nonneg (fun j _ => sumRange_nonneg (fun i _ => bInt_nonneg _))
      omega
    · rw [bInt_neg hm] at hpos ⊢
      have hzm : sumRange m (fun i => bInt (P i ∧ P m)) = 0 :=
        sumRange_eq_zero (fun i _ => bInt_neg (fun h => hm h.2))
      rw [hzm]
      have := ih (by omega)
      omega

private theorem mul_bInt_le_sumRange_and10 (K : Nat) (P : Nat → Prop) [∀ i, Decidable (P i)]
    (Q : Prop) [Decidable Q] (w : Int) (hw : 0 ≤ w)
    (hpos : 1 ≤ sumRange K (fun i => bInt (P i))) :
    w * bInt Q ≤ sumRange K (fun i => w * bInt (P i ∧ Q)) := by
  by_cases hq : Q
  · rw [bInt_pos hq, Int.mul_one]
    have hc : ∀ i, i < K → w * bInt (P i ∧ Q) = w * bInt (P i) :=
      fun i _ => by rw [bInt_iff (show (P i ∧ Q) ↔ P i by simp [hq])]
    rw [sumRange_congr hc, sumRange_mul_left]
    have h1 := Int.mul_le_mul_of_nonneg_left hpos hw
    rw [Int.mul_one] at h1; exact h1
  · rw [bInt_neg hq, Int.mul_zero]
    apply sumRange_nonneg; intro i _
    exact Int.mul_nonneg hw (bInt_nonneg _)

private theorem sumRange_bInt_ge_one10 {K k0 : Nat} {P : Nat → Prop} [∀ k, Decidable (P k)]
    (hk0 : k0 < K) (hp : P k0) :
    1 ≤ sumRange K (fun k => bInt (P k)) := by
  have hle : sumRange K (fun k => if k = k0 then (1 : Int) else 0) ≤
             sumRange K (fun k => bInt (P k)) := by
    apply sumRange_le; intro k _
    by_cases h : k = k0
    · subst h; rw [ite_eq_left rfl, bInt_pos hp]; exact Int.le_refl 1
    · rw [ite_eq_right h]; exact bInt_nonneg _
  rw [sumRange_single hk0] at hle; exact hle

private theorem sumRange_bInt_ge_two {K i j : Nat} {P : Nat → Prop} [∀ k, Decidable (P k)]
    (hi : i < K) (hj : j < K) (hij : i ≠ j) (hpi : P i) (hpj : P j) :
    2 ≤ sumRange K (fun k => bInt (P k)) := by
  have hle : sumRange K (fun k => (if k = i then (1 : Int) else 0) + (if k = j then (1 : Int) else 0)) ≤
             sumRange K (fun k => bInt (P k)) := by
    apply sumRange_le; intro k _
    by_cases h1 : k = i
    · subst h1; rw [ite_eq_left rfl, ite_eq_right hij, bInt_pos hpi]; omega
    · by_cases h2 : k = j
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, bInt_pos hpj]; omega
      · rw [ite_eq_right h1, ite_eq_right h2]; have := bInt_nonneg (P k); omega
  rw [sumRange_add_fn, sumRange_single hi, sumRange_single hj] at hle
  omega

private theorem crossCount_eq_zero10 {a b c d : Nat}
    (h0 : a + b ≠ 2 * c) (h1 : a + b ≠ 2 * d)
    (h2 : c + d ≠ 2 * a) (h3 : c + d ≠ 2 * b)
    (h4 : 2 * (a : Int) - b ≠ c) (h5 : 2 * (b : Int) - a ≠ c)
    (h6 : 2 * (a : Int) - b ≠ d) (h7 : 2 * (b : Int) - a ≠ d)
    (h8 : 2 * (c : Int) - d ≠ a) (h9 : 2 * (d : Int) - c ≠ a)
    (h10 : 2 * (c : Int) - d ≠ b) (h11 : 2 * (d : Int) - c ≠ b) :
    crossCount a b c d = 0 := by
  unfold crossCount
  rw [bInt_neg h0, bInt_neg h1, bInt_neg h2, bInt_neg h3,
      bInt_neg h4, bInt_neg h5, bInt_neg h6, bInt_neg h7,
      bInt_neg h8, bInt_neg h9, bInt_neg h10, bInt_neg h11]
  rfl

/-! ## Section 2. The Sharp `m = 10` Moment Vector `mu10` (`D = 60000`) -/

/-- Explicit integer-scaled degree-4 moment functional at denominator `D = 60000` (`α = 1/10`). -/
def mu10 : Supp4 → Int
  | .s0 => 60000
  | .s1 _ => 6000
  | .s2 _ _ => 600
  | .s3 a b c => if a + c == 2 * b then 0 else 60
  | .s4 a b c d =>
      if (a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c) then 0
      else 6 + 2 * smm4 a b c d + see4 a b c d

theorem mu10_nonneg (S : Supp4) : 0 ≤ mu10 S := by
  cases S with
  | s0 => change (0 : Int) ≤ 60000; omega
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

theorem mu10_ap_zero (S : Supp4) (h : S.has3AP = true) : mu10 S = 0 := by
  cases S with
  | s0 | s1 _ | s2 _ _ => simp [Supp4.has3AP] at h
  | s3 a b c => simp [Supp4.has3AP] at h; simp [mu10, h]
  | s4 a b c d => simp [Supp4.has3AP] at h; simp [mu10, h]

theorem mu10_sumObj (N : Nat) : 10 * sumObj N mu10 = (N : Int) * 60000 := by
  unfold sumObj
  have hc : ∀ i, i < N → mu10 (.s1 i) = 6000 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]
  omega

/-! ## Section 3. The 7-Family Physical-Space SoS Kernel `quadSOS10` -/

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
  have h1 := expand_sq_family10 N (3 * N) (w1a_10 N) v
  have h2 := expand_sq_family10 N (3 * N) (w1b_10 N) v
  have h3 := expand_sq_family10 N (2 * N) wOddM v
  have h4 := expand_sq_family10 N N wGap v
  have h5 := expand_sq_family10 N N wOddGap v
  have h6 := expand_sq_family10 N (3 * N) wW v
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

/-! ## Section 4. Exact Closed-Form Evaluation of `qMat10` -/

def qPair10 (a b c d : Nat) : Int :=
  6 + 54 * ovCount a b c d - 6 * crossCount a b c d + shadowSum a b c d

theorem qMat10_empty_right {N : Nat} {I : Row2} (_ : I.valid N) :
    qMat10 N I .empty = mu10 (unionRow2 I .empty) := by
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
  unfold qMat10; rw [h1a, h1b, hom, hg, hog, hw]
  cases I <;> simp [w0_10, unionRow2, Supp4.ofRow2, mu10]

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

theorem qMat10_one_one {N i j : Nat} (hi : i < N) (_hj : j < N) :
    qMat10 N (.one i) (.one j) = mu10 (unionRow2 (.one i) (.one j)) := by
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
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_shift_eq10 N i j (by omega) (by omega)]
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.one i) * w1b_10 N z (.one j)) =
      3600 * bInt ((i : Int) = (j : Int)) := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.one i) * w1b_10 N z (.one j) =
        3600 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((j : Int) = (z : Int) - (N : Int))) := by
      intro z _; unfold w1b_10 bInt
      by_cases a : (i : Int) = (z : Int) - (N : Int) <;>
        by_cases b : (j : Int) = (z : Int) - (N : Int) <;> simp [a, b]
    rw [sumRange_congr hc, sumRange_mul_left, sumRange_bInt_shift_eq10 N i j (by omega) (by omega)]
  unfold qMat10
  rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0_10, unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, bInt_neg (by omega)]; rfl
  · by_cases heq : j = i
    · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, bInt_pos rfl]; rfl
    · rw [ite_eq_right hlt, ite_eq_right heq, bInt_neg (by omega)]; rfl

theorem qMat10_one_two {N i a b : Nat} (hi : i < N) (hab : a < b) (hb : b < N) :
    qMat10 N (.one i) (.two a b) = mu10 (unionRow2 (.one i) (.two a b)) := by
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
        90 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((a : Int) = (z : Int) - (N : Int))) +
        90 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((b : Int) = (z : Int) - (N : Int))) -
        30 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((a : Int) + b = 2 * ((z : Int) - (N : Int)))) := by
      intro z _; unfold w1a_10
      by_cases hz : (i : Int) = (z : Int) - (N : Int)
      · simp only [ite_eq_left hz, bInt]; split <;> split <;> split <;> omega
      · simp only [ite_eq_right hz, bInt, Int.zero_mul]; omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq10 N i a (by omega) (by omega),
        sumRange_bInt_shift_eq10 N i b (by omega) (by omega),
        sumRange_bInt_shift_half10 N i ((a : Int) + b) (by omega) (by omega)]
    omega
  have h1b : sumRange (3 * N) (fun z => w1b_10 N z (.one i) * w1b_10 N z (.two a b)) =
      360 * (bInt ((i : Int) = a) + bInt ((i : Int) = b))
      - 60 * (bInt ((i : Int) = 2 * a - b) + bInt ((i : Int) = 2 * b - a)) := by
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.one i) * w1b_10 N z (.two a b) =
        360 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((a : Int) = (z : Int) - (N : Int))) +
        360 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt ((b : Int) = (z : Int) - (N : Int))) -
        60 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt (2 * (a : Int) - b = (z : Int) - (N : Int))) -
        60 * (bInt ((i : Int) = (z : Int) - (N : Int)) * bInt (2 * (b : Int) - a = (z : Int) - (N : Int))) := by
      intro z _; unfold w1b_10
      by_cases hz : (i : Int) = (z : Int) - (N : Int)
      · simp only [ite_eq_left hz, bInt]; split <;> split <;> split <;> split <;> omega
      · simp only [ite_eq_right hz, bInt, Int.zero_mul]; omega
    rw [sumRange_congr hc, sumRange_sub_fn, sumRange_sub_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq10 N i a (by omega) (by omega),
        sumRange_bInt_shift_eq10 N i b (by omega) (by omega),
        sumRange_bInt_shift_eq10 N i (2 * (a : Int) - b) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N i (2 * (b : Int) - a) (by omega) (by omega)]
    omega
  unfold qMat10
  rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0_10]
  have hI : Row2.valid N (.one i) := hi
  have hJ : Row2.valid N (.two a b) := ⟨hab, hb⟩
  rw [unionRow2_symm hI hJ]
  simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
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
      rw [ite_eq_right h1, ite_eq_left rfl]
      rw [bInt_pos rfl,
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
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
          rw [bInt_neg (show ¬ ((i : Int) = a) by omega),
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

/-- Compare `qMat10` directly against `qMat` from `Lasserre2LinearBarrier` so all 4 shared shadow
    families (`wOddM`, `wGap`, `wOddGap`, `wW`) cancel in one subtraction! -/
theorem qMat10_two_two {N a b c d : Nat} (hab : a < b) (hb : b < N) (hcd : c < d) (hd : d < N) :
    qMat10 N (.two a b) (.two c d) = qPair10 a b c d := by
  let ia : Int := a; let ib : Int := b; let ic : Int := c; let id : Int := d
  have hdiff_1a : sumRange (3 * N) (fun z => w1a_10 N z (.two a b) * w1a_10 N z (.two c d)) -
      sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d)) =
      (-16) * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
      + 2 * (bInt (ic + id = 2 * ia) + bInt (ic + id = 2 * ib)
             + bInt (ia + ib = 2 * ic) + bInt (ia + ib = 2 * id)) := by
    rw [← sumRange_sub_fn]
    have hc : ∀ z, z < 3 * N →
        w1a_10 N z (.two a b) * w1a_10 N z (.two c d) - w1a N z (.two a b) * w1a N z (.two c d) =
        (-16) * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        (-16) * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        (-16) * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        (-16) * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        2 * (bInt (ia = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) +
        2 * (bInt (ib = (z : Int) - N) * bInt (ic + id = 2 * ((z : Int) - N))) +
        2 * (bInt (ic = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) +
        2 * (bInt (id = (z : Int) - N) * bInt (ia + ib = 2 * ((z : Int) - N))) := by
      intro z _; unfold w1a_10 w1a
      let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
      let p3 := bInt (ia + ib = 2 * ((z : Int) - N))
      let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
      let q3 := bInt (ic + id = 2 * ((z : Int) - N))
      change (3 * (p1 + p2) - p3) * (3 * (q1 + q2) - q3) - (5 * (p1 + p2) - p3) * (5 * (q1 + q2) - q3) = _
      have halg : ∀ x1 x2 x3 y1 y2 y3 : Int,
          (3 * (x1 + x2) - x3) * (3 * (y1 + y2) - y3) - (5 * (x1 + x2) - x3) * (5 * (y1 + y2) - y3) =
          (-16) * (x1 * y1) + (-16) * (x1 * y2) + (-16) * (x2 * y1) + (-16) * (x2 * y2) +
          2 * (x1 * y3) + 2 * (x2 * y3) + 2 * (y1 * x3) + 2 * (y2 * x3) := by
        intro x1 x2 x3 y1 y2 y3
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_add 3, Int.mul_add 3, Int.mul_add 5, Int.mul_add 5]
        repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
        have e1 : ∀ u v : Int, (3 * u) * (3 * v) = 9 * (u * v) := fun u v => by
          have : (3 : Int) * 3 = 9 := rfl; rw [← this]; ac_rfl
        have e2 : ∀ u v : Int, (5 * u) * (5 * v) = 25 * (u * v) := fun u v => by
          have : (5 : Int) * 5 = 25 := rfl; rw [← this]; ac_rfl
        have f3r : ∀ u v : Int, (3 * u) * v = 3 * (u * v) := fun u v => Int.mul_assoc 3 u v
        have f5r : ∀ u v : Int, (5 * u) * v = 5 * (u * v) := fun u v => Int.mul_assoc 5 u v
        have f3l : ∀ u v : Int, u * (3 * v) = 3 * (v * u) := fun u v => by rw [Int.mul_comm u, Int.mul_assoc]
        have f5l : ∀ u v : Int, u * (5 * v) = 5 * (v * u) := fun u v => by rw [Int.mul_comm u, Int.mul_assoc]
        rw [e1, e1, e1, e1, e2, e2, e2, e2, f3r, f3r, f5r, f5r, f3l, f3l, f5l, f5l]
        omega
      exact halg p1 p2 p3 q1 q2 q3
    rw [sumRange_congr hc,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq10 N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib id (by omega) (by omega),
        sumRange_bInt_shift_half10 N ia (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half10 N ib (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half10 N ic (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_half10 N id (ia + ib) (by omega) (by omega)]
    omega
  have hdiff_1b : sumRange (3 * N) (fun z => w1b_10 N z (.two a b) * w1b_10 N z (.two c d)) -
      sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d)) =
      (-64) * (bInt (ia = ic) + bInt (ia = id) + bInt (ib = ic) + bInt (ib = id))
      + 4 * (bInt (ia = 2 * ic - id) + bInt (ia = 2 * id - ic)
             + bInt (ib = 2 * ic - id) + bInt (ib = 2 * id - ic)
             + bInt (ic = 2 * ia - ib) + bInt (ic = 2 * ib - ia)
             + bInt (id = 2 * ia - ib) + bInt (id = 2 * ib - ia)) := by
    rw [← sumRange_sub_fn]
    have hc : ∀ z, z < 3 * N →
        w1b_10 N z (.two a b) * w1b_10 N z (.two c d) - w1b N z (.two a b) * w1b N z (.two c d) =
        (-64) * (bInt (ia = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        (-64) * (bInt (ia = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        (-64) * (bInt (ib = (z : Int) - N) * bInt (ic = (z : Int) - N)) +
        (-64) * (bInt (ib = (z : Int) - N) * bInt (id = (z : Int) - N)) +
        4 * (bInt (ia = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
        4 * (bInt (ia = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) +
        4 * (bInt (ib = (z : Int) - N) * bInt (2 * ic - id = (z : Int) - N)) +
        4 * (bInt (ib = (z : Int) - N) * bInt (2 * id - ic = (z : Int) - N)) +
        4 * (bInt (ic = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) +
        4 * (bInt (ic = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) +
        4 * (bInt (id = (z : Int) - N) * bInt (2 * ia - ib = (z : Int) - N)) +
        4 * (bInt (id = (z : Int) - N) * bInt (2 * ib - ia = (z : Int) - N)) := by
      intro z _; unfold w1b_10 w1b
      let p1 := bInt (ia = (z : Int) - N); let p2 := bInt (ib = (z : Int) - N)
      let p3 := bInt (2 * ia - ib = (z : Int) - N); let p4 := bInt (2 * ib - ia = (z : Int) - N)
      let q1 := bInt (ic = (z : Int) - N); let q2 := bInt (id = (z : Int) - N)
      let q3 := bInt (2 * ic - id = (z : Int) - N); let q4 := bInt (2 * id - ic = (z : Int) - N)
      change (6 * (p1 + p2) - (p3 + p4)) * (6 * (q1 + q2) - (q3 + q4)) -
             (10 * (p1 + p2) - (p3 + p4)) * (10 * (q1 + q2) - (q3 + q4)) = _
      have halg : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : Int,
          (6 * (x1 + x2) - (x3 + x4)) * (6 * (y1 + y2) - (y3 + y4)) -
          (10 * (x1 + x2) - (x3 + x4)) * (10 * (y1 + y2) - (y3 + y4)) =
          (-64) * (x1 * y1) + (-64) * (x1 * y2) + (-64) * (x2 * y1) + (-64) * (x2 * y2) +
          4 * (x1 * y3) + 4 * (x1 * y4) + 4 * (x2 * y3) + 4 * (x2 * y4) +
          4 * (y1 * x3) + 4 * (y1 * x4) + 4 * (y2 * x3) + 4 * (y2 * x4) := by
        intro x1 x2 x3 x4 y1 y2 y3 y4
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_add 6, Int.mul_add 6, Int.mul_add 10, Int.mul_add 10]
        repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
        have e1 : ∀ u v : Int, (6 * u) * (6 * v) = 36 * (u * v) := fun u v => by
          have : (6 : Int) * 6 = 36 := rfl; rw [← this]; ac_rfl
        have e2 : ∀ u v : Int, (10 * u) * (10 * v) = 100 * (u * v) := fun u v => by
          have : (10 : Int) * 10 = 100 := rfl; rw [← this]; ac_rfl
        have f6r : ∀ u v : Int, (6 * u) * v = 6 * (u * v) := fun u v => Int.mul_assoc 6 u v
        have f10r : ∀ u v : Int, (10 * u) * v = 10 * (u * v) := fun u v => Int.mul_assoc 10 u v
        have f6l : ∀ u v : Int, u * (6 * v) = 6 * (v * u) := fun u v => by rw [Int.mul_comm u, Int.mul_assoc]
        have f10l : ∀ u v : Int, u * (10 * v) = 10 * (v * u) := fun u v => by rw [Int.mul_comm u, Int.mul_assoc]
        rw [e1, e1, e1, e1, e2, e2, e2, e2, f6r, f6r, f6r, f6r, f10r, f10r, f10r, f10r,
            f6l, f6l, f6l, f6l, f10l, f10l, f10l, f10l]
        omega
      exact halg p1 p2 p3 p4 q1 q2 q3 q4
    rw [sumRange_congr hc,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_mul_left, sumRange_mul_left, sumRange_mul_left, sumRange_mul_left,
        sumRange_bInt_shift_eq10 N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib id (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ia (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ia (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ic (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ic (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N id (2 * ia - ib) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N id (2 * ib - ia) (by omega) (by omega)]
    omega
  have hbase := qMat_two_two hab hb hcd hd
  have hsub : qMat10 N (.two a b) (.two c d) - qMat N (.two a b) (.two c d) =
      -4 + 2 * (sumRange (3 * N) (fun z => w1a_10 N z (.two a b) * w1a_10 N z (.two c d)) -
                sumRange (3 * N) (fun z => w1a N z (.two a b) * w1a N z (.two c d)))
      + (sumRange (3 * N) (fun z => w1b_10 N z (.two a b) * w1b_10 N z (.two c d)) -
         sumRange (3 * N) (fun z => w1b N z (.two a b) * w1b N z (.two c d))) := by
    simp only [qMat10, qMat, w0_10, w0]; omega
  rw [hbase] at hsub
  rw [hdiff_1a, hdiff_1b] at hsub
  have hcast : ∀ x y : Nat, bInt ((x : Int) = (y : Int)) = bInt (x = y) :=
    fun x y => bInt_iff (by omega)
  have hsym : ∀ x y : Int, bInt (x = y) = bInt (y = x) :=
    fun x y => bInt_iff eq_comm
  unfold qPair10; unfold qPair at hsub; unfold ovCount crossCount at hsub ⊢
  dsimp only [ia, ib, ic, id] at hsub
  rw [hcast, hcast, hcast, hcast,
      bInt_iff (show ((c : Int) + d = 2 * a) ↔ c + d = 2 * a by omega),
      bInt_iff (show ((c : Int) + d = 2 * b) ↔ c + d = 2 * b by omega),
      bInt_iff (show ((a : Int) + b = 2 * c) ↔ a + b = 2 * c by omega),
      bInt_iff (show ((a : Int) + b = 2 * d) ↔ a + b = 2 * d by omega),
      hsym a (2 * c - d), hsym a (2 * d - c),
      hsym b (2 * c - d), hsym b (2 * d - c),
      hsym c (2 * a - b), hsym c (2 * b - a),
      hsym d (2 * a - b), hsym d (2 * b - a)] at hsub
  omega

/-! ## Section 5. Exact Pair-Pair Residual & Sharp Row-Sum Bound (`≤ 440 ≤ 478`) -/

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
  unfold rPair10
  have hu : unionRow2 (.two a b) (.two a b) = .s2 a b :=
    unionRow2_self (N := b + 1) (I := .two a b) ⟨hab, Nat.lt_succ_self b⟩
  rw [hu]
  dsimp only [mu10, qPair10, ovCount, crossCount, shadowSum, pairEE]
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

/-- Off-diagonal shadow sum is strictly bounded by `12` (since `a+b=c+d ∧ b-a=d-c ⇒ a=c ∧ b=d`). -/
theorem shadowSum_le_12_of_ne {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) : shadowSum a b c d ≤ 12 := by
  have h14 := shadowSum_le_14 a b c d
  have hnotboth : ¬ (a + b = c + d ∧ b - a = d - c) := by omega
  unfold shadowSum pairEE at h14 ⊢
  have l0 := bInt_le_one (a + b = c + d)
  have l1 := bInt_le_one (2 * (a : Int) - b = 2 * c - d)
  have l2 := bInt_le_one (2 * (a : Int) - b = 2 * d - c)
  have l3 := bInt_le_one (2 * (b : Int) - a = 2 * c - d)
  have l4 := bInt_le_one (2 * (b : Int) - a = 2 * d - c)
  have l5 := bInt_le_one (b - a = d - c)
  have l6 := bInt_le_one (b - a = 2 * (d - c))
  have l7 := bInt_le_one (d - c = 2 * (b - a))
  have l8 := bInt_le_one (2 * a + b = 2 * c + d)
  have l9 := bInt_le_one (2 * a + b = c + 2 * d)
  have l10 := bInt_le_one (a + 2 * b = 2 * c + d)
  have l11 := bInt_le_one (a + 2 * b = c + 2 * d)
  by_cases hs0 : a + b = c + d
  · have hs5 : ¬ (b - a = d - c) := fun h => hnotboth ⟨hs0, h⟩
    rw [bInt_neg hs5]; omega
  · rw [bInt_neg hs0]; omega

/-- Reuse `Lasserre2LinearBarrier.rPair`: on disjoint 3-AP-free pairs `rPair = 0`, which directly
    proves `mu10(.s4 ...) = 6 + shadowSum a b c d` in 4 lines with zero case duplication! -/
theorem disjoint_no3ap_mu10_eq {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) (hcc0 : crossCount a b c d = 0) :
    mu10 (unionRow2 (.two a b) (.two c d)) = 6 + shadowSum a b c d := by
  have h16 := rPair_abs_le_rBound hab hcd (by omega)
  have hrb0 : rBound a b c d = 0 := by
    unfold rBound
    have ht1 : sumRange 6 (fun k => bInt (ovAPLine k a b c d)) = 0 :=
      sumRange_eq_zero (fun k hk => bInt_neg (by
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [ovAPLine]; omega)))
    have ht2 : sumRange 4 (fun o => sumRange 12 (fun s => shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d))) = 0 :=
      sumRange_eq_zero (fun o ho => sumRange_eq_zero (fun s _ => by
        have hno : ¬ ovLine o a b c d := by
          have ho' : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
          rcases ho' with rfl | rfl | rfl | rfl <;> (simp only [ovLine]; omega)
        rw [bInt_neg (fun h => hno h.1), Int.mul_zero]))
    have hnoap : ∀ i, i < 12 → ¬ apLine i a b c d := by
      intro i hi hapi
      have hge := sumRange_bInt_ge_one10 (K := 12) (P := fun k => apLine k a b c d) hi hapi
      rw [← crossCount_eq_sum] at hge; omega
    have ht3 : sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) = 0 :=
      sumRange_eq_zero (fun j hj => sumRange_eq_zero (fun i _ =>
        bInt_neg (fun h => hnoap j hj h.2)))
    have ht4 : sumRange 12 (fun i => sumRange 12 (fun s => shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d))) = 0 :=
      sumRange_eq_zero (fun i hi => sumRange_eq_zero (fun s _ => by
        rw [bInt_neg (fun h => hnoap i hi h.1), Int.mul_zero]))
    rw [ht1, ht2, ht3, ht4]; rfl
  rw [hrb0] at h16
  have hr0 : rPair a b c d = 0 := by
    have ha := abs_int_def (rPair a b c d); split at ha <;> omega
  have hov0 : ovCount a b c d = 0 := by
    unfold ovCount
    rw [bInt_neg hdisj.1, bInt_neg hdisj.2.1, bInt_neg hdisj.2.2.1, bInt_neg hdisj.2.2.2]; rfl
  unfold rPair qPair at hr0
  rw [hov0, hcc0] at hr0
  -- Match `unionRow2 (.two a b) (.two c d)` as `.s4`: `muLin = 10 + shadowSum > 0`, so `has3AP = false` and `mu10 = muLin - 4`.
  have hsh0 := shadowSum_nonneg a b c d
  have hmuLin : muLin (unionRow2 (.two a b) (.two c d)) = 10 + shadowSum a b c d := by omega
  cases hu : unionRow2 (.two a b) (.two c d) with
  | s0 | s1 _ | s2 _ _ =>
    rw [hu] at hmuLin; simp only [muLin] at hmuLin
    have h14 := shadowSum_le_14 a b c d; omega
  | s3 x y z =>
    rw [hu] at hmuLin; simp only [muLin] at hmuLin
    have h14 := shadowSum_le_14 a b c d
    split at hmuLin <;> omega
  | s4 p0 p1 p2 p3 =>
    rw [hu] at hmuLin; dsimp only [muLin] at hmuLin; dsimp only [mu10]
    split at hmuLin
    · omega
    · next hnot => rw [ite_eq_right hnot]; omega

/-- On any disjoint pair with `crossCount ≥ 1`, `unionRow2 (.two a b) (.two c d)` contains a 3-AP,
    so `mu10` vanishes identically. -/
theorem disjoint_has3ap_mu10_zero {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) (hcc : 1 ≤ crossCount a b c d) :
    mu10 (unionRow2 (.two a b) (.two c d)) = 0 := by
  have h1 : ∀ p0 p1 p2 p3 : Nat,
      (p0 = a ∨ p0 = b ∨ p0 = c ∨ p0 = d) →
      (p1 = a ∨ p1 = b ∨ p1 = c ∨ p1 = d) →
      (p2 = a ∨ p2 = b ∨ p2 = c ∨ p2 = d) →
      (p3 = a ∨ p3 = b ∨ p3 = c ∨ p3 = d) →
      p0 < p1 → p1 < p2 → p2 < p3 →
      mu10 (.s4 p0 p1 p2 p3) = 0 := by
    intro p0 p1 p2 p3 h0 h1 h2 h3 hp01 hp12 hp23
    have hnotall : ¬ (p0 + p2 ≠ 2 * p1 ∧ p0 + p3 ≠ 2 * p1 ∧ p0 + p3 ≠ 2 * p2 ∧ p1 + p3 ≠ 2 * p2) := by
      intro ⟨n1, n2, n3, n4⟩
      have hcc0 : crossCount a b c d = 0 := by
        -- Every apLine involves 3 distinct elements of `{a, b, c, d} = {p0, p1, p2, p3}`
        have hmem : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → (x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3) := by
          intro x hx
          rcases h0 with rfl|rfl|rfl|rfl <;> rcases h1 with rfl|rfl|rfl|rfl <;>
            rcases h2 with rfl|rfl|rfl|rfl <;> rcases h3 with rfl|rfl|rfl|rfl <;> omega
        have hno3 : ∀ u v w : Nat, u < v → v < w →
            (u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3) →
            (v = p0 ∨ v = p1 ∨ v = p2 ∨ v = p3) →
            (w = p0 ∨ w = p1 ∨ w = p2 ∨ w = p3) → u + w ≠ 2 * v := by
          intro u v w huv hvw hu hv hw; omega
        have haM := hmem a (Or.inl rfl)
        have hbM := hmem b (Or.inr (Or.inl rfl))
        have hcM := hmem c (Or.inr (Or.inr (Or.inl rfl)))
        have hdM := hmem d (Or.inr (Or.inr (Or.inr rfl)))
        apply crossCount_eq_zero10
        · intro he; exact hno3 a c b (by omega) (by omega) haM hcM hbM he
        · intro he; exact hno3 a d b (by omega) (by omega) haM hdM hbM he
        · intro he; exact hno3 c a d (by omega) (by omega) hcM haM hdM he
        · intro he; exact hno3 c b d (by omega) (by omega) hcM hbM hdM he
        · intro he; exact hno3 c a b (by omega) (by omega) hcM haM hbM (by omega)
        · intro he; exact hno3 a b c (by omega) (by omega) haM hbM hcM (by omega)
        · intro he; exact hno3 d a b (by omega) (by omega) hdM haM hbM (by omega)
        · intro he; exact hno3 a b d (by omega) (by omega) haM hbM hdM (by omega)
        · intro he; exact hno3 a c d (by omega) (by omega) haM hcM hdM (by omega)
        · intro he; exact hno3 c d a (by omega) (by omega) hcM hdM haM (by omega)
        · intro he; exact hno3 b c d (by omega) (by omega) hbM hcM hdM (by omega)
        · intro he; exact hno3 c d b (by omega) (by omega) hcM hdM hbM (by omega)
      omega
    dsimp only [mu10]
    have hb : ((p0 + p2 == 2 * p1) || (p0 + p3 == 2 * p1) || (p0 + p3 == 2 * p2) || (p1 + p3 == 2 * p2)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]; omega
    rw [hb]; rfl
  -- Match the 6 sorted orderings of `unionRow2 (.two a b) (.two c d)`
  by_cases hca : c < a
  · by_cases hda : d < a
    · have hu : unionRow2 (.two a b) (.two c d) = .s4 c d a b := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      rw [hu]; exact h1 c d a b (by omega) (by omega) (by omega) (by omega) hcd hda hab
    · by_cases hdb : d < b
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 c a d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; exact h1 c a d b (by omega) (by omega) (by omega) (by omega) hca (by omega) hdb
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 c a b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; exact h1 c a b d (by omega) (by omega) (by omega) (by omega) hca hab (by omega)
  · by_cases hcb : c < b
    · by_cases hdb : d < b
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 a c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; exact h1 a c d b (by omega) (by omega) (by omega) (by omega) (by omega) hcd hdb
      · have hu : unionRow2 (.two a b) (.two c d) = .s4 a c b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        rw [hu]; exact h1 a c b d (by omega) (by omega) (by omega) (by omega) (by omega) hcb (by omega)
    · have hu : unionRow2 (.two a b) (.two c d) = .s4 a b c d := by
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      rw [hu]; exact h1 a b c d (by omega) (by omega) (by omega) (by omega) hab (by omega) hcd

/-- On each of the 6 overlapping 3-AP configurations, `crossCount = 2` and `shadowSum = 2`,
    so `|rPair10| = 50` identically. -/
private theorem ovAP_cross_shadow_eq_two {a b c d k : Nat} (hab : a < b) (hk : k < 6)
    (hov : ovAPLine k a b c d) :
    crossCount a b c d = 2 ∧ shadowSum a b c d = 2 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [ovAPLine] at hov
    unfold crossCount shadowSum pairEE bInt
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    exact ⟨by omega, by omega⟩

/-- Sharp 4-term pointwise upper bound on `|rPair10 a b c d|` for all `(c, d) ≠ (a, b)`. -/
def rBound10 (a b c d : Nat) : Int :=
  50 * sumRange 6 (fun k => bInt (ovAPLine k a b c d))
  + sumRange 4 (fun o => sumRange 12 (fun s =>
      shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b))))
  + 6 * sumRange 12 (fun j => sumRange j (fun i =>
      bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0)))
  + sumRange 12 (fun i => sumRange 12 (fun s =>
      shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1)))

theorem rPair10_abs_le_rBound10 {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) :
    (Int.natAbs (rPair10 a b c d) : Int) ≤ rBound10 a b c d := by
  have ht1_nn : 0 ≤ 50 * sumRange 6 (fun k => bInt (ovAPLine k a b c d)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => bInt_nonneg _))
  have ht2_nn : 0 ≤ sumRange 4 (fun o => sumRange 12 (fun s =>
      shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b)))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
      Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
  have ht3_nn : 0 ≤ 6 * sumRange 12 (fun j => sumRange j (fun i =>
      bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => bInt_nonneg _)))
  have ht4_nn : 0 ≤ sumRange 12 (fun i => sumRange 12 (fun s =>
      shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
      Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
  by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · have hov0 : ovCount a b c d = 0 := by
      unfold ovCount
      rw [bInt_neg hdisj.1, bInt_neg hdisj.2.1, bInt_neg hdisj.2.2.1, bInt_neg hdisj.2.2.2]; rfl
    have hcc0_ge := crossCount_nonneg a b c d
    by_cases hcc0 : crossCount a b c d = 0
    · have hmu := disjoint_no3ap_mu10_eq hab hcd hdisj hcc0
      have hr0 : rPair10 a b c d = 0 := by unfold rPair10 qPair10; rw [hmu, hov0, hcc0]; omega
      rw [hr0]; unfold rBound10; omega
    · have hmu := disjoint_has3ap_mu10_zero hab hcd hdisj (by omega)
      have hr_eq : rPair10 a b c d = 6 * (crossCount a b c d - 1) - shadowSum a b c d := by
        unfold rPair10 qPair10; rw [hmu, hov0]; omega
      have hsh0 := shadowSum_nonneg a b c d
      have hsh12 := shadowSum_le_12_of_ne hab hcd hne
      by_cases hcc1 : crossCount a b c d = 1
      · have hr_abs : (Int.natAbs (rPair10 a b c d) : Int) ≤ shadowSum a b c d := by
          rw [hr_eq, hcc1, abs_int_def]; split <;> omega
        have hcc_pos : 1 ≤ sumRange 12 (fun i => bInt (apLine i a b c d)) := by
          rw [← crossCount_eq_sum]; omega
        have hsh_le : shadowSum a b c d ≤ sumRange 12 (fun i => sumRange 12 (fun s =>
            shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1))) := by
          rw [shadowSum_eq_sum, sumRange_swap]
          apply sumRange_le; intro s _
          have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
          have hstep := mul_bInt_le_sumRange_and10 12 (fun i => apLine i a b c d) (shLine s a b c d)
            (shWeight s) hw hcc_pos
          refine Int.le_trans hstep (Int.le_of_eq (sumRange_congr (fun i _ => ?_)))
          congr 1; exact bInt_iff (by simp [hov0, hcc1])
        unfold rBound10; omega
      · have hcc_ge2 : 2 ≤ crossCount a b c d := by omega
        have hr_abs : (Int.natAbs (rPair10 a b c d) : Int) ≤ 6 * (crossCount a b c d - 1) := by
          rw [hr_eq, abs_int_def]; split <;> omega
        have hcc_pos : 1 ≤ sumRange 12 (fun i => bInt (apLine i a b c d)) := by
          rw [← crossCount_eq_sum]; omega
        have hsub := sumRange_sub_one_le_pairs10 12 (fun i => apLine i a b c d) hcc_pos
        rw [← crossCount_eq_sum] at hsub
        have hcongr : sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d))) =
            sumRange 12 (fun j => sumRange j (fun i => bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0))) := by
          apply sumRange_congr; intro j _; apply sumRange_congr; intro i _
          exact bInt_iff (by simp [hov0])
        rw [hcongr] at hsub
        unfold rBound10; omega
  · -- Overlap case: exactly one shared element between `(a, b)` and `(c, d)`
    have hne_or : c ≠ a ∨ d ≠ b := by omega
    have hov_sum : 1 ≤ sumRange 4 (fun o => bInt (ovLine o a b c d)) := by
      simp only [sumRange, ovLine]
      have h0 := bInt_nonneg (a = c); have h1 := bInt_nonneg (a = d)
      have h2 := bInt_nonneg (b = c); have h3 := bInt_nonneg (b = d)
      by_cases e0 : a = c
      · rw [bInt_pos e0]; omega
      · by_cases e1 : a = d
        · rw [bInt_pos e1]; omega
        · by_cases e2 : b = c
          · rw [bInt_pos e2]; omega
          · have e3 : b = d := by omega
            rw [bInt_pos e3]; omega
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
    have hsh0 := shadowSum_nonneg a b c d
    have hclose_ap : ∀ x y z k, k < 6 → unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z = 2 * y →
        ovAPLine k a b c d → (Int.natAbs (rPair10 a b c d) : Int) ≤ rBound10 a b c d := by
      intro x y z k hk hu hap3 hovk
      have hmu0 : mu10 (.s3 x y z) = 0 := by dsimp only [mu10]; rw [beq_iff_eq.mpr hap3]; rfl
      obtain ⟨hcc2, hsh2⟩ := ovAP_cross_shadow_eq_two hab hk hovk
      have hr50 : (Int.natAbs (rPair10 a b c d) : Int) = 50 := by
        unfold rPair10 qPair10; rw [hu, hmu0, hov1, hcc2, hsh2]; rfl
      have hge1 := sumRange_bInt_ge_one10 (K := 6) (P := fun j => ovAPLine j a b c d) hk hovk
      unfold rBound10; omega
    have hclose_noap : ∀ x y z, unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z ≠ 2 * y →
        crossCount a b c d = 0 → (Int.natAbs (rPair10 a b c d) : Int) ≤ rBound10 a b c d := by
      intro x y z hu hnoap3 hcc0
      have hmu60 : mu10 (.s3 x y z) = 60 := by dsimp only [mu10]; rw [beq_false_of_ne hnoap3]; rfl
      have hr_abs : (Int.natAbs (rPair10 a b c d) : Int) ≤ shadowSum a b c d := by
        unfold rPair10 qPair10; rw [hu, hmu60, hov1, hcc0, abs_int_def]; split <;> omega
      have hsh_le : shadowSum a b c d ≤ sumRange 4 (fun o => sumRange 12 (fun s =>
          shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b)))) := by
        rw [shadowSum_eq_sum, sumRange_swap]
        apply sumRange_le; intro s _
        have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
        have hstep := mul_bInt_le_sumRange_and10 4 (fun o => ovLine o a b c d) (shLine s a b c d)
          (shWeight s) hw hov_sum
        refine Int.le_trans hstep (Int.le_of_eq (sumRange_congr (fun o _ => ?_)))
        congr 1; exact bInt_iff (by simp [hcc0, hne_or])
      unfold rBound10; omega
    by_cases h1 : c = a
    · subst h1
      by_cases hdb : d < b
      · have hu : unionRow2 (.two c b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + b = 2 * d
        · exact hclose_ap c d b 2 (by omega) hu hap (show (c : Int) = c ∧ 2 * (d : Int) = (c : Int) + b by omega)
        · exact hclose_noap c d b hu hap (crossCount_eq_zero10
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · have hu : unionRow2 (.two c b) (.two c d) = .s3 c b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + d = 2 * b
        · exact hclose_ap c b d 3 (by omega) hu hap (show (c : Int) = c ∧ (d : Int) = 2 * (b : Int) - c by omega)
        · exact hclose_noap c b d hu hap (crossCount_eq_zero10
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · by_cases h2 : d = a
      · subst h2
        have hu : unionRow2 (.two d b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + b = 2 * d
        · exact hclose_ap c d b 0 (by omega) hu hap (show (d : Int) = d ∧ (c : Int) = 2 * (d : Int) - b by omega)
        · exact hclose_noap c d b hu hap (crossCount_eq_zero10
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · by_cases h3 : c = b
        · subst h3
          have hu : unionRow2 (.two a c) (.two c d) = .s3 a c d := by
            dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          by_cases hap : a + d = 2 * c
          · exact hclose_ap a c d 5 (by omega) hu hap (show (c : Int) = c ∧ (d : Int) = 2 * (c : Int) - a by omega)
          · exact hclose_noap a c d hu hap (crossCount_eq_zero10
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        · have h4 : d = b := by omega
          subst h4
          by_cases hca : c < a
          · have hu : unionRow2 (.two a d) (.two c d) = .s3 c a d := by
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
              dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            by_cases hap : c + d = 2 * a
            · exact hclose_ap c a d 1 (by omega) hu hap (show (d : Int) = d ∧ (c : Int) = 2 * (a : Int) - d by omega)
            · exact hclose_noap c a d hu hap (crossCount_eq_zero10
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          · have hu : unionRow2 (.two a d) (.two c d) = .s3 a c d := by
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
              dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            by_cases hap : a + d = 2 * c
            · exact hclose_ap a c d 4 (by omega) hu hap (show (d : Int) = d ∧ 2 * (c : Int) = (a : Int) + d by omega)
            · exact hclose_noap a c d hu hap (crossCount_eq_zero10
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-! ### Exact Feasibility Filters Eliminating Impossible Line Intersections -/

private def ovShFeas (o s : Nat) : Bool :=
  (o == 1 || o == 2) && (s == 1 || s == 4 || s == 6 || s == 7)

private theorem ovSh_impossible {a b c d o s : Nat} (hab : a < b) (hcd : c < d)
    (ho : o < 4) (hs : s < 12) (hinf : ovShFeas o s = false)
    (h1 : ovLine o a b c d) (h2 : shLine s a b c d) (hcc0 : crossCount a b c d = 0)
    (hne : c ≠ a ∨ d ≠ b) : False := by
  have hnoap : ∀ k, k < 12 → ¬ apLine k a b c d := by
    intro k hk hap
    have hge := sumRange_bInt_ge_one10 (K := 12) (P := fun j => apLine j a b c d) hk hap
    rw [← crossCount_eq_sum] at hge; omega
  have ho' : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨
             s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
  have hk0 := hnoap 0 (by omega); have hk1 := hnoap 1 (by omega)
  have hk2 := hnoap 2 (by omega); have hk3 := hnoap 3 (by omega)
  have hk4 := hnoap 4 (by omega); have hk7 := hnoap 7 (by omega)
  simp only [apLine] at hk0 hk1 hk2 hk3 hk4 hk7
  rcases ho' with rfl | rfl | rfl | rfl <;>
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd hinf (by decide)
    | (simp only [ovLine, shLine] at h1 h2; omega)

private def apApFeas (i j : Nat) : Bool :=
  match i, j with
  | 0, 3 | 0, 7 | 0, 11 | 1, 2 | 1, 4 | 1, 8
  | 2, 7 | 2, 11 | 3, 4 | 3, 8 | 4, 7 | 4, 9
  | 5, 8 | 5, 10 | 6, 9 | 6, 11 | 7, 10 | 8, 11 => true
  | _, _ => false

private theorem apAp_impossible {a b c d i j : Nat} (hab : a < b) (hcd : c < d)
    (hi : i < 12) (hj : j < 12) (hij : i < j) (hinf : apApFeas i j = false)
    (h1 : apLine i a b c d) (h2 : apLine j a b c d) (hov0 : ovCount a b c d = 0) : False := by
  have hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    unfold ovCount bInt at hov0
    split at hov0 <;> split at hov0 <;> split at hov0 <;> split at hov0 <;> omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
             j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | omega
    | exact absurd hinf (by decide)
    | (simp only [apLine] at h1 h2; omega)

private def apShFeas (i s : Nat) : Bool :=
  match i, s with
  | 0, 4 | 0, 7 | 1, 1 | 1, 7 | 2, 4 | 2, 6
  | 3, 1 | 3, 6 | 4, 10 | 4, 11 | 5, 1 | 5, 6
  | 6, 4 | 6, 6 | 7, 8 | 7, 9 | 8, 9 | 8, 11
  | 9, 1 | 9, 7 | 10, 4 | 10, 7 | 11, 8 | 11, 10 => true
  | _, _ => false

private def apShKill (i s : Nat) : Nat :=
  match i, s with
  | 0, 1 => 7 | 0, 5 => 3 | 0, 11 => 11
  | 1, 4 => 4 | 1, 5 => 2 | 1, 8 => 8
  | 2, 1 => 11 | 2, 5 => 1 | 2, 11 => 7
  | 3, 4 => 8 | 3, 5 => 0 | 3, 8 => 4
  | 4, 0 => 7 | 4, 4 => 1 | 4, 6 => 9 | 4, 8 => 3
  | 5, 5 => 10 | 5, 7 => 8
  | 6, 5 => 9 | 6, 7 => 11
  | 7, 0 => 4 | 7, 1 => 0 | 7, 6 => 10 | 7, 11 => 2
  | 8, 0 => 11 | 8, 4 => 3 | 8, 7 => 5 | 8, 8 => 1
  | 9, 5 => 6 | 9, 6 => 4
  | 10, 5 => 5 | 10, 6 => 7
  | 11, 0 => 8 | 11, 1 => 2 | 11, 7 => 6 | 11, 11 => 0
  | _, _ => 0

private theorem apSh_impossible {a b c d i s : Nat} (hab : a < b) (hcd : c < d)
    (hi : i < 12) (hs : s < 12) (hinf : apShFeas i s = false)
    (h1 : apLine i a b c d) (h2 : shLine s a b c d)
    (hov0 : ovCount a b c d = 0) (hcc1 : crossCount a b c d = 1) : False := by
  have hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    unfold ovCount bInt at hov0
    split at hov0 <;> split at hov0 <;> split at hov0 <;> split at hov0 <;> omega
  have hno2 : ∀ j, j < 12 → j ≠ i → ¬ apLine j a b c d := by
    intro j hj hji hapj
    have hge := sumRange_bInt_ge_two (K := 12) (P := fun k => apLine k a b c d) hi hj hji.symm h1 hapj
    rw [← crossCount_eq_sum] at hge; omega
  let jk := apShKill i s
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨
             s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd hinf (by decide)
    | (simp only [apLine, shLine] at h1 h2; omega)
    | (have hbad := hno2 jk (by decide) (by decide)
       simp only [jk, apShKill, apLine, shLine] at hbad h1 h2; omega)

/-- Uniform off-diagonal row-sum bound: `∑_{(c,d) ≠ (a,b)} |rPair10 a b c d| ≤ 440 ≤ 478`. -/
theorem rPair10_off_diag_row_sum_le {N a b : Nat} (hab : a < b) (_hb : b < N) :
    sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤ 440 := by
  have hle : sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤
             sumPairs N (fun c d => rBound10 a b c d) := by
    apply sumPairs_le; intro c d hcd _
    by_cases hne : c = a ∧ d = b
    · rw [ite_eq_left hne]; unfold rBound10
      have h1 : 0 ≤ 50 * sumRange 6 (fun k => bInt (ovAPLine k a b c d)) :=
        Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => bInt_nonneg _))
      have h2 : 0 ≤ sumRange 4 (fun o => sumRange 12 (fun s =>
          shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b)))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
          Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
      have h3 : 0 ≤ 6 * sumRange 12 (fun j => sumRange j (fun i =>
          bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0))) :=
        Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => bInt_nonneg _)))
      have h4 : 0 ≤ sumRange 12 (fun i => sumRange 12 (fun s =>
          shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1))) :=
        sumRange_nonneg (fun _ _ => sumRange_nonneg (fun s _ =>
          Int.mul_nonneg (by unfold shWeight; split <;> omega) (bInt_nonneg _)))
      omega
    · rw [ite_eq_right hne]; exact rPair10_abs_le_rBound10 hab hcd hne
  have swapPR : ∀ (K : Nat) (f : Nat → Nat → Nat → Int),
      sumPairs N (fun c d => sumRange K (fun k => f k c d)) =
      sumRange K (fun k => sumPairs N (fun c d => f k c d)) := by
    intro K f; induction K with
    | zero => simp [sumRange]; exact sumPairs_eq_zero (fun _ _ _ _ => rfl)
    | succ m ih =>
      rw [sumRange_succ, ← ih, ← sumPairs_add_fn]
      exact sumPairs_congr (fun c d _ _ => sumRange_succ m (fun k => f k c d))
  unfold rBound10 at hle
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
      sumPairs_mul_left, sumPairs_mul_left] at hle
  -- Term 1: `≤ 50 * 6 = 300`
  have t1 : sumPairs N (fun c d => sumRange 6 (fun k => bInt (ovAPLine k a b c d))) ≤ 6 := by
    rw [swapPR]
    have h := sumRange_le (N := 6) (f := fun k => sumPairs N (fun c d => bInt (ovAPLine k a b c d)))
      (g := fun _ => 1) (fun k hk => sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ovAPLine_unique hk h1 h2))
    rw [sumRange_const] at h; omega
  -- Term 2: `≤ 8`
  have t2 : sumPairs N (fun c d => sumRange 4 (fun o => sumRange 12 (fun s =>
      shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b))))) ≤ 8 := by
    rw [swapPR]
    have h := sumRange_le (N := 4)
      (f := fun o => sumPairs N (fun c d => sumRange 12 (fun s =>
        shWeight s * bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b)))))
      (g := fun o => sumRange 12 (fun s => if ovShFeas o s then shWeight s else 0)) (fun o ho => by
        rw [swapPR]
        apply sumRange_le; intro s hs
        rw [sumPairs_mul_left]
        cases hf : ovShFeas o s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : sumPairs N (fun c d => bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b))) = 0 :=
            sumPairs_eq_zero (fun c d hcd _ => bInt_neg (fun ⟨h1, h2, h3, h4⟩ =>
              ovSh_impossible hab hcd ho hs hf h1 h2 h3 h4))
          rw [hz, Int.mul_zero]; exact Int.le_refl 0
        · simp only [↓reduceIte]
          have hu : sumPairs N (fun c d => bInt (ovLine o a b c d ∧ shLine s a b c d ∧ crossCount a b c d = 0 ∧ (c ≠ a ∨ d ≠ b))) ≤ 1 :=
            sumPairs_bInt_unique (fun _ _ _ _ hcd1 _ hcd2 _ h1 h2 =>
              ovLine_shLine_unique hab ho hs hcd1 hcd2 ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩)
          have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
          have := Int.mul_le_mul_of_nonneg_left hu hw; rw [Int.mul_one] at this; exact this)
    have h8 : sumRange 4 (fun o => sumRange 12 (fun s => if ovShFeas o s then shWeight s else 0)) = 8 := by decide
    omega
  -- Term 3: `≤ 18` (`6 * 18 = 108`)
  have t3 : sumPairs N (fun c d => sumRange 12 (fun j => sumRange j (fun i =>
      bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0)))) ≤ 18 := by
    rw [swapPR]
    have h := sumRange_le (N := 12)
      (f := fun j => sumPairs N (fun c d => sumRange j (fun i =>
        bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0))))
      (g := fun j => sumRange j (fun i => if apApFeas i j then 1 else 0)) (fun j hj => by
        rw [swapPR]
        apply sumRange_le; intro i hi
        cases hf : apApFeas i j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : sumPairs N (fun c d => bInt (apLine i a b c d ∧ apLine j a b c d ∧ ovCount a b c d = 0)) = 0 :=
            sumPairs_eq_zero (fun c d hcd _ => bInt_neg (fun ⟨h1, h2, h3⟩ =>
              apAp_impossible hab hcd (by omega) hj hi hf h1 h2 h3))
          rw [hz]; exact Int.le_refl 0
        · simp only [↓reduceIte]
          exact sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 =>
            apLine_apLine_unique hab (by omega) hj hi ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩))
    have h18 : sumRange 12 (fun j => sumRange j (fun i => if apApFeas i j then (1 : Int) else 0)) = 18 := by decide
    omega
  -- Term 4: `≤ 24`
  have t4 : sumPairs N (fun c d => sumRange 12 (fun i => sumRange 12 (fun s =>
      shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1)))) ≤ 24 := by
    rw [swapPR]
    have h := sumRange_le (N := 12)
      (f := fun i => sumPairs N (fun c d => sumRange 12 (fun s =>
        shWeight s * bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1))))
      (g := fun i => sumRange 12 (fun s => if apShFeas i s then shWeight s else 0)) (fun i hi => by
        rw [swapPR]
        apply sumRange_le; intro s hs
        rw [sumPairs_mul_left]
        cases hf : apShFeas i s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : sumPairs N (fun c d => bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1)) = 0 :=
            sumPairs_eq_zero (fun c d hcd _ => bInt_neg (fun ⟨h1, h2, h3, h4⟩ =>
              apSh_impossible hab hcd hi hs hf h1 h2 h3 h4))
          rw [hz, Int.mul_zero]; exact Int.le_refl 0
        · simp only [↓reduceIte]
          have hu : sumPairs N (fun c d => bInt (apLine i a b c d ∧ shLine s a b c d ∧ ovCount a b c d = 0 ∧ crossCount a b c d = 1)) ≤ 1 :=
            sumPairs_bInt_unique (fun _ _ _ _ hcd1 _ hcd2 _ h1 h2 =>
              apLine_shLine_unique hab hi hs hcd1 hcd2 ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩)
          have hw : 0 ≤ shWeight s := by unfold shWeight; split <;> omega
          have := Int.mul_le_mul_of_nonneg_left hu hw; rw [Int.mul_one] at this; exact this)
    have h24 : sumRange 12 (fun i => sumRange 12 (fun s => if apShFeas i s then shWeight s else 0)) = 24 := by decide
    omega
  omega

/-! ## Section 6. Diagonal Dominance & Main All-`N` Sharp `N/10` Barrier Theorem -/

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
        rw [hneg]; apply sumPairs_congr; intro a b _ _
        rw [hneg]; apply sumPairs_congr; intro c d _ _; rw [Int.neg_mul]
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
        intro a b _ _; rw [← sumPairs_add_fn]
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
      have hrow : sumPairs N (fun c d => offAbs a b c d) ≤ 440 := rPair10_off_diag_row_sum_le hab hb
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
    rw [← hsub]; apply sumRows_congr; intro I _
    rw [← hsub]; apply sumRows_congr; intro J _; rw [Int.mul_sub]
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

/-- **Master Theorem (`Q7` Sharpening — `L_2^+(H_3(N)) ≥ N / 10` for ALL `N : Nat`)**:
    For **every** `N : Nat`, there exists a non-negative Order-2 Lasserre feasible moment vector
    `μ` at denominator `D = 60000` with exact objective `sumObj N μ / D = N / 10`. -/
theorem lasserre2_sharp_10_all_N (N : Nat) :
    ∃ μ : Supp4 → Int,
      FeasibleL2 N 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj N μ = (N : Int) * 60000 :=
  ⟨mu10, mu10_feasible N, mu10_nonneg, mu10_sumObj N⟩

/-- Non-vacuity witness at `N = 1000`: `L_2^+(H_3(1000)) ≥ 100` (exact `sumObj = 6000000`, `D = 60000`). -/
theorem lasserre2_sharp_10_nonvacuity :
    FeasibleL2 1000 60000 mu10 ∧ sumObj 1000 mu10 = 6000000 :=
  ⟨mu10_feasible 1000, by have h := mu10_sumObj 1000; omega⟩

end Lasserre2Sharp10
