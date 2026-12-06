import Lasserre2LinearBarrier

/-!
# Sharp Linear Order-2 Lasserre Barrier on `H_3(N)`: `L_2^+(H_3(N)) ≥ N / 10` (`v0.21.0`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`, with `muLin10_nonneg`, `muLin10_sumObj`,
and `quadSOS10_eq_bilinear` strictly `[propext, Quot.sound]`) proof sharpening the unconditional
Order-2 Lasserre / Degree-4 Sum-of-Squares linear barrier on `H_3(N)` from `N / 16`
(`Lasserre2LinearBarrier.lean`, `D = 655360`) to the exact integer physical-space optimum
`N / 10` (`D = 60000`) for **every** `N : Nat`.

## Main Theorem (`lasserre2_linear_barrier_10_all_N`)
For **every** `N : Nat`, there exists an explicit integer-scaled degree-4 Boolean moment vector
`muLin10 : Supp4 → Int` at denominator `D = 60000` such that:
1. `FeasibleL2 N 60000 muLin10` (exact normalization, 3-AP vanishing, and PSD order-2 matrix),
2. `∀ S : Supp4, 0 ≤ muLin10 S` (non-negative moments, feasible for `L_2^+(H_3(N))`),
3. `10 * sumObj N muLin10 = (N : Int) * 60000`, i.e., `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10`.

## Proof Architecture (Exact 52-Point Rational Line-Intersection Certificate)
At `D = 60000 = 6 * 100^2` (`α = 1/10`), the physical-space SoS kernel cancels all empty,
singleton, and generic pair-pair entries identically, leaving a residual pair-pair matrix
`rPair10 a b c d` with constant diagonal `rPair10 a b a b = 478` and off-diagonal support
contained in **exactly 52 rational line-intersection points** (`6` overlap-3AP points at
`|r| = 50`, `4` overlap-shadow points at `|r| = 2`, and `42` disjoint-3AP points with
`|r| ∈ {1, 4, 5}` summing to `108`). The exact uniform row-sum bound is:
```
  ∑_{(c,d) ≠ (a,b)} |rPair10 a b c d| ≤ 300 + 8 + 108 = 416 < 478  (margin +62)
```
for **every** `N : Nat` and **every** pair `a < b < N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre2LinearBarrier10

open Lasserre2Cert Lasserre2LinearBarrier

/-! ## Section 1. Private Sum & Disjoint-Union Helpers (Self-Contained) -/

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

private theorem shadowSum_eq_sorted10 {a b c d p0 p1 p2 p3 : Nat}
    (hab : a < b) (hcd : c < d)
    (hord : (p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ b < c) ∨
            (p0 = a ∧ p1 = c ∧ p2 = b ∧ p3 = d ∧ a < c ∧ c < b ∧ b < d) ∨
            (p0 = a ∧ p1 = c ∧ p2 = d ∧ p3 = b ∧ a < c ∧ d < b) ∨
            (p0 = c ∧ p1 = a ∧ p2 = b ∧ p3 = d ∧ c < a ∧ b < d) ∨
            (p0 = c ∧ p1 = a ∧ p2 = d ∧ p3 = b ∧ c < a ∧ a < d ∧ d < b) ∨
            (p0 = c ∧ p1 = d ∧ p2 = a ∧ p3 = b ∧ d < a)) :
    2 * smm4 p0 p1 p2 p3 + see4 p0 p1 p2 p3 = shadowSum a b c d := by
  have pEE_norm : ∀ x1 x2 y1 y2 : Nat, x1 < x2 → y1 < y2 →
      pairEE x1 x2 y1 y2 =
      bInt (2 * (x1 : Int) - x2 = 2 * y1 - y2) +
      bInt (2 * (x1 : Int) - x2 = 2 * y2 - y1) +
      bInt (2 * (x2 : Int) - x1 = 2 * y1 - y2) +
      bInt (2 * (x2 : Int) - x1 = 2 * y2 - y1) := fun _ _ _ _ _ _ => rfl
  rcases hord with ⟨hp0, hp1, hp2, hp3, h1⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ |
                   ⟨hp0, hp1, hp2, hp3, h1, h2⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2⟩ |
                   ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ | ⟨hp0, hp1, hp2, hp3, h1⟩
  all_goals (rw [hp0, hp1, hp2, hp3])
  · -- a < b < c < d
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (a + d = b + c) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(a:Int)-c = 2*d-b) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*b-c) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*c-b) by omega),
        bInt_iff (show (2*(d:Int)-a = 2*b-c) ↔ a + 2 * b = c + 2 * d by omega),
        bInt_neg (show ¬ (2*(d:Int)-a = 2*c-b) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega)]
    omega
  · -- a < c < b < d
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (a + d = c + b) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(a:Int)-c = 2*d-b) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*c-b) by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*b-c) by omega),
        bInt_neg (show ¬ (2*(d:Int)-a = 2*c-b) by omega),
        bInt_iff (show (2*(d:Int)-a = 2*b-c) ↔ a + 2 * b = c + 2 * d by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega)]
    omega
  · -- a < c < d < b
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (a + b = c + d) ↔ a + b = c + d by rfl),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(a:Int)-d = 2*c-b) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2*(a:Int)-d = 2*b-c) by omega),
        bInt_neg (show ¬ (2*(d:Int)-a = 2*c-b) by omega),
        bInt_iff (show (2*(d:Int)-a = 2*b-c) ↔ a + 2 * b = c + 2 * d by omega)]
    -- Note `d - c = 2 * (b - a)` is also false since `d - c < b - a`!
    rw [bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega)]
    omega
  · -- c < a < b < d
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (c + d = a + b) ↔ a + b = c + d by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*b-d) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(c:Int)-b = 2*a-d) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*d-a) by omega),
        bInt_neg (show ¬ (2*(b:Int)-c = 2*a-d) by omega),
        bInt_iff (show (2*(b:Int)-c = 2*d-a) ↔ a + 2 * b = c + 2 * d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*a-b) ↔ 2*(a:Int)-b = 2*c-d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*b-a) ↔ 2*(b:Int)-a = 2*c-d by omega),
        bInt_iff (show (2*(d:Int)-c = 2*a-b) ↔ 2*(a:Int)-b = 2*d-c by omega),
        bInt_iff (show (2*(d:Int)-c = 2*b-a) ↔ 2*(b:Int)-a = 2*d-c by omega)]
    rw [bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega)]
    omega
  · -- c < a < d < b
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (c + b = a + d) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(c:Int)-a = 2*b-d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*a-d) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*d-a) by omega),
        bInt_iff (show (2*(b:Int)-c = 2*a-d) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2*(b:Int)-c = 2*d-a) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega),
        bInt_iff (show (2*(c:Int)-d = 2*a-b) ↔ 2*(a:Int)-b = 2*c-d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*b-a) ↔ 2*(b:Int)-a = 2*c-d by omega),
        bInt_iff (show (2*(d:Int)-c = 2*a-b) ↔ 2*(a:Int)-b = 2*d-c by omega),
        bInt_iff (show (2*(d:Int)-c = 2*b-a) ↔ 2*(b:Int)-a = 2*d-c by omega)]
    omega
  · -- c < d < a < b
    unfold smm4 see4 shadowSum pairEE
    rw [bInt_iff (show (c + b = d + a) ↔ b - a = d - c by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_iff (show (2*(c:Int)-a = 2*d-b) ↔ b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (2*(c:Int)-a = 2*b-d) by omega),
        bInt_iff (show (2*(a:Int)-c = 2*d-b) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (2*(a:Int)-c = 2*b-d) ↔ d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*d-a) by omega),
        bInt_neg (show ¬ (2*(c:Int)-b = 2*a-d) by omega),
        bInt_neg (show ¬ (2*(b:Int)-c = 2*d-a) by omega),
        bInt_iff (show (2*(b:Int)-c = 2*a-d) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega),
        bInt_iff (show (2*(c:Int)-d = 2*a-b) ↔ 2*(a:Int)-b = 2*c-d by omega),
        bInt_iff (show (2*(c:Int)-d = 2*b-a) ↔ 2*(b:Int)-a = 2*c-d by omega),
        bInt_iff (show (2*(d:Int)-c = 2*a-b) ↔ 2*(a:Int)-b = 2*d-c by omega),
        bInt_iff (show (2*(d:Int)-c = 2*b-a) ↔ 2*(b:Int)-a = 2*d-c by omega)]
    omega

/-- Disjoint 4-set classification: `unionRow2 (.two a b) (.two c d)` is `.s4 p0 p1 p2 p3`
    in one of the 6 sorted orderings, and `has3AP = true ↔ crossCount a b c d ≥ 1`. -/
private theorem disjoint_union_cases10 {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    ∃ p0 p1 p2 p3,
      unionRow2 (.two a b) (.two c d) = .s4 p0 p1 p2 p3 ∧
      ((p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ b < c) ∨
       (p0 = a ∧ p1 = c ∧ p2 = b ∧ p3 = d ∧ a < c ∧ c < b ∧ b < d) ∨
       (p0 = a ∧ p1 = c ∧ p2 = d ∧ p3 = b ∧ a < c ∧ d < b) ∨
       (p0 = c ∧ p1 = a ∧ p2 = b ∧ p3 = d ∧ c < a ∧ b < d) ∨
       (p0 = c ∧ p1 = a ∧ p2 = d ∧ p3 = b ∧ c < a ∧ a < d ∧ d < b) ∨
       (p0 = c ∧ p1 = d ∧ p2 = a ∧ p3 = b ∧ d < a)) ∧
      ((Supp4.s4 p0 p1 p2 p3).has3AP = true ↔ 1 ≤ crossCount a b c d) := by
  have hcc_iff : ∀ p0 p1 p2 p3,
      ((p0 = a ∧ p1 = b ∧ p2 = c ∧ p3 = d ∧ b < c) ∨
       (p0 = a ∧ p1 = c ∧ p2 = b ∧ p3 = d ∧ a < c ∧ c < b ∧ b < d) ∨
       (p0 = a ∧ p1 = c ∧ p2 = d ∧ p3 = b ∧ a < c ∧ d < b) ∨
       (p0 = c ∧ p1 = a ∧ p2 = b ∧ p3 = d ∧ c < a ∧ b < d) ∨
       (p0 = c ∧ p1 = a ∧ p2 = d ∧ p3 = b ∧ c < a ∧ a < d ∧ d < b) ∨
       (p0 = c ∧ p1 = d ∧ p2 = a ∧ p3 = b ∧ d < a)) →
      ((Supp4.s4 p0 p1 p2 p3).has3AP = true ↔ 1 ≤ crossCount a b c d) := by
    intro p0 p1 p2 p3 hor
    unfold Supp4.has3AP crossCount
    rcases hor with ⟨hp0, hp1, hp2, hp3, h1⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ |
                    ⟨hp0, hp1, hp2, hp3, h1, h2⟩ | ⟨hp0, hp1, hp2, hp3, h1, h2⟩ |
                    ⟨hp0, hp1, hp2, hp3, h1, h2, h3⟩ | ⟨hp0, hp1, hp2, hp3, h1⟩
    all_goals
      rw [hp0, hp1, hp2, hp3]
      simp only [Bool.or_eq_true, beq_iff_eq]
      have hge : ∀ P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 : Prop,
          [Decidable P1] → [Decidable P2] → [Decidable P3] → [Decidable P4] →
          [Decidable P5] → [Decidable P6] → [Decidable P7] → [Decidable P8] →
          [Decidable P9] → [Decidable P10] → [Decidable P11] → [Decidable P12] →
          (1 ≤ bInt P1 + bInt P2 + bInt P3 + bInt P4 + bInt P5 + bInt P6 +
               bInt P7 + bInt P8 + bInt P9 + bInt P10 + bInt P11 + bInt P12 ↔
           P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ P8 ∨ P9 ∨ P10 ∨ P11 ∨ P12) := by
        intro P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 _ _ _ _ _ _ _ _ _ _ _ _
        have h1 := bInt_nonneg P1; have h2 := bInt_nonneg P2; have h3 := bInt_nonneg P3
        have h4 := bInt_nonneg P4; have h5 := bInt_nonneg P5; have h6 := bInt_nonneg P6
        have h7 := bInt_nonneg P7; have h8 := bInt_nonneg P8; have h9 := bInt_nonneg P9
        have h10 := bInt_nonneg P10; have h11 := bInt_nonneg P11; have h12 := bInt_nonneg P12
        constructor
        · intro hs
          by_cases p1 : P1; · exact Or.inl p1
          by_cases p2 : P2; · exact Or.inr (Or.inl p2)
          by_cases p3 : P3; · exact Or.inr (Or.inr (Or.inl p3))
          by_cases p4 : P4; · exact Or.inr (Or.inr (Or.inr (Or.inl p4)))
          by_cases p5 : P5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p5))))
          by_cases p6 : P6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p6)))))
          by_cases p7 : P7; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p7))))))
          by_cases p8 : P8; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p8)))))))
          by_cases p9 : P9; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p9))))))))
          by_cases p10 : P10; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p10)))))))))
          by_cases p11 : P11; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p11))))))))))
          by_cases p12 : P12; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p12))))))))))
          rw [bInt_neg p1, bInt_neg p2, bInt_neg p3, bInt_neg p4, bInt_neg p5, bInt_neg p6,
              bInt_neg p7, bInt_neg p8, bInt_neg p9, bInt_neg p10, bInt_neg p11, bInt_neg p12] at hs
          omega
        · rintro (p|p|p|p|p|p|p|p|p|p|p|p) <;> (rw [bInt_pos p]; omega)
      rw [hge]; omega
  by_cases h1 : c < a
  · by_cases h2 : d < a
    · refine ⟨c, d, a, b, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h2⟩)))),
              hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, h2⟩)))))⟩
      dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      dsimp only
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    · by_cases h3 : d < b
      · refine ⟨c, a, d, b, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega, h3⟩)))),
                hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega, h3⟩)))))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · refine ⟨c, a, b, d, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega⟩))),
                hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, h1, by omega⟩))))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  · by_cases h2 : c < b
    · by_cases h3 : d < b
      · refine ⟨a, c, d, b, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h3⟩)),
                hcc_iff _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h3⟩)))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      · refine ⟨a, c, b, d, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h2, by omega⟩),
                hcc_iff _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, h2, by omega⟩))⟩
        dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        dsimp only
        repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
    · refine ⟨a, b, c, d, ?_, Or.inl ⟨rfl, rfl, rfl, rfl, by omega⟩,
              hcc_iff _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl, by omega⟩)⟩
      dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
      dsimp only
      repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])


/-! ## Section 2. The Explicit Moment Vector `muLin10` (`D = 60000`, Density `1/10`) -/

def muLin10 : Supp4 → Int
  | .s0 => 60000
  | .s1 _ => 6000
  | .s2 _ _ => 600
  | .s3 a b c => if a + c == 2 * b then 0 else 60
  | .s4 a b c d =>
      if (a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c) then 0
      else 6 + 2 * smm4 a b c d + see4 a b c d

theorem muLin10_nonneg (S : Supp4) : 0 ≤ muLin10 S := by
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

theorem muLin10_ap_zero (S : Supp4) (h : S.has3AP = true) : muLin10 S = 0 := by
  cases S with
  | s0 | s1 _ | s2 _ _ => simp [Supp4.has3AP] at h
  | s3 a b c => simp [Supp4.has3AP] at h; simp [muLin10, h]
  | s4 a b c d => simp [Supp4.has3AP] at h; simp [muLin10, h]

theorem muLin10_sumObj (N : Nat) : 10 * sumObj N muLin10 = (N : Int) * 60000 := by
  unfold sumObj
  have hc : ∀ i, i < N → muLin10 (.s1 i) = 6000 := fun _ _ => rfl
  rw [sumRange_congr hc, sumRange_const]
  omega

/-! ## Section 3. Physical-Space Sum-of-Squares Kernel `quadSOS10` -/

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

/-! ## Section 4. Exact Closed-Form Evaluation of `qMat10 N I J` -/

def qPair10 (a b c d : Nat) : Int :=
  6 + 54 * ovCount a b c d - 6 * crossCount a b c d + shadowSum a b c d

theorem qMat10_empty_right {N : Nat} {I : Row2} (_ : I.valid N) :
    qMat10 N I .empty = muLin10 (unionRow2 I .empty) := by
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
  cases I <;> simp [w0_10, unionRow2, Supp4.ofRow2, muLin10]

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
    qMat10 N (.one i) (.one j) = muLin10 (unionRow2 (.one i) (.one j)) := by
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
  unfold qMat10; rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0_10, unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases hlt : j < i
  · rw [ite_eq_left hlt, bInt_neg (by omega)]; rfl
  · by_cases heq : j = i
    · subst heq; rw [ite_eq_right hlt, ite_eq_left rfl, bInt_pos rfl]; rfl
    · rw [ite_eq_right hlt, ite_eq_right heq, bInt_neg (by omega)]; rfl

theorem qMat10_one_two {N i a b : Nat} (hi : i < N) (hab : a < b) (hb : b < N) :
    qMat10 N (.one i) (.two a b) = muLin10 (unionRow2 (.one i) (.two a b)) := by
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
  unfold qMat10; rw [h1a, h1b, hom, hg, hog, hw]
  simp only [w0_10]
  have hI : Row2.valid N (.one i) := hi
  have hJ : Row2.valid N (.two a b) := ⟨hab, hb⟩
  rw [unionRow2_symm hI hJ]
  simp only [unionRow2, Supp4.ofRow2, Supp4.insert]
  by_cases h1 : i < a
  · simp only [ite_eq_left h1, muLin10]
    rw [bInt_neg (show ¬ ((i : Int) = a) by omega), bInt_neg (show ¬ ((i : Int) = b) by omega),
        bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega), bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
    by_cases hap : i + b = 2 * a
    · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
    · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl
  · by_cases h2 : i = a
    · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]
      rw [bInt_pos rfl, bInt_neg (show ¬ ((i : Int) = b) by omega),
          bInt_neg (show ¬ ((i : Int) + b = 2 * i) by omega),
          bInt_neg (show ¬ ((i : Int) = 2 * i - b) by omega),
          bInt_neg (show ¬ ((i : Int) = 2 * b - i) by omega)]; rfl
    · by_cases h3 : i < b
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, muLin10]
        rw [bInt_neg (show ¬ ((i : Int) = a) by omega), bInt_neg (show ¬ ((i : Int) = b) by omega),
            bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega), bInt_neg (show ¬ ((i : Int) = 2 * b - a) by omega)]
        by_cases hap : a + b = 2 * i
        · rw [beq_iff_eq.mpr hap, bInt_pos (by omega)]; rfl
        · rw [beq_false_of_ne hap, bInt_neg (by omega)]; rfl
      · by_cases h4 : i = b
        · subst h4; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
          rw [bInt_neg (show ¬ ((i : Int) = a) by omega), bInt_pos rfl,
              bInt_neg (show ¬ ((a : Int) + i = 2 * i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * a - i) by omega),
              bInt_neg (show ¬ ((i : Int) = 2 * i - a) by omega)]; rfl
        · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, muLin10]
          rw [bInt_neg (show ¬ ((i : Int) = a) by omega), bInt_neg (show ¬ ((i : Int) = b) by omega),
              bInt_neg (show ¬ ((a : Int) + b = 2 * i) by omega), bInt_neg (show ¬ ((i : Int) = 2 * a - b) by omega)]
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
        sumRange_bInt_shift_eq10 N ia ic (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ia id (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib ic (by omega) (by omega),
        sumRange_bInt_shift_eq10 N ib id (by omega) (by omega),
        sumRange_bInt_shift_half10 N ia (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half10 N ib (ic + id) (by omega) (by omega),
        sumRange_bInt_shift_half10 N ic (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_half10 N id (ia + ib) (by omega) (by omega),
        sumRange_bInt_shift_even10 N (ia + ib) (ic + id) (by omega) (by omega)]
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
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add 6 p1 p2, Int.mul_add 6 q1 q2]
      repeat (first | rw [Int.add_mul] | rw [Int.mul_add])
      have h6 : ∀ x y : Int, (6 * x) * (6 * y) = 36 * (x * y) := by
        intro x y; rw [Int.mul_assoc, Int.mul_comm x (6 * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]; rfl
      have h6r : ∀ x y : Int, (6 * x) * y = 6 * (x * y) := fun x y => Int.mul_assoc 6 x y
      have h6l : ∀ x y : Int, x * (6 * y) = 6 * (y * x) := by intro x y; rw [Int.mul_comm x, Int.mul_assoc]
      rw [h6, h6, h6, h6, h6r, h6r, h6r, h6r, h6l, h6l, h6l, h6l]; omega
    rw [sumRange_congr hc,
        sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
        sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn, sumRange_sub_fn,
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
        sumRange_bInt_shift_eq10 N id (2 * ib - ia) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N (2 * ia - ib) (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N (2 * ia - ib) (2 * id - ic) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N (2 * ib - ia) (2 * ic - id) (by omega) (by omega),
        sumRange_bInt_shift_eq10 N (2 * ib - ia) (2 * id - ic) (by omega) (by omega)]
    unfold pairEE; omega
  have hom : sumRange (2 * N) (fun s => wOddM s (.two a b) * wOddM s (.two c d)) =
      bInt (a + b = c + d ∧ (a + b) % 2 = 1) := by
    by_cases hodd : (a + b) % 2 = 1
    · have hc : ∀ s, s < 2 * N →
          wOddM s (.two a b) * wOddM s (.two c d) = bInt (s = a + b) * bInt (a + b = c + d) := by
        intro s _; dsimp only [wOddM, bInt]
        by_cases hs : s = a + b
        · subst hs
          by_cases he : a + b = c + d
          · rw [ite_eq_left ⟨hodd, rfl⟩, ite_eq_left ⟨hodd, he.symm⟩, ite_eq_left rfl, ite_eq_left he]
          · have hne : ¬ (c + d = a + b) := fun h => he h.symm
            rw [ite_eq_left ⟨hodd, rfl⟩, ite_eq_right (fun h => hne h.2), ite_eq_left rfl, ite_eq_right he]
        · have hne : ¬ (a + b = s) := fun h => hs h.symm
          simp [hs, hne]
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq (2 * N) (a + b) (by omega), Int.one_mul]
      exact bInt_iff (by simp [hodd])
    · have hc : ∀ s, s < 2 * N → wOddM s (.two a b) * wOddM s (.two c d) = 0 := by
        intro s _; unfold wOddM
        by_cases h : s % 2 = 1 ∧ a + b = s
        · omega
        · simp [h]
      rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
          bInt_neg (show ¬ (a + b = c + d ∧ (a + b) % 2 = 1) by simp [hodd])]
  have hgap : sumRange N (fun k => wGap k (.two a b) * wGap k (.two c d))
      + sumRange N (fun k => wOddGap k (.two a b) * wOddGap k (.two c d)) =
      2 * bInt (b - a = d - c) + bInt (b - a = 2 * (d - c)) + bInt (d - c = 2 * (b - a)) := by
    let g1 := b - a; let g2 := d - c
    have hg1 : 0 < g1 ∧ g1 < N := by omega
    have hg2 : 0 < g2 ∧ g2 < N := by omega
    have hwg : ∀ k, k < N →
        wGap k (.two a b) * wGap k (.two c d) =
        bInt (k = g1 ∧ k = g2) + bInt (k = g1 ∧ 2 * k = g2) +
        bInt (2 * k = g1 ∧ k = g2) + bInt (2 * k = g1 ∧ 2 * k = g2) := by
      intro k _; unfold wGap bInt
      change (if 0 < k ∧ (g1 = k ∨ g1 = 2 * k) then (1 : Int) else 0) *
             (if 0 < k ∧ (g2 = k ∨ g2 = 2 * k) then (1 : Int) else 0) = _
      split <;> split <;> split <;> split <;> split <;> split <;> omega
    rw [sumRange_congr hwg, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn]
    have s1 : sumRange N (fun k => bInt (k = g1 ∧ k = g2)) = bInt (g1 = g2) := by
      have hc : ∀ k, k < N → bInt (k = g1 ∧ k = g2) = bInt (k = g1) * bInt (g1 = g2) := by
        intro k _; unfold bInt; by_cases h : k = g1 <;> by_cases h2 : g1 = g2 <;> simp_all
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g1 hg1.2, Int.one_mul]
    have s2 : sumRange N (fun k => bInt (k = g1 ∧ 2 * k = g2)) = bInt (g2 = 2 * g1) := by
      have hc : ∀ k, k < N → bInt (k = g1 ∧ 2 * k = g2) = bInt (k = g1) * bInt (g2 = 2 * g1) := by
        intro k _; unfold bInt
        by_cases h : k = g1
        · subst h; by_cases h2 : g2 = 2 * g1 <;> simp_all [eq_comm]
        · simp [h]
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g1 hg1.2, Int.one_mul]
    have s3 : sumRange N (fun k => bInt (2 * k = g1 ∧ k = g2)) = bInt (g1 = 2 * g2) := by
      have hc : ∀ k, k < N → bInt (2 * k = g1 ∧ k = g2) = bInt (k = g2) * bInt (g1 = 2 * g2) := by
        intro k _; unfold bInt
        by_cases h : k = g2
        · subst h; by_cases h2 : g1 = 2 * g2 <;> simp_all [eq_comm]
        · simp [h]
      rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g2 hg2.2, Int.one_mul]
    have s4 : sumRange N (fun k => bInt (2 * k = g1 ∧ 2 * k = g2)) =
        bInt (g1 = g2 ∧ g1 % 2 = 0) := by
      by_cases hev : g1 % 2 = 0
      · have hc : ∀ k, k < N → bInt (2 * k = g1 ∧ 2 * k = g2) = bInt (k = g1 / 2) * bInt (g1 = g2) := by
          intro k _; unfold bInt
          by_cases h : k = g1 / 2
          · by_cases h2 : g1 = g2 <;> (split <;> omega)
          · split <;> omega
        rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N (g1 / 2) (by omega), Int.one_mul]
        exact bInt_iff (by simp [hev])
      · have hc : ∀ k, k < N → bInt (2 * k = g1 ∧ 2 * k = g2) = 0 := by
          intro k _; unfold bInt; split <;> omega
        rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
            bInt_neg (show ¬ (g1 = g2 ∧ g1 % 2 = 0) by simp [hev])]
    have s5 : sumRange N (fun k => wOddGap k (.two a b) * wOddGap k (.two c d)) =
        bInt (g1 = g2 ∧ g1 % 2 = 1) := by
      by_cases hodd : g1 % 2 = 1
      · have hc : ∀ k, k < N →
            wOddGap k (.two a b) * wOddGap k (.two c d) = bInt (k = g1) * bInt (g1 = g2) := by
          intro k _; unfold wOddGap bInt
          change (if k % 2 = 1 ∧ g1 = k then (1 : Int) else 0) *
                 (if k % 2 = 1 ∧ g2 = k then (1 : Int) else 0) = _
          split <;> split <;> split <;> split <;> omega
        rw [sumRange_congr hc, sumRange_mul_right, sumRange_ite_eq N g1 hg1.2, Int.one_mul]
        exact bInt_iff (by simp [hodd])
      · have hc : ∀ k, k < N → wOddGap k (.two a b) * wOddGap k (.two c d) = 0 := by
          intro k _; unfold wOddGap
          change (if k % 2 = 1 ∧ g1 = k then (1 : Int) else 0) *
                 (if k % 2 = 1 ∧ g2 = k then (1 : Int) else 0) = 0
          split <;> omega
        rw [sumRange_congr hc, sumRange_eq_zero (fun _ _ => rfl),
            bInt_neg (show ¬ (g1 = g2 ∧ g1 % 2 = 1) by simp [hodd])]
    rw [s1, s2, s3, s4, s5]
    unfold bInt
    by_cases h12 : g1 = g2 <;> by_cases hp : g1 % 2 = 0 <;> simp [h12, hp] <;> omega
  have hw : sumRange (3 * N) (fun z => wW z (.two a b) * wW z (.two c d)) =
      bInt (2 * a + b = 2 * c + d) + bInt (2 * a + b = c + 2 * d) +
      bInt (a + 2 * b = 2 * c + d) + bInt (a + 2 * b = c + 2 * d) := by
    have hc : ∀ z, z < 3 * N →
        wW z (.two a b) * wW z (.two c d) =
        bInt ((z : Int) = (2 * a + b : Nat)) * bInt ((z : Int) = (2 * c + d : Nat)) +
        bInt ((z : Int) = (2 * a + b : Nat)) * bInt ((z : Int) = (c + 2 * d : Nat)) +
        bInt ((z : Int) = (a + 2 * b : Nat)) * bInt ((z : Int) = (2 * c + d : Nat)) +
        bInt ((z : Int) = (a + 2 * b : Nat)) * bInt ((z : Int) = (c + 2 * d : Nat)) := by
      intro z _; dsimp only [wW]
      have e1 : bInt (2 * a + b = z) = bInt ((z : Int) = (2 * a + b : Nat)) := bInt_iff (by omega)
      have e2 : bInt (a + 2 * b = z) = bInt ((z : Int) = (a + 2 * b : Nat)) := bInt_iff (by omega)
      have e3 : bInt (2 * c + d = z) = bInt ((z : Int) = (2 * c + d : Nat)) := bInt_iff (by omega)
      have e4 : bInt (c + 2 * d = z) = bInt ((z : Int) = (c + 2 * d : Nat)) := bInt_iff (by omega)
      rw [e1, e2, e3, e4]
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [sumRange_congr hc, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_bInt_pair_eq10 (3 * N) _ _ (by omega) (by omega),
        sumRange_bInt_pair_eq10 (3 * N) _ _ (by omega) (by omega),
        sumRange_bInt_pair_eq10 (3 * N) _ _ (by omega) (by omega),
        sumRange_bInt_pair_eq10 (3 * N) _ _ (by omega) (by omega)]
    rw [bInt_iff (show (((2 * a + b : Nat) : Int) = ((2 * c + d : Nat) : Int)) ↔ 2 * a + b = 2 * c + d by omega),
        bInt_iff (show (((2 * a + b : Nat) : Int) = ((c + 2 * d : Nat) : Int)) ↔ 2 * a + b = c + 2 * d by omega),
        bInt_iff (show (((a + 2 * b : Nat) : Int) = ((2 * c + d : Nat) : Int)) ↔ a + 2 * b = 2 * c + d by omega),
        bInt_iff (show (((a + 2 * b : Nat) : Int) = ((c + 2 * d : Nat) : Int)) ↔ a + 2 * b = c + 2 * d by omega)]
  unfold qMat10 qPair10 ovCount crossCount shadowSum
  rw [h1a, h1b, hom, hw]
  have hcast : ∀ x y : Nat, bInt ((x : Int) = (y : Int)) = bInt (x = y) := fun x y => bInt_iff (by omega)
  have hsym : ∀ x y : Int, bInt (x = y) = bInt (y = x) := fun x y => bInt_iff eq_comm
  have hsm : bInt (ia + ib = ic + id ∧ (ia + ib) % 2 = 0) + bInt (a + b = c + d ∧ (a + b) % 2 = 1) =
      bInt (a + b = c + d) := by
    unfold bInt
    by_cases h1 : a + b = c + d <;> by_cases h2 : (a + b) % 2 = 0
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left h1]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left ⟨h1, by omega⟩, ite_eq_left h1]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1]; rfl
  rw [hcast, hcast, hcast, hcast,
      bInt_iff (show (ic + id = 2 * ia) ↔ c + d = 2 * a by omega),
      bInt_iff (show (ic + id = 2 * ib) ↔ c + d = 2 * b by omega),
      bInt_iff (show (ia + ib = 2 * ic) ↔ a + b = 2 * c by omega),
      bInt_iff (show (ia + ib = 2 * id) ↔ a + b = 2 * d by omega),
      hsym ia (2 * ic - id), hsym ia (2 * id - ic),
      hsym ib (2 * ic - id), hsym ib (2 * id - ic),
      hsym ic (2 * ia - ib), hsym ic (2 * ib - ia),
      hsym id (2 * ia - ib), hsym id (2 * ib - ia)]
  simp only [w0_10]
  dsimp only [ia, ib, ic, id] at h1a h1b hsm ⊢
  omega

/-! ## Section 5. Exact 52-Point Rational Residual Support & `416 ≤ 478` Row-Sum Bound -/

def rPair10 (a b c d : Nat) : Int :=
  muLin10 (unionRow2 (.two a b) (.two c d)) - qPair10 a b c d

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
  dsimp only [muLin10, qPair10, ovCount, crossCount, shadowSum, pairEE]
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

/-- Compact specification of a rational line-intersection point `((numC/denC), (numD/denD))`
    in affine coordinates of `(a, b)` together with its exact residual weight `w`. -/
structure PtSpec where
  denC : Int
  numC : Int
  denD : Int
  numD : Int
  w    : Int

def ptSpecsList : List PtSpec := [
  ⟨1, -1, 1, 0, 50⟩,  -- 0: (-1, 0), |r|=50
  ⟨1, -1, 1, 1, 50⟩,  -- 1: (-1, 1), |r|=50
  ⟨1, 0, 2, 1, 50⟩,  -- 2: (0, 1/2), |r|=50
  ⟨1, 0, 1, 2, 50⟩,  -- 3: (0, 2), |r|=50
  ⟨2, 1, 1, 1, 50⟩,  -- 4: (1/2, 1), |r|=50
  ⟨1, 1, 1, 2, 50⟩,  -- 5: (1, 2), |r|=50
  ⟨1, -2, 1, 0, 2⟩,  -- 6: (-2, 0), |r|=2
  ⟨2, -1, 1, 0, 2⟩,  -- 7: (-1/2, 0), |r|=2
  ⟨1, 1, 2, 3, 2⟩,  -- 8: (1, 3/2), |r|=2
  ⟨1, 1, 1, 3, 2⟩,  -- 9: (1, 3), |r|=2
  ⟨1, -4, 1, -2, 1⟩,  -- 10: (-4, -2), |r|=1
  ⟨1, -4, 1, -1, 1⟩,  -- 11: (-4, -1), |r|=1
  ⟨1, -3, 1, -1, 5⟩,  -- 12: (-3, -1), |r|=5
  ⟨1, -3, 1, 2, 1⟩,  -- 13: (-3, 2), |r|=1
  ⟨1, -2, 1, -1, 4⟩,  -- 14: (-2, -1), |r|=4
  ⟨1, -2, 1, 2, 5⟩,  -- 15: (-2, 2), |r|=5
  ⟨2, -3, 1, -1, 1⟩,  -- 16: (-3/2, -1), |r|=1
  ⟨2, -3, 2, 1, 1⟩,  -- 17: (-3/2, 1/2), |r|=1
  ⟨1, -1, 2, -1, 5⟩,  -- 18: (-1, -1/2), |r|=5
  ⟨1, -1, 2, 1, 5⟩,  -- 19: (-1, 1/2), |r|=5
  ⟨1, -1, 2, 3, 1⟩,  -- 20: (-1, 3/2), |r|=1
  ⟨1, -1, 1, 2, 4⟩,  -- 21: (-1, 2), |r|=4
  ⟨1, -1, 1, 3, 5⟩,  -- 22: (-1, 3), |r|=5
  ⟨1, -1, 1, 4, 1⟩,  -- 23: (-1, 4), |r|=1
  ⟨3, -2, 3, -1, 1⟩,  -- 24: (-2/3, -1/3), |r|=1
  ⟨3, -2, 3, 2, 1⟩,  -- 25: (-2/3, 2/3), |r|=1
  ⟨2, -1, 2, 1, 4⟩,  -- 26: (-1/2, 1/2), |r|=4
  ⟨2, -1, 1, 2, 1⟩,  -- 27: (-1/2, 2), |r|=1
  ⟨3, -1, 3, 1, 5⟩,  -- 28: (-1/3, 1/3), |r|=5
  ⟨4, -1, 4, 1, 1⟩,  -- 29: (-1/4, 1/4), |r|=1
  ⟨4, -1, 2, 1, 1⟩,  -- 30: (-1/4, 1/2), |r|=1
  ⟨5, 1, 5, 2, 1⟩,  -- 31: (1/5, 2/5), |r|=1
  ⟨5, 1, 5, 3, 1⟩,  -- 32: (1/5, 3/5), |r|=1
  ⟨4, 1, 2, 1, 5⟩,  -- 33: (1/4, 1/2), |r|=5
  ⟨3, 1, 3, 2, 4⟩,  -- 34: (1/3, 2/3), |r|=4
  ⟨3, 1, 3, 5, 1⟩,  -- 35: (1/3, 5/3), |r|=1
  ⟨5, 2, 5, 4, 1⟩,  -- 36: (2/5, 4/5), |r|=1
  ⟨2, 1, 4, 3, 5⟩,  -- 37: (1/2, 3/4), |r|=5
  ⟨2, 1, 4, 5, 1⟩,  -- 38: (1/2, 5/4), |r|=1
  ⟨2, 1, 2, 3, 4⟩,  -- 39: (1/2, 3/2), |r|=4
  ⟨2, 1, 1, 2, 5⟩,  -- 40: (1/2, 2), |r|=5
  ⟨2, 1, 2, 5, 1⟩,  -- 41: (1/2, 5/2), |r|=1
  ⟨5, 3, 5, 4, 1⟩,  -- 42: (3/5, 4/5), |r|=1
  ⟨3, 2, 3, 4, 5⟩,  -- 43: (2/3, 4/3), |r|=5
  ⟨4, 3, 4, 5, 1⟩,  -- 44: (3/4, 5/4), |r|=1
  ⟨3, 4, 3, 5, 1⟩,  -- 45: (4/3, 5/3), |r|=1
  ⟨2, 3, 1, 2, 5⟩,  -- 46: (3/2, 2), |r|=5
  ⟨1, 2, 2, 5, 1⟩,  -- 47: (2, 5/2), |r|=1
  ⟨1, 2, 1, 3, 4⟩,  -- 48: (2, 3), |r|=4
  ⟨1, 2, 1, 4, 5⟩,  -- 49: (2, 4), |r|=5
  ⟨1, 2, 1, 5, 1⟩,  -- 50: (2, 5), |r|=1
  ⟨1, 3, 1, 5, 1⟩  -- 51: (3, 5), |r|=1
]

def ptSpec (k : Nat) : PtSpec := ptSpecsList.getD k ⟨1, 0, 1, 1, 0⟩

def ptPred (k a b c d : Nat) : Prop :=
  let s := ptSpec k
  s.denC * (c : Int) = (s.denC - s.numC) * (a : Int) + s.numC * (b : Int) ∧
  s.denD * (d : Int) = (s.denD - s.numD) * (a : Int) + s.numD * (b : Int)

instance (k a b c d : Nat) : Decidable (ptPred k a b c d) := by
  unfold ptPred; infer_instance

def ptWeight (k : Nat) : Int := (ptSpec k).w

theorem ptSpec_props (k : Nat) : 0 < (ptSpec k).denC ∧ 0 < (ptSpec k).denD ∧ 0 ≤ (ptSpec k).w := by
  have h52 : ∀ j : Fin 52, 0 < (ptSpec j.val).denC ∧ 0 < (ptSpec j.val).denD ∧ 0 ≤ (ptSpec j.val).w := by decide
  by_cases hk : k < 52
  · exact h52 ⟨k, hk⟩
  · have hget : ptSpec k = ⟨1, 0, 1, 1, 0⟩ := by
      unfold ptSpec; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [ptSpecsList]; omega)]; rfl
    rw [hget]; decide

theorem ptWeight_nonneg (k : Nat) : 0 ≤ ptWeight k := (ptSpec_props k).2.2

theorem sumRange_ptWeight_eq : sumRange 52 ptWeight = 416 := by decide

def rBound10 (a b c d : Nat) : Int :=
  sumRange 52 (fun k => ptWeight k * bInt (ptPred k a b c d))

theorem rBound10_nonneg (a b c d : Nat) : 0 ≤ rBound10 a b c d :=
  sumRange_nonneg (fun k _ => Int.mul_nonneg (ptWeight_nonneg k) (bInt_nonneg _))

theorem rBound10_ge_of_pt {k a b c d : Nat} (hk : k < 52) (hp : ptPred k a b c d) :
    ptWeight k ≤ rBound10 a b c d := by
  unfold rBound10
  have hle : sumRange 52 (fun j => if j = k then ptWeight k else 0) ≤
             sumRange 52 (fun j => ptWeight j * bInt (ptPred j a b c d)) := by
    apply sumRange_le; intro j _
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, bInt_pos hp, Int.mul_one]; omega
    · rw [ite_eq_right hjk]; exact Int.mul_nonneg (ptWeight_nonneg j) (bInt_nonneg _)
  rw [sumRange_single hk] at hle; exact hle

/-- Zero-casework uniqueness: every `ptPred k` fixes `(c, d)` uniquely since `denC > 0` and `denD > 0`. -/
theorem ptPred_unique {a b : Nat} {k : Nat}
    {c₁ d₁ c₂ d₂ : Nat} (h1 : ptPred k a b c₁ d₁) (h2 : ptPred k a b c₂ d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hpos := ptSpec_props k
  rcases h1 with ⟨hc1, hd1⟩
  rcases h2 with ⟨hc2, hd2⟩
  have heqC : (ptSpec k).denC * (c₁ : Int) = (ptSpec k).denC * (c₂ : Int) := by omega
  have heqD : (ptSpec k).denD * (d₁ : Int) = (ptSpec k).denD * (d₂ : Int) := by omega
  have hnzC : (ptSpec k).denC ≠ 0 := by omega
  have hnzD : (ptSpec k).denD ≠ 0 := by omega
  have hc : (c₁ : Int) = (c₂ : Int) := Int.eq_of_mul_eq_mul_left hnzC heqC
  have hd : (d₁ : Int) = (d₂ : Int) := Int.eq_of_mul_eq_mul_left hnzD heqD
  omega

private theorem ovap_pt_bound {a b c d : Nat} (_hab : a < b) (_hcd : c < d)
    {k : Nat} (hk : k < 6) (hp : ptPred k a b c d)
    (hov1 : ovCount a b c d = 1) (hmu0 : muLin10 (unionRow2 (.two a b) (.two c d)) = 0) :
    (Int.natAbs (rPair10 a b c d) : Int) ≤ 50 := by
  unfold rPair10 qPair10; rw [hmu0, hov1]
  match k with
  | 0 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) := hp
    dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_pos (show b - a = d - c by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 1 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_pos (show c + d = 2 * a by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_pos (show 2 * a + b = c + 2 * d by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 2 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_pos (show a + b = 2 * d by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_pos (show 2 * a + b = c + 2 * d by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 3 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_pos (show c + d = 2 * b by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_pos (show a + 2 * b = 2 * c + d by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 4 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_pos (show a + b = 2 * c by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_pos (show a + 2 * b = 2 * c + d by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 5 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_pos (show b - a = d - c by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | _ + 6 => omega

private theorem ovsh_pt_bound {a b c d : Nat} (_hab : a < b) (_hcd : c < d)
    {k : Nat} (hk : 6 ≤ k ∧ k < 10) (hp : ptPred k a b c d) :
    shadowSum a b c d ≤ 2 := by
  match k with
  | 6 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) := hp
    dsimp only [shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    omega
  | 7 =>
    have hp' : (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) := hp
    dsimp only [shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    omega
  | 8 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    dsimp only [shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    omega
  | 9 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    dsimp only [shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    omega
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 10 => omega

private theorem disj_pt_bound_lo {a b c d : Nat} (_hab : a < b) (_hcd : c < d)
    {k : Nat} (hk : 10 ≤ k ∧ k < 31) (hp : ptPred k a b c d) :
    (Int.natAbs (-(6 - 6 * crossCount a b c d + shadowSum a b c d)) : Int) ≤ ptWeight k := by
  match k with
  | 10 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -4) * (a : Int) + (-4 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) := hp
    have hw : ptWeight 10 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_pos (show 2 * (d : Int) - c = a by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 11 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -4) * (a : Int) + (-4 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) := hp
    have hw : ptWeight 11 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_pos (show 2 * (a : Int) - b = d by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 12 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) := hp
    have hw : ptWeight 12 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_pos (show 2 * (a : Int) - b = d by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 13 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 13 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_pos (show 2 * a + b = c + 2 * d by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 14 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) := hp
    have hw : ptWeight 14 = 4 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_pos (show 2 * (a : Int) - b = d by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_pos (show 2 * (d : Int) - c = a by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_pos (show b - a = d - c by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 15 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 15 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_pos (show c + d = 2 * a by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_pos (show a + 2 * b = c + 2 * d by omega)]
    rw [abs_int_def]; split <;> omega
  | 16 =>
    have hp' : (2 : Int) * (c : Int) = (2 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) := hp
    have hw : ptWeight 16 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_pos (show 2 * (a : Int) - b = d by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 17 =>
    have hp' : (2 : Int) * (c : Int) = (2 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 17 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_pos (show a + b = 2 * d by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 18 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) := hp
    have hw : ptWeight 18 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_pos (show 2 * (d : Int) - c = a by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 19 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 19 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_pos (show a + b = 2 * d by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 20 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    have hw : ptWeight 20 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_pos (show a + 2 * b = c + 2 * d by omega)]
    rw [abs_int_def]; split <;> omega
  | 21 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 21 = 4 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_pos (show a + b = c + d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 22 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    have hw : ptWeight 22 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_pos (show c + d = 2 * b by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_pos (show 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 23 =>
    have hp' : (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 4) * (a : Int) + (4 : Int) * (b : Int) := hp
    have hw : ptWeight 23 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_pos (show 2 * (a : Int) - b = c by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_pos (show a + 2 * b = 2 * c + d by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 24 =>
    have hp' : (3 : Int) * (c : Int) = (3 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - -1) * (a : Int) + (-1 : Int) * (b : Int) := hp
    have hw : ptWeight 24 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_pos (show 2 * (d : Int) - c = a by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 25 =>
    have hp' : (3 : Int) * (c : Int) = (3 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 25 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_pos (show c + d = 2 * a by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 26 =>
    have hp' : (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 26 = 4 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_pos (show a + b = 2 * d by omega),
        bInt_pos (show c + d = 2 * a by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_pos (show b - a = d - c by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 27 =>
    have hp' : (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 27 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_pos (show 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 28 =>
    have hp' : (3 : Int) * (c : Int) = (3 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 28 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_pos (show c + d = 2 * a by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 29 =>
    have hp' : (4 : Int) * (c : Int) = (4 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 29 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_pos (show c + d = 2 * a by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 30 =>
    have hp' : (4 : Int) * (c : Int) = (4 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 30 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_pos (show a + b = 2 * d by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 31 => omega

private theorem disj_pt_bound_hi {a b c d : Nat} (_hab : a < b) (_hcd : c < d)
    {k : Nat} (hk : 31 ≤ k ∧ k < 52) (hp : ptPred k a b c d) :
    (Int.natAbs (-(6 - 6 * crossCount a b c d + shadowSum a b c d)) : Int) ≤ ptWeight k := by
  match k with
  | 31 =>
    have hp' : (5 : Int) * (c : Int) = (5 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 31 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_pos (show 2 * a + b = c + 2 * d by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 32 =>
    have hp' : (5 : Int) * (c : Int) = (5 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    have hw : ptWeight 32 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_pos (show 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 33 =>
    have hp' : (4 : Int) * (c : Int) = (4 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) := hp
    have hw : ptWeight 33 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_pos (show a + b = 2 * d by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_pos (show 2 * a + b = 2 * c + d by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 34 =>
    have hp' : (3 : Int) * (c : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 34 = 4 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_pos (show a + b = c + d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 35 =>
    have hp' : (3 : Int) * (c : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 35 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_pos (show c + d = 2 * b by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 36 =>
    have hp' : (5 : Int) * (c : Int) = (5 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 4) * (a : Int) + (4 : Int) * (b : Int) := hp
    have hw : ptWeight 36 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_pos (show a + 2 * b = c + 2 * d by omega)]
    rw [abs_int_def]; split <;> omega
  | 37 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    have hw : ptWeight 37 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_pos (show a + b = 2 * c by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_pos (show a + 2 * b = c + 2 * d by omega)]
    rw [abs_int_def]; split <;> omega
  | 38 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 38 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_pos (show a + b = 2 * c by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 39 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    have hw : ptWeight 39 = 4 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_pos (show a + b = 2 * c by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_pos (show c + d = 2 * b by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_pos (show b - a = d - c by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 40 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 40 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_pos (show a + b = 2 * c by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 41 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 41 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_pos (show a + b = 2 * c by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 42 =>
    have hp' : (5 : Int) * (c : Int) = (5 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 4) * (a : Int) + (4 : Int) * (b : Int) := hp
    have hw : ptWeight 42 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_pos (show 2 * (d : Int) - c = b by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_pos (show a + 2 * b = 2 * c + d by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 43 =>
    have hp' : (3 : Int) * (c : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 4) * (a : Int) + (4 : Int) * (b : Int) := hp
    have hw : ptWeight 43 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_pos (show c + d = 2 * b by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 44 =>
    have hp' : (4 : Int) * (c : Int) = (4 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 44 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_pos (show c + d = 2 * b by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 45 =>
    have hp' : (3 : Int) * (c : Int) = (3 - 4) * (a : Int) + (4 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 45 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_pos (show 2 * (c : Int) - d = b by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_pos (show 2 * (b : Int) - a = 2 * d - c by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 46 =>
    have hp' : (2 : Int) * (c : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) := hp
    have hw : ptWeight 46 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_pos (show 2 * (b : Int) - a = d by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_pos (show 2 * (c : Int) - d = b by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 47 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 47 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_pos (show 2 * (b : Int) - a = c by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_pos (show b - a = 2 * (d - c) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 48 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) := hp
    have hw : ptWeight 48 = 4 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_pos (show 2 * (b : Int) - a = c by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_pos (show 2 * (c : Int) - d = b by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_pos (show b - a = d - c by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 49 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 4) * (a : Int) + (4 : Int) * (b : Int) := hp
    have hw : ptWeight 49 = 5 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_pos (show 2 * (b : Int) - a = c by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_pos (show 2 * (c : Int) - d = a by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 50 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 50 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_pos (show 2 * (b : Int) - a = c by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = b) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_pos (show 2 * (a : Int) - b = 2 * c - d by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_neg (show ¬ (d - c = 2 * (b - a)) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 51 =>
    have hp' : (1 : Int) * (c : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 5) * (a : Int) + (5 : Int) * (b : Int) := hp
    have hw : ptWeight 51 = 1 := rfl
    rw [hw]; dsimp only [crossCount, shadowSum, pairEE]
    rw [bInt_neg (show ¬ (a + b = 2 * c) by omega),
        bInt_neg (show ¬ (a + b = 2 * d) by omega),
        bInt_neg (show ¬ (c + d = 2 * a) by omega),
        bInt_neg (show ¬ (c + d = 2 * b) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = c) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = d) by omega),
        bInt_neg (show ¬ (2 * (c : Int) - d = a) by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = a) by omega),
        bInt_pos (show 2 * (c : Int) - d = b by omega),
        bInt_neg (show ¬ (2 * (d : Int) - c = b) by omega),
        bInt_neg (show ¬ (a + b = c + d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (a : Int) - b = 2 * d - c) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * c - d) by omega),
        bInt_neg (show ¬ (2 * (b : Int) - a = 2 * d - c) by omega),
        bInt_neg (show ¬ (b - a = d - c) by omega),
        bInt_neg (show ¬ (b - a = 2 * (d - c)) by omega),
        bInt_pos (show d - c = 2 * (b - a) by omega),
        bInt_neg (show ¬ (2 * a + b = 2 * c + d) by omega),
        bInt_neg (show ¬ (2 * a + b = c + 2 * d) by omega),
        bInt_neg (show ¬ (a + 2 * b = 2 * c + d) by omega),
        bInt_neg (show ¬ (a + 2 * b = c + 2 * d) by omega)]
    rw [abs_int_def]; split <;> omega
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | _ + 52 => omega

private theorem disj_pt_bound {a b c d : Nat} (hab : a < b) (hcd : c < d)
    {k : Nat} (hk : 10 ≤ k ∧ k < 52) (hp : ptPred k a b c d) :
    (Int.natAbs (-(6 - 6 * crossCount a b c d + shadowSum a b c d)) : Int) ≤ ptWeight k := by
  by_cases hlt : k < 31
  · exact disj_pt_bound_lo hab hcd ⟨hk.1, hlt⟩ hp
  · exact disj_pt_bound_hi hab hcd ⟨by omega, hk.2⟩ hp

private theorem ov_sh_mem_pts {a b c d o s : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) (hcc0 : crossCount a b c d = 0)
    (ho : o < 4) (hs : s < 12) (h1 : ovLine o a b c d) (h2 : shLine s a b c d) :
    ∃ k, 6 ≤ k ∧ k < 10 ∧ ptPred k a b c d := by
  have hcc_zero : ∀ i, i < 12 → ¬ apLine i a b c d := by
    intro i hi hap
    have hge : 1 ≤ sumRange 12 (fun j => bInt (apLine j a b c d)) := by
      have hle : sumRange 12 (fun j => if j = i then (1 : Int) else 0) ≤
                 sumRange 12 (fun j => bInt (apLine j a b c d)) := by
        apply sumRange_le; intro j _
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl, bInt_pos hap]; omega
        · rw [ite_eq_right hji]; exact bInt_nonneg _
      rw [sumRange_single hi] at hle; exact hle
    rw [← crossCount_eq_sum] at hge; omega
  have nap0 := hcc_zero 0 (by omega); have nap1 := hcc_zero 1 (by omega)
  have nap2 := hcc_zero 2 (by omega); have nap3 := hcc_zero 3 (by omega)
  have nap4 := hcc_zero 4 (by omega); have nap5 := hcc_zero 5 (by omega)
  have nap6 := hcc_zero 6 (by omega); have nap7 := hcc_zero 7 (by omega)
  have nap8 := hcc_zero 8 (by omega); have nap9 := hcc_zero 9 (by omega)
  have nap10 := hcc_zero 10 (by omega); have nap11 := hcc_zero 11 (by omega)
  simp only [apLine] at nap0 nap1 nap2 nap3 nap4 nap5 nap6 nap7 nap8 nap9 nap10 nap11
  match o, s with
  | 0, 0 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 1 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 2 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 3 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 4 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 5 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 6 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 7 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 8 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 9 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 10 => simp only [ovLine, shLine] at h1 h2; omega
  | 0, 11 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 0 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 1 => simp only [ovLine, shLine] at h1 h2; exact ⟨7, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) by omega⟩
  | 1, 2 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 3 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 4 => simp only [ovLine, shLine] at h1 h2; exact ⟨6, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) by omega⟩
  | 1, 5 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 6 => simp only [ovLine, shLine] at h1 h2; exact ⟨7, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) by omega⟩
  | 1, 7 => simp only [ovLine, shLine] at h1 h2; exact ⟨6, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (a : Int) + (0 : Int) * (b : Int) by omega⟩
  | 1, 8 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 9 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 10 => simp only [ovLine, shLine] at h1 h2; omega
  | 1, 11 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 0 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 1 => simp only [ovLine, shLine] at h1 h2; exact ⟨9, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 2, 2 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 3 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 4 => simp only [ovLine, shLine] at h1 h2; exact ⟨8, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 2, 5 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 6 => simp only [ovLine, shLine] at h1 h2; exact ⟨8, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 2, 7 => simp only [ovLine, shLine] at h1 h2; exact ⟨9, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 2, 8 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 9 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 10 => simp only [ovLine, shLine] at h1 h2; omega
  | 2, 11 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 0 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 1 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 2 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 3 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 4 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 5 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 6 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 7 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 8 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 9 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 10 => simp only [ovLine, shLine] at h1 h2; omega
  | 3, 11 => simp only [ovLine, shLine] at h1 h2; omega
  | _ + 4, _ => omega
  | _, _ + 12 => omega

private theorem ap_ap_mem_pts {a b c d i j : Nat} (hab : a < b) (hcd : c < d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (hi : i < j) (hj : j < 12) (h1 : apLine i a b c d) (h2 : apLine j a b c d) :
    ∃ k, 10 ≤ k ∧ k < 52 ∧ ptPred k a b c d := by
  match i, j with
  | 0, 0 => omega
  | 0, 1 => simp only [apLine] at h1 h2; omega
  | 0, 2 => simp only [apLine] at h1 h2; omega
  | 0, 3 => simp only [apLine] at h1 h2; exact ⟨39, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 0, 4 => simp only [apLine] at h1 h2; omega
  | 0, 5 => simp only [apLine] at h1 h2; omega
  | 0, 6 => simp only [apLine] at h1 h2; omega
  | 0, 7 => simp only [apLine] at h1 h2; exact ⟨40, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 0, 8 => simp only [apLine] at h1 h2; omega
  | 0, 9 => simp only [apLine] at h1 h2; omega
  | 0, 10 => simp only [apLine] at h1 h2; omega
  | 0, 11 => simp only [apLine] at h1 h2; exact ⟨37, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 1, 0 => omega
  | 1, 1 => omega
  | 1, 2 => simp only [apLine] at h1 h2; exact ⟨26, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 3 => simp only [apLine] at h1 h2; omega
  | 1, 4 => simp only [apLine] at h1 h2; exact ⟨19, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 5 => simp only [apLine] at h1 h2; omega
  | 1, 6 => simp only [apLine] at h1 h2; omega
  | 1, 7 => simp only [apLine] at h1 h2; omega
  | 1, 8 => simp only [apLine] at h1 h2; exact ⟨33, by omega, by omega, show (4 : Int) * (c : Int) = (4 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 9 => simp only [apLine] at h1 h2; omega
  | 1, 10 => simp only [apLine] at h1 h2; omega
  | 1, 11 => simp only [apLine] at h1 h2; omega
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => omega
  | 2, 3 => simp only [apLine] at h1 h2; omega
  | 2, 4 => simp only [apLine] at h1 h2; omega
  | 2, 5 => simp only [apLine] at h1 h2; omega
  | 2, 6 => simp only [apLine] at h1 h2; omega
  | 2, 7 => simp only [apLine] at h1 h2; exact ⟨15, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 2, 8 => simp only [apLine] at h1 h2; omega
  | 2, 9 => simp only [apLine] at h1 h2; omega
  | 2, 10 => simp only [apLine] at h1 h2; omega
  | 2, 11 => simp only [apLine] at h1 h2; exact ⟨28, by omega, by omega, show (3 : Int) * (c : Int) = (3 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 3, 0 => omega
  | 3, 1 => omega
  | 3, 2 => omega
  | 3, 3 => omega
  | 3, 4 => simp only [apLine] at h1 h2; exact ⟨22, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 3, 5 => simp only [apLine] at h1 h2; omega
  | 3, 6 => simp only [apLine] at h1 h2; omega
  | 3, 7 => simp only [apLine] at h1 h2; omega
  | 3, 8 => simp only [apLine] at h1 h2; exact ⟨43, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 3, 9 => simp only [apLine] at h1 h2; omega
  | 3, 10 => simp only [apLine] at h1 h2; omega
  | 3, 11 => simp only [apLine] at h1 h2; omega
  | 4, 0 => omega
  | 4, 1 => omega
  | 4, 2 => omega
  | 4, 3 => omega
  | 4, 4 => omega
  | 4, 5 => simp only [apLine] at h1 h2; omega
  | 4, 6 => simp only [apLine] at h1 h2; omega
  | 4, 7 => simp only [apLine] at h1 h2; exact ⟨21, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 4, 8 => simp only [apLine] at h1 h2; omega
  | 4, 9 => simp only [apLine] at h1 h2; exact ⟨18, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 4, 10 => simp only [apLine] at h1 h2; omega
  | 4, 11 => simp only [apLine] at h1 h2; omega
  | 5, 0 => omega
  | 5, 1 => omega
  | 5, 2 => omega
  | 5, 3 => omega
  | 5, 4 => omega
  | 5, 5 => omega
  | 5, 6 => simp only [apLine] at h1 h2; omega
  | 5, 7 => simp only [apLine] at h1 h2; omega
  | 5, 8 => simp only [apLine] at h1 h2; exact ⟨49, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 5, 9 => simp only [apLine] at h1 h2; omega
  | 5, 10 => simp only [apLine] at h1 h2; exact ⟨48, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 5, 11 => simp only [apLine] at h1 h2; omega
  | 6, 0 => omega
  | 6, 1 => omega
  | 6, 2 => omega
  | 6, 3 => omega
  | 6, 4 => omega
  | 6, 5 => omega
  | 6, 6 => omega
  | 6, 7 => simp only [apLine] at h1 h2; omega
  | 6, 8 => simp only [apLine] at h1 h2; omega
  | 6, 9 => simp only [apLine] at h1 h2; exact ⟨14, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 6, 10 => simp only [apLine] at h1 h2; omega
  | 6, 11 => simp only [apLine] at h1 h2; exact ⟨12, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 7, 0 => omega
  | 7, 1 => omega
  | 7, 2 => omega
  | 7, 3 => omega
  | 7, 4 => omega
  | 7, 5 => omega
  | 7, 6 => omega
  | 7, 7 => omega
  | 7, 8 => simp only [apLine] at h1 h2; omega
  | 7, 9 => simp only [apLine] at h1 h2; omega
  | 7, 10 => simp only [apLine] at h1 h2; exact ⟨46, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 7, 11 => simp only [apLine] at h1 h2; omega
  | 8, 0 => omega
  | 8, 1 => omega
  | 8, 2 => omega
  | 8, 3 => omega
  | 8, 4 => omega
  | 8, 5 => omega
  | 8, 6 => omega
  | 8, 7 => omega
  | 8, 8 => omega
  | 8, 9 => simp only [apLine] at h1 h2; omega
  | 8, 10 => simp only [apLine] at h1 h2; omega
  | 8, 11 => simp only [apLine] at h1 h2; exact ⟨34, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 9, 0 => omega
  | 9, 1 => omega
  | 9, 2 => omega
  | 9, 3 => omega
  | 9, 4 => omega
  | 9, 5 => omega
  | 9, 6 => omega
  | 9, 7 => omega
  | 9, 8 => omega
  | 9, 9 => omega
  | 9, 10 => simp only [apLine] at h1 h2; omega
  | 9, 11 => simp only [apLine] at h1 h2; omega
  | 10, 0 => omega
  | 10, 1 => omega
  | 10, 2 => omega
  | 10, 3 => omega
  | 10, 4 => omega
  | 10, 5 => omega
  | 10, 6 => omega
  | 10, 7 => omega
  | 10, 8 => omega
  | 10, 9 => omega
  | 10, 10 => omega
  | 10, 11 => simp only [apLine] at h1 h2; omega
  | 11, 0 => omega
  | 11, 1 => omega
  | 11, 2 => omega
  | 11, 3 => omega
  | 11, 4 => omega
  | 11, 5 => omega
  | 11, 6 => omega
  | 11, 7 => omega
  | 11, 8 => omega
  | 11, 9 => omega
  | 11, 10 => omega
  | 11, 11 => omega
  | _ + 12, _ => omega
  | _, _ + 12 => omega

private theorem ap_sh_mem_pts {a b c d i s : Nat} (hab : a < b) (hcd : c < d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (hi : i < 12) (hs : s < 12) (h1 : apLine i a b c d) (h2 : shLine s a b c d) :
    ∃ k, 10 ≤ k ∧ k < 52 ∧ ptPred k a b c d := by
  match i, s with
  | 0, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨40, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 0, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨38, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 0, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨39, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 0, 6 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨41, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 0, 8 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 0, 11 => simp only [apLine, shLine] at h1 h2; exact ⟨37, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 1, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 1, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨30, by omega, by omega, show (4 : Int) * (c : Int) = (4 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 1, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 1, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨19, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨26, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 6 => simp only [apLine, shLine] at h1 h2; omega
  | 1, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨17, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 8 => simp only [apLine, shLine] at h1 h2; exact ⟨33, by omega, by omega, show (4 : Int) * (c : Int) = (4 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 1, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 1, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 1, 11 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨28, by omega, by omega, show (3 : Int) * (c : Int) = (3 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 2, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨25, by omega, by omega, show (3 : Int) * (c : Int) = (3 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 2, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨26, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 2, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨29, by omega, by omega, show (4 : Int) * (c : Int) = (4 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 2, 7 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 8 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 2, 11 => simp only [apLine, shLine] at h1 h2; exact ⟨15, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 3, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 3, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨35, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 3, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 3, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 3, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨43, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 3, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨39, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 3, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨44, by omega, by omega, show (4 : Int) * (c : Int) = (4 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 3, 7 => simp only [apLine, shLine] at h1 h2; omega
  | 3, 8 => simp only [apLine, shLine] at h1 h2; exact ⟨22, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 3, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 3, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 3, 11 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 0 => simp only [apLine, shLine] at h1 h2; exact ⟨21, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 4, 1 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨19, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 4, 5 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨18, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 4, 7 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 8 => simp only [apLine, shLine] at h1 h2; exact ⟨22, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 4, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 4, 10 => simp only [apLine, shLine] at h1 h2; exact ⟨23, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 4, 11 => simp only [apLine, shLine] at h1 h2; exact ⟨20, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 5, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨50, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 5, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 4 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨48, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 5, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨47, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 5, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨49, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 5, 8 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 5, 11 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 1 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨11, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -4) * (a : Int) + (-4 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 6, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨14, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 6, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨16, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 6, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨12, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 6, 8 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 6, 11 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 0 => simp only [apLine, shLine] at h1 h2; exact ⟨21, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 7, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨40, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 7, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 4 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 5 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨46, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 7, 7 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 8 => simp only [apLine, shLine] at h1 h2; exact ⟨27, by omega, by omega, show (2 : Int) * (c : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 7, 9 => simp only [apLine, shLine] at h1 h2; exact ⟨13, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 7, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 7, 11 => simp only [apLine, shLine] at h1 h2; exact ⟨15, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 8, 0 => simp only [apLine, shLine] at h1 h2; exact ⟨34, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 8, 1 => simp only [apLine, shLine] at h1 h2; omega
  | 8, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 8, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 8, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨43, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 8, 5 => simp only [apLine, shLine] at h1 h2; omega
  | 8, 6 => simp only [apLine, shLine] at h1 h2; omega
  | 8, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨49, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 8, 8 => simp only [apLine, shLine] at h1 h2; exact ⟨33, by omega, by omega, show (4 : Int) * (c : Int) = (4 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 8, 9 => simp only [apLine, shLine] at h1 h2; exact ⟨31, by omega, by omega, show (5 : Int) * (c : Int) = (5 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 8, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 8, 11 => simp only [apLine, shLine] at h1 h2; exact ⟨36, by omega, by omega, show (5 : Int) * (c : Int) = (5 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 9, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨24, by omega, by omega, show (3 : Int) * (c : Int) = (3 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 9, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 4 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨14, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 9, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨18, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 9, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨10, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -4) * (a : Int) + (-4 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -2) * (a : Int) + (-2 : Int) * (b : Int) by omega⟩
  | 9, 8 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 9, 11 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 0 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 1 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 4 => simp only [apLine, shLine] at h1 h2; exact ⟨45, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 4) * (a : Int) + (4 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 10, 5 => simp only [apLine, shLine] at h1 h2; exact ⟨48, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 10, 6 => simp only [apLine, shLine] at h1 h2; exact ⟨46, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 10, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨51, by omega, by omega, show (1 : Int) * (c : Int) = (1 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 5) * (a : Int) + (5 : Int) * (b : Int) by omega⟩
  | 10, 8 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 10 => simp only [apLine, shLine] at h1 h2; omega
  | 10, 11 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 0 => simp only [apLine, shLine] at h1 h2; exact ⟨34, by omega, by omega, show (3 : Int) * (c : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 2) * (a : Int) + (2 : Int) * (b : Int) by omega⟩
  | 11, 1 => simp only [apLine, shLine] at h1 h2; exact ⟨28, by omega, by omega, show (3 : Int) * (c : Int) = (3 - -1) * (a : Int) + (-1 : Int) * (b : Int) ∧ (3 : Int) * (d : Int) = (3 - 1) * (a : Int) + (1 : Int) * (b : Int) by omega⟩
  | 11, 2 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 3 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 4 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 5 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 6 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 7 => simp only [apLine, shLine] at h1 h2; exact ⟨12, by omega, by omega, show (1 : Int) * (c : Int) = (1 - -3) * (a : Int) + (-3 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (b : Int) by omega⟩
  | 11, 8 => simp only [apLine, shLine] at h1 h2; exact ⟨32, by omega, by omega, show (5 : Int) * (c : Int) = (5 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | 11, 9 => simp only [apLine, shLine] at h1 h2; omega
  | 11, 10 => simp only [apLine, shLine] at h1 h2; exact ⟨42, by omega, by omega, show (5 : Int) * (c : Int) = (5 - 3) * (a : Int) + (3 : Int) * (b : Int) ∧ (5 : Int) * (d : Int) = (5 - 4) * (a : Int) + (4 : Int) * (b : Int) by omega⟩
  | 11, 11 => simp only [apLine, shLine] at h1 h2; exact ⟨37, by omega, by omega, show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (b : Int) ∧ (4 : Int) * (d : Int) = (4 - 3) * (a : Int) + (3 : Int) * (b : Int) by omega⟩
  | _ + 12, _ => omega
  | _, _ + 12 => omega

private theorem exists_of_sumRange_bInt_ge_one {K : Nat} {P : Nat → Prop} [∀ i, Decidable (P i)]
    (h : 1 ≤ sumRange K (fun i => bInt (P i))) : ∃ i, i < K ∧ P i := by
  induction K with
  | zero => simp [sumRange] at h
  | succ m ih =>
    rw [sumRange_succ] at h
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm⟩
    · rw [bInt_neg hm] at h
      rcases ih (by omega) with ⟨i, hi, hpi⟩
      exact ⟨i, by omega, hpi⟩

private theorem exists_two_of_sumRange_bInt_ge_two {K : Nat} {P : Nat → Prop} [∀ i, Decidable (P i)]
    (h : 2 ≤ sumRange K (fun i => bInt (P i))) : ∃ i j, i < j ∧ j < K ∧ P i ∧ P j := by
  induction K with
  | zero => simp [sumRange] at h
  | succ m ih =>
    rw [sumRange_succ] at h
    by_cases hm : P m
    · rw [bInt_pos hm] at h
      rcases exists_of_sumRange_bInt_ge_one (K := m) (P := P) (by omega) with ⟨i, hi, hpi⟩
      exact ⟨i, m, hi, Nat.lt_succ_self m, hpi, hm⟩
    · rw [bInt_neg hm] at h
      rcases ih (by omega) with ⟨i, j, hij, hj, hpi, hpj⟩
      exact ⟨i, j, hij, by omega, hpi, hpj⟩

private theorem exists_shLine_of_shadowSum_pos {a b c d : Nat} (h : 1 ≤ shadowSum a b c d) :
    ∃ s, s < 12 ∧ shLine s a b c d := by
  rw [shadowSum_eq_sum] at h
  have hle : sumRange 12 (fun s => shWeight s * bInt (shLine s a b c d)) ≤
             2 * sumRange 12 (fun s => bInt (shLine s a b c d)) := by
    rw [← sumRange_mul_left]
    apply sumRange_le; intro s _
    have hb := bInt_nonneg (shLine s a b c d)
    unfold shWeight; split <;> omega
  exact exists_of_sumRange_bInt_ge_one (K := 12) (P := fun s => shLine s a b c d) (by omega)

private theorem crossCount_eq_zero10 {a b c d : Nat}
    (h0 : a + b ≠ 2 * c) (h1 : a + b ≠ 2 * d) (h2 : c + d ≠ 2 * a) (h3 : c + d ≠ 2 * b)
    (h4 : 2 * (a : Int) - b ≠ c) (h5 : 2 * (b : Int) - a ≠ c)
    (h6 : 2 * (a : Int) - b ≠ d) (h7 : 2 * (b : Int) - a ≠ d)
    (h8 : 2 * (c : Int) - d ≠ a) (h9 : 2 * (d : Int) - c ≠ a)
    (h10 : 2 * (c : Int) - d ≠ b) (h11 : 2 * (d : Int) - c ≠ b) :
    crossCount a b c d = 0 := by
  unfold crossCount
  rw [bInt_neg h0, bInt_neg h1, bInt_neg h2, bInt_neg h3, bInt_neg h4, bInt_neg h5,
      bInt_neg h6, bInt_neg h7, bInt_neg h8, bInt_neg h9, bInt_neg h10, bInt_neg h11]; rfl

/-- Pointwise bound: for EVERY `(c, d) ≠ (a, b)` with `a < b, c < d`,
    `|rPair10 a b c d| ≤ rBound10 a b c d`. -/
theorem rPair10_abs_le_rBound10 {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hne : ¬ (c = a ∧ d = b)) :
    (Int.natAbs (rPair10 a b c d) : Int) ≤ rBound10 a b c d := by
  have hrb := rBound10_nonneg a b c d
  by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · have hov0 : ovCount a b c d = 0 := by
      unfold ovCount
      rw [bInt_neg hdisj.1, bInt_neg hdisj.2.1, bInt_neg hdisj.2.2.1, bInt_neg hdisj.2.2.2]; rfl
    rcases disjoint_union_cases10 hab hcd hdisj with ⟨p0, p1, p2, p3, hu, hord, hap_iff⟩
    by_cases hcc0 : crossCount a b c d = 0
    · have hnoap : (Supp4.s4 p0 p1 p2 p3).has3AP = false := by
        cases hval : (Supp4.s4 p0 p1 p2 p3).has3AP
        · rfl
        · have := hap_iff.mp hval; omega
      have hsh := shadowSum_eq_sorted10 hab hcd hord
      have hmu : muLin10 (unionRow2 (.two a b) (.two c d)) = 6 + shadowSum a b c d := by
        rw [hu]; dsimp only [muLin10]
        simp only [Supp4.has3AP] at hnoap
        rw [hnoap]; simp only [Bool.false_eq_true, ite_false]; omega
      have hr0 : rPair10 a b c d = 0 := by
        unfold rPair10 qPair10; rw [hmu, hov0, hcc0]; omega
      rw [hr0]; simp only [Int.natAbs_zero]; exact hrb
    · have hcc_ge := crossCount_nonneg a b c d
      have hap : (Supp4.s4 p0 p1 p2 p3).has3AP = true := hap_iff.mpr (by omega)
      have hmu0 : muLin10 (unionRow2 (.two a b) (.two c d)) = 0 := by
        rw [hu]; exact muLin10_ap_zero _ hap
      have hreq : rPair10 a b c d = -(6 - 6 * crossCount a b c d + shadowSum a b c d) := by
        unfold rPair10 qPair10; rw [hmu0, hov0]; omega
      by_cases hcc1 : crossCount a b c d = 1
      · by_cases hsh0 : shadowSum a b c d = 0
        · have hr0 : rPair10 a b c d = 0 := by rw [hreq, hcc1, hsh0]; omega
          rw [hr0]; simp only [Int.natAbs_zero]; exact hrb
        · have hsh_ge := shadowSum_nonneg a b c d
          have hcc_sum : 1 ≤ sumRange 12 (fun i => bInt (apLine i a b c d)) := by rw [← crossCount_eq_sum]; omega
          rcases exists_of_sumRange_bInt_ge_one hcc_sum with ⟨i, hi, hapi⟩
          rcases exists_shLine_of_shadowSum_pos (a := a) (b := b) (c := c) (d := d) (by omega) with ⟨s, hs, hshs⟩
          rcases ap_sh_mem_pts hab hcd hdisj hi hs hapi hshs with ⟨k, hk1, hk2, hpk⟩
          have hb1 := disj_pt_bound hab hcd ⟨hk1, hk2⟩ hpk
          have hb2 := rBound10_ge_of_pt hk2 hpk
          rw [hreq]; omega
      · have hcc_sum2 : 2 ≤ sumRange 12 (fun i => bInt (apLine i a b c d)) := by rw [← crossCount_eq_sum]; omega
        rcases exists_two_of_sumRange_bInt_ge_two hcc_sum2 with ⟨i, j, hij, hj, hapi, hapj⟩
        rcases ap_ap_mem_pts hab hcd hdisj hij hj hapi hapj with ⟨k, hk1, hk2, hpk⟩
        have hb1 := disj_pt_bound hab hcd ⟨hk1, hk2⟩ hpk
        have hb2 := rBound10_ge_of_pt hk2 hpk
        rw [hreq]; omega
  · have hov1 : ovCount a b c d = 1 := by
      unfold ovCount
      by_cases e0 : a = c
      · rw [bInt_pos e0, bInt_neg (by omega), bInt_neg (by omega), bInt_neg (by omega)]; rfl
      · by_cases e1 : a = d
        · rw [bInt_neg e0, bInt_pos e1, bInt_neg (by omega), bInt_neg (by omega)]; rfl
        · by_cases e2 : b = c
          · rw [bInt_neg e0, bInt_neg e1, bInt_pos e2, bInt_neg (by omega)]; rfl
          · have e3 : b = d := by omega
            rw [bInt_neg e0, bInt_neg e1, bInt_neg e2, bInt_pos e3]; rfl
    have hov_ex : ∃ o, o < 4 ∧ ovLine o a b c d := by
      by_cases e0 : a = c; · exact ⟨0, by omega, e0⟩
      by_cases e1 : a = d; · exact ⟨1, by omega, e1⟩
      by_cases e2 : b = c; · exact ⟨2, by omega, e2⟩
      exact ⟨3, by omega, show b = d by omega⟩
    have hclose_ap : ∀ x y z k, k < 6 → unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z = 2 * y →
        ptPred k a b c d → (Int.natAbs (rPair10 a b c d) : Int) ≤ rBound10 a b c d := by
      intro x y z k hk hu hap3 hpk
      have hmu0 : muLin10 (unionRow2 (.two a b) (.two c d)) = 0 := by
        rw [hu]; dsimp only [muLin10]; rw [beq_iff_eq.mpr hap3]; rfl
      have hb1 := ovap_pt_bound hab hcd hk hpk hov1 hmu0
      have hb2 := rBound10_ge_of_pt (by omega : k < 52) hpk
      have hw50 : ptWeight k = 50 := by match k with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
      omega
    have hclose_noap : ∀ x y z, unionRow2 (.two a b) (.two c d) = .s3 x y z → x + z ≠ 2 * y →
        crossCount a b c d = 0 → (Int.natAbs (rPair10 a b c d) : Int) ≤ rBound10 a b c d := by
      intro x y z hu hnoap3 hcc0
      have hmu60 : muLin10 (unionRow2 (.two a b) (.two c d)) = 60 := by
        rw [hu]; dsimp only [muLin10]; rw [beq_false_of_ne hnoap3]; rfl
      have hsh0 := shadowSum_nonneg a b c d
      have hr_abs : (Int.natAbs (rPair10 a b c d) : Int) = shadowSum a b c d := by
        unfold rPair10 qPair10; rw [hmu60, hov1, hcc0, abs_int_def]; split <;> omega
      by_cases hsz : shadowSum a b c d = 0
      · rw [hr_abs, hsz]; exact hrb
      · rcases hov_ex with ⟨o, ho, hovo⟩
        rcases exists_shLine_of_shadowSum_pos (a := a) (b := b) (c := c) (d := d) (by omega) with ⟨s, hs, hshs⟩
        rcases ov_sh_mem_pts hab hcd hne hcc0 ho hs hovo hshs with ⟨k, hk1, hk2, hpk⟩
        have hb1 := ovsh_pt_bound hab hcd ⟨hk1, hk2⟩ hpk
        have hb2 := rBound10_ge_of_pt (by omega : k < 52) hpk
        have hw2 : ptWeight k = 2 := by match k with | 6 | 7 | 8 | 9 => rfl | 0 | 1 | 2 | 3 | 4 | 5 | _ + 10 => omega
        omega
    by_cases h1 : c = a
    · subst h1
      by_cases hdb : d < b
      · have hu : unionRow2 (.two c b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + b = 2 * d
        · exact hclose_ap c d b 2 (by omega) hu hap (show (1 : Int) * (c : Int) = (1 - 0) * (c : Int) + (0 : Int) * (b : Int) ∧ (2 : Int) * (d : Int) = (2 - 1) * (c : Int) + (1 : Int) * (b : Int) by omega)
        · exact hclose_noap c d b hu hap (crossCount_eq_zero10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · have hu : unionRow2 (.two c b) (.two c d) = .s3 c b d := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + d = 2 * b
        · exact hclose_ap c b d 3 (by omega) hu hap (show (1 : Int) * (c : Int) = (1 - 0) * (c : Int) + (0 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (c : Int) + (2 : Int) * (b : Int) by omega)
        · exact hclose_noap c b d hu hap (crossCount_eq_zero10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · by_cases h2 : d = a
      · subst h2
        have hu : unionRow2 (.two d b) (.two c d) = .s3 c d b := by
          dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
          repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
        by_cases hap : c + b = 2 * d
        · exact hclose_ap c d b 0 (by omega) hu hap (show (1 : Int) * (c : Int) = (1 - -1) * (d : Int) + (-1 : Int) * (b : Int) ∧ (1 : Int) * (d : Int) = (1 - 0) * (d : Int) + (0 : Int) * (b : Int) by omega)
        · exact hclose_noap c d b hu hap (crossCount_eq_zero10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      · by_cases h3 : c = b
        · subst h3
          have hu : unionRow2 (.two a c) (.two c d) = .s3 a c d := by
            dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
            repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
          by_cases hap : a + d = 2 * c
          · exact hclose_ap a c d 5 (by omega) hu hap (show (1 : Int) * (c : Int) = (1 - 1) * (a : Int) + (1 : Int) * (c : Int) ∧ (1 : Int) * (d : Int) = (1 - 2) * (a : Int) + (2 : Int) * (c : Int) by omega)
          · exact hclose_noap a c d hu hap (crossCount_eq_zero10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        · have h4 : d = b := by omega
          subst h4
          by_cases hca : c < a
          · have hu : unionRow2 (.two a d) (.two c d) = .s3 c a d := by
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
              dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            by_cases hap : c + d = 2 * a
            · exact hclose_ap c a d 1 (by omega) hu hap (show (1 : Int) * (c : Int) = (1 - -1) * (a : Int) + (-1 : Int) * (d : Int) ∧ (1 : Int) * (d : Int) = (1 - 1) * (a : Int) + (1 : Int) * (d : Int) by omega)
            · exact hclose_noap c a d hu hap (crossCount_eq_zero10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          · have hu : unionRow2 (.two a d) (.two c d) = .s3 a c d := by
              dsimp only [unionRow2, Supp4.ofRow2, Supp4.insert]
              repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
              dsimp only; repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
            by_cases hap : a + d = 2 * c
            · exact hclose_ap a c d 4 (by omega) hu hap (show (2 : Int) * (c : Int) = (2 - 1) * (a : Int) + (1 : Int) * (d : Int) ∧ (1 : Int) * (d : Int) = (1 - 1) * (a : Int) + (1 : Int) * (d : Int) by omega)
            · exact hclose_noap a c d hu hap (crossCount_eq_zero10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Exact uniform off-diagonal row-sum bound: `∑_{(c,d) ≠ (a,b)} |rPair10 a b c d| ≤ 416 < 478`. -/
theorem rPair10_off_diag_row_sum_le {N a b : Nat} (hab : a < b) (_hb : b < N) :
    sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤ 416 := by
  have hle : sumPairs N (fun c d => if c = a ∧ d = b then 0 else (Int.natAbs (rPair10 a b c d) : Int)) ≤
             sumPairs N (fun c d => rBound10 a b c d) := by
    apply sumPairs_le; intro c d hcd _
    by_cases hne : c = a ∧ d = b
    · rw [ite_eq_left hne]; exact rBound10_nonneg a b c d
    · rw [ite_eq_right hne]; exact rPair10_abs_le_rBound10 hab hcd hne
  have swapPR : ∀ (K : Nat) (f : Nat → Nat → Nat → Int),
      sumPairs N (fun c d => sumRange K (fun k => f k c d)) =
      sumRange K (fun k => sumPairs N (fun c d => f k c d)) := by
    intro K f
    induction K with
    | zero => simp [sumRange]; exact sumPairs_eq_zero (fun _ _ _ _ => rfl)
    | succ m ih =>
      rw [sumRange_succ, ← ih, ← sumPairs_add_fn]
      exact sumPairs_congr (fun c d _ _ => sumRange_succ m (fun k => f k c d))
  unfold rBound10 at hle
  rw [swapPR] at hle
  have hsum : sumRange 52 (fun k => sumPairs N (fun c d => ptWeight k * bInt (ptPred k a b c d))) ≤
              sumRange 52 ptWeight := by
    apply sumRange_le; intro k _
    rw [sumPairs_mul_left]
    have hu : sumPairs N (fun c d => bInt (ptPred k a b c d)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ptPred_unique h1 h2)
    have hw := ptWeight_nonneg k
    have := Int.mul_le_mul_of_nonneg_left hu hw
    omega
  have h416 := sumRange_ptWeight_eq
  omega

/-! ## Section 6. Diagonal Dominance & Main `L_2^+(H_3(N)) ≥ N / 10` Theorem -/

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
          intro f; have h1 := sumPairs_mul_left N (-1) f
          have h2 : ∀ x y, x < y → y < N → -1 * f x y = -(f x y) := fun x y _ _ => by omega
          rw [sumPairs_congr h2] at h1; omega
        rw [hneg]; apply sumPairs_congr; intro a b _ _
        rw [hneg]; apply sumPairs_congr; intro c d _ _; rw [Int.neg_mul]
      rw [hl]; apply sumPairs_le; intro a b _ _
      rw [← sumPairs_mul_left]; apply sumPairs_le; intro c d _ _
      dsimp only [offAbs]
      by_cases h : c = a ∧ d = b
      · simp [h]
      · simp only [ite_eq_right h]; exact neg_abs_mul_le (rPair10 a b c d) (v (.two a b)) (v (.two c d))
    have hsym_abs :
        sumPairs N (fun a b => sumPairs N (fun c d =>
            offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d)))) =
        2 * sumPairs N (fun a b =>
            (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) := by
      have hexp : ∀ a b, a < b → b < N →
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b) + v (.two c d) * v (.two c d))) =
          sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b))) +
          sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d))) := by
        intro a b _ _; rw [← sumPairs_add_fn]; exact sumPairs_congr (fun c d _ _ => Int.mul_add _ _ _)
      rw [sumPairs_congr hexp, sumPairs_add_fn]
      have h1 : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two a b) * v (.two a b)))) =
                sumPairs N (fun a b => (sumPairs N (fun c d => offAbs a b c d)) * (v (.two a b) * v (.two a b))) :=
        sumPairs_congr (fun a b _ _ => sumPairs_mul_right N _ _)
      have h2' : sumPairs N (fun a b => sumPairs N (fun c d => offAbs a b c d * (v (.two c d) * v (.two c d)))) =
                 sumPairs N (fun c d => (sumPairs N (fun a b => offAbs c d a b)) * (v (.two c d) * v (.two c d))) := by
        rw [sumPairs_swap]; apply sumPairs_congr; intro c d hcd hd
        rw [← sumPairs_mul_right]; apply sumPairs_congr; intro a b hab hb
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

theorem quadL2_muLin10_eq_sos_plus_res (N : Nat) (v : Row2 → Int) :
    quadL2 N muLin10 v =
    quadSOS10 N v + sumPairs N (fun a b => sumPairs N (fun c d =>
      v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
  rw [quadSOS10_eq_bilinear]; unfold quadL2
  have hdiff :
      sumRows N (fun I => sumRows N (fun J => v I * v J * muLin10 (unionRow2 I J))) -
      sumRows N (fun I => sumRows N (fun J => v I * v J * qMat10 N I J)) =
      sumRows N (fun I => sumRows N (fun J => v I * v J * (muLin10 (unionRow2 I J) - qMat10 N I J))) := by
    have hsub : ∀ f g : Row2 → Int, sumRows N (fun x => f x - g x) = sumRows N f - sumRows N g := by
      intro f g; dsimp only [sumRows]; rw [sumRange_sub_fn, sumPairs_sub_fn]; omega
    rw [← hsub]; apply sumRows_congr; intro I _
    rw [← hsub]; apply sumRows_congr; intro J _; rw [Int.mul_sub]
  have honly_pp :
      sumRows N (fun I => sumRows N (fun J => v I * v J * (muLin10 (unionRow2 I J) - qMat10 N I J))) =
      sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
    have hzero_row : ∀ I J : Row2, I.valid N → J.valid N →
        (match I, J with | .two _ _, .two _ _ => False | _, _ => True) →
        muLin10 (unionRow2 I J) - qMat10 N I J = 0 := by
      intro I J hI hJ hnot
      cases I with
      | empty => rw [qMat10_symm, qMat10_empty_right hJ, unionRow2_symm (show Row2.valid N .empty from trivial) hJ]; omega
      | one i =>
        cases J with
        | empty => rw [qMat10_empty_right hI]; omega
        | one j => rw [qMat10_one_one hI hJ]; omega
        | two a b => rw [qMat10_one_two hI hJ.1 hJ.2]; omega
      | two a b =>
        cases J with
        | empty => rw [qMat10_empty_right hI]; omega
        | one j => rw [qMat10_symm, qMat10_one_two hJ hI.1 hI.2, unionRow2_symm (N := N) hI hJ]; omega
        | two _ _ => exact False.elim hnot
    dsimp only [sumRows]
    have he : v .empty * v .empty * (muLin10 (unionRow2 .empty .empty) - qMat10 N .empty .empty) +
        sumRange N (fun j => v .empty * v (.one j) * (muLin10 (unionRow2 .empty (.one j)) - qMat10 N .empty (.one j))) +
        sumPairs N (fun c d => v .empty * v (.two c d) * (muLin10 (unionRow2 .empty (.two c d)) - qMat10 N .empty (.two c d))) = 0 := by
      have h0 : v .empty * v .empty * (muLin10 (unionRow2 .empty .empty) - qMat10 N .empty .empty) = 0 := by
        rw [hzero_row .empty .empty trivial trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v .empty * v (.one j) * (muLin10 (unionRow2 .empty (.one j)) - qMat10 N .empty (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row .empty (.one j) trivial hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v .empty * v (.two c d) * (muLin10 (unionRow2 .empty (.two c d)) - qMat10 N .empty (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row .empty (.two c d) trivial ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have ho : sumRange N (fun i =>
        v (.one i) * v .empty * (muLin10 (unionRow2 (.one i) .empty) - qMat10 N (.one i) .empty) +
        sumRange N (fun j => v (.one i) * v (.one j) * (muLin10 (unionRow2 (.one i) (.one j)) - qMat10 N (.one i) (.one j))) +
        sumPairs N (fun c d => v (.one i) * v (.two c d) * (muLin10 (unionRow2 (.one i) (.two c d)) - qMat10 N (.one i) (.two c d)))) = 0 := by
      apply sumRange_eq_zero; intro i hi
      have h0 : v (.one i) * v .empty * (muLin10 (unionRow2 (.one i) .empty) - qMat10 N (.one i) .empty) = 0 := by
        rw [hzero_row (.one i) .empty hi trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.one i) * v (.one j) * (muLin10 (unionRow2 (.one i) (.one j)) - qMat10 N (.one i) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.one i) (.one j) hi hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.one i) * v (.two c d) * (muLin10 (unionRow2 (.one i) (.two c d)) - qMat10 N (.one i) (.two c d))) = 0 :=
        sumPairs_eq_zero (fun c d hcd hd => by rw [hzero_row (.one i) (.two c d) hi ⟨hcd, hd⟩ trivial, Int.mul_zero])
      rw [h0, h1, h2]; omega
    have hp : sumPairs N (fun a b =>
        v (.two a b) * v .empty * (muLin10 (unionRow2 (.two a b) .empty) - qMat10 N (.two a b) .empty) +
        sumRange N (fun j => v (.two a b) * v (.one j) * (muLin10 (unionRow2 (.two a b) (.one j)) - qMat10 N (.two a b) (.one j))) +
        sumPairs N (fun c d => v (.two a b) * v (.two c d) * (muLin10 (unionRow2 (.two a b) (.two c d)) - qMat10 N (.two a b) (.two c d)))) =
        sumPairs N (fun a b => sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d)) := by
      apply sumPairs_congr; intro a b hab hb
      have h0 : v (.two a b) * v .empty * (muLin10 (unionRow2 (.two a b) .empty) - qMat10 N (.two a b) .empty) = 0 := by
        rw [hzero_row (.two a b) .empty ⟨hab, hb⟩ trivial trivial, Int.mul_zero]
      have h1 : sumRange N (fun j => v (.two a b) * v (.one j) * (muLin10 (unionRow2 (.two a b) (.one j)) - qMat10 N (.two a b) (.one j))) = 0 :=
        sumRange_eq_zero (fun j hj => by rw [hzero_row (.two a b) (.one j) ⟨hab, hb⟩ hj trivial, Int.mul_zero])
      have h2 : sumPairs N (fun c d => v (.two a b) * v (.two c d) * (muLin10 (unionRow2 (.two a b) (.two c d)) - qMat10 N (.two a b) (.two c d))) =
                sumPairs N (fun c d => v (.two a b) * v (.two c d) * rPair10 a b c d) :=
        sumPairs_congr (fun c d hcd hd => by rw [qMat10_two_two hab hb hcd hd]; rfl)
      rw [h0, h1, h2]; omega
    rw [he, ho, hp]; omega
  omega

/-- **Unconditional Feasibility of `muLin10` for Order-2 Lasserre on `[0, N)` (All `N : Nat`)**. -/
theorem muLin10_feasible (N : Nat) : FeasibleL2 N 60000 muLin10 where
  D_pos := by decide
  norm := rfl
  ap_zero := fun S _ h => muLin10_ap_zero S h
  psd := fun v => by
    rw [quadL2_muLin10_eq_sos_plus_res]
    have h1 := quadSOS10_nonneg N v
    have h2 := quadResidual10_nonneg N v
    omega

/-- **Master Sharp Barrier Theorem**: For **every** `N : Nat`,
    `L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 10` (exact denominator `D = 60000`). -/
theorem lasserre2_linear_barrier_10_all_N (N : Nat) :
    ∃ μ : Supp4 → Int,
      FeasibleL2 N 60000 μ ∧
      (∀ S : Supp4, 0 ≤ μ S) ∧
      10 * sumObj N μ = (N : Int) * 60000 :=
  ⟨muLin10, muLin10_feasible N, muLin10_nonneg, muLin10_sumObj N⟩

/-- Non-vacuity witness at `N = 1000`: `L_2^+(H_3(1000)) ≥ 100` (exact `sumObj = 6000000`, `D = 60000`). -/
theorem lasserre2_linear_barrier_10_nonvacuity :
    FeasibleL2 1000 60000 muLin10 ∧ sumObj 1000 muLin10 = 6000000 :=
  ⟨muLin10_feasible 1000, by have h := muLin10_sumObj 1000; omega⟩

end Lasserre2LinearBarrier10
