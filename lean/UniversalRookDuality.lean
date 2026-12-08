import RookFolnerSA

/-!
# Universal All-Round, All-`k` Algebraic Rook-Duality Across the Entire 2D `(r, k)` Plane

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
(`[propext, Quot.sound]` — zero `Classical.choice`!) Lean 4.35.0 formalization
proving the **Universal Closed-Form Algebraic Rook-Duality Theorem** for **EVERY**
Sherali-Adams round `r : Nat` and **EVERY** progression length `k ≥ 2` across the entire
infinite 2D quadrant:
  - Sub-diagonal (`r ≤ k - 2`),
  - Critical diagonal (`r = k - 1`), and
  - Super-critical regime (`r ≥ k`).

## Main Theorems

1. **Exact 3-Term Rook-Board Recurrence (`rookBoard_three_term`, `rookZ_three_term`):**
   `rookZ (a + 1) (b + 1) + a * b * rookZ (a - 1) (b - 1) = (a + b + 2) * rookZ a b` (`∀ a b : Nat`).
2. **Closed-Form Strictly Positive Binomial-Rook Dual Weights (`rookDualWeight`, `rookDualWeight_pos`):**
   `w(r, k, i) = ∑_{m=0}^{i} fallingFact r m * rookZ (r - m) (k - 2 - m) * binom (r - m) (i - m) > 0`.
3. **Universal Sub-Diagonal & Critical-Diagonal Ring Identity (`universal_rook_identity_le`):**
   For EVERY `r : Nat`, EVERY `k ≥ r + 1`, and EVERY sequence `y : Nat → Int`:
   `∑_{i=0}^{r} w(r, k, i) * C_i(r, k; y) = (k - 1) * rookBoard (k - 2) r * y 0 - rookBoard (k - 1) (r + 1) * y 1`.
4. **Universal Full-Plane Identity (`universal_rook_identity_all_r_k`):**
   For EVERY `r : Nat`, EVERY `k ≥ 2`, and EVERY sequence `y : Nat → Int` with `∀ t, k ≤ t → y t = 0`:
   `∑_{i=0}^{min r (k - 1)} w(r, k, i) * C_i(r, k; y) = (k - 1) * rookBoard (k - 2) r * y 0 - rookBoard (k - 1) (r + 1) * y 1`.
5. **Universal Exact Zero-Gap Cardinality-Symmetric `SA_r(H_k(N))` Duality
   (`universal_card_sym_sa_rook_exact`):**
   For EVERY `r : Nat`, EVERY `k ≥ 3`, and EVERY `N ≥ k + r`, the exact optimum of all
   cardinality-symmetric `SARoundSymFeasible k r N D y` pseudo-distributions equals
   `N * rookNum k r / rookD k r = N * (k - 1) * rookBoard (k - 2) r / rookBoard (k - 1) (r + 1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UniversalRookDuality

open SAHierarchyExact
open RookFolnerSA

/-! ## Section 1. Finite Integer Sum & Binomial Helpers -/

private theorem sumR_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumR_zero (n : Nat) : sumR n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih, Int.add_zero]

private theorem sumR_add_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_sub_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.mul_add]

private theorem sumR_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumR n (fun i => f i * c) = sumR n f * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.add_mul]

private theorem sumR_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumR_step (n : Nat) (f : Nat → Int) :
    sumR (n + 1) f = sumR n f + f n := rfl

private theorem sumR_const_val (n : Nat) (v : Int) :
    sumR n (fun _ => v) = (n : Int) * v := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    rw [sumR_step, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumR_succ_shift (n : Nat) (f : Nat → Int) :
    sumR (n + 1) f = f 0 + sumR n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    rw [sumR_step (m + 1) f, sumR_step m (fun i => f (i + 1)), ih]
    omega

private theorem sumR_split (a b : Nat) (f : Nat → Int) :
    sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumR]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumR, ih]
    omega

/-- Triangular double-sum interchange:
    `∑_{i=0}^{n-1} ∑_{m=0}^{i} F m i = ∑_{m=0}^{n-1} ∑_{u=0}^{n-1-m} F m (m + u)`. -/
theorem sumR_tri_swap (n : Nat) (F : Nat → Nat → Int) :
    sumR n (fun i => sumR (i + 1) (fun m => F m i)) =
    sumR n (fun m => sumR (n - m) (fun u => F m (m + u))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR_step n (fun i => sumR (i + 1) (fun m => F m i)),
        sumR_step n (fun m => sumR (n + 1 - m) (fun u => F m (m + u))),
        sumR_step n (fun m => F m n), ih]
    have hlast : n + 1 - n = 1 := by omega
    rw [hlast]
    have h1 : sumR 1 (fun u => F n (n + u)) = F n n := by simp [sumR]
    rw [h1]
    have hstep : sumR n (fun m => sumR (n + 1 - m) (fun u => F m (m + u))) =
        sumR n (fun m => sumR (n - m) (fun u => F m (m + u)) + F m n) := by
      apply sumR_congr
      intro m hm
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub, sumR_step]
      have hmn : m + (n - m) = n := by omega
      rw [hmn]
    rw [hstep, sumR_add_fn]
    omega

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt_zero : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [binom]
    rw [binom_gt_zero a b (by omega), binom_gt_zero a (b + 1) (by omega)]

private theorem binom_succ_mul (n m : Nat) :
    (m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ k => simp [binom]
  | succ x ih =>
    cases m with
    | zero =>
      have hb1 : ∀ z, binom z 1 = z := by
        intro z; induction z with
        | zero => rfl
        | succ w ihw =>
          have hdef : binom (w + 1) 1 = binom w 0 + binom w 1 := rfl
          rw [hdef, binom_zero_right, ihw]; omega
      rw [Nat.zero_add, Nat.one_mul, hb1, binom_zero_right, Nat.mul_one]
    | succ k =>
      have hdef : binom (x + 1 + 1) (k + 1 + 1) =
          binom (x + 1) (k + 1) + binom (x + 1) (k + 1 + 1) := rfl
      rw [hdef, Nat.mul_add]
      have h1 := ih (k + 1)
      have h2 := ih k
      have hsplit : (k + 1 + 1) * binom (x + 1) (k + 1) =
          (k + 1) * binom (x + 1) (k + 1) + binom (x + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hpascal : binom (x + 1) (k + 1) = binom x k + binom x (k + 1) := rfl
      have hsum : (x + 1 + 1) * binom (x + 1) (k + 1) =
          (x + 1) * binom (x + 1) (k + 1) + binom (x + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsum]
      have hmul : (x + 1) * binom (x + 1) (k + 1) =
          (x + 1) * binom x k + (x + 1) * binom x (k + 1) := by
        rw [hpascal, Nat.mul_add]
      omega

private theorem binom_pos_of_le {n m : Nat} (h : m ≤ n) : 1 ≤ binom n m := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; decide
  | succ n ih =>
    cases m with
    | zero => rw [binom_zero_right]; exact Nat.le_refl 1
    | succ m =>
      have hdef : binom (n + 1) (m + 1) = binom n m + binom n (m + 1) := rfl
      have h1 := ih (m := m) (by omega)
      omega

/-! ## Section 2. Exact 3-Term Rook-Board Recurrence (`rookZ_three_term`) -/

/-- Signed-argument rook board extension:
    `rookZ 0 b = 1` for all `b : Int`; `rookZ a b = 0` for `a ≥ 1, b < 0`;
    `rookZ a b = rookBoard a b.toNat` for `b ≥ 0`. -/
def rookZ (a : Nat) (b : Int) : Int :=
  if a = 0 then 1
  else if b < 0 then 0
  else (rookBoard a b.toNat : Int)

theorem rookZ_zero_left (b : Int) : rookZ 0 b = 1 := by
  simp [rookZ]

theorem rookZ_of_nat (a b : Nat) : rookZ a (b : Int) = (rookBoard a b : Int) := by
  unfold rookZ
  cases a with
  | zero =>
    simp only [↓reduceIte]
    have h0 : rookBoard 0 b = 1 := by cases b <;> rfl
    rw [h0]; rfl
  | succ a =>
    have hne : a + 1 ≠ 0 := Nat.succ_ne_zero a
    have hnn : ¬ ((b : Int) < 0) := by omega
    simp only [hne, hnn, ↓reduceIte, Int.toNat_natCast]

theorem rookZ_nonneg (a : Nat) (b : Int) : 0 ≤ rookZ a b := by
  unfold rookZ
  split
  · omega
  · split
    · omega
    · exact Int.natCast_nonneg _

theorem rookZ_pos_of_nonneg (a : Nat) {b : Int} (hb : 0 ≤ b) : 1 ≤ rookZ a b := by
  unfold rookZ
  split
  · omega
  · have hnn : ¬ (b < 0) := by omega
    simp only [hnn, ↓reduceIte]
    have hp := rookBoard_pos a b.toNat
    omega

private theorem rookBoard_zero_l (n : Nat) : rookBoard 0 n = 1 := by cases n <;> rfl
private theorem rookBoard_zero_r (m : Nat) : rookBoard m 0 = 1 := by cases m <;> rfl

theorem rookBoard_one_left (b : Nat) : rookBoard 1 b = b + 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hdef : rookBoard 1 (b + 1) = rookBoard 1 b + 1 * rookBoard 0 b := rfl
    rw [hdef, ih, rookBoard_zero_l, Nat.one_mul]

theorem rookBoard_one_right (a : Nat) : rookBoard a 1 = a + 1 := by
  rw [rookBoard_symm, rookBoard_one_left]

/-- **Fundamental 3-Term Rook-Board Recurrence (`rookBoard_three_term`)**:
    For all `a b : Nat`:
    `rookBoard (a + 2) (b + 2) + (a + 1) * (b + 1) * rookBoard a b = (a + b + 4) * rookBoard (a + 1) (b + 1)`. -/
theorem rookBoard_three_term (a b : Nat) :
    rookBoard (a + 2) (b + 2) + (a + 1) * (b + 1) * rookBoard a b =
    (a + b + 4) * rookBoard (a + 1) (b + 1) := by
  have h1 : rookBoard (a + 2) (b + 2) =
      rookBoard (a + 2) (b + 1) + (a + 2) * rookBoard (a + 1) (b + 1) := rfl
  have h2 : rookBoard (a + 2) (b + 1) =
      rookBoard (a + 1) (b + 1) + (b + 1) * rookBoard (a + 1) b := by
    rw [rookBoard_symm (a + 2) (b + 1)]
    have hs : rookBoard (b + 1) (a + 2) =
        rookBoard (b + 1) (a + 1) + (b + 1) * rookBoard b (a + 1) := rfl
    rw [hs, rookBoard_symm (b + 1) (a + 1), rookBoard_symm b (a + 1)]
  have h3 : rookBoard (a + 1) (b + 1) =
      rookBoard (a + 1) b + (a + 1) * rookBoard a b := rfl
  have h4 : (b + 1) * rookBoard (a + 1) (b + 1) =
      (b + 1) * rookBoard (a + 1) b + (a + 1) * (b + 1) * rookBoard a b := by
    rw [h3, Nat.mul_add]
    have hc : (b + 1) * ((a + 1) * rookBoard a b) = (a + 1) * (b + 1) * rookBoard a b := by ac_rfl
    rw [hc]
  have h5 : (a + b + 4) * rookBoard (a + 1) (b + 1) =
      rookBoard (a + 1) (b + 1) + (a + 2) * rookBoard (a + 1) (b + 1) +
      (b + 1) * rookBoard (a + 1) (b + 1) := by
    have hs : a + b + 4 = 1 + (a + 2) + (b + 1) := by omega
    rw [hs, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [h1, h2, h5, h4]
  omega

/-- **Unified 3-Term `rookZ` Recurrence** for ALL `a b : Nat` (including boundary `a = 0` or `b = 0`):
    `rookZ (a + 1) ((b : Int) + 1) + (a : Int) * (b : Int) * rookZ (a - 1) ((b : Int) - 1)
      = ((a : Int) + (b : Int) + 2) * rookZ a (b : Int)`. -/
theorem rookZ_three_term (a b : Nat) :
    rookZ (a + 1) ((b : Int) + 1) + (a : Int) * (b : Int) * rookZ (a - 1) ((b : Int) - 1) =
    ((a : Int) + (b : Int) + 2) * rookZ a (b : Int) := by
  have hb1 : ((b : Int) + 1) = ((b + 1 : Nat) : Int) := by omega
  rw [hb1, rookZ_of_nat (a + 1) (b + 1), rookZ_of_nat a b]
  cases a with
  | zero =>
    simp only [Int.ofNat_zero, Int.zero_mul, Int.add_zero, Int.zero_add, rookBoard_zero_l]
    have h1 : rookBoard (0 + 1) (b + 1) = b + 2 := rookBoard_one_left (b + 1)
    rw [h1]; omega
  | succ a' =>
    cases b with
    | zero =>
      simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero, rookBoard_zero_r]
      have h1 : rookBoard (a' + 1 + 1) (0 + 1) = a' + 3 := rookBoard_one_right (a' + 2)
      rw [h1]; omega
    | succ b' =>
      have hsub_a : a' + 1 - 1 = a' := by omega
      have hsub_b : ((b' + 1 : Nat) : Int) - 1 = (b' : Int) := by omega
      rw [hsub_a, hsub_b, rookZ_of_nat a' b']
      have hnat := rookBoard_three_term a' b'
      have hint : ((rookBoard (a' + 2) (b' + 2) + (a' + 1) * (b' + 1) * rookBoard a' b' : Nat) : Int) =
          (((a' + b' + 4) * rookBoard (a' + 1) (b' + 1) : Nat) : Int) :=
        congrArg Int.ofNat hnat
      simp only [Int.natCast_add, Int.natCast_mul] at hint
      have h1 : (a' + 1 + 1 : Nat) = a' + 2 := rfl
      have h2 : (b' + 1 + 1 : Nat) = b' + 2 := rfl
      have h3 : (((a' + 1 : Nat) : Int) + ((b' + 1 : Nat) : Int) + 2) =
          ((a' + b' + 4 : Nat) : Int) := by omega
      rw [h1, h2, h3]
      exact hint

/-! ## Section 3. Binomial Forward-Difference Identities -/

/-- Forward difference operator: `fwdDiff y i 0 = y i`,
    `fwdDiff y i (j + 1) = fwdDiff y i j - fwdDiff y (i + 1) j`. -/
def fwdDiff (y : Nat → Int) : Nat → Nat → Int
  | i, 0 => y i
  | i, j + 1 => fwdDiff y i j - fwdDiff y (i + 1) j

theorem fwdDiff_zero_of_ge {y : Nat → Int} {K : Nat} (hy : ∀ t, K ≤ t → y t = 0) :
    ∀ j i, K ≤ i → fwdDiff y i j = 0 := by
  intro j
  induction j with
  | zero => intro i hi; exact hy i hi
  | succ j ih =>
    intro i hi
    simp only [fwdDiff, ih i hi, ih (i + 1) (by omega), Int.sub_self]

/-- **Binomial Inversion for Forward Differences (`sum_binom_fwdDiff`)**:
    `∑_{u=0}^{n} C(n, u) * Δ^{n-u} y_{m+u} = y_m`. -/
theorem sum_binom_fwdDiff (y : Nat → Int) :
    ∀ n m : Nat,
      sumR (n + 1) (fun u => (binom n u : Int) * fwdDiff y (m + u) (n - u)) = y m
  | 0, m => by simp [sumR, binom, fwdDiff]
  | n + 1, m => by
    rw [sumR_succ_shift]
    have h0 : (binom (n + 1) 0 : Int) * fwdDiff y (m + 0) (n + 1 - 0) =
        fwdDiff y m n - fwdDiff y (m + 1) n := by
      rw [binom_zero_right]; simp [fwdDiff]
    rw [h0]
    have hsplit : sumR (n + 1) (fun i =>
        (binom (n + 1) (i + 1) : Int) * fwdDiff y (m + (i + 1)) (n + 1 - (i + 1))) =
        sumR (n + 1) (fun i => (binom n i : Int) * fwdDiff y ((m + 1) + i) (n - i))
        + sumR (n + 1) (fun i => (binom n (i + 1) : Int) * fwdDiff y (m + (i + 1)) (n - i)) := by
      rw [← sumR_add_fn]
      apply sumR_congr
      intro i _
      have hsub : n + 1 - (i + 1) = n - i := by omega
      have hidx : m + (i + 1) = (m + 1) + i := by omega
      have hpas : (binom (n + 1) (i + 1) : Int) = (binom n i : Int) + (binom n (i + 1) : Int) := by
        have hp : binom (n + 1) (i + 1) = binom n i + binom n (i + 1) := rfl
        rw [hp, Int.natCast_add]
      rw [hsub, hpas, Int.add_mul, hidx]
    rw [hsplit, sum_binom_fwdDiff y n (m + 1)]
    have hgt : binom n (n + 1) = 0 := binom_gt_zero n (n + 1) (Nat.lt_succ_self n)
    have h2_eq : sumR (n + 1) (fun i => (binom n (i + 1) : Int) * fwdDiff y (m + (i + 1)) (n - i)) =
        sumR n (fun i => (binom n (i + 1) : Int) *
          (fwdDiff y (m + (i + 1)) (n - (i + 1)) - fwdDiff y ((m + 1) + (i + 1)) (n - (i + 1)))) := by
      simp only [sumR, hgt, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      apply sumR_congr
      intro i hi
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      have hidx : m + (i + 1) + 1 = (m + 1) + (i + 1) := by omega
      rw [hsub]
      simp only [fwdDiff, hidx]
    rw [h2_eq]
    have hA : fwdDiff y m n + sumR n (fun i => (binom n (i + 1) : Int) * fwdDiff y (m + (i + 1)) (n - (i + 1))) =
        y m := by
      have hfull := sum_binom_fwdDiff y n m
      rw [sumR_succ_shift] at hfull
      rw [binom_zero_right] at hfull
      simpa using hfull
    have hB : fwdDiff y (m + 1) n +
        sumR n (fun i => (binom n (i + 1) : Int) * fwdDiff y ((m + 1) + (i + 1)) (n - (i + 1))) =
        y (m + 1) := by
      have hfull := sum_binom_fwdDiff y n (m + 1)
      rw [sumR_succ_shift] at hfull
      rw [binom_zero_right] at hfull
      simpa using hfull
    have hdiff : sumR n (fun i => (binom n (i + 1) : Int) *
          (fwdDiff y (m + (i + 1)) (n - (i + 1)) - fwdDiff y ((m + 1) + (i + 1)) (n - (i + 1)))) =
        sumR n (fun i => (binom n (i + 1) : Int) * fwdDiff y (m + (i + 1)) (n - (i + 1))) -
        sumR n (fun i => (binom n (i + 1) : Int) * fwdDiff y ((m + 1) + (i + 1)) (n - (i + 1))) := by
      rw [← sumR_sub_fn]
      exact sumR_congr (fun i _ => Int.mul_sub _ _ _)
    rw [hdiff]
    omega

/-- **Weighted Binomial Inversion (`sum_binom_mul_fwdDiff`)**:
    `∑_{u=0}^{n} u * C(n, u) * Δ^{n-u} y_{m+u} = n * y_{m+1}`. -/
theorem sum_binom_mul_fwdDiff (y : Nat → Int) (n m : Nat) :
    sumR (n + 1) (fun u => (u : Int) * (binom n u : Int) * fwdDiff y (m + u) (n - u)) =
    (n : Int) * y (m + 1) := by
  cases n with
  | zero => simp [sumR]
  | succ n' =>
    rw [sumR_succ_shift]
    simp only [Int.ofNat_zero, Int.zero_mul, Int.zero_add]
    have hrew : sumR (n' + 1) (fun u =>
        ((u + 1 : Nat) : Int) * (binom (n' + 1) (u + 1) : Int) *
          fwdDiff y (m + (u + 1)) (n' + 1 - (u + 1))) =
        ((n' + 1 : Nat) : Int) *
          sumR (n' + 1) (fun u => (binom n' u : Int) * fwdDiff y ((m + 1) + u) (n' - u)) := by
      rw [← sumR_mul_left]
      apply sumR_congr
      intro u _
      have hbm : ((u + 1 : Nat) : Int) * (binom (n' + 1) (u + 1) : Int) =
          ((n' + 1 : Nat) : Int) * (binom n' u : Int) := by
        have h := congrArg Int.ofNat (binom_succ_mul n' u)
        simpa [Int.natCast_mul] using h
      have hsub : n' + 1 - (u + 1) = n' - u := by omega
      have hidx : m + (u + 1) = (m + 1) + u := by omega
      rw [hbm, hsub, hidx, Int.mul_assoc]
    rw [hrew, sum_binom_fwdDiff y n' (m + 1)]

/-! ## Section 4. Closed-Form Universal Dual Weights & Telescoping Identity -/

/-- The `i`-th cardinality-symmetric Round-`r` Sherali-Adams `k`-AP constraint:
    `C_i(r, k; y) = (k - 1 - i) * Δ^{r - i} y_i - (k - i) * Δ^{r - i} y_{i + 1}`. -/
def saConstraint (r k i : Nat) (y : Nat → Int) : Int :=
  ((k : Int) - 1 - (i : Int)) * fwdDiff y i (r - i) -
  ((k : Int) - (i : Int)) * fwdDiff y (i + 1) (r - i)

/-- The `m`-th binomial-rook coefficient `A_m(r, k) = fallingFact r m * rookZ (r - m) (k - 2 - m)`. -/
def rookA (r k m : Nat) : Int :=
  (fallingFact r m : Int) * rookZ (r - m) ((k : Int) - 2 - (m : Int))

/-- Closed-form universal binomial-rook dual weight:
    `w(r, k, i) = ∑_{m=0}^{i} fallingFact r m * rookZ (r - m) (k - 2 - m) * C(r - m, i - m)`. -/
def rookDualWeight (r k i : Nat) : Int :=
  sumR (i + 1) (fun m => rookA r k m * (binom (r - m) (i - m) : Int))

theorem rookA_nonneg (r k m : Nat) : 0 ≤ rookA r k m :=
  Int.mul_nonneg (Int.natCast_nonneg _) (rookZ_nonneg _ _)

theorem rookDualWeight_nonneg (r k i : Nat) : 0 ≤ rookDualWeight r k i :=
  sumR_nonneg (fun m _ => Int.mul_nonneg (rookA_nonneg r k m) (Int.natCast_nonneg _))

theorem rookDualWeight_pos {r k i : Nat} (hk : 2 ≤ k) (hi : i ≤ r) :
    1 ≤ rookDualWeight r k i := by
  unfold rookDualWeight
  rw [sumR_succ_shift]
  have h0 : 1 ≤ rookA r k 0 * (binom (r - 0) (i - 0) : Int) := by
    unfold rookA
    have hff : (fallingFact r 0 : Int) = 1 := rfl
    have hrz : 1 ≤ rookZ (r - 0) ((k : Int) - 2 - (0 : Int)) :=
      rookZ_pos_of_nonneg (r - 0) (by omega)
    have hbn : 1 ≤ (binom (r - 0) (i - 0) : Int) := by
      have hb := binom_pos_of_le (n := r - 0) (m := i - 0) (by omega)
      omega
    rw [hff, Int.one_mul]
    exact Int.mul_le_mul hrz hbn (by omega) (by omega)
  have hrest : 0 ≤ sumR i (fun m => rookA r k (m + 1) * (binom (r - (m + 1)) (i - (m + 1)) : Int)) :=
    sumR_nonneg (fun m _ => Int.mul_nonneg (rookA_nonneg r k (m + 1)) (Int.natCast_nonneg _))
  omega

/-- The inner `S_m` expression after interchanging `i` and `m`:
    `S_m(r, k; y) = (k - 1 - m) * y m - (k + r - 2m) * y (m + 1) + (r - m) * y (m + 2)`. -/
def innerS (r k m : Nat) (y : Nat → Int) : Int :=
  ((k : Int) - 1 - (m : Int)) * y m -
  ((k : Int) + (r : Int) - 2 * (m : Int)) * y (m + 1) +
  ((r : Int) - (m : Int)) * y (m + 2)

/-- Exact evaluation of the inner binomial-difference sum `S_m` for every `m ≤ r`. -/
theorem inner_sum_eq_S (r k m : Nat) (hm : m ≤ r) (y : Nat → Int) :
    sumR (r + 1 - m) (fun u =>
      (binom (r - m) u : Int) * saConstraint r k (m + u) y) = innerS r k m y := by
  let n : Nat := r - m
  have hlen : r + 1 - m = n + 1 := by omega
  rw [hlen]
  have hsplit : sumR (n + 1) (fun u => (binom n u : Int) * saConstraint r k (m + u) y) =
      ((k : Int) - 1 - (m : Int)) *
        sumR (n + 1) (fun u => (binom n u : Int) * fwdDiff y (m + u) (n - u))
      - sumR (n + 1) (fun u => (u : Int) * (binom n u : Int) * fwdDiff y (m + u) (n - u))
      - ((k : Int) - (m : Int)) *
        sumR (n + 1) (fun u => (binom n u : Int) * fwdDiff y ((m + 1) + u) (n - u))
      + sumR (n + 1) (fun u => (u : Int) * (binom n u : Int) * fwdDiff y ((m + 1) + u) (n - u)) := by
    rw [← sumR_mul_left, ← sumR_mul_left, ← sumR_sub_fn, ← sumR_sub_fn, ← sumR_add_fn]
    apply sumR_congr
    intro u _
    unfold saConstraint
    have hsub : r - (m + u) = n - u := by omega
    have hidx : m + u + 1 = (m + 1) + u := by omega
    rw [hsub, hidx]
    have ha : ((k : Int) - 1 - ((m + u : Nat) : Int)) = ((k : Int) - 1 - (m : Int)) - (u : Int) := by omega
    have hb : ((k : Int) - ((m + u : Nat) : Int)) = ((k : Int) - (m : Int)) - (u : Int) := by omega
    rw [ha, hb]
    let A : Int := (k : Int) - 1 - (m : Int)
    let B : Int := (k : Int) - (m : Int)
    let f1 : Int := fwdDiff y (m + u) (n - u)
    let f2 : Int := fwdDiff y (m + 1 + u) (n - u)
    let bn : Int := (binom n u : Int)
    change bn * ((A - (u : Int)) * f1 - (B - (u : Int)) * f2) =
        A * (bn * f1) - (u : Int) * bn * f1 - B * (bn * f2) + (u : Int) * bn * f2
    have e1 : bn * ((A - (u : Int)) * f1 - (B - (u : Int)) * f2) =
        bn * (A * f1 - (u : Int) * f1) - bn * (B * f2 - (u : Int) * f2) := by
      have s1 : (A - (u : Int)) * f1 = A * f1 - (u : Int) * f1 := Int.sub_mul A (u : Int) f1
      have s2 : (B - (u : Int)) * f2 = B * f2 - (u : Int) * f2 := Int.sub_mul B (u : Int) f2
      rw [Int.mul_sub, s1, s2]
    rw [e1, Int.mul_sub, Int.mul_sub]
    have c1 : bn * (A * f1) = A * (bn * f1) := by ac_rfl
    have c2 : bn * ((u : Int) * f1) = (u : Int) * bn * f1 := by ac_rfl
    have c3 : bn * (B * f2) = B * (bn * f2) := by ac_rfl
    have c4 : bn * ((u : Int) * f2) = (u : Int) * bn * f2 := by ac_rfl
    rw [c1, c2, c3, c4]; omega
  rw [hsplit, sum_binom_fwdDiff y n m, sum_binom_mul_fwdDiff y n m,
      sum_binom_fwdDiff y n (m + 1), sum_binom_mul_fwdDiff y n (m + 1)]
  unfold innerS
  have hn : (n : Int) = (r : Int) - (m : Int) := by omega
  have hm2 : m + 1 + 1 = m + 2 := by omega
  rw [hn, hm2]
  have h2 : ((k : Int) + (r : Int) - 2 * (m : Int)) * y (m + 1) =
      ((r : Int) - (m : Int)) * y (m + 1) + ((k : Int) - (m : Int)) * y (m + 1) := by
    rw [← Int.add_mul]; congr 1; omega
  omega

/-- Exact 3-term cancellation of `rookA` coefficients at `y_{p + 2}` for `p + 1 ≤ r` and `p + 3 ≤ k`. -/
theorem rookA_three_term_cancel (r k p : Nat) (hp_r : p + 1 ≤ r) (hp_k : p + 3 ≤ k) :
    ((r : Int) - (p : Int)) * rookA r k p
    - ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1)
    + ((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2) = 0 := by
  have hff1 : fallingFact r (p + 1) = fallingFact r p * (r - p) := rfl
  have hff2 : fallingFact r (p + 2) = fallingFact r (p + 1) * (r - (p + 1)) := rfl
  let a : Nat := r - (p + 1)
  let b : Nat := k - (p + 3)
  have hrm0 : r - p = a + 1 := by omega
  have hrm1 : r - (p + 1) = a := rfl
  have hrm2 : r - (p + 2) = a - 1 := by omega
  have hkb0 : (k : Int) - 2 - (p : Int) = (b : Int) + 1 := by omega
  have hkb1 : (k : Int) - 2 - ((p + 1 : Nat) : Int) = (b : Int) := by omega
  have hkb2 : (k : Int) - 2 - ((p + 2 : Nat) : Int) = (b : Int) - 1 := by omega
  have hrec := rookZ_three_term a b
  have hfac0 : ((r : Int) - (p : Int)) * rookA r k p =
      (fallingFact r (p + 1) : Int) * rookZ (a + 1) ((b : Int) + 1) := by
    unfold rookA
    rw [hrm0, hkb0, hff1, Int.natCast_mul]
    have hsub : ((r - p : Nat) : Int) = (r : Int) - (p : Int) := by omega
    rw [hsub]; ac_rfl
  have hfac1 : ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1) =
      (fallingFact r (p + 1) : Int) * (((a : Int) + (b : Int) + 2) * rookZ a (b : Int)) := by
    unfold rookA
    rw [hrm1, hkb1]
    have hc : (k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int) = (a : Int) + (b : Int) + 2 := by omega
    rw [hc]; ac_rfl
  have hfac2 : ((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2) =
      (fallingFact r (p + 1) : Int) * ((a : Int) * (b : Int) * rookZ (a - 1) ((b : Int) - 1)) := by
    unfold rookA
    rw [hrm2, hkb2, hff2, Int.natCast_mul]
    have hsub : ((r - (p + 1) : Nat) : Int) = (a : Int) := rfl
    have hc : (k : Int) - 1 - ((p + 2 : Nat) : Int) = (b : Int) := by omega
    rw [hsub, hc]; ac_rfl
  rw [hfac0, hfac1, hfac2]
  have hzero : rookZ (a + 1) ((b : Int) + 1)
      - ((a : Int) + (b : Int) + 2) * rookZ a (b : Int)
      + (a : Int) * (b : Int) * rookZ (a - 1) ((b : Int) - 1) = 0 := by omega
  calc (fallingFact r (p + 1) : Int) * rookZ (a + 1) ((b : Int) + 1)
      - (fallingFact r (p + 1) : Int) * (((a : Int) + (b : Int) + 2) * rookZ a (b : Int))
      + (fallingFact r (p + 1) : Int) * ((a : Int) * (b : Int) * rookZ (a - 1) ((b : Int) - 1))
    _ = (fallingFact r (p + 1) : Int) * (rookZ (a + 1) ((b : Int) + 1)
        - ((a : Int) + (b : Int) + 2) * rookZ a (b : Int)
        + (a : Int) * (b : Int) * rookZ (a - 1) ((b : Int) - 1)) := by
          rw [Int.mul_add, Int.mul_sub]
    _ = (fallingFact r (p + 1) : Int) * 0 := by rw [hzero]
    _ = 0 := Int.mul_zero _

/-- Exact boundary cancellation at `y_{r + 1}` when `k ≥ r + 1` and `r ≥ 1`:
    `1 * A_{r - 1} - (k - r) * A_r = 0`. -/
theorem rookA_top_cancel (r k : Nat) (hr : 1 ≤ r) (hk : r + 1 ≤ k) :
    ((r : Int) - ((r - 1 : Nat) : Int)) * rookA r k (r - 1)
    - ((k : Int) + (r : Int) - 2 * (r : Int)) * rookA r k r = 0 := by
  have hff : fallingFact r r = fallingFact r (r - 1) * (r - (r - 1)) := by
    cases r with
    | zero => omega
    | succ r' => rfl
  have h1 : r - (r - 1) = 1 := by omega
  rw [h1, Nat.mul_one] at hff
  unfold rookA
  rw [hff, h1, Nat.sub_self, rookZ_zero_left]
  have hrz1 : rookZ 1 ((k : Int) - 2 - ((r - 1 : Nat) : Int)) = ((k : Int) - (r : Int)) := by
    have hnat : (k : Int) - 2 - ((r - 1 : Nat) : Int) = ((k - r - 1 : Nat) : Int) := by omega
    rw [hnat, rookZ_of_nat 1 (k - r - 1), rookBoard_one_left]
    omega
  rw [hrz1]
  have hc1 : (r : Int) - ((r - 1 : Nat) : Int) = 1 := by omega
  have hc2 : (k : Int) + (r : Int) - 2 * (r : Int) = (k : Int) - (r : Int) := by omega
  rw [hc1, hc2, Int.one_mul, Int.mul_one]
  have hcomm : ((k : Int) - (r : Int)) * (fallingFact r (r - 1) : Int) =
      (fallingFact r (r - 1) : Int) * ((k : Int) - (r : Int)) := Int.mul_comm _ _
  rw [hcomm]; omega

/-- Exact coefficient of `y 1` for EVERY `r : Nat` and `k ≥ 2`:
    `((k + r) * A_0 - (k - 2) * A_1) = rookBoard (k - 1) (r + 1)`. -/
theorem rookA_y1_coeff (r k : Nat) (hk : 2 ≤ k) :
    ((k : Int) + (r : Int)) * rookA r k 0 - ((k : Int) - 2) * rookA r k 1 =
    (rookBoard (k - 1) (r + 1) : Int) := by
  have hrec := rookZ_three_term r (k - 2)
  have hkb : ((k - 2 : Nat) : Int) + 1 = ((k - 1 : Nat) : Int) := by omega
  rw [hkb, rookZ_of_nat (r + 1) (k - 1), rookBoard_symm (r + 1) (k - 1)] at hrec
  unfold rookA
  have hff0 : (fallingFact r 0 : Int) = 1 := rfl
  have hff1 : (fallingFact r 1 : Int) = (r : Int) := by
    have h : fallingFact r 1 = 1 * (r - 0) := rfl
    rw [h, Nat.one_mul, Nat.sub_zero]
  rw [hff0, hff1, Int.one_mul, Nat.sub_zero]
  have hz0 : (k : Int) - 2 - ((0 : Nat) : Int) = ((k - 2 : Nat) : Int) := by omega
  have hz1 : (k : Int) - 2 - ((1 : Nat) : Int) = ((k - 2 : Nat) : Int) - 1 := by omega
  rw [hz0, hz1]
  have hsum : ((r : Int) + ((k - 2 : Nat) : Int) + 2) = (k : Int) + (r : Int) := by omega
  have hk2 : (k : Int) - 2 = ((k - 2 : Nat) : Int) := by omega
  rw [hsum] at hrec
  rw [hk2]
  have hc : ((k - 2 : Nat) : Int) * ((r : Int) * rookZ (r - 1) (((k - 2 : Nat) : Int) - 1)) =
      (r : Int) * ((k - 2 : Nat) : Int) * rookZ (r - 1) (((k - 2 : Nat) : Int) - 1) := by ac_rfl
  rw [hc]
  omega

/-- Exact coefficient of `y 0` for EVERY `r : Nat` and `k ≥ 2`:
    `(k - 1) * A_0 = (k - 1) * rookBoard (k - 2) r`. -/
theorem rookA_y0_coeff (r k : Nat) (hk : 2 ≤ k) :
    ((k : Int) - 1) * rookA r k 0 = (((k - 1) * rookBoard (k - 2) r : Nat) : Int) := by
  unfold rookA
  have hff0 : (fallingFact r 0 : Int) = 1 := rfl
  rw [hff0, Int.one_mul, Nat.sub_zero]
  have hz0 : (k : Int) - 2 - ((0 : Nat) : Int) = ((k - 2 : Nat) : Int) := by omega
  rw [hz0, rookZ_of_nat r (k - 2), rookBoard_symm r (k - 2), Int.natCast_mul]
  have hk1 : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
  rw [hk1]

/-- **Partial-Sum Telescoping Identity for `∑_{m=0}^{L} A_m * S_m`** (`L ≤ r`):
    For EVERY `L ≤ r`, if `L ≤ k - 2` (or `y t = 0` for `t ≥ k`), all intermediate terms
    `y 2, ..., y L` cancel identically! -/
theorem sum_rookA_innerS_telescoping (r k : Nat) (hk : 2 ≤ k) (y : Nat → Int) :
    ∀ L : Nat, L ≤ r → (L + 1 ≤ k ∨ ∀ t, k ≤ t → y t = 0) →
      sumR (L + 1) (fun m => rookA r k m * innerS r k m y) =
      (((k - 1) * rookBoard (k - 2) r : Nat) : Int) * y 0
      - (rookBoard (k - 1) (r + 1) : Int) * y 1
      + (if L = 0 then
          -(((k : Int) - 2) * rookA r k 1 * y 1) + ((r : Int) * rookA r k 0) * y 2
        else
          (((r : Int) - ((L - 1 : Nat) : Int)) * rookA r k (L - 1)
            - ((k : Int) + (r : Int) - 2 * (L : Int)) * rookA r k L) * y (L + 1)
          + ((r : Int) - (L : Int)) * rookA r k L * y (L + 2)) := by
  intro L
  induction L with
  | zero =>
    intro _ _
    simp only [sumR, Int.zero_add, ↓reduceIte, innerS]
    have h0 := rookA_y0_coeff r k hk
    have h1 := rookA_y1_coeff r k hk
    simp only [Int.ofNat_zero, Int.sub_zero, Int.mul_zero, Int.mul_add, Int.mul_sub]
    have c0 : rookA r k 0 * (((k : Int) - 1) * y 0) = (((k : Int) - 1) * rookA r k 0) * y 0 := by ac_rfl
    have c1 : rookA r k 0 * (((k : Int) + (r : Int)) * y 1) = (((k : Int) + (r : Int)) * rookA r k 0) * y 1 := by ac_rfl
    have c2 : rookA r k 0 * ((r : Int) * y 2) = ((r : Int) * rookA r k 0) * y 2 := by ac_rfl
    rw [c0, c1, c2, h0]
    have hy1 : (((k : Int) + (r : Int)) * rookA r k 0) * y 1 =
        (rookBoard (k - 1) (r + 1) : Int) * y 1 + (((k : Int) - 2) * rookA r k 1) * y 1 := by
      rw [← Int.add_mul]; congr 1; omega
    rw [hy1]
    omega
  | succ L ih =>
    intro hLr hcond
    have hcond_prev : L + 1 ≤ k ∨ ∀ t, k ≤ t → y t = 0 := by
      rcases hcond with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr h2
    have hprev := ih (by omega) hcond_prev
    rw [sumR_step (L + 1) (fun m => rookA r k m * innerS r k m y), hprev]
    have hne : L + 1 ≠ 0 := Nat.succ_ne_zero L
    simp only [hne, ↓reduceIte]
    have hsub : L + 1 - 1 = L := by omega
    rw [hsub]
    unfold innerS
    simp only [Int.mul_add, Int.mul_sub]
    have ct0 : rookA r k (L + 1) * (((k : Int) - 1 - ((L + 1 : Nat) : Int)) * y (L + 1)) =
        (((k : Int) - 1 - ((L + 1 : Nat) : Int)) * rookA r k (L + 1)) * y (L + 1) := by ac_rfl
    have ct1 : rookA r k (L + 1) * (((k : Int) + (r : Int) - 2 * ((L + 1 : Nat) : Int)) * y (L + 2)) =
        (((k : Int) + (r : Int) - 2 * ((L + 1 : Nat) : Int)) * rookA r k (L + 1)) * y (L + 2) := by ac_rfl
    have ct2 : rookA r k (L + 1) * (((r : Int) - ((L + 1 : Nat) : Int)) * y (L + 3)) =
        (((r : Int) - ((L + 1 : Nat) : Int)) * rookA r k (L + 1)) * y (L + 3) := by ac_rfl
    rw [ct0, ct1, ct2]
    cases L with
    | zero =>
      simp only [↓reduceIte, Int.ofNat_zero, Int.sub_zero]
      have h01 : (0 + 1 : Nat) = 1 := rfl
      have h02 : (0 + 2 : Nat) = 2 := rfl
      have h03 : (0 + 3 : Nat) = 3 := rfl
      rw [h01, h02, h03]
      have hc0 : ((k : Int) - 1 - ((1 : Nat) : Int)) = (k : Int) - 2 := by omega
      rw [hc0]
      have hcomb : ((r : Int) * rookA r k 0) * y 2
          - (((k : Int) + (r : Int) - 2 * ((1 : Nat) : Int)) * rookA r k 1) * y 2 =
          ((r : Int) * rookA r k 0 - ((k : Int) + (r : Int) - 2 * ((1 : Nat) : Int)) * rookA r k 1) * y 2 :=
        (Int.sub_mul ((r : Int) * rookA r k 0) (((k : Int) + (r : Int) - 2 * ((1 : Nat) : Int)) * rookA r k 1) (y 2)).symm
      omega
    | succ p =>
      have hpne : p + 1 ≠ 0 := Nat.succ_ne_zero p
      simp only [hpne, ↓reduceIte]
      have hpsub : p + 1 - 1 = p := by omega
      rw [hpsub]
      have hkill' : ((((r : Int) - (p : Int)) * rookA r k p
          - ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1))
          + ((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 2) = 0 := by
        by_cases hpk : p + 3 ≤ k
        · rw [rookA_three_term_cancel r k p (by omega) hpk, Int.zero_mul]
        · rcases hcond with hle | hyz
          · omega
          · rw [hyz (p + 2) (by omega), Int.mul_zero]
      have hgroup : (((r : Int) - (p : Int)) * rookA r k p
          - ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1)) * y (p + 2)
          + (((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 2) = 0 := by
        rw [← Int.add_mul]; exact hkill'
      have hcomb2 : (((r : Int) - ((p + 1 : Nat) : Int)) * rookA r k (p + 1)) * y (p + 3)
          - (((k : Int) + (r : Int) - 2 * ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 3) =
          (((r : Int) - ((p + 1 : Nat) : Int)) * rookA r k (p + 1)
            - ((k : Int) + (r : Int) - 2 * ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 3) :=
        (Int.sub_mul (((r : Int) - ((p + 1 : Nat) : Int)) * rookA r k (p + 1))
          (((k : Int) + (r : Int) - 2 * ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) (y (p + 3))).symm
      have hp2 : p + 1 + 1 = p + 2 := rfl
      have hp3 : p + 1 + 2 = p + 3 := rfl
      have hp4 : p + 1 + 3 = p + 4 := rfl
      rw [hp2, hp3, hp4]
      omega

/-- Core interchange identity:
    `∑_{i=0}^{r} w(r, k, i) * C_i(r, k; y) = ∑_{m=0}^{r} A_m(r, k) * S_m(r, k; y)`. -/
theorem dual_sum_eq_innerS_sum (r k : Nat) (y : Nat → Int) :
    sumR (r + 1) (fun i => rookDualWeight r k i * saConstraint r k i y) =
    sumR (r + 1) (fun m => rookA r k m * innerS r k m y) := by
  have h1 : sumR (r + 1) (fun i => rookDualWeight r k i * saConstraint r k i y) =
      sumR (r + 1) (fun i => sumR (i + 1) (fun m =>
        (rookA r k m * (binom (r - m) (i - m) : Int)) * saConstraint r k i y)) := by
    apply sumR_congr; intro i _
    unfold rookDualWeight
    rw [← sumR_mul_right]
  rw [h1, sumR_tri_swap]
  apply sumR_congr
  intro m hm
  have hinner : sumR (r + 1 - m) (fun u =>
      (rookA r k m * (binom (r - m) (m + u - m) : Int)) * saConstraint r k (m + u) y) =
      rookA r k m * sumR (r + 1 - m) (fun u =>
        (binom (r - m) u : Int) * saConstraint r k (m + u) y) := by
    rw [← sumR_mul_left]
    apply sumR_congr; intro u _
    have hsub : m + u - m = u := by omega
    rw [hsub, Int.mul_assoc]
  rw [hinner, inner_sum_eq_S r k m (by omega) y]

/-- **MAIN THEOREM 1 (UNIVERSAL SUB-DIAGONAL & CRITICAL-DIAGONAL RING IDENTITY)**:
    For **EVERY** Sherali-Adams round `r : Nat`, **EVERY** `k ≥ r + 1` (covering both the entire
    sub-diagonal `r ≤ k - 2` AND the critical diagonal `r = k - 1`), and **EVERY** sequence
    `y : Nat → Int`:
    ```
    ∑_{i=0}^{r} w(r, k, i) * C_i(r, k; y)
      = (k - 1) * rookBoard (k - 2) r * y 0 - rookBoard (k - 1) (r + 1) * y 1.
    ``` -/
theorem universal_rook_identity_le (r k : Nat) (hk2 : 2 ≤ k) (hkr : r + 1 ≤ k) (y : Nat → Int) :
    sumR (r + 1) (fun i => rookDualWeight r k i * saConstraint r k i y) =
    (((k - 1) * rookBoard (k - 2) r : Nat) : Int) * y 0
    - (rookBoard (k - 1) (r + 1) : Int) * y 1 := by
  rw [dual_sum_eq_innerS_sum]
  have htel := sum_rookA_innerS_telescoping r k hk2 y r (Nat.le_refl r) (Or.inl hkr)
  rw [htel]
  cases r with
  | zero =>
    simp only [↓reduceIte, Int.ofNat_zero, Int.zero_mul]
    have hff : fallingFact 0 1 = 0 := rfl
    have ha1 : rookA 0 k 1 = 0 := by unfold rookA; rw [hff]; simp
    rw [ha1]; omega
  | succ r' =>
    have hne : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
    simp only [hne, ↓reduceIte]
    have htop := rookA_top_cancel (r' + 1) k (by omega) hkr
    have hsub : ((r' + 1 : Nat) : Int) - ((r' + 1 : Nat) : Int) = 0 := by omega
    rw [htop, hsub, Int.zero_mul, Int.zero_mul, Int.zero_mul]
    omega

/-- **MAIN THEOREM 2 (UNIVERSAL FULL-PLANE IDENTITY ACROSS ALL `(r, k)` WITH `k ≥ 2`)**:
    For **EVERY** `r : Nat` and **EVERY** `k ≥ 2` (sub-diagonal, critical diagonal, AND
    super-critical `r ≥ k`), if `∀ t, k ≤ t → y t = 0`:
    ```
    ∑_{i=0}^{min r (k - 1)} w(r, k, i) * C_i(r, k; y)
      = (k - 1) * rookBoard (k - 2) r * y 0 - rookBoard (k - 1) (r + 1) * y 1.
    ``` -/
theorem universal_rook_identity_all_r_k (r k : Nat) (hk : 2 ≤ k) (y : Nat → Int)
    (hyz : ∀ t, k ≤ t → y t = 0) :
    sumR (min r (k - 1) + 1) (fun i => rookDualWeight r k i * saConstraint r k i y) =
    (((k - 1) * rookBoard (k - 2) r : Nat) : Int) * y 0
    - (rookBoard (k - 1) (r + 1) : Int) * y 1 := by
  -- First show `∑_{i=0}^{min r (k-1)} = ∑_{i=0}^{r}` because `saConstraint r k i y = 0` for `i ≥ k`!
  have htrunc : sumR (min r (k - 1) + 1) (fun i => rookDualWeight r k i * saConstraint r k i y) =
      sumR (r + 1) (fun i => rookDualWeight r k i * saConstraint r k i y) := by
    by_cases hle : r ≤ k - 1
    · have hmin : min r (k - 1) = r := Nat.min_eq_left hle
      rw [hmin]
    · have hmin : min r (k - 1) = k - 1 := Nat.min_eq_right (by omega)
      rw [hmin]
      have hsplit : r + 1 = (k - 1 + 1) + (r - (k - 1)) := by omega
      have hsp := sumR_split (k - 1 + 1) (r - (k - 1)) (fun i => rookDualWeight r k i * saConstraint r k i y)
      rw [← hsplit] at hsp
      have htail : sumR (r - (k - 1)) (fun j =>
          rookDualWeight r k (k - 1 + 1 + j) * saConstraint r k (k - 1 + 1 + j) y) = 0 := by
        have hz : sumR (r - (k - 1)) (fun j =>
            rookDualWeight r k (k - 1 + 1 + j) * saConstraint r k (k - 1 + 1 + j) y) =
            sumR (r - (k - 1)) (fun _ => (0 : Int)) := by
          apply sumR_congr; intro j _
          unfold saConstraint
          rw [fwdDiff_zero_of_ge hyz _ _ (by omega), fwdDiff_zero_of_ge hyz _ _ (by omega)]
          simp
        rw [hz, sumR_zero]
      rw [hsp, htail, Int.add_zero]
  rw [htrunc, dual_sum_eq_innerS_sum]
  have htel := sum_rookA_innerS_telescoping r k hk y r (Nat.le_refl r) (Or.inr hyz)
  rw [htel]
  cases r with
  | zero =>
    simp only [↓reduceIte, Int.ofNat_zero, Int.zero_mul]
    have hff : fallingFact 0 1 = 0 := rfl
    have ha1 : rookA 0 k 1 = 0 := by unfold rookA; rw [hff]; simp
    rw [ha1]; omega
  | succ r' =>
    have hne : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
    simp only [hne, ↓reduceIte]
    have hsub : ((r' + 1 : Nat) : Int) - ((r' + 1 : Nat) : Int) = 0 := by omega
    rw [hsub, Int.zero_mul, Int.zero_mul]
    by_cases hkr : r' + 2 ≤ k
    · have htop := rookA_top_cancel (r' + 1) k (by omega) hkr
      rw [htop, Int.zero_mul]; omega
    · rw [hyz (r' + 2) (by omega), Int.mul_zero]; omega

/-! ## Section 5. Bridge to `RookFolnerSA.SARoundSymFeasible` — Exact Zero-Gap All-`(r, k)` Duality -/

private def iotaFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: iotaFrom (start + 1) n

private theorem iotaFrom_length (start n : Nat) : (iotaFrom start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [iotaFrom, ih]

private theorem mem_iotaFrom (start n x : Nat) :
    x ∈ iotaFrom start n ↔ start ≤ x ∧ x < start + n := by
  induction n generalizing start with
  | zero =>
    simp only [iotaFrom, List.not_mem_nil, Nat.add_zero]
    constructor
    · intro h; exact False.elim h
    · intro ⟨h1, h2⟩; omega
  | succ n ih =>
    simp only [iotaFrom, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl heq => omega
      | inr h2 => omega
    · intro ⟨h1, h2⟩
      by_cases hx : x = start
      · exact Or.inl hx
      · exact Or.inr ⟨by omega, by omega⟩

private theorem iotaFrom_nodup (start n : Nat) : (iotaFrom start n).Nodup := by
  induction n generalizing start with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (start + 1)⟩
    intro hmem
    have := (mem_iotaFrom (start + 1) n start).mp hmem
    omega

/-- Evaluating `saAtom y I J` on a cardinality-symmetric `y` (where `y S = c S.length` on `Nodup`
    lists inside `[0, N)` of length `≤ r + 1`) yields `fwdDiff c I.length J.length`. -/
theorem saAtom_eq_fwdDiff {N r : Nat} {y : List Nat → Int} {c : Nat → Int}
    (hsym : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < N) → S.length ≤ r + 1 → y S = c S.length) :
    ∀ J I : List Nat, I.Nodup → J.Nodup → (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) →
      (∀ x ∈ I, x ∉ J) → I.length + J.length ≤ r + 1 →
      saAtom y I J = fwdDiff c I.length J.length
  | [], I, hInd, _, hIlt, _, _, hlen => by
    simp only [saAtom, List.length_nil, fwdDiff]
    exact hsym I hInd hIlt (by simpa using hlen)
  | j :: Js, I, hInd, hJnd, hIlt, hJlt, hdisj, hlen => by
    have hj_not_Js : j ∉ Js := (List.nodup_cons.mp hJnd).1
    have hJs_nd : Js.Nodup := (List.nodup_cons.mp hJnd).2
    have hj_not_I : j ∉ I := fun hmem => hdisj j hmem (List.mem_cons_self ..)
    have hdisj1 : ∀ x ∈ I, x ∉ Js := fun x hx hmem => hdisj x hx (List.mem_cons_of_mem j hmem)
    have hdisj2 : ∀ x ∈ (j :: I), x ∉ Js := by
      intro x hx hmem
      cases List.mem_cons.mp hx with
      | inl heq => exact hj_not_Js (heq ▸ hmem)
      | inr hxI => exact hdisj1 x hxI hmem
    have hjI_nd : (j :: I).Nodup := List.nodup_cons.mpr ⟨hj_not_I, hInd⟩
    have hjI_lt : ∀ x ∈ (j :: I), x < N := by
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => rw [heq]; exact hJlt j (List.mem_cons_self ..)
      | inr hxI => exact hIlt x hxI
    have hJs_lt : ∀ x ∈ Js, x < N := fun x hx => hJlt x (List.mem_cons_of_mem j hx)
    have hlen1 : I.length + Js.length ≤ r + 1 := by
      simp only [List.length_cons] at hlen; omega
    have hlen2 : (j :: I).length + Js.length ≤ r + 1 := by
      simp only [List.length_cons] at hlen ⊢; omega
    simp only [saAtom, List.length_cons, fwdDiff]
    rw [saAtom_eq_fwdDiff hsym Js I hInd hJs_nd hIlt hJs_lt hdisj1 hlen1,
        saAtom_eq_fwdDiff hsym Js (j :: I) hjI_nd hJs_nd hjI_lt hJs_lt hdisj2 hlen2]
    rfl

/-- Cardinality-symmetric predicate on `[0, N)` up to order `r + 1`. -/
def CardSym (N r : Nat) (y : List Nat → Int) (c : Nat → Int) : Prop :=
  ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < N) → S.length ≤ r + 1 → y S = c S.length

/-- Helper: extract `0 ≤ saConstraint r k i c` from `SARoundSymFeasible` on `[0, N)` (`N ≥ k + r`)
    using the progression `P = {0, 1, ..., k - 1}`, `I = {0, ..., i - 1} ⊆ P`, and
    `J = {k, ..., k + r - i - 1}` disjoint from `P`. -/
theorem cardSym_extract_saConstraint {k r N D : Nat} {y : List Nat → Int} {c : Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hsym : CardSym N r y c)
    (hk : 2 ≤ k) (hN : k + r ≤ N) {i : Nat} (hir : i ≤ r) (hik : i ≤ k - 1) :
    0 ≤ saConstraint r k i c := by
  let I : List Nat := iotaFrom 0 i
  let J : List Nat := iotaFrom k (r - i)
  have hI_nd : I.Nodup := iotaFrom_nodup 0 i
  have hJ_nd : J.Nodup := iotaFrom_nodup k (r - i)
  have hI_len : I.length = i := iotaFrom_length 0 i
  have hJ_len : J.length = r - i := iotaFrom_length k (r - i)
  have hI_lt : ∀ x ∈ I, x < N := by
    intro x hx; have := (mem_iotaFrom 0 i x).mp hx; omega
  have hJ_lt : ∀ x ∈ J, x < N := by
    intro x hx; have := (mem_iotaFrom k (r - i) x).mp hx; omega
  have hdisj : ∀ x ∈ I, x ∉ J := by
    intro x hxI hxJ
    have h1 := (mem_iotaFrom 0 i x).mp hxI
    have h2 := (mem_iotaFrom k (r - i) x).mp hxJ
    omega
  have hlen : I.length + J.length ≤ r := by omega
  have hap := h.ap_lift_nonneg 0 1 I J (by omega) (by omega) hI_nd hJ_nd hI_lt hJ_lt hdisj hlen
  have hA0 : saAtom y I J = fwdDiff c i (r - i) := by
    have := saAtom_eq_fwdDiff hsym J I hI_nd hJ_nd hI_lt hJ_lt hdisj (by omega)
    simpa [hI_len, hJ_len] using this
  have hsum_eq : sumR k (fun t => saAtomMulX y I J (0 + t * 1)) =
      (i : Int) * fwdDiff c i (r - i) + ((k - i : Nat) : Int) * fwdDiff c (i + 1) (r - i) := by
    have hsplit : k = i + (k - i) := by omega
    have hsp := sumR_split i (k - i) (fun t => saAtomMulX y I J (0 + t * 1))
    rw [← hsplit] at hsp
    rw [hsp]
    have hpart1 : sumR i (fun t => saAtomMulX y I J (0 + t * 1)) = (i : Int) * fwdDiff c i (r - i) := by
      have hc : sumR i (fun t => saAtomMulX y I J (0 + t * 1)) =
          sumR i (fun _ => fwdDiff c i (r - i)) := by
        apply sumR_congr; intro t ht
        unfold saAtomMulX
        have hmem : 0 + t * 1 ∈ I := (mem_iotaFrom 0 i (0 + t * 1)).mpr ⟨by omega, by omega⟩
        simp only [hmem, ↓reduceIte, hA0]
      rw [hc, sumR_const_val]
    have hpart2 : sumR (k - i) (fun j => saAtomMulX y I J (0 + (i + j) * 1)) =
        ((k - i : Nat) : Int) * fwdDiff c (i + 1) (r - i) := by
      have hc : sumR (k - i) (fun j => saAtomMulX y I J (0 + (i + j) * 1)) =
          sumR (k - i) (fun _ => fwdDiff c (i + 1) (r - i)) := by
        apply sumR_congr; intro j hj
        unfold saAtomMulX
        have ht_notI : 0 + (i + j) * 1 ∉ I := by
          intro hmem; have := (mem_iotaFrom 0 i _).mp hmem; omega
        have ht_notJ : 0 + (i + j) * 1 ∉ J := by
          intro hmem; have := (mem_iotaFrom k (r - i) _).mp hmem; omega
        simp only [ht_notI, ht_notJ, ↓reduceIte]
        have hnd' : ((0 + (i + j) * 1) :: I).Nodup := List.nodup_cons.mpr ⟨ht_notI, hI_nd⟩
        have hlt' : ∀ x ∈ ((0 + (i + j) * 1) :: I), x < N := by
          intro x hx
          cases List.mem_cons.mp hx with
          | inl heq => omega
          | inr hxI => exact hI_lt x hxI
        have hdisj' : ∀ x ∈ ((0 + (i + j) * 1) :: I), x ∉ J := by
          intro x hx hxJ
          cases List.mem_cons.mp hx with
          | inl heq => exact ht_notJ (heq ▸ hxJ)
          | inr hxI => exact hdisj x hxI hxJ
        have hlen' : ((0 + (i + j) * 1) :: I).length + J.length ≤ r + 1 := by
          simp only [List.length_cons, hI_len, hJ_len]; omega
        have heq := saAtom_eq_fwdDiff hsym J ((0 + (i + j) * 1) :: I) hnd' hJ_nd hlt' hJ_lt hdisj' hlen'
        simpa [List.length_cons, hI_len, hJ_len] using heq
      rw [hc, sumR_const_val]
    rw [hpart1, hpart2]
  rw [hA0, hsum_eq] at hap
  unfold saConstraint
  have hki : ((k - i : Nat) : Int) = (k : Int) - (i : Int) := by omega
  have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hki, hk1] at hap
  have hsub : ((k : Int) - 1 - (i : Int)) * fwdDiff c i (r - i) =
      ((k : Int) - 1) * fwdDiff c i (r - i) - (i : Int) * fwdDiff c i (r - i) := by
    rw [Int.sub_mul]
  omega

/-- Extract `c t = 0` for all `k ≤ t ≤ r + 1` in the super-critical regime `r ≥ k - 1`
    directly from `SARoundSymFeasible` (`ap_lift_nonneg` at `|I| = k - 1, J = []` + monotonicity). -/
theorem cardSym_vanish_ge_k {k r N D : Nat} {y : List Nat → Int} {c : Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hsym : CardSym N r y c)
    (hk : 2 ≤ k) (hN : k + r ≤ N) (hkr : k - 1 ≤ r) :
    ∀ t, k ≤ t → t ≤ r + 1 → c t = 0 := by
  have hck_le : c k ≤ 0 := by
    let I : List Nat := iotaFrom 0 (k - 1)
    have hI_nd : I.Nodup := iotaFrom_nodup 0 (k - 1)
    have hI_len : I.length = k - 1 := iotaFrom_length 0 (k - 1)
    have hI_lt : ∀ x ∈ I, x < N := by
      intro x hx; have := (mem_iotaFrom 0 (k - 1) x).mp hx; omega
    have hap := h.ap_lift_nonneg 0 1 I [] (by omega) (by omega) hI_nd List.nodup_nil hI_lt
      (by simp) (by simp) (by simp [hI_len]; omega)
    have hA0 : saAtom y I [] = c (k - 1) := by
      simp only [saAtom]; rw [hsym I hI_nd hI_lt (by omega), hI_len]
    have hsum : sumR k (fun t => saAtomMulX y I [] (0 + t * 1)) =
        ((k - 1 : Nat) : Int) * c (k - 1) + c k := by
      have hk_sp : k = (k - 1) + 1 := by omega
      have hst := sumR_step (k - 1) (fun t => saAtomMulX y I [] (0 + t * 1))
      rw [← hk_sp] at hst
      rw [hst]
      have hlast_not : 0 + (k - 1) * 1 ∉ I := by
        intro hmem; have := (mem_iotaFrom 0 (k - 1) _).mp hmem; omega
      have hlast : saAtomMulX y I [] (0 + (k - 1) * 1) = c k := by
        unfold saAtomMulX
        simp only [hlast_not, List.not_mem_nil, ↓reduceIte, saAtom]
        have hnd' : ((0 + (k - 1) * 1) :: I).Nodup := List.nodup_cons.mpr ⟨hlast_not, hI_nd⟩
        have hlt' : ∀ x ∈ ((0 + (k - 1) * 1) :: I), x < N := by
          intro x hx; cases List.mem_cons.mp hx with | inl heq => omega | inr hxI => exact hI_lt x hxI
        rw [hsym _ hnd' hlt' (by simp [hI_len]; omega)]
        have hl : ((0 + (k - 1) * 1) :: I).length = k := by simp [hI_len]; omega
        rw [hl]
      rw [hlast]
      have hpref : sumR (k - 1) (fun t => saAtomMulX y I [] (0 + t * 1)) =
          ((k - 1 : Nat) : Int) * c (k - 1) := by
        have hc : sumR (k - 1) (fun t => saAtomMulX y I [] (0 + t * 1)) =
            sumR (k - 1) (fun _ => c (k - 1)) := by
          apply sumR_congr; intro t ht
          unfold saAtomMulX
          have hmem : 0 + t * 1 ∈ I := (mem_iotaFrom 0 (k - 1) _).mpr ⟨by omega, by omega⟩
          simp only [hmem, ↓reduceIte, hA0]
        rw [hc, sumR_const_val]
      rw [hpref]
    rw [hA0, hsum] at hap
    omega
  -- Monotonicity `0 ≤ c t` and `c (t + 1) ≤ c t` for `t ≤ r + 1`:
  have hc_nn : ∀ t, t ≤ r + 1 → 0 ≤ c t := by
    intro t ht
    let S := iotaFrom 0 t
    have hS_nd : S.Nodup := iotaFrom_nodup 0 t
    have hS_len : S.length = t := iotaFrom_length 0 t
    have hS_lt : ∀ x ∈ S, x < N := by intro x hx; have := (mem_iotaFrom 0 t x).mp hx; omega
    have ha := h.atom_nonneg S [] hS_nd List.nodup_nil hS_lt (by simp) (by simp)
      (by simp only [List.length_nil, hS_len]; omega)
    simp only [saAtom] at ha
    rw [hsym S hS_nd hS_lt (by rw [hS_len]; exact ht), hS_len] at ha
    exact ha
  have hc_mono : ∀ t, t + 1 ≤ r + 1 → c (t + 1) ≤ c t := by
    intro t ht
    let S := iotaFrom 0 t
    have hS_nd : S.Nodup := iotaFrom_nodup 0 t
    have hS_len : S.length = t := iotaFrom_length 0 t
    have hS_lt : ∀ x ∈ S, x < N := by intro x hx; have := (mem_iotaFrom 0 t x).mp hx; omega
    have hnot : t ∉ S := by intro hmem; have := (mem_iotaFrom 0 t t).mp hmem; omega
    have ha := h.atom_nonneg S [t] hS_nd (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      hS_lt (by intro x hx; simp at hx; omega)
      (by intro x hx hmem; simp at hmem; exact hnot (hmem ▸ hx))
      (by simp only [List.length_cons, List.length_nil, hS_len]; omega)
    simp only [saAtom] at ha
    have h1 := hsym S hS_nd hS_lt (by rw [hS_len]; omega)
    have h2 := hsym (t :: S) (List.nodup_cons.mpr ⟨hnot, hS_nd⟩)
      (by intro x hx; cases List.mem_cons.mp hx with | inl heq => omega | inr hxS => exact hS_lt x hxS)
      (by simp only [List.length_cons, hS_len]; exact ht)
    rw [h1, h2, hS_len, List.length_cons, hS_len] at ha
    omega
  intro t hkt htr
  have hle_ck : c t ≤ c k := by
    have hd : ∃ d, t = k + d := ⟨t - k, by omega⟩
    rcases hd with ⟨d, rfl⟩
    induction d with
    | zero => exact Int.le_refl _
    | succ d ihd =>
      have h1 := hc_mono (k + d) (by omega)
      have h2 := ihd (by omega)
      have hadd : k + (d + 1) = k + d + 1 := by omega
      rw [hadd]
      omega
  have hnn := hc_nn t htr
  omega

/-- **MAIN THEOREM 3 (UNIVERSAL ALL-ROUND, ALL-`k` CARDINALITY-SYMMETRIC ROOK DUALITY)**:
    For **EVERY** Sherali-Adams round `r : Nat`, **EVERY** `k ≥ 3`, and **EVERY** `N ≥ k + r`:
    1. **Exact Upper Bound:** Every cardinality-symmetric `SARoundSymFeasible k r N D y`
       pseudo-distribution (`CardSym N r y c`) satisfies
       `rookD k r * c 1 ≤ rookNum k r * D`, i.e.,
       `rookD k r * sumR N (fun i => y [i]) ≤ rookNum k r * N * D`.
    2. **Exact Matching Lower Bound:** `rookY k r` attains exact equality for EVERY `N : Nat`! -/
theorem universal_card_sym_sa_rook_exact (r k N : Nat) (hk : 3 ≤ k) (hN : k + r ≤ N) :
    (∀ (D : Nat) (y : List Nat → Int) (c : Nat → Int),
      SARoundSymFeasible k r N D y → CardSym N r y c →
      (rookD k r : Int) * sumR N (fun i => y [i]) ≤ (rookNum k r : Int) * (N : Int) * (D : Int)) ∧
    (SARoundSymFeasible k r N (rookD k r) (rookY k r) ∧
      sumR N (fun i => rookY k r [i]) = (rookNum k r : Int) * (N : Int)) := by
  constructor
  · intro D y c h hsym
    have hc0 : c 0 = (D : Int) := by
      have h0 := hsym [] List.nodup_nil (by simp) (by simp)
      rw [h.y_empty] at h0
      exact h0.symm
    -- Define truncated sequence `c'` matching `c` on `t ≤ r + 1` and `0` on `t ≥ k` when `k ≤ r + 1`!
    let c' : Nat → Int := fun t => if t ≤ r + 1 then c t else 0
    have hc'_eq : ∀ t, t ≤ r + 1 → c' t = c t := fun t ht => by simp [c', ht]
    have hfd_eq : ∀ j i, i + j ≤ r + 1 → fwdDiff c' i j = fwdDiff c i j := by
      intro j
      induction j with
      | zero => intro i hi; exact hc'_eq i (by omega)
      | succ j ih =>
        intro i hi
        simp only [fwdDiff, ih i (by omega), ih (i + 1) (by omega)]
    have hC_eq : ∀ i, i ≤ r → saConstraint r k i c' = saConstraint r k i c := by
      intro i hi
      unfold saConstraint
      rw [hfd_eq (r - i) i (by omega), hfd_eq (r - i) (i + 1) (by omega)]
    have hdual_nn : 0 ≤ sumR (min r (k - 1) + 1) (fun i =>
        rookDualWeight r k i * saConstraint r k i c') := by
      apply sumR_nonneg; intro i hi
      have hir : i ≤ r := by omega
      have hik : i ≤ k - 1 := by omega
      rw [hC_eq i hir]
      exact Int.mul_nonneg (rookDualWeight_nonneg r k i)
        (cardSym_extract_saConstraint h hsym (by omega) hN hir hik)
    have hmain : (rookD k r : Int) * c 1 ≤ (rookNum k r : Int) * (D : Int) := by
      by_cases hkr : r + 1 ≤ k
      · have hmin : min r (k - 1) = r := Nat.min_eq_left (by omega)
        rw [hmin, universal_rook_identity_le r k (by omega) hkr c'] at hdual_nn
        rw [hc'_eq 0 (by omega), hc'_eq 1 (by omega), hc0] at hdual_nn
        unfold rookD rookNum
        omega
      · have hyz : ∀ t, k ≤ t → c' t = 0 := by
          intro t hkt
          by_cases htr : t ≤ r + 1
          · rw [hc'_eq t htr]
            exact cardSym_vanish_ge_k h hsym (by omega) hN (by omega) t hkt htr
          · simp [c', htr]
        rw [universal_rook_identity_all_r_k r k (by omega) c' hyz] at hdual_nn
        rw [hc'_eq 0 (by omega), hc'_eq 1 (by omega), hc0] at hdual_nn
        unfold rookD rookNum
        omega
    -- Sum `y [i] = c 1` over `i = 0 .. N - 1`!
    have hsum_y : sumR N (fun i => y [i]) = (N : Int) * c 1 := by
      have hcongr : sumR N (fun i => y [i]) = sumR N (fun _ => c 1) := by
        apply sumR_congr; intro i hi
        have hnd : ([i] : List Nat).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
        have hlt : ∀ x ∈ ([i] : List Nat), x < N := by intro x hx; simp at hx; omega
        exact hsym [i] hnd hlt (by simp)
      rw [hcongr, sumR_const_val]
    rw [hsum_y]
    have hmul := Int.mul_le_mul_of_nonneg_left hmain (Int.natCast_nonneg N)
    have hL : (N : Int) * ((rookD k r : Int) * c 1) = (rookD k r : Int) * ((N : Int) * c 1) := by ac_rfl
    have hR : (N : Int) * ((rookNum k r : Int) * (D : Int)) = (rookNum k r : Int) * (N : Int) * (D : Int) := by ac_rfl
    rw [hL, hR] at hmul
    exact hmul
  · exact rook_sa_lower_all_k_r k r N hk

/-! ## Section 6. Concrete Higher-Round Instantiations (`r = 4, 5, 6`) -/

/-- First machine-checked Round-4 exact cardinality-symmetric Rook-Duality (`k = 5`: `292/501`, `k = 6`: `1045/1546`). -/
theorem rook_duality_r4_k5_k6 :
    rookNum 5 4 = 292 ∧ rookD 5 4 = 501 ∧
    rookNum 6 4 = 1045 ∧ rookD 6 4 = 1546 ∧
    rookNum 6 5 = 2505 ∧ rookD 6 5 = 4051 := by decide

end UniversalRookDuality
