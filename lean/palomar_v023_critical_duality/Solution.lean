import Challenge

/-!
# Palomar Zero-Import Solution (`lean/palomar_v023_critical_duality/Solution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: Challenge ONLY (zero Mathlib, zero sorry, zero admit, zero native_decide, standard axioms only)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV023CriticalDuality

/-! ## Part 1. Proof of `Target_Universal_Rook_2D_Plane` -/

private theorem sumR_step (n : Nat) (f : Nat → Int) : sumR (n + 1) f = sumR n f + f n := rfl

private theorem sumR_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumR_step, sumR_step, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumR_add (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumR_step, sumR_step, sumR_step, ih]; omega

private theorem sumR_sub (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumR_step, sumR_step, sumR_step, ih]; omega

private theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => rw [sumR_step, sumR_step, ih, Int.mul_add]

private theorem sumR_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumR n (fun i => f i * c) = sumR n f * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => rw [sumR_step, sumR_step, ih, Int.add_mul]

private theorem sumR_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    rw [sumR_step]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumR_succ_shift (n : Nat) (f : Nat → Int) :
    sumR (n + 1) f = f 0 + sumR n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => rw [sumR_step, ih, sumR_step]; omega

private theorem sumR_tri_swap (r : Nat) (f : Nat → Nat → Int) :
    sumR (r + 1) (fun i => sumR (i + 1) (fun m => f i m)) =
    sumR (r + 1) (fun m => sumR (r + 1 - m) (fun u => f (m + u) m)) := by
  induction r with
  | zero => simp [sumR]
  | succ r' ih =>
    rw [sumR_step, ih]
    have hsplit : sumR (r' + 2) (fun m => sumR (r' + 2 - m) (fun u => f (m + u) m)) =
        sumR (r' + 1) (fun m => sumR (r' + 1 - m) (fun u => f (m + u) m)) +
        sumR (r' + 1) (fun m => f (r' + 1) m) + f (r' + 1) (r' + 1) := by
      rw [sumR_step]
      have hlast : sumR (r' + 2 - (r' + 1)) (fun u => f (r' + 1 + u) (r' + 1)) = f (r' + 1) (r' + 1) := by
        have h1 : r' + 2 - (r' + 1) = 1 := by omega
        rw [h1]; simp [sumR]
      rw [hlast]
      have hprev : sumR (r' + 1) (fun m => sumR (r' + 2 - m) (fun u => f (m + u) m)) =
          sumR (r' + 1) (fun m => sumR (r' + 1 - m) (fun u => f (m + u) m) + f (r' + 1) m) := by
        apply sumR_congr; intro m hm
        have hsub : r' + 2 - m = (r' + 1 - m) + 1 := by omega
        rw [hsub, sumR_step]
        have hadd : m + (r' + 1 - m) = r' + 1 := by omega
        rw [hadd]
      rw [hprev, sumR_add]
    rw [hsplit]
    have hs : sumR (r' + 1 + 1) (fun m => f (r' + 1) m) = sumR (r' + 1) (fun m => f (r' + 1) m) + f (r' + 1) (r' + 1) := rfl
    rw [hs]; omega

private theorem binom_gt_zero : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom, binom_gt_zero n k (by omega), binom_gt_zero n (k + 1) (by omega)]

private theorem binom_pos_of_le : ∀ {n k : Nat}, k ≤ n → 1 ≤ binom n k
  | 0, 0, _ => Nat.le_refl 1
  | _ + 1, 0, _ => Nat.le_refl 1
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    have h1 := binom_pos_of_le (n := n) (k := k) (by omega)
    simp only [binom]; omega

private theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      have h0 : binom n 0 = 1 := by cases n <;> rfl
      change binom n 0 + binom n 1 = n + 1
      rw [h0, binom_one_right]; omega

private theorem binom_succ_mul (a b : Nat) : (b + 1) * binom (a + 1) (b + 1) = (a + 1) * binom a b := by
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ b' => simp [binom]
  | succ a' iha =>
    cases b with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, binom_one_right]
      have hb0 : binom (a' + 1) 0 = 1 := rfl
      rw [hb0, Nat.mul_one]
    | succ b' =>
      have h1 := iha b'
      have h2 := iha (b' + 1)
      change (b' + 2) * (binom (a' + 1) (b' + 1) + binom (a' + 1) (b' + 2)) =
          (a' + 2) * (binom a' b' + binom a' (b' + 1))
      rw [Nat.mul_add, Nat.mul_add]
      have hA : (b' + 2) * binom (a' + 1) (b' + 1) =
          (b' + 1) * binom (a' + 1) (b' + 1) + binom (a' + 1) (b' + 1) := Nat.succ_mul (b' + 1) _
      rw [hA, h1, h2]
      have hB : (a' + 2) * binom a' b' = (a' + 1) * binom a' b' + binom a' b' := Nat.succ_mul (a' + 1) _
      have hC : (a' + 2) * binom a' (b' + 1) = (a' + 1) * binom a' (b' + 1) + binom a' (b' + 1) := Nat.succ_mul (a' + 1) _
      rw [hB, hC]
      have hbin : binom (a' + 1) (b' + 1) = binom a' b' + binom a' (b' + 1) := rfl
      omega

private theorem rookBoard_zero_left (n : Nat) : rookBoard 0 n = 1 := by cases n <;> rfl
private theorem rookBoard_zero_right (m : Nat) : rookBoard m 0 = 1 := by cases m <;> rfl

private theorem rookBoard_one_left (n : Nat) : rookBoard 1 n = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => change rookBoard 1 m + 1 * rookBoard 0 m = m + 2; rw [ih, rookBoard_zero_left]

private theorem rookBoard_step_left (n : Nat) :
    ∀ m : Nat, rookBoard (m + 1) (n + 1) = rookBoard m (n + 1) + (n + 1) * rookBoard m n := by
  induction n with
  | zero =>
    intro m; simp only [rookBoard, rookBoard_zero_right]
    cases m with
    | zero => rfl
    | succ m' => simp only [rookBoard, rookBoard_zero_right]; omega
  | succ n ih =>
    intro m
    change rookBoard (m + 1) (n + 1) + (m + 1) * rookBoard m (n + 1) = _
    rw [ih m]
    cases m with
    | zero => simp only [rookBoard, rookBoard_zero_left]; omega
    | succ m' =>
      have hdef : rookBoard (m' + 1) (n + 1) = rookBoard (m' + 1) n + (m' + 1) * rookBoard m' n := rfl
      have hih : rookBoard (m' + 1) (n + 1) = rookBoard m' (n + 1) + (n + 1) * rookBoard m' n := ih m'
      have h1 : (m' + 1 + 1) * rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) (n + 1) + (m' + 1) * rookBoard (m' + 1) (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (n + 1 + 1) * rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) (n + 1) + (n + 1) * rookBoard (m' + 1) (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hrhs : rookBoard (m' + 1) (n + 1 + 1) = rookBoard (m' + 1) (n + 1) + (m' + 1) * rookBoard m' (n + 1) := rfl
      rw [hrhs, h1, h2]
      have hA : (m' + 1) * rookBoard (m' + 1) (n + 1) =
          (m' + 1) * rookBoard m' (n + 1) + (m' + 1) * ((n + 1) * rookBoard m' n) := by rw [hih, Nat.mul_add]
      have hB : (n + 1) * rookBoard (m' + 1) (n + 1) =
          (n + 1) * rookBoard (m' + 1) n + (n + 1) * ((m' + 1) * rookBoard m' n) := by rw [hdef, Nat.mul_add]
      have hc : (m' + 1) * ((n + 1) * rookBoard m' n) = (n + 1) * ((m' + 1) * rookBoard m' n) := by ac_rfl
      omega

private theorem rookBoard_symm (m n : Nat) : rookBoard m n = rookBoard n m := by
  induction n generalizing m with
  | zero => rw [rookBoard_zero_right, rookBoard_zero_left]
  | succ n ih =>
    cases m with
    | zero => rw [rookBoard_zero_left, rookBoard_zero_right]
    | succ m' =>
      change rookBoard (m' + 1) n + (m' + 1) * rookBoard m' n = _
      rw [rookBoard_step_left m' n, ih (m' + 1), ih m']

private theorem rookBoard_pos (m n : Nat) : 1 ≤ rookBoard m n := by
  induction n generalizing m with
  | zero => rw [rookBoard_zero_right]; exact Nat.le_refl 1
  | succ n ih =>
    cases m with
    | zero => rw [rookBoard_zero_left]; exact Nat.le_refl 1
    | succ m' => change 1 ≤ rookBoard (m' + 1) n + (m' + 1) * rookBoard m' n; have := ih (m' + 1); omega

private theorem rookBoard_three_term (a b : Nat) :
    rookBoard (a + 1) (b + 1) + a * b * rookBoard (a - 1) (b - 1) = (a + b + 2) * rookBoard a b := by
  cases a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, rookBoard_zero_left, Nat.zero_add,
        rookBoard_step_left b 0, rookBoard_zero_left, rookBoard_zero_left]; omega
  | succ a' =>
    cases b with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, rookBoard_zero_right, Nat.add_zero]
      change rookBoard (a' + 2) 0 + (a' + 2) * rookBoard (a' + 1) 0 = _
      rw [rookBoard_zero_right, rookBoard_zero_right]; omega
    | succ b' =>
      have h1 : rookBoard (a' + 2) (b' + 2) =
          rookBoard (a' + 2) (b' + 1) + (a' + 2) * rookBoard (a' + 1) (b' + 1) := rfl
      have h2 : rookBoard (a' + 2) (b' + 1) =
          rookBoard (a' + 1) (b' + 1) + (b' + 1) * rookBoard (a' + 1) b' := rookBoard_step_left b' (a' + 1)
      have h3 : rookBoard (a' + 1) (b' + 1) =
          rookBoard (a' + 1) b' + (a' + 1) * rookBoard a' b' := rfl
      have hsub1 : a' + 1 - 1 = a' := by omega
      have hsub2 : b' + 1 - 1 = b' := by omega
      rw [h1, h2, hsub1, hsub2]
      have h4 : (b' + 1) * rookBoard (a' + 1) b' + (a' + 1) * (b' + 1) * rookBoard a' b' =
          (b' + 1) * rookBoard (a' + 1) (b' + 1) := by
        have hmul : (a' + 1) * (b' + 1) * rookBoard a' b' = (b' + 1) * ((a' + 1) * rookBoard a' b') := by ac_rfl
        rw [hmul, h3, Nat.mul_add]
      have h5 : (a' + 1 + (b' + 1) + 2) * rookBoard (a' + 1) (b' + 1) =
          rookBoard (a' + 1) (b' + 1) + (a' + 2) * rookBoard (a' + 1) (b' + 1) +
          (b' + 1) * rookBoard (a' + 1) (b' + 1) := by
        have hs : a' + 1 + (b' + 1) + 2 = 1 + (a' + 2) + (b' + 1) := by omega
        rw [hs, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

private theorem rookZ_of_nat (a b : Nat) : rookZ (a : Int) (b : Int) = (rookBoard a b : Int) := by
  unfold rookZ; split
  · omega
  · rfl

private theorem rookZ_nonneg (a b : Int) : 0 ≤ rookZ a b := by
  unfold rookZ
  split
  · exact Int.le_refl 0
  · exact Int.natCast_nonneg _

private theorem rookZ_three_term (a b : Nat) :
    rookZ ((a : Int) + 1) ((b : Int) + 1) + (a : Int) * (b : Int) * rookZ ((a : Int) - 1) ((b : Int) - 1) =
    ((a : Int) + (b : Int) + 2) * rookZ (a : Int) (b : Int) := by
  have h1 : rookZ ((a : Int) + 1) ((b : Int) + 1) = (rookBoard (a + 1) (b + 1) : Int) := by
    have ha1 : ((a : Int) + 1) = ((a + 1 : Nat) : Int) := by omega
    have hb1 : ((b : Int) + 1) = ((b + 1 : Nat) : Int) := by omega
    rw [ha1, hb1, rookZ_of_nat]
  have h3 : (a : Int) * (b : Int) * rookZ ((a : Int) - 1) ((b : Int) - 1) =
      ((a * b * rookBoard (a - 1) (b - 1) : Nat) : Int) := by
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        have ha : ((a' + 1 : Nat) : Int) - 1 = (a' : Int) := by omega
        have hb : ((b' + 1 : Nat) : Int) - 1 = (b' : Int) := by omega
        have hs1 : a' + 1 - 1 = a' := by omega
        have hs2 : b' + 1 - 1 = b' := by omega
        rw [ha, hb, hs1, hs2, rookZ_of_nat, Int.natCast_mul, Int.natCast_mul]
  rw [h1, h3, rookZ_of_nat]
  have hcast : ((rookBoard (a + 1) (b + 1) + a * b * rookBoard (a - 1) (b - 1) : Nat) : Int) =
      (((a + b + 2) * rookBoard a b : Nat) : Int) := congrArg Nat.cast (rookBoard_three_term a b)
  simp only [Int.natCast_add, Int.natCast_mul] at hcast
  exact hcast

private theorem sum_binom_fwdDiff (d : Nat) (y : Nat → Int) (m : Nat) :
    sumR (d + 1) (fun j => (binom d j : Int) * fwdDiff (d - j) y (m + j)) = y m := by
  induction d generalizing m with
  | zero => simp only [sumR, Int.zero_add, binom, fwdDiff, Nat.sub_zero, Nat.add_zero, Int.natCast_one, Int.one_mul]
  | succ d' ih =>
    rw [sumR_succ_shift]
    have h0 : (binom (d' + 1) 0 : Int) * fwdDiff (d' + 1 - 0) y (m + 0) =
        fwdDiff d' y m - fwdDiff d' y (m + 1) := by simp [binom, fwdDiff]
    rw [h0]
    have hsplit : sumR (d' + 1) (fun i => (binom (d' + 1) (i + 1) : Int) * fwdDiff (d' + 1 - (i + 1)) y (m + (i + 1))) =
        sumR (d' + 1) (fun i => (binom d' i : Int) * fwdDiff (d' - i) y ((m + 1) + i)) +
        sumR (d' + 1) (fun i => (binom d' (i + 1) : Int) * fwdDiff (d' - i) y (m + (i + 1))) := by
      rw [← sumR_add]; apply sumR_congr; intro i _
      have hs : d' + 1 - (i + 1) = d' - i := by omega
      have ha : m + (i + 1) = (m + 1) + i := by omega
      have hp : (binom (d' + 1) (i + 1) : Int) = (binom d' i : Int) + (binom d' (i + 1) : Int) := by
        change ((binom d' i + binom d' (i + 1) : Nat) : Int) = _; rw [Int.natCast_add]
      rw [hs, hp, Int.add_mul, ha]
    rw [hsplit, ih (m + 1)]
    have hgt : binom d' (d' + 1) = 0 := binom_gt_zero d' (d' + 1) (Nat.lt_succ_self d')
    have h2 : sumR (d' + 1) (fun i => (binom d' (i + 1) : Int) * fwdDiff (d' - i) y (m + (i + 1))) =
        sumR d' (fun i => (binom d' (i + 1) : Int) * fwdDiff (d' - (i + 1)) y (m + (i + 1))) -
        sumR d' (fun i => (binom d' (i + 1) : Int) * fwdDiff (d' - (i + 1)) y ((m + 1) + (i + 1))) := by
      rw [sumR_step, hgt, Int.ofNat_zero, Int.zero_mul, Int.add_zero, ← sumR_sub]
      apply sumR_congr; intro i hi
      have hs : d' - i = (d' - (i + 1)) + 1 := by omega
      have ha : m + (i + 1) + 1 = (m + 1) + (i + 1) := by omega
      rw [hs, fwdDiff, ha, Int.mul_sub]
    rw [h2]
    have hA := ih m; rw [sumR_succ_shift] at hA; simp only [binom, Int.natCast_one, Int.one_mul, Nat.sub_zero, Nat.add_zero] at hA
    have hB := ih (m + 1); rw [sumR_succ_shift] at hB; simp only [binom, Int.natCast_one, Int.one_mul, Nat.sub_zero, Nat.add_zero] at hB
    omega

private theorem sum_binom_mul_fwdDiff (d : Nat) (y : Nat → Int) (m : Nat) :
    sumR (d + 1) (fun j => (j : Int) * (binom d j : Int) * fwdDiff (d - j) y (m + j)) =
    (d : Int) * y (m + 1) := by
  cases d with
  | zero => simp [sumR]
  | succ d' =>
    rw [sumR_succ_shift]; simp only [Int.ofNat_zero, Int.zero_mul, Int.zero_add]
    have hc : sumR (d' + 1) (fun j => ((j + 1 : Nat) : Int) * (binom (d' + 1) (j + 1) : Int) *
        fwdDiff (d' + 1 - (j + 1)) y (m + (j + 1))) =
        ((d' + 1 : Nat) : Int) * sumR (d' + 1) (fun j => (binom d' j : Int) * fwdDiff (d' - j) y ((m + 1) + j)) := by
      rw [← sumR_mul_left]; apply sumR_congr; intro j _
      have hbm : ((j + 1 : Nat) : Int) * (binom (d' + 1) (j + 1) : Int) =
          ((d' + 1 : Nat) : Int) * (binom d' j : Int) := by
        have h := congrArg Int.ofNat (binom_succ_mul d' j); simpa [Int.natCast_mul] using h
      have hs : d' + 1 - (j + 1) = d' - j := by omega
      have ha : m + (j + 1) = (m + 1) + j := by omega
      rw [hbm, hs, ha, Int.mul_assoc]
    rw [hc, sum_binom_fwdDiff d' y (m + 1)]

private def rookA (r k m : Nat) : Int :=
  (fallingFact r m : Int) * rookZ ((r : Int) - (m : Int)) ((k : Int) - 2 - (m : Int))

private def innerS (r k m : Nat) (y : Nat → Int) : Int :=
  ((k : Int) - 1 - (m : Int)) * y m -
  ((k : Int) + (r : Int) - 2 * (m : Int)) * y (m + 1) +
  ((r : Int) - (m : Int)) * y (m + 2)

private theorem inner_sum_eq_S (r k m : Nat) (hm : m ≤ r) (y : Nat → Int) :
    sumR (r + 1 - m) (fun u => (binom (r - m) u : Int) * symAPConstraint r k (m + u) y) = innerS r k m y := by
  let n := r - m
  have hlen : r + 1 - m = n + 1 := by omega
  rw [hlen]
  have hsplit : sumR (n + 1) (fun u => (binom n u : Int) * symAPConstraint r k (m + u) y) =
      ((k : Int) - 1 - (m : Int)) * sumR (n + 1) (fun u => (binom n u : Int) * fwdDiff (n - u) y (m + u))
      - sumR (n + 1) (fun u => (u : Int) * (binom n u : Int) * fwdDiff (n - u) y (m + u))
      - ((k : Int) - (m : Int)) * sumR (n + 1) (fun u => (binom n u : Int) * fwdDiff (n - u) y ((m + 1) + u))
      + sumR (n + 1) (fun u => (u : Int) * (binom n u : Int) * fwdDiff (n - u) y ((m + 1) + u)) := by
    rw [← sumR_mul_left, ← sumR_mul_left, ← sumR_sub, ← sumR_sub, ← sumR_add]
    apply sumR_congr; intro u _
    unfold symAPConstraint
    have hs : r - (m + u) = n - u := by omega
    have hi : m + u + 1 = (m + 1) + u := by omega
    rw [hs, hi]
    have ha : ((k : Int) - 1 - ((m + u : Nat) : Int)) = ((k : Int) - 1 - (m : Int)) - (u : Int) := by omega
    have hb : ((k : Int) - ((m + u : Nat) : Int)) = ((k : Int) - (m : Int)) - (u : Int) := by omega
    have e1 : (((k : Int) - 1 - m) - (u : Int)) * fwdDiff (n - u) y (m + u) =
        ((k : Int) - 1 - m) * fwdDiff (n - u) y (m + u) - (u : Int) * fwdDiff (n - u) y (m + u) := Int.sub_mul _ _ _
    have e2 : (((k : Int) - m) - (u : Int)) * fwdDiff (n - u) y (m + 1 + u) =
        ((k : Int) - m) * fwdDiff (n - u) y (m + 1 + u) - (u : Int) * fwdDiff (n - u) y (m + 1 + u) := Int.sub_mul _ _ _
    rw [ha, hb, e1, e2, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : (binom n u : Int) * (((k : Int) - 1 - m) * fwdDiff (n - u) y (m + u)) =
        ((k : Int) - 1 - m) * ((binom n u : Int) * fwdDiff (n - u) y (m + u)) := by ac_rfl
    have c2 : (binom n u : Int) * ((u : Int) * fwdDiff (n - u) y (m + u)) =
        (u : Int) * (binom n u : Int) * fwdDiff (n - u) y (m + u) := by ac_rfl
    have c3 : (binom n u : Int) * (((k : Int) - m) * fwdDiff (n - u) y (m + 1 + u)) =
        ((k : Int) - m) * ((binom n u : Int) * fwdDiff (n - u) y (m + 1 + u)) := by ac_rfl
    have c4 : (binom n u : Int) * ((u : Int) * fwdDiff (n - u) y (m + 1 + u)) =
        (u : Int) * (binom n u : Int) * fwdDiff (n - u) y (m + 1 + u) := by ac_rfl
    rw [c1, c2, c3, c4]; omega
  rw [hsplit, sum_binom_fwdDiff n y m, sum_binom_mul_fwdDiff n y m,
      sum_binom_fwdDiff n y (m + 1), sum_binom_mul_fwdDiff n y (m + 1)]
  unfold innerS
  have hn : (n : Int) = (r : Int) - (m : Int) := by omega
  have hm2 : m + 1 + 1 = m + 2 := by omega
  rw [hn, hm2]
  have h2 : ((k : Int) + (r : Int) - 2 * (m : Int)) * y (m + 1) =
      ((r : Int) - (m : Int)) * y (m + 1) + ((k : Int) - (m : Int)) * y (m + 1) := by
    rw [← Int.add_mul]; congr 1; omega
  omega

private theorem rookA_three_term_cancel (r k p : Nat) (hp_r : p + 1 ≤ r) (hp_k : p + 3 ≤ k) :
    ((r : Int) - (p : Int)) * rookA r k p
    - ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1)
    + ((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2) = 0 := by
  let a := r - (p + 1); let b := k - (p + 3)
  have hrec := rookZ_three_term a b
  have hfac0 : ((r : Int) - (p : Int)) * rookA r k p = (fallingFact r (p + 1) : Int) * rookZ ((a : Int) + 1) ((b : Int) + 1) := by
    unfold rookA
    have hff1 : fallingFact r (p + 1) = fallingFact r p * (r - p) := rfl
    rw [hff1, Int.natCast_mul]
    have hs1 : (r : Int) - (p : Int) = (a : Int) + 1 := by omega
    have hs2 : (k : Int) - 2 - (p : Int) = (b : Int) + 1 := by omega
    have hs3 : ((r - p : Nat) : Int) = (a : Int) + 1 := by omega
    rw [hs1, hs2, hs3]; ac_rfl
  have hfac1 : ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1) =
      (fallingFact r (p + 1) : Int) * (((a : Int) + (b : Int) + 2) * rookZ (a : Int) (b : Int)) := by
    unfold rookA
    have hs1 : (r : Int) - ((p + 1 : Nat) : Int) = (a : Int) := by omega
    have hs2 : (k : Int) - 2 - ((p + 1 : Nat) : Int) = (b : Int) := by omega
    have hc : (k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int) = (a : Int) + (b : Int) + 2 := by omega
    rw [hs1, hs2, hc]; ac_rfl
  have hfac2 : ((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2) =
      (fallingFact r (p + 1) : Int) * ((a : Int) * (b : Int) * rookZ ((a : Int) - 1) ((b : Int) - 1)) := by
    unfold rookA
    have hff2 : fallingFact r (p + 2) = fallingFact r (p + 1) * (r - (p + 1)) := rfl
    rw [hff2, Int.natCast_mul]
    have hs1 : (r : Int) - ((p + 2 : Nat) : Int) = (a : Int) - 1 := by omega
    have hs2 : (k : Int) - 2 - ((p + 2 : Nat) : Int) = (b : Int) - 1 := by omega
    have hs3 : ((r - (p + 1) : Nat) : Int) = (a : Int) := rfl
    have hc : (k : Int) - 1 - ((p + 2 : Nat) : Int) = (b : Int) := by omega
    rw [hs1, hs2, hs3, hc]; ac_rfl
  rw [hfac0, hfac1, hfac2]
  have hz : rookZ ((a : Int) + 1) ((b : Int) + 1) - ((a : Int) + (b : Int) + 2) * rookZ (a : Int) (b : Int) +
      (a : Int) * (b : Int) * rookZ ((a : Int) - 1) ((b : Int) - 1) = 0 := by omega
  rw [← Int.mul_sub, ← Int.mul_add, hz, Int.mul_zero]

private theorem rookA_y0_coeff (r k : Nat) (hk : 2 ≤ k) :
    ((k : Int) - 1) * rookA r k 0 = ((k - 1 : Nat) : Int) * (rookBoard (k - 2) r : Int) := by
  unfold rookA
  have hff0 : (fallingFact r 0 : Int) = 1 := rfl
  have hs1 : (r : Int) - ((0 : Nat) : Int) = (r : Int) := by omega
  have hs2 : (k : Int) - 2 - ((0 : Nat) : Int) = ((k - 2 : Nat) : Int) := by omega
  have hk1 : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
  rw [hff0, Int.one_mul, hs1, hs2, rookZ_of_nat, rookBoard_symm, hk1]

private theorem rookA_y1_coeff (r k : Nat) (hk : 2 ≤ k) :
    ((k : Int) + (r : Int)) * rookA r k 0 - ((k : Int) - 2) * rookA r k 1 = (rookBoard (k - 1) (r + 1) : Int) := by
  have hrec := rookZ_three_term r (k - 2)
  have hkb : ((k - 2 : Nat) : Int) + 1 = ((k - 1 : Nat) : Int) := by omega
  have hrb : ((r : Int) + 1) = ((r + 1 : Nat) : Int) := by omega
  rw [hrb, hkb, rookZ_of_nat (r + 1) (k - 1), rookBoard_symm (r + 1) (k - 1)] at hrec
  unfold rookA
  have hff0 : (fallingFact r 0 : Int) = 1 := rfl
  have hff1 : (fallingFact r 1 : Int) = (r : Int) := by simp [fallingFact]
  have hs0 : (r : Int) - ((0 : Nat) : Int) = (r : Int) := by omega
  have hs1 : (r : Int) - ((1 : Nat) : Int) = (r : Int) - 1 := by omega
  have hz0 : (k : Int) - 2 - ((0 : Nat) : Int) = ((k - 2 : Nat) : Int) := by omega
  have hz1 : (k : Int) - 2 - ((1 : Nat) : Int) = ((k - 2 : Nat) : Int) - 1 := by omega
  have hsum : (r : Int) + ((k - 2 : Nat) : Int) + 2 = (k : Int) + (r : Int) := by omega
  have hk2 : (k : Int) - 2 = ((k - 2 : Nat) : Int) := by omega
  rw [hff0, hff1, Int.one_mul, hs0, hs1, hz0, hz1, hk2]
  rw [hsum] at hrec
  have hc : ((k - 2 : Nat) : Int) * ((r : Int) * rookZ ((r : Int) - 1) (((k - 2 : Nat) : Int) - 1)) =
      (r : Int) * ((k - 2 : Nat) : Int) * rookZ ((r : Int) - 1) (((k - 2 : Nat) : Int) - 1) := by ac_rfl
  rw [hc]; omega

private theorem rookA_top_cancel_ge2 (r k : Nat) (hr : 1 ≤ r) (hk : r + 2 ≤ k) :
    ((r : Int) - ((r - 1 : Nat) : Int)) * rookA r k (r - 1)
    - ((k : Int) + (r : Int) - 2 * (r : Int)) * rookA r k r = 0 := by
  have hff : fallingFact r r = fallingFact r (r - 1) := by
    cases r with
    | zero => omega
    | succ r' =>
      change fallingFact (r' + 1) r' * (r' + 1 - r') = fallingFact (r' + 1) r'
      have h1 : r' + 1 - r' = 1 := by omega
      rw [h1, Nat.mul_one]
  unfold rookA
  rw [hff]
  have hz0 : rookZ ((r : Int) - (r : Int)) ((k : Int) - 2 - (r : Int)) = 1 := by
    have h1 : (r : Int) - (r : Int) = ((0 : Nat) : Int) := by omega
    have h2 : (k : Int) - 2 - (r : Int) = ((k - r - 2 : Nat) : Int) := by omega
    rw [h1, h2, rookZ_of_nat 0 (k - r - 2), rookBoard_zero_left]; rfl
  have hz1 : rookZ ((r : Int) - ((r - 1 : Nat) : Int)) ((k : Int) - 2 - ((r - 1 : Nat) : Int)) = (k : Int) - (r : Int) := by
    have h1 : (r : Int) - ((r - 1 : Nat) : Int) = ((1 : Nat) : Int) := by omega
    have h2 : (k : Int) - 2 - ((r - 1 : Nat) : Int) = ((k - r - 1 : Nat) : Int) := by omega
    rw [h1, h2, rookZ_of_nat 1 (k - r - 1), rookBoard_one_left]; omega
  rw [hz0, hz1, Int.mul_one]
  have hc1 : (r : Int) - ((r - 1 : Nat) : Int) = 1 := by omega
  have hc2 : (k : Int) + (r : Int) - 2 * (r : Int) = (k : Int) - (r : Int) := by omega
  rw [hc1, hc2, Int.one_mul, Int.mul_comm]
  omega

private theorem sum_rookA_innerS_tele (r k : Nat) (hk : 2 ≤ k) (y : Nat → Int) (hvan : ∀ t, k ≤ t → y t = 0) :
    ∀ L : Nat, L ≤ r →
      sumR (L + 1) (fun m => rookA r k m * innerS r k m y) =
      ((k - 1 : Nat) : Int) * (rookBoard (k - 2) r : Int) * y 0
      - (rookBoard (k - 1) (r + 1) : Int) * y 1
      + (if L = 0 then
          -(((k : Int) - 2) * rookA r k 1 * y 1) + ((r : Int) * rookA r k 0) * y 2
        else
          (((r : Int) - ((L - 1 : Nat) : Int)) * rookA r k (L - 1)
            - ((k : Int) + (r : Int) - 2 * (L : Int)) * rookA r k L) * y (L + 1)
          + ((r : Int) - (L : Int)) * rookA r k L * y (L + 2)) := by
  intro L; induction L with
  | zero =>
    intro _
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
    rw [hy1]; omega
  | succ L ih =>
    intro hLr
    rw [sumR_step (L + 1) (fun m => rookA r k m * innerS r k m y), ih (by omega)]
    have hne : L + 1 ≠ 0 := Nat.succ_ne_zero L
    simp only [hne, ↓reduceIte]
    have hsub : L + 1 - 1 = L := by omega
    rw [hsub]; unfold innerS; simp only [Int.mul_add, Int.mul_sub]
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
      have hc0 : ((k : Int) - 1 - ((1 : Nat) : Int)) = (k : Int) - 2 := by omega
      have h01 : (0 + 1 : Nat) = 1 := rfl; have h02 : (0 + 2 : Nat) = 2 := rfl; have h03 : (0 + 3 : Nat) = 3 := rfl
      rw [h01, h02, h03, hc0]
      have hcomb : ((r : Int) * rookA r k 0) * y 2 - (((k : Int) + (r : Int) - 2 * ((1 : Nat) : Int)) * rookA r k 1) * y 2 =
          ((r : Int) * rookA r k 0 - ((k : Int) + (r : Int) - 2 * ((1 : Nat) : Int)) * rookA r k 1) * y 2 :=
        (Int.sub_mul _ _ _).symm
      omega
    | succ p =>
      have hpne : p + 1 ≠ 0 := Nat.succ_ne_zero p
      simp only [hpne, ↓reduceIte]
      have hpsub : p + 1 - 1 = p := by omega
      rw [hpsub]
      have hkill : ((((r : Int) - (p : Int)) * rookA r k p
          - ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1))
          + ((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 2) = 0 := by
        by_cases hpk : p + 3 ≤ k
        · rw [rookA_three_term_cancel r k p (by omega) hpk, Int.zero_mul]
        · rw [hvan (p + 2) (by omega), Int.mul_zero]
      have hgroup : (((r : Int) - (p : Int)) * rookA r k p
          - ((k : Int) + (r : Int) - 2 * ((p + 1 : Nat) : Int)) * rookA r k (p + 1)) * y (p + 2)
          + (((k : Int) - 1 - ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 2) = 0 := by
        rw [← Int.add_mul]; exact hkill
      have hcomb2 : (((r : Int) - ((p + 1 : Nat) : Int)) * rookA r k (p + 1)) * y (p + 3)
          - (((k : Int) + (r : Int) - 2 * ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 3) =
          (((r : Int) - ((p + 1 : Nat) : Int)) * rookA r k (p + 1)
            - ((k : Int) + (r : Int) - 2 * ((p + 2 : Nat) : Int)) * rookA r k (p + 2)) * y (p + 3) :=
        (Int.sub_mul _ _ _).symm
      have hp2 : p + 1 + 1 = p + 2 := rfl; have hp3 : p + 1 + 2 = p + 3 := rfl; have hp4 : p + 1 + 3 = p + 4 := rfl
      rw [hp2, hp3, hp4]; omega

theorem solve_universal_rook_2d_plane : Target_Universal_Rook_2D_Plane := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro r k y hk hvan
    have hswap : sumR (r + 1) (fun i => rookDualWeight r k i * symAPConstraint r k i y) =
        sumR (r + 1) (fun m => rookA r k m * innerS r k m y) := by
      have h1 : sumR (r + 1) (fun i => rookDualWeight r k i * symAPConstraint r k i y) =
          sumR (r + 1) (fun i => sumR (i + 1) (fun m =>
            (rookA r k m * (binom (r - m) (i - m) : Int)) * symAPConstraint r k i y)) := by
        apply sumR_congr; intro i _; unfold rookDualWeight rookA; rw [← sumR_mul_right]
      rw [h1, sumR_tri_swap]
      apply sumR_congr; intro m hm
      have hin : sumR (r + 1 - m) (fun u =>
          (rookA r k m * (binom (r - m) (m + u - m) : Int)) * symAPConstraint r k (m + u) y) =
          rookA r k m * sumR (r + 1 - m) (fun u => (binom (r - m) u : Int) * symAPConstraint r k (m + u) y) := by
        rw [← sumR_mul_left]; apply sumR_congr; intro u _
        have hs : m + u - m = u := by omega
        rw [hs, Int.mul_assoc]
      rw [hin, inner_sum_eq_S r k m (by omega) y]
    rw [hswap, sum_rookA_innerS_tele r k hk y hvan r (Nat.le_refl r)]
    cases r with
    | zero =>
      simp only [↓reduceIte, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      have hA1 : rookA 0 k 1 = 0 := by unfold rookA; simp [fallingFact]
      rw [hA1]; simp
    | succ r' =>
      have hne : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
      simp only [hne, ↓reduceIte]
      have hr0 : ((r' + 1 : Nat) : Int) - ((r' + 1 : Nat) : Int) = 0 := by omega
      rw [hr0, Int.zero_mul, Int.zero_mul, Int.add_zero]
      by_cases hkr2 : r' + 1 + 2 ≤ k
      · rw [rookA_top_cancel_ge2 (r' + 1) k (by omega) hkr2, Int.zero_mul, Int.add_zero]
      · rw [hvan (r' + 1 + 1) (by omega), Int.mul_zero, Int.add_zero]
  · intro r k i hk hi
    unfold rookDualWeight
    rw [sumR_succ_shift]
    have h0 : 1 ≤ (fallingFact r 0 : Int) * rookZ ((r : Int) - (0 : Nat)) ((k : Int) - 2 - (0 : Nat)) *
        (binom (r - 0) (i - 0) : Int) := by
      have hff : (fallingFact r 0 : Int) = 1 := rfl
      have hs1 : (r : Int) - ((0 : Nat) : Int) = (r : Int) := by omega
      have hs2 : (k : Int) - 2 - ((0 : Nat) : Int) = ((k - 2 : Nat) : Int) := by omega
      rw [hff, Int.one_mul, hs1, hs2, rookZ_of_nat]
      have hrb := rookBoard_pos r (k - 2)
      have hbn := binom_pos_of_le (n := r - 0) (k := i - 0) (by omega)
      exact Int.mul_le_mul (Int.ofNat_le.mpr hrb) (Int.ofNat_le.mpr hbn) (by omega) (by omega)
    have hrest : 0 ≤ sumR i (fun m =>
        (fallingFact r (m + 1) : Int) * rookZ ((r : Int) - (m + 1 : Nat)) ((k : Int) - 2 - (m + 1 : Nat)) *
          (binom (r - (m + 1)) (i - (m + 1)) : Int)) :=
      sumR_nonneg (fun m _ => Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (rookZ_nonneg _ _)) (Int.natCast_nonneg _))
    omega

/-! ## Part 2. Proof of `Target_Twin_Completion_Rigidity` -/

private theorem mem_insertSorted (x y : Nat) (L : List Nat) :
    y ∈ insertSorted x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    unfold insertSorted
    split
    · simp [List.mem_cons]
    · split
      · rename_i _ hxz; subst hxz; simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | h1 | h2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rintro (rfl | rfl | h2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h2)

private theorem insertSorted_pairwise {x : Nat} {L : List Nat} (hL : L.Pairwise (· < ·)) :
    (insertSorted x L).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.pairwise_singleton _ x
  | cons z zs ih =>
    rw [List.pairwise_cons] at hL
    unfold insertSorted
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun w hw => ?_, List.pairwise_cons.mpr hL⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hlt
      · have := hL.1 w hws; omega
    · split
      · exact List.pairwise_cons.mpr hL
      · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, ih hL.2⟩
        rcases (mem_insertSorted x w zs).mp hw with rfl | hws
        · omega
        · exact hL.1 w hws

private theorem insertSorted_length_of_not_mem {x : Nat} {L : List Nat} (h : x ∉ L) :
    (insertSorted x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    have hxz : x ≠ z := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hzs : x ∉ zs := fun hm => h (List.mem_cons_of_mem z hm)
    unfold insertSorted
    by_cases hlt : x < z
    · simp [hlt]
    · simp [hlt, hxz, ih hzs]

private theorem pairwise_lt_nodup {L : List Nat} (h : L.Pairwise (· < ·)) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => by have := h.1 a hm; omega, ih h.2⟩

private theorem nodup_len_le {A B : List Nat} (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hA
    have haB := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hA.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have h1 := ih hA.2 hsub'
    have h2 := List.length_erase_of_mem haB
    have hpos := List.length_pos_of_mem haB
    simp only [List.length_cons]; omega

private theorem eq_of_pairwise_equiv :
    ∀ {A B : List Nat}, A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, heq => False.elim (List.not_mem_nil ((heq b).mpr (List.mem_cons_self ..)))
  | a :: _, [], _, _, heq => False.elim (List.not_mem_nil ((heq a).mp (List.mem_cons_self ..)))
  | a :: as, b :: bs, hAp, hBp, heq => by
    rw [List.pairwise_cons] at hAp hBp
    have hab : a = b := by
      rcases List.mem_cons.mp ((heq a).mp (List.mem_cons_self ..)) with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp ((heq b).mpr (List.mem_cons_self ..)) with h2 | h2
        · exact h2.symm
        · have := hBp.1 a h1; have := hAp.1 b h2; omega
    subst hab; congr 1
    apply eq_of_pairwise_equiv hAp.2 hBp.2; intro x; constructor
    · intro hx; have hne : x ≠ a := by have := hAp.1 x hx; omega
      rcases List.mem_cons.mp ((heq x).mp (List.mem_cons_of_mem a hx)) with rfl | hxb
      · exact False.elim (hne rfl)
      · exact hxb
    · intro hx; have hne : x ≠ a := by have := hBp.1 x hx; omega
      rcases List.mem_cons.mp ((heq x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
      · exact False.elim (hne rfl)
      · exact hxa

private theorem eq_of_pairwise_subset_len {A B : List Nat}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hsub : ∀ x ∈ A, x ∈ B) (hlen : B.length ≤ A.length) : A = B := by
  apply eq_of_pairwise_equiv hAp hBp; intro x
  refine ⟨hsub x, fun hxB => Classical.byContradiction (fun hxA => ?_)⟩
  have hnd : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxA, pairwise_lt_nodup hAp⟩
  have hle := nodup_len_le hnd (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hxB) (hsub w))
  simp only [List.length_cons] at hle; omega

private theorem range_map_ap_succ (m a d : Nat) :
    (List.range (m + 1)).map (fun t => a + t * d) = a :: (List.range m).map (fun t => a + (t + 1) * d) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.zero_mul, Nat.add_zero]; rfl

private theorem range_map_ap_pairwise (k a d : Nat) (hd : 0 < d) :
    ((List.range k).map (fun t => a + t * d)).Pairwise (· < ·) := by
  induction k generalizing a with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [range_map_ap_succ]
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      have : 1 * d ≤ (t + 1) * d := Nat.mul_le_mul_right d (by omega); omega
    · have hEq : (List.range m).map (fun t => a + (t + 1) * d) = (List.range m).map (fun t => (a + d) + t * d) :=
        List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
      rw [hEq]; exact ih (a + d)

private theorem ap_insert_head_rigid {r a d u j0 j1 j2 : Nat} {rest : List Nat}
    (hr : 3 ≤ r) (hp : (j0 :: j1 :: j2 :: rest).Pairwise (· < ·)) (hu : u ∉ j0 :: j1 :: j2 :: rest)
    (heq : insertSorted u (j0 :: j1 :: j2 :: rest) = (List.range (r + 1)).map (fun t => a + t * d)) :
    min (j1 - j0) (j2 - j1) = d ∧ ((u < j0 ∧ u = a ∧ j0 = a + d) ∨ (j0 < u ∧ j0 = a)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  have hmap4 : (List.range (r' + 3 + 1)).map (fun t => a + t * d) =
      a :: (a + d) :: (a + 2 * d) :: (a + 3 * d) :: (List.range r').map (fun t => a + (t + 4) * d) := by
    rw [range_map_ap_succ]
    have h1 : (List.range (r' + 3)).map (fun t => a + (t + 1) * d) = (List.range (r' + 3)).map (fun t => (a + d) + t * d) :=
      List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [h1, range_map_ap_succ]
    have h2 : (List.range (r' + 2)).map (fun t => (a + d) + (t + 1) * d) = (List.range (r' + 2)).map (fun t => (a + 2 * d) + t * d) :=
      List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [h2, range_map_ap_succ]
    have h3 : (List.range (r' + 1)).map (fun t => (a + 2 * d) + (t + 1) * d) = (List.range (r' + 1)).map (fun t => (a + 3 * d) + t * d) :=
      List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [h3, range_map_ap_succ]; congr 4
    exact List.map_congr_left (fun t _ => by rw [Nat.add_mul, Nat.add_mul]; omega)
  rw [hmap4] at heq
  have hne0 : u ≠ j0 := fun h => hu (h ▸ List.mem_cons_self ..)
  have hne1 : u ≠ j1 := fun h => hu (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hne2 : u ≠ j2 := fun h => hu (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [List.pairwise_cons] at hp
  have hj01 : j0 < j1 := hp.1 j1 (List.mem_cons_self ..)
  have hj12 : j1 < j2 := (List.pairwise_cons.mp hp.2).1 j2 (List.mem_cons_self ..)
  by_cases h0 : u < j0
  · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = u :: j0 :: j1 :: j2 :: rest := by simp [insertSorted, h0]
    rw [hins] at heq; injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3; injection t3 with e3 _
    exact ⟨by omega, Or.inl ⟨h0, e0, e1⟩⟩
  · have hgt0 : j0 < u := by omega
    by_cases h1 : u < j1
    · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = j0 :: u :: j1 :: j2 :: rest := by simp [insertSorted, h0, hne0, h1]
      rw [hins] at heq; injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3; injection t3 with e3 _
      exact ⟨by omega, Or.inr ⟨hgt0, e0⟩⟩
    · have hgt1 : j1 < u := by omega
      by_cases h2 : u < j2
      · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = j0 :: j1 :: u :: j2 :: rest := by simp [insertSorted, h0, hne0, h1, hne1, h2]
        rw [hins] at heq; injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 t3; injection t3 with e3 _
        exact ⟨by omega, Or.inr ⟨hgt0, e0⟩⟩
      · have hins : insertSorted u (j0 :: j1 :: j2 :: rest) = j0 :: j1 :: j2 :: insertSorted u rest := by simp [insertSorted, h0, hne0, h1, hne1, h2, hne2]
        rw [hins] at heq; injection heq with e0 t1; injection t1 with e1 t2; injection t2 with e2 _
        exact ⟨by omega, Or.inr ⟨hgt0, e0⟩⟩

theorem solve_twin_completion_rigidity : Target_Twin_Completion_Rigidity := by
  intro r u v J hr huv hJp hJlen huJ hvJ ⟨a1, d1, hd1, hall1⟩ ⟨a2, d2, hd2, hall2⟩
  let E1 := (List.range (r + 1)).map (fun t => a1 + t * d1)
  let E2 := (List.range (r + 1)).map (fun t => a2 + t * d2)
  have hEq1 : insertSorted u J = E1 := by
    apply Eq.symm
    apply eq_of_pairwise_subset_len (range_map_ap_pairwise (r + 1) a1 d1 hd1) (insertSorted_pairwise hJp)
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; exact hall1 t (List.mem_range.mp ht)
    · rw [insertSorted_length_of_not_mem huJ, hJlen]; simp
  have hEq2 : insertSorted v J = E2 := by
    apply Eq.symm
    apply eq_of_pairwise_subset_len (range_map_ap_pairwise (r + 1) a2 d2 hd2) (insertSorted_pairwise hJp)
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; exact hall2 t (List.mem_range.mp ht)
    · rw [insertSorted_length_of_not_mem hvJ, hJlen]; simp
  cases hJ : J with
  | nil => rw [hJ] at hJlen; simp at hJlen; omega
  | cons j0 t1 =>
    cases t1 with
    | nil => rw [hJ] at hJlen; simp at hJlen; omega
    | cons j1 t2 =>
      cases t2 with
      | nil => rw [hJ] at hJlen; simp at hJlen; omega
      | cons j2 rest =>
        rw [hJ] at hJp huJ hvJ hEq1 hEq2
        obtain ⟨hd1_eq, hcase1⟩ := ap_insert_head_rigid hr hJp huJ hEq1
        obtain ⟨hd2_eq, hcase2⟩ := ap_insert_head_rigid hr hJp hvJ hEq2
        have hd_eq : d1 = d2 := by omega
        subst hd_eq
        have ha_ne : a1 ≠ a2 := by
          intro haeq
          have heqUV : insertSorted u (j0 :: j1 :: j2 :: rest) = insertSorted v (j0 :: j1 :: j2 :: rest) := by
            rw [hEq1, hEq2]; simp [E1, E2, haeq]
          have hu_in_v : u ∈ insertSorted v (j0 :: j1 :: j2 :: rest) :=
            heqUV ▸ (mem_insertSorted u u _).mpr (Or.inl rfl)
          rcases (mem_insertSorted v u _).mp hu_in_v with rfl | huin
          · omega
          · exact huJ huin
        have honly : u < j0 ∧ u = a1 ∧ j0 = a1 + d1 ∧ a2 = u + d1 := by
          rcases hcase1 with ⟨hu1, hua1, hj0a1⟩ | ⟨hgtu, hj0a1⟩
          · rcases hcase2 with ⟨_, _, hj0a2⟩ | ⟨_, hj0a2⟩
            · omega
            · exact ⟨hu1, hua1, hj0a1, by omega⟩
          · rcases hcase2 with ⟨hv1, _, _⟩ | ⟨_, hj0a2⟩ <;> omega
        obtain ⟨hult, hua1, _, ha2eq⟩ := honly
        subst hua1
        have hins_u : insertSorted u (j0 :: j1 :: j2 :: rest) = u :: (j0 :: j1 :: j2 :: rest) := by simp [insertSorted, hult]
        rw [hins_u] at hEq1; dsimp only [E1] at hEq1; rw [range_map_ap_succ] at hEq1
        injection hEq1 with _ hJ_eq
        have hv_in_E2 : v ∈ E2 := hEq2 ▸ (mem_insertSorted v v _).mpr (Or.inl rfl)
        rcases List.mem_map.mp hv_in_E2 with ⟨t, ht, hvt⟩
        have ht_lt : t < r + 1 := List.mem_range.mp ht
        have ht_eq_r : t = r := Classical.byContradiction (fun hne => by
          have ht_r : t < r := by omega
          have hv_in_J : v ∈ j0 :: j1 :: j2 :: rest := by
            rw [hJ_eq]; refine List.mem_map.mpr ⟨t, List.mem_range.mpr ht_r, ?_⟩
            rw [← hvt, ha2eq, Nat.add_mul, Nat.one_mul]; omega
          exact hvJ hv_in_J)
        have hv_eq : v = u + (r + 1) * d1 := by rw [← hvt, ht_eq_r, ha2eq, Nat.add_mul, Nat.one_mul]; omega
        have hsub_eq : v - u = (r + 1) * d1 := by omega
        have hmod : (v - u) % (r + 1) = 0 := by rw [hsub_eq, Nat.mul_mod_right]
        have hdiv : (v - u) / (r + 1) = d1 := by rw [hsub_eq, Nat.mul_div_right d1 (by omega)]
        exact ⟨hmod, by rw [hdiv]; exact hJ_eq⟩

/-! ## Part 3. Proof of `Target_Equianharmonic_Mod7_Obstruction` -/

private def strip7 : Nat → Nat → Nat → Nat × Nat
  | 0, d1, d2 => (d1 % 7, d2 % 7)
  | n + 1, d1, d2 => if d1 % 7 = 0 ∧ d2 % 7 = 0 then strip7 n (d1 / 7) (d2 / 7) else (d1 % 7, d2 % 7)

private def equiOrb7FastNat (x0 x1 x2 : Nat) : Nat :=
  let (s0, s1, s2) := sort3 x0 x1 x2
  let (a, b) := strip7 3 (s1 - s0) (s2 - s0)
  let c := (b + 7 - a) % 7
  if a = 0 ∨ b = 0 ∨ c = 0 then 137
  else if (a * a + b * b + 6 * a * b) % 7 = 0 then 138
  else 136

private theorem equiOrb7Prim_bounds (x0 x1 x2 : Nat) :
    136 ≤ equiOrb7Prim x0 x1 x2 ∧ equiOrb7Prim x0 x1 x2 ≤ 138 := by
  unfold equiOrb7Prim; dsimp only
  split
  · omega
  · split <;> omega

private theorem equiOrb7FastNat_bounds (x0 x1 x2 : Nat) :
    136 ≤ equiOrb7FastNat x0 x1 x2 ∧ equiOrb7FastNat x0 x1 x2 ≤ 138 := by
  unfold equiOrb7FastNat; dsimp only
  split
  · omega
  · split <;> omega

private theorem equiOrb7Prim_eq_fast_le20 (t u v : Nat) (ht : t ≤ 20) (hu : u ≤ 20) (hv : v ≤ 20) :
    equiOrb7Prim t u v = (equiOrb7FastNat t u v : Int) := by
  have hd : ∀ d1 d2 : Fin 21,
      (let g := Nat.gcd d1.val d2.val
       let a := (if g = 0 then d1.val else d1.val / g) % 7
       let b := (if g = 0 then d2.val else d2.val / g) % 7
       let c := (b + 7 - a) % 7
       if a = 0 ∨ b = 0 ∨ c = 0 then (137 : Int)
       else if (a * a + b * b + 6 * a * b) % 7 = 0 then 138 else 136) =
      Int.ofNat (match strip7 3 d1.val d2.val with
        | (a, b) =>
          let c := (b + 7 - a) % 7
          if a = 0 ∨ b = 0 ∨ c = 0 then 137
          else if (a * a + b * b + 6 * a * b) % 7 = 0 then 138 else 136) := by decide
  have hsort : (sort3 t u v).2.1 - (sort3 t u v).1 < 21 ∧ (sort3 t u v).2.2 - (sort3 t u v).1 < 21 := by
    unfold sort3
    by_cases h1 : t ≤ u <;> simp only [h1, ↓reduceIte]
    · by_cases h2 : v < t <;> simp only [h2, ↓reduceIte]
      · omega
      · by_cases h3 : v < u <;> simp only [h3, ↓reduceIte] <;> omega
    · by_cases h2 : v < u <;> simp only [h2, ↓reduceIte]
      · omega
      · by_cases h3 : v < t <;> simp only [h3, ↓reduceIte] <;> omega
  rcases hs : sort3 t u v with ⟨s0, s1, s2⟩
  rw [hs] at hsort
  have hres := hd ⟨s1 - s0, hsort.1⟩ ⟨s2 - s0, hsort.2⟩
  unfold equiOrb7Prim equiOrb7FastNat
  rw [hs]
  exact hres

private def sum7Nat (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private def checkPair20Nat (u v : Nat) : Bool :=
  let s0 := sum7Nat (fun t => if t == u || t == v then 171 else equiOrb7FastNat t u v)
  let s1 := sum7Nat (fun t => if t == u then 41 else if t == v then 0 else 171 - equiOrb7FastNat v t u)
  let s2 := sum7Nat (fun t => if t == u || t == v then 0 else equiOrb7FastNat v u t - 130)
  decide (s0 ≤ 1026) && decide (s1 ≤ 246) && decide (s2 ≤ 48)

private theorem checkWindow20Nat_true :
    (List.range 21).all (fun u => (List.range 21).all (fun v => if u == v then true else checkPair20Nat u v)) = true := by
  decide

private theorem sumR_7_eq_sum7Nat_int (f : Nat → Nat) :
    sumR 7 (fun t => (f t : Int)) = (sum7Nat f : Int) := by
  simp only [sumR, sum7Nat, Int.zero_add, Int.natCast_add]

theorem solve_equianharmonic_mod7_obstruction : Target_Equianharmonic_Mod7_Obstruction := by
  refine ⟨rfl, ?_, by decide, ?_, ?_, by decide, by decide⟩
  · intro N; induction N with
    | zero => rfl
    | succ m ih =>
      change sumR m (fun i => yEqui7Prim [i]) + yEqui7Prim [m] = 212 * ((m + 1 : Nat) : Int)
      rw [ih]; change 212 * (m : Int) + 212 = 212 * ((m + 1 : Nat) : Int); omega
  · intro I J hlen
    match J with
    | [] =>
      match I with
      | [] => exact Int.le_trans (by decide : (0 : Int) ≤ 261) (Int.le_refl _)
      | [_] => exact Int.le_trans (by decide : (0 : Int) ≤ 212) (Int.le_refl _)
      | [_, _] => exact Int.le_trans (by decide : (0 : Int) ≤ 171) (Int.le_refl _)
      | [x0, x1, x2] => have hb := equiOrb7Prim_bounds x0 x1 x2; change 0 ≤ equiOrb7Prim x0 x1 x2; omega
      | _ :: _ :: _ :: _ :: _ => simp at hlen
    | [j0] =>
      match I with
      | [] => exact Int.le_trans (by decide : (0 : Int) ≤ 49) (Int.le_refl _)
      | [_] => exact Int.le_trans (by decide : (0 : Int) ≤ 41) (Int.le_refl _)
      | [x0, x1] => have hb := equiOrb7Prim_bounds j0 x0 x1; change 0 ≤ 171 - equiOrb7Prim j0 x0 x1; omega
      | _ :: _ :: _ :: _ => simp at hlen
    | [j0, j1] =>
      match I with
      | [] => exact Int.le_trans (by decide : (0 : Int) ≤ 8) (Int.le_refl _)
      | [x0] => have hb := equiOrb7Prim_bounds j1 j0 x0; change 0 ≤ (212 - 171) - (171 - equiOrb7Prim j1 j0 x0); omega
      | _ :: _ :: _ => simp at hlen
    | [j0, j1, j2] =>
      match I with
      | [] => have hb := equiOrb7Prim_bounds j2 j1 j0; change 0 ≤ ((261 - 212) - (212 - 171)) - ((212 - 171) - (171 - equiOrb7Prim j2 j1 j0)); omega
      | _ :: _ => simp at hlen
    | _ :: _ :: _ :: _ :: _ => simp at hlen; omega
  · intro u v hu hv huv
    have hall := List.all_eq_true.mp checkWindow20Nat_true u (List.mem_range.mpr (by omega))
    have hvall := List.all_eq_true.mp hall v (List.mem_range.mpr (by omega))
    have hbeq : (u == v) = false := beq_false_of_ne huv
    rw [hbeq] at hvall
    simp only [Bool.false_eq_true, ↓reduceIte] at hvall
    dsimp only [checkPair20Nat] at hvall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvall
    obtain ⟨⟨h0, h1⟩, h2⟩ := hvall
    have hsum_eq : ∀ (f : Nat → Int) (g : Nat → Nat),
        (∀ t, t < 7 → f t = (g t : Int)) → sumR 7 f = (sum7Nat g : Int) := by
      intro f g hfg; rw [← sumR_7_eq_sum7Nat_int]
      exact sumR_congr hfg
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_eq _ (fun t => if t == u || t == v then 171 else equiOrb7FastNat t u v) (fun t ht => by
        simp only [saAtomMulX, saAtom, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte, yEqui7Prim]
        by_cases htu : t = u
        · subst htu; simp
        · by_cases htv : t = v
          · subst htv; simp
          · simp only [htu, htv, beq_false_of_ne htu, beq_false_of_ne htv, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact equiOrb7Prim_eq_fast_le20 t u v (by omega) hu hv)]
      change _ ≤ (1026 : Int); omega
    · rw [hsum_eq _ (fun t => if t == u then 41 else if t == v then 0 else 171 - equiOrb7FastNat v t u) (fun t ht => by
        simp only [saAtomMulX, saAtom, List.mem_singleton, yEqui7Prim]
        by_cases htu : t = u
        · subst htu; simp
        · by_cases htv : t = v
          · subst htv; simp [htu, beq_false_of_ne htu]
          · simp only [htu, htv, beq_false_of_ne htu, beq_false_of_ne htv, Bool.false_eq_true, ↓reduceIte]
            rw [equiOrb7Prim_eq_fast_le20 v t u hv (by omega) hu]
            have hb := equiOrb7FastNat_bounds v t u; omega)]
      change _ ≤ (246 : Int); omega
    · rw [hsum_eq _ (fun t => if t == u || t == v then 0 else equiOrb7FastNat v u t - 130) (fun t ht => by
        simp only [saAtomMulX, saAtom, List.not_mem_nil, List.mem_cons, or_false, ↓reduceIte, yEqui7Prim]
        by_cases htu : t = u
        · subst htu; simp
        · by_cases htv : t = v
          · subst htv; simp
          · simp only [htu, htv, beq_false_of_ne htu, beq_false_of_ne htv,
              or_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [equiOrb7Prim_eq_fast_le20 v u t hv hu (by omega)]
            have hb := equiOrb7FastNat_bounds v u t; omega)]
      change _ ≤ (48 : Int); omega

/-! ## Part 4. Proof of `Target_Critical_Diagonal_Exponent_Gap` -/

theorem solve_critical_diagonal_exponent_gap : Target_Critical_Diagonal_Exponent_Gap :=
  ⟨fun _ _ _ _ _ => by omega, by decide⟩

end PalomarV023CriticalDuality
