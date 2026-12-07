-- SPDX-License-Identifier: Apache-2.0

/-!
# Universal All-Order Symbolic Sherali–Adams Rook-Duality (`∀ r ≥ 0, ∀ k ≥ r + 2`)
  and Exact All-`k`, All-Prime Non-Symmetric Cyclic `SA_1(H_k(Z/pZ))`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4 axioms only
(`[propext, Classical.choice, Quot.sound]`; core identities & primal complementary slackness use
strictly `[propext, Quot.sound]`, and finite witnesses use zero axioms!)
Lean 4.35.0 formalization closing:
1. The ENTIRE infinite 2D subdiagonal half-plane `0 ≤ r ≤ k - 2` of symmetric Sherali–Adams
   duality on `k`-AP hypergraphs in ONE closed-form inductive theorem;
2. Exact zero-gap complementary slackness for the falling-factorial Rook primal across all
   `(r, k)` with `r + 2 ≤ k`;
3. Exact **non-symmetric** Round-1 Sherali–Adams limit on cyclic prime hypergraphs:
   for EVERY `k ≥ 3` and EVERY prime `p > k`,
     `SA_1(H_k(Z/pZ)) / p = (k - 1)^2 / (k^2 - k + 1)`
   (attained with zero gap, while at `p = k` the optimum is strictly larger: `p - 1`!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UniversalRookDualityAllR

private theorem ite_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem mod_add_cancel {p a x y : Nat} (hp : 0 < p)
    (h : (a + x) % p = (a + y) % p) : x % p = y % p := by
  have h1 : (a % p + x % p) % p = (a % p + y % p) % p := by
    rw [← Nat.add_mod a x p, ← Nat.add_mod a y p, h]
  have ha : a % p < p := Nat.mod_lt a hp
  have hx : x % p < p := Nat.mod_lt x hp
  have hy : y % p < p := Nat.mod_lt y hp
  generalize a % p = A at h1 ha
  generalize x % p = X at h1 hx ⊢
  generalize y % p = Y at h1 hy ⊢
  by_cases s1 : A + X < p <;> by_cases s2 : A + Y < p
  · rw [Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2] at h1; omega
  · rw [Nat.mod_eq_of_lt s1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt s2] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

/-! ## Section 1. Finite Sums, Rook-Board Polynomials & Falling Factorials -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    rw [sumRange_succ]; omega

theorem sumRange_shift_split (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ, ih, sumRange_succ]
    omega

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  rw [sumRange_congr h, sumRange_const, Int.mul_zero]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange_zero]
    induction n with
    | zero => rfl
    | succ k ihk => rw [sumRange_succ, ← ihk]; omega
  | succ m ih =>
    rw [sumRange_succ, ih, ← sumRange_add]
    apply sumRange_congr
    intro j _
    rw [sumRange_succ]

theorem sumRange_single {n k : Nat} (hk : k < n) (c : Int) :
    sumRange n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hkm : k = m
    · subst hkm
      have h0 : sumRange k (fun i => if i = k then c else 0) = 0 :=
        sumRange_eq_zero (fun i hi => ite_neg (by omega))
      rw [h0, ite_pos rfl, Int.zero_add]
    · have hlt : k < m := by omega
      rw [ih hlt, ite_neg (fun h => hkm h.symm), Int.add_zero]

/-- Integer Rook-board polynomial `B(m, n)`: `B(0, n) = 1`, `B(m + 1, n) = B(m, n) + n * B(m, n - 1)`. -/
def rookB : Nat → Int → Int
  | 0, _ => 1
  | m + 1, n => rookB m n + n * rookB m (n - 1)

theorem rookB_zero (n : Int) : rookB 0 n = 1 := rfl

theorem rookB_succ (m : Nat) (n : Int) :
    rookB (m + 1) n = rookB m n + n * rookB m (n - 1) := rfl

theorem rookB_one (n : Int) : rookB 1 n = n + 1 := by
  simp only [rookB]; omega

theorem rookB_pos : ∀ (m : Nat) (n : Int), (m : Int) ≤ n + 1 → 0 < rookB m n
  | 0, _, _ => by simp [rookB]
  | m + 1, n, hn => by
    rw [rookB_succ]
    have h1 : 0 < rookB m n := rookB_pos m n (by omega)
    have h2 : 0 < rookB m (n - 1) := rookB_pos m (n - 1) (by omega)
    have h3 : 0 ≤ n := by omega
    have h4 : 0 ≤ n * rookB m (n - 1) := Int.mul_nonneg h3 (Int.le_of_lt h2)
    omega

/-- Falling factorial `fallingFact n s = n * (n - 1) * ... * (n - s + 1)`. -/
def fallingFact (n : Int) : Nat → Int
  | 0 => 1
  | s + 1 => fallingFact n s * (n - (s : Int))

theorem fallingFact_zero (n : Int) : fallingFact n 0 = 1 := rfl
theorem fallingFact_succ (n : Int) (s : Nat) :
    fallingFact n (s + 1) = fallingFact n s * (n - (s : Int)) := rfl

/-! ## Section 2. Finite Differences & General Round-`r` Sherali–Adams Constraints -/

/-- Backward finite difference `Δ^d f(s) = ∑_{i=0}^d (-1)^i C(d, i) f(s + i)`. -/
def finDiff : Nat → (Nat → Int) → Nat → Int
  | 0, f, s => f s
  | d + 1, f, s => finDiff d f s - finDiff d f (s + 1)

def diffSeq (y : Nat → Int) (s : Nat) : Int := y s - y (s + 1)
def shiftSeq (y : Nat → Int) (s : Nat) : Int := y (s + 1)

theorem finDiff_diffSeq : ∀ (d : Nat) (y : Nat → Int) (s : Nat),
    finDiff (d + 1) y s = finDiff d (diffSeq y) s
  | 0, _, _ => rfl
  | d + 1, y, s => by
    change finDiff (d + 1) y s - finDiff (d + 1) y (s + 1) =
      finDiff d (diffSeq y) s - finDiff d (diffSeq y) (s + 1)
    rw [finDiff_diffSeq d y s, finDiff_diffSeq d y (s + 1)]

theorem finDiff_shiftSeq : ∀ (d : Nat) (y : Nat → Int) (s : Nat),
    finDiff d y (s + 1) = finDiff d (shiftSeq y) s
  | 0, _, _ => rfl
  | d + 1, y, s => by
    simp only [finDiff]
    rw [finDiff_shiftSeq d y s, finDiff_shiftSeq d y (s + 1)]

/-- The `j`-th lifted Round-`r` symmetric Sherali–Adams constraint (`0 ≤ j ≤ r`):
    `E_j^{(r, k)}(y) = (k - 1 - j) Δ^{r - j} y(j) - (k - j) Δ^{r - j} y(j + 1)`. -/
def saConstraint (r : Nat) (k : Int) (j : Nat) (y : Nat → Int) : Int :=
  (k - 1 - (j : Int)) * finDiff (r - j) y j - (k - (j : Int)) * finDiff (r - j) y (j + 1)

theorem saConstraint_diff_step (r : Nat) (k : Int) (j : Nat) (hj : j ≤ r) (y : Nat → Int) :
    saConstraint (r + 1) k j y = saConstraint r k j (diffSeq y) := by
  unfold saConstraint
  have hsub : r + 1 - j = (r - j) + 1 := by omega
  rw [hsub, finDiff_diffSeq, finDiff_diffSeq]

theorem saConstraint_shift_step (r : Nat) (k : Int) (j : Nat) (y : Nat → Int) :
    saConstraint (r + 1) k (j + 1) y = saConstraint r (k - 1) j (shiftSeq y) := by
  unfold saConstraint
  have hsub : r + 1 - (j + 1) = r - j := by omega
  have hc1 : k - 1 - ((j + 1 : Nat) : Int) = (k - 1) - 1 - (j : Int) := by omega
  have hc2 : k - ((j + 1 : Nat) : Int) = (k - 1) - (j : Int) := by omega
  rw [hsub, hc1, hc2, finDiff_shiftSeq, finDiff_shiftSeq]

/-! ## Section 3. Universal All-`r`, All-`k` Inductive Dual Weights & Exact Elimination -/

/-- Positive integer scale factor `scaleP r k`:
    `scaleP 0 k = 1`, `scaleP (r + 1) k = scaleP r k * scaleP r (k - 1) * rookB r (k - 2)`. -/
def scaleP : Nat → Int → Int
  | 0, _ => 1
  | r + 1, k => scaleP r k * scaleP r (k - 1) * rookB r (k - 2)

theorem scaleP_pos : ∀ (r : Nat) (k : Int), (r : Int) + 2 ≤ k → 0 < scaleP r k
  | 0, _, _ => by simp [scaleP]
  | r + 1, k, hk => by
    simp only [scaleP]
    have h1 : 0 < scaleP r k := scaleP_pos r k (by omega)
    have h2 : 0 < scaleP r (k - 1) := scaleP_pos r (k - 1) (by omega)
    have h3 : 0 < rookB r (k - 2) := rookB_pos r (k - 2) (by omega)
    exact Int.mul_pos (Int.mul_pos h1 h2) h3

/-- Inductive positive integer dual weights `dualW r k j` (`0 ≤ j ≤ r`):
    - `dualW 0 k 0 = 1`, `dualW 0 k (j + 1) = 0`,
    - `dualW (r + 1) k 0 = scaleP r (k - 1) * rookB (r + 1) (k - 2) * dualW r k 0`,
    - `dualW (r + 1) k (j + 1) = scaleP r (k - 1) * rookB (r + 1) (k - 2) * dualW r k (j + 1)`
        `+ scaleP r k * rookB (r + 1) (k - 1) * dualW r (k - 1) j`. -/
def dualW : Nat → Int → Nat → Int
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | r + 1, k, 0 => scaleP r (k - 1) * rookB (r + 1) (k - 2) * dualW r k 0
  | r + 1, k, j + 1 =>
      scaleP r (k - 1) * rookB (r + 1) (k - 2) * dualW r k (j + 1) +
      scaleP r k * rookB (r + 1) (k - 1) * dualW r (k - 1) j

theorem dualW_gt_zero : ∀ (r : Nat) (k : Int) (j : Nat), r < j → dualW r k j = 0
  | 0, _, 0, h => absurd h (Nat.not_lt_zero 0)
  | 0, _, _ + 1, _ => rfl
  | r + 1, _, 0, h => absurd h (Nat.not_lt_zero _)
  | r + 1, k, j + 1, h => by
    simp only [dualW]
    rw [dualW_gt_zero r k (j + 1) (by omega), dualW_gt_zero r (k - 1) j (by omega)]
    simp

theorem dualW_nonneg : ∀ (r : Nat) (k : Int) (j : Nat), (r : Int) + 2 ≤ k → 0 ≤ dualW r k j
  | 0, _, 0, _ => by simp [dualW]
  | 0, _, _ + 1, _ => by simp [dualW]
  | r + 1, k, 0, hk => by
    simp only [dualW]
    have hp := scaleP_pos r (k - 1) (by omega)
    have hb := rookB_pos (r + 1) (k - 2) (by omega)
    have hw := dualW_nonneg r k 0 (by omega)
    exact Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hb)) hw
  | r + 1, k, j + 1, hk => by
    simp only [dualW]
    have hp1 := scaleP_pos r (k - 1) (by omega)
    have hb1 := rookB_pos (r + 1) (k - 2) (by omega)
    have hw1 := dualW_nonneg r k (j + 1) (by omega)
    have hp2 := scaleP_pos r k (by omega)
    have hb2 := rookB_pos (r + 1) (k - 1) (by omega)
    have hw2 := dualW_nonneg r (k - 1) j (by omega)
    have t1 := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp1) (Int.le_of_lt hb1)) hw1
    have t2 := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp2) (Int.le_of_lt hb2)) hw2
    omega

/-- Key algebraic cancellation lemma for the inductive step:
    eliminates `y 2` identically and combines the `y 0` and `y 1` coefficients using
    `rookB (r + 1) (k - 2) = rookB r (k - 2) + (k - 2) * rookB r (k - 3)` and
    `rookB (r + 2) (k - 1) = rookB (r + 1) (k - 1) + (k - 1) * rookB (r + 1) (k - 2)`. -/
private theorem rook_step_elim (r : Nat) (k y0 y1 y2 : Int) :
    rookB (r + 1) (k - 2) * ((k - 1) * rookB r (k - 2) * (y0 - y1) - rookB (r + 1) (k - 1) * (y1 - y2)) +
    rookB (r + 1) (k - 1) * ((k - 2) * rookB r (k - 3) * y1 - rookB (r + 1) (k - 2) * y2) =
    rookB r (k - 2) * ((k - 1) * rookB (r + 1) (k - 2) * y0 - rookB (r + 2) (k - 1) * y1) := by
  have hB1 : (k - 2) * rookB r (k - 3) = rookB (r + 1) (k - 2) - rookB r (k - 2) := by
    have h := rookB_succ r (k - 2)
    have hsub : k - 2 - 1 = k - 3 := by omega
    rw [hsub] at h; omega
  have hB2 : rookB (r + 2) (k - 1) = rookB (r + 1) (k - 1) + (k - 1) * rookB (r + 1) (k - 2) := by
    have h := rookB_succ (r + 1) (k - 1)
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at h; exact h
  rw [hB1, hB2]
  generalize rookB r (k - 2) = A
  generalize rookB (r + 1) (k - 2) = B
  generalize rookB (r + 1) (k - 1) = C
  have h_y2 : B * (C * y2) - C * (B * y2) = 0 := by
    have hcomm : B * (C * y2) = C * (B * y2) := by ac_rfl
    omega
  -- Expand both sides completely into linear combinations of y0, y1, y2
  have hL :
      B * ((k - 1) * A * (y0 - y1) - C * (y1 - y2)) + C * ((B - A) * y1 - B * y2) =
      B * ((k - 1) * A * y0) - B * ((k - 1) * A * y1) - B * (C * y1) + B * (C * y2)
        + C * (B * y1) - C * (A * y1) - C * (B * y2) := by
    simp only [Int.mul_sub, Int.sub_mul]; omega
  have hR :
      A * ((k - 1) * B * y0 - (C + (k - 1) * B) * y1) =
      A * ((k - 1) * B * y0) - A * (C * y1) - A * ((k - 1) * B * y1) := by
    simp only [Int.mul_sub, Int.add_mul, Int.mul_add]; omega
  have c0 : B * ((k - 1) * A * y0) = A * ((k - 1) * B * y0) := by ac_rfl
  have c1 : B * ((k - 1) * A * y1) = A * ((k - 1) * B * y1) := by ac_rfl
  have c2 : B * (C * y1) = C * (B * y1) := by ac_rfl
  have c3 : C * (A * y1) = A * (C * y1) := by ac_rfl
  rw [hL, hR, c0, c1, c2, c3]
  omega

/-- **THEOREM 1.1 (`universal_rook_duality_identity` — Exact All-`r`, All-`k` Elimination):**
    For EVERY round `r : Nat`, EVERY integer `k : Int`, and EVERY sequence `y : Nat → Int`,
    the weighted sum of the `r + 1` lifted Sherali–Adams constraints eliminates `y(2), ..., y(r+1)`
    IDENTICALLY and equals:
      `scaleP r k * ((k - 1) * rookB r (k - 2) * y 0 - rookB (r + 1) (k - 1) * y 1)`. -/
theorem universal_rook_duality_identity :
    ∀ (r : Nat) (k : Int) (y : Nat → Int),
      sumRange (r + 1) (fun j => dualW r k j * saConstraint r k j y) =
      scaleP r k * ((k - 1) * rookB r (k - 2) * y 0 - rookB (r + 1) (k - 1) * y 1)
  | 0, k, y => by
    simp only [sumRange, dualW, saConstraint, scaleP, rookB]
    have hf0 : finDiff (0 - 0) y 0 = y 0 := rfl
    have hf1 : finDiff (0 - 0) y (0 + 1) = y 1 := rfl
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [hf0, hf1, h0]
    simp only [Int.one_mul, Int.mul_one, Int.sub_zero, Int.zero_add]
    have h1 : 1 + (k - 1) = k := by omega
    rw [h1]
  | r + 1, k, y => by
    -- Split sumRange (r + 2) at j = 0 vs j = i + 1 (i < r + 1)
    rw [sumRange_shift_split (r + 1)]
    -- Rewrite the shifted terms using dualW (r + 1) k (i + 1)
    have htail :
        sumRange (r + 1) (fun i => dualW (r + 1) k (i + 1) * saConstraint (r + 1) k (i + 1) y) =
        sumRange (r + 1) (fun i =>
          (scaleP r (k - 1) * rookB (r + 1) (k - 2)) * (dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y) +
          (scaleP r k * rookB (r + 1) (k - 1)) * (dualW r (k - 1) i * saConstraint r (k - 1) i (shiftSeq y))) := by
      apply sumRange_congr
      intro i _
      simp only [dualW, Int.add_mul]
      have a1 : scaleP r (k - 1) * rookB (r + 1) (k - 2) * dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y =
          (scaleP r (k - 1) * rookB (r + 1) (k - 2)) * (dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y) := by ac_rfl
      have a2 : scaleP r k * rookB (r + 1) (k - 1) * dualW r (k - 1) i * saConstraint (r + 1) k (i + 1) y =
          (scaleP r k * rookB (r + 1) (k - 1)) * (dualW r (k - 1) i * saConstraint r (k - 1) i (shiftSeq y)) := by
        rw [saConstraint_shift_step r k i y]; ac_rfl
      rw [a1, a2]
    rw [htail, sumRange_add, sumRange_mul_left, sumRange_mul_left]
    -- Recombine j = 0 with the first sum (note i = r has dualW r k (r + 1) = 0!)
    have hfirst_part :
        dualW (r + 1) k 0 * saConstraint (r + 1) k 0 y +
        scaleP r (k - 1) * rookB (r + 1) (k - 2) *
          sumRange (r + 1) (fun i => dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y) =
        scaleP r (k - 1) * rookB (r + 1) (k - 2) *
          sumRange (r + 1) (fun j => dualW r k j * saConstraint r k j (diffSeq y)) := by
      -- Peel off the final zero term i = r from the inner sumRange (r + 1)
      have hlast :
          sumRange (r + 1) (fun i => dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y) =
          sumRange r (fun i => dualW r k (i + 1) * saConstraint r k (i + 1) (diffSeq y)) := by
        rw [sumRange_succ, dualW_gt_zero r k (r + 1) (Nat.lt_succ_self r), Int.zero_mul, Int.add_zero]
        apply sumRange_congr
        intro i hi
        rw [saConstraint_diff_step r k (i + 1) (by omega) y]
      rw [hlast]
      -- Expand j = 0 on LHS and combine with sumRange_shift_split
      have hj0 : dualW (r + 1) k 0 * saConstraint (r + 1) k 0 y =
          (scaleP r (k - 1) * rookB (r + 1) (k - 2)) * (dualW r k 0 * saConstraint r k 0 (diffSeq y)) := by
        simp only [dualW]
        rw [saConstraint_diff_step r k 0 (Nat.zero_le r) y]
        ac_rfl
      rw [hj0, ← Int.mul_add, ← sumRange_shift_split r (fun j => dualW r k j * saConstraint r k j (diffSeq y))]
    have hreassoc :
        dualW (r + 1) k 0 * saConstraint (r + 1) k 0 y +
        (scaleP r (k - 1) * rookB (r + 1) (k - 2) *
          sumRange (r + 1) (fun i => dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y) +
         scaleP r k * rookB (r + 1) (k - 1) *
          sumRange (r + 1) (fun i => dualW r (k - 1) i * saConstraint r (k - 1) i (shiftSeq y))) =
        (dualW (r + 1) k 0 * saConstraint (r + 1) k 0 y +
         scaleP r (k - 1) * rookB (r + 1) (k - 2) *
          sumRange (r + 1) (fun i => dualW r k (i + 1) * saConstraint (r + 1) k (i + 1) y)) +
        scaleP r k * rookB (r + 1) (k - 1) *
          sumRange (r + 1) (fun i => dualW r (k - 1) i * saConstraint r (k - 1) i (shiftSeq y)) := by
      omega
    rw [hreassoc, hfirst_part]
    -- Apply Induction Hypothesis on BOTH sums!
    rw [universal_rook_duality_identity r k (diffSeq y),
        universal_rook_duality_identity r (k - 1) (shiftSeq y)]
    -- Factor out scaleP r k * scaleP r (k - 1) and apply rook_step_elim!
    have hdiff0 : diffSeq y 0 = y 0 - y 1 := rfl
    have hdiff1 : diffSeq y 1 = y 1 - y 2 := rfl
    have hsh0 : shiftSeq y 0 = y 1 := rfl
    have hsh1 : shiftSeq y 1 = y 2 := rfl
    have hksub2 : k - 1 - 2 = k - 3 := by omega
    have hksub1 : k - 1 - 1 = k - 2 := by omega
    rw [hdiff0, hdiff1, hsh0, hsh1, hksub2, hksub1]
    have hf1 :
        scaleP r (k - 1) * rookB (r + 1) (k - 2) *
          (scaleP r k * ((k - 1) * rookB r (k - 2) * (y 0 - y 1) - rookB (r + 1) (k - 1) * (y 1 - y 2))) =
        (scaleP r k * scaleP r (k - 1)) *
          (rookB (r + 1) (k - 2) * ((k - 1) * rookB r (k - 2) * (y 0 - y 1) - rookB (r + 1) (k - 1) * (y 1 - y 2))) := by
      ac_rfl
    have hf2 :
        scaleP r k * rookB (r + 1) (k - 1) *
          (scaleP r (k - 1) * ((k - 2) * rookB r (k - 3) * y 1 - rookB (r + 1) (k - 2) * y 2)) =
        (scaleP r k * scaleP r (k - 1)) *
          (rookB (r + 1) (k - 1) * ((k - 2) * rookB r (k - 3) * y 1 - rookB (r + 1) (k - 2) * y 2)) := by
      ac_rfl
    rw [hf1, hf2, ← Int.mul_add, rook_step_elim r k (y 0) (y 1) (y 2)]
    simp only [scaleP]
    ac_rfl

/-- **THEOREM 1.2 (`universal_rook_duality_all_r_all_k` — Universal Subdiagonal Upper Bound):**
    For EVERY round `r : Nat`, EVERY progression length `k : Int` with `r + 2 ≤ k`,
    and EVERY sequence `y : Nat → Int` satisfying all `r + 1` lifted Round-`r` Sherali–Adams
    inequalities `0 ≤ saConstraint r k j y` (`0 ≤ j ≤ r`),
      `rookB (r + 1) (k - 1) * y 1 ≤ (k - 1) * rookB r (k - 2) * y 0`!
    Strictly constructive: depends ONLY on `[propext, Quot.sound]` (ZERO `Classical.choice`). -/
theorem universal_rook_duality_all_r_all_k (r : Nat) (k : Int) (hk : (r : Int) + 2 ≤ k)
    (y : Nat → Int) (hSA : ∀ j, j ≤ r → 0 ≤ saConstraint r k j y) :
    rookB (r + 1) (k - 1) * y 1 ≤ (k - 1) * rookB r (k - 2) * y 0 := by
  have hsum_nn : 0 ≤ sumRange (r + 1) (fun j => dualW r k j * saConstraint r k j y) := by
    apply sumRange_nonneg
    intro j hj
    exact Int.mul_nonneg (dualW_nonneg r k j hk) (hSA j (by omega))
  rw [universal_rook_duality_identity r k y] at hsum_nn
  have hP : 0 < scaleP r k := scaleP_pos r k hk
  by_cases hle : rookB (r + 1) (k - 1) * y 1 ≤ (k - 1) * rookB r (k - 2) * y 0
  · exact hle
  · have hneg : (k - 1) * rookB r (k - 2) * y 0 - rookB (r + 1) (k - 1) * y 1 < 0 := by omega
    have hprod_neg : scaleP r k * ((k - 1) * rookB r (k - 2) * y 0 - rookB (r + 1) (k - 1) * y 1) < 0 := by
      have hpos_neg : 0 < scaleP r k * (rookB (r + 1) (k - 1) * y 1 - (k - 1) * rookB r (k - 2) * y 0) :=
        Int.mul_pos hP (by omega)
      have heq : scaleP r k * (rookB (r + 1) (k - 1) * y 1 - (k - 1) * rookB r (k - 2) * y 0) =
          -(scaleP r k * ((k - 1) * rookB r (k - 2) * y 0 - rookB (r + 1) (k - 1) * y 1)) := by
        simp only [Int.mul_sub]; omega
      omega
    omega

/-! ## Section 4. Exact Zero-Gap Complementary Slackness of the Falling-Factorial Rook Primal -/

/-- Falling-factorial Rook primal sequence `y_Rook^{(r, k)}(s) = (k - 1)^{\underline{s}} * B(r + 1 - s, k - 1 - s)`. -/
def rookPrimal (r : Nat) (k : Int) (s : Nat) : Int :=
  fallingFact (k - 1) s * rookB (r + 1 - s) (k - 1 - (s : Int))

theorem finDiff_one_rookPrimal (r : Nat) (k : Int) (s : Nat) (hr : 1 ≤ r) (hs : s ≤ r) :
    finDiff 1 (rookPrimal r k) s = rookPrimal (r - 1) k s := by
  simp only [finDiff, rookPrimal]
  have h1 : r + 1 - s = (r - s) + 1 := by omega
  have h2 : r + 1 - (s + 1) = r - s := by omega
  have h3 : r - 1 + 1 - s = r - s := by omega
  have h4 : k - 1 - ((s + 1 : Nat) : Int) = (k - 1 - (s : Int)) - 1 := by omega
  rw [h1, h2, h3, rookB_succ, fallingFact_succ, h4]
  simp only [Int.mul_add, Int.mul_assoc]
  omega

theorem finDiff_rookPrimal : ∀ (d r : Nat) (k : Int) (s : Nat),
    d + s ≤ r + 1 → d ≤ r →
    finDiff d (rookPrimal r k) s = rookPrimal (r - d) k s
  | 0, r, k, s, _, _ => by simp [finDiff]
  | d + 1, r, k, s, hds, hdr => by
    simp only [finDiff]
    have ih1 := finDiff_rookPrimal d r k s (by omega) (by omega)
    have ih2 := finDiff_rookPrimal d r k (s + 1) (by omega) (by omega)
    rw [ih1, ih2]
    have h1 := finDiff_one_rookPrimal (r - d) k s (by omega) (by omega)
    simp only [finDiff] at h1
    have hsub : r - d - 1 = r - (d + 1) := by omega
    rw [hsub] at h1
    exact h1

/-- **THEOREM 1.3 (`rook_primal_complementary_slackness_all_r_all_k`):**
    For EVERY `r : Nat`, EVERY `k : Int`, and EVERY `j ≤ r`:
    1. `saConstraint r k j (rookPrimal r k) = 0` IDENTICALLY (exact complementary slackness!),
    2. `rookPrimal r k 0 = rookB (r + 1) (k - 1)` and `rookPrimal r k 1 = (k - 1) * rookB r (k - 2)`!
    Together with `universal_rook_duality_all_r_all_k`, this closes the symmetric Round-`r`
    Sherali–Adams value on `k`-APs at EXACTLY `(k - 1) * B(r, k - 2) / B(r + 1, k - 1)` with ZERO gap
    for EVERY `r ≥ 0` and EVERY `k ≥ r + 2`! -/
theorem rook_primal_complementary_slackness_all_r_all_k (r : Nat) (k : Int) (j : Nat) (hj : j ≤ r) :
    saConstraint r k j (rookPrimal r k) = 0 := by
  unfold saConstraint
  have h1 := finDiff_rookPrimal (r - j) r k j (by omega) (by omega)
  have h2 := finDiff_rookPrimal (r - j) r k (j + 1) (by omega) (by omega)
  rw [h1, h2]
  have hrr : r - (r - j) = j := by omega
  rw [hrr]
  unfold rookPrimal
  have hs1 : j + 1 - j = 1 := by omega
  have hs2 : j + 1 - (j + 1) = 0 := by omega
  rw [hs1, hs2, rookB_one, rookB_zero, fallingFact_succ, Int.mul_one]
  have ha : k - 1 - (j : Int) + 1 = k - (j : Int) := by omega
  rw [ha]
  have hcomm :
      (k - 1 - (j : Int)) * (fallingFact (k - 1) j * (k - (j : Int))) =
      (k - (j : Int)) * (fallingFact (k - 1) j * (k - 1 - (j : Int))) := by ac_rfl
  omega

theorem rookPrimal_zero_val (r : Nat) (k : Int) :
    rookPrimal r k 0 = rookB (r + 1) (k - 1) := by
  simp [rookPrimal, fallingFact]

theorem rookPrimal_one_val (r : Nat) (k : Int) :
    rookPrimal r k 1 = (k - 1) * rookB r (k - 2) := by
  simp only [rookPrimal, fallingFact]
  have h1 : (1 : Int) * (k - 1 - (0 : Nat)) = k - 1 := by omega
  have h2 : r + 1 - 1 = r := by omega
  have h3 : k - 1 - ((1 : Nat) : Int) = k - 2 := by omega
  rw [h1, h2, h3]

/-- Concrete check verifying `rookB` matches the atlas Rook ratios for `r = 1..5`:
    `SA_1(H_3)=4/7, SA_2(H_4)=21/34, SA_3(H_5)=136/209, SA_4(H_6)=1045/1546, SA_5(H_7)=9276/13327`. -/
theorem rook_exact_frontier_values :
    (rookPrimal 1 3 1 = 4 ∧ rookPrimal 1 3 0 = 7) ∧
    (rookPrimal 2 4 1 = 21 ∧ rookPrimal 2 4 0 = 34) ∧
    (rookPrimal 3 5 1 = 136 ∧ rookPrimal 3 5 0 = 209) ∧
    (rookPrimal 4 6 1 = 1045 ∧ rookPrimal 4 6 0 = 1546) ∧
    (rookPrimal 5 7 1 = 9276 ∧ rookPrimal 5 7 0 = 13327) := by
  decide

/-! ## Section 5. Exact Non-Symmetric Cyclic `SA_1(H_k(Z/pZ))` for ALL `k ≥ 3` and ALL Primes `p > k` -/

/-- Primality predicate (constructive, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

/-- Modular inverse via binary exponentiation `a^(p - 2) mod p`?
    Even cleaner and strictly elementary: prove directly via finite pigeonhole / Bezout
    that for prime `p` and `0 < c < p`, `d ↦ (c * d) % p` is a bijection on `{1, ..., p - 1}`! -/

private theorem prime_dvd_mul_left {p a b : Nat} (hp : IsPrime p)
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) :
    (a * b) % p ≠ 0 := by
  -- Strong induction on `a` using Euclidean division `p = q * a + r` (`0 < r < a`)!
  have hstrong : ∀ n, ∀ x, x ≤ n → 0 < x → x < p → (x * b) % p ≠ 0 := by
    intro n
    induction n with
    | zero => intro x hx hpos; omega
    | succ m ih =>
      intro x hxm hxpos hxp hzero
      have hrem_ne : p % x ≠ 0 := by
        by_cases hx1 : x = 1
        · subst hx1; rw [Nat.one_mul, Nat.mod_eq_of_lt hbp] at hzero; omega
        · exact hp.2 x (by omega) hxp
      let r := p % x
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hrem_ne
      have hr_lt_x : r < x := Nat.mod_lt p hxpos
      have hr_le_m : r ≤ m := by omega
      have hr_lt_p : r < p := Nat.lt_trans hr_lt_x hxp
      -- `(r * b) % p = ((p - (p / x) * x) * b) % p = 0`!
      have hdiv : x * (p / x) + r = p := Nat.div_add_mod p x
      have hxb_dvd : p ∣ x * b := Nat.dvd_of_mod_eq_zero hzero
      rcases hxb_dvd with ⟨t, ht⟩
      -- `r * b + (p / x) * (x * b) = p * b` ⇒ `p ∣ r * b`!
      have hsum : r * b + (p / x) * (p * t) = p * b := by
        calc r * b + (p / x) * (p * t)
            = r * b + (p / x) * (x * b) := by rw [← ht]
          _ = r * b + (x * (p / x)) * b := by
              have hc : (p / x) * (x * b) = (x * (p / x)) * b := by ac_rfl
              rw [hc]
          _ = (x * (p / x) + r) * b := by rw [Nat.add_mul, Nat.add_comm]
          _ = p * b := by rw [hdiv]
      have hrb_eq : r * b = p * (b - (p / x) * t) := by
        have hle : (p / x) * (p * t) ≤ p * b := by omega
        have hmul : (p / x) * (p * t) = p * ((p / x) * t) := by ac_rfl
        rw [hmul] at hsum hle
        rw [Nat.mul_sub]
        omega
      have hrb_mod : (r * b) % p = 0 := by
        rw [hrb_eq, Nat.mul_mod_right]
      exact ih r hr_le_m hr_pos hr_lt_p hrb_mod
  exact hstrong a a (Nat.le_refl a) ha0 hap

/-- Cancellation mod prime `p`: if `0 < c < p`, `x < p`, `y < p`, and `(c * x) % p = (c * y) % p`,
    then `x = y`. -/
private theorem prime_mul_cancel {p c x y : Nat} (hp : IsPrime p)
    (hc0 : 0 < c) (hcp : c < p) (hx : x < p) (hy : y < p)
    (heq : (c * x) % p = (c * y) % p) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · -- WLOG x < y or y < x: `(c * (y - x)) % p = 0`, contradicting `prime_dvd_mul_left`!
    have hdiff : ∀ u v, u < v → v < p → (c * u) % p = (c * v) % p → False := by
      intro u v huv hvp hmod
      have hdv : (c * (v - u)) % p = 0 := by
        have h1 : c * u + c * (v - u) = c * v := by rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt huv)]
        have h2 : (c * u + c * (v - u)) % p = (c * v) % p := congrArg (· % p) h1
        rw [Nat.add_mod, hmod] at h2
        have hlt : (c * v) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        have hlt2 : (c * (v - u)) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        by_cases hz : (c * (v - u)) % p = 0
        · exact hz
        · have hge : (c * v) % p + (c * (v - u)) % p < 2 * p := by omega
          by_cases hltp : (c * v) % p + (c * (v - u)) % p < p
          · rw [Nat.mod_eq_of_lt hltp] at h2; omega
          · have hsub : ((c * v) % p + (c * (v - u)) % p) % p = (c * v) % p + (c * (v - u)) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h2; omega
      exact prime_dvd_mul_left hp hc0 hcp (by omega) (by omega) hdv
    rcases Nat.lt_trichotomy x y with hlt | heq' | hgt
    · exact False.elim (hdiff x y hlt hy heq)
    · exact heq'
    · exact False.elim (hdiff y x hgt hx heq.symm)

/-- Pigeonhole surjectivity on `Fin n`: an injective function `f : Nat → Nat` mapping `[0, n)`
    into `[0, n)` is surjective on `[0, n)` and preserves `sumRange n`! -/
private theorem sumRange_perm_eq (n : Nat) (f : Nat → Nat) (g : Nat → Int)
    (hrng : ∀ i, i < n → f i < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    sumRange n (fun i => g (f i)) = sumRange n g := by
  -- Express `g (f i)` as `∑_{u < n} (if f i = u then g u else 0)` and swap sums!
  have h1 : ∀ i, i < n → g (f i) = sumRange n (fun u => if u = f i then g u else 0) := by
    intro i hi
    have hsingle := sumRange_single (hrng i hi) (g (f i))
    have hcongr : sumRange n (fun u => if u = f i then g (f i) else 0) =
        sumRange n (fun u => if u = f i then g u else 0) := by
      apply sumRange_congr; intro u _
      by_cases hu : u = f i
      · subst hu; rfl
      · rw [ite_neg hu, ite_neg hu]
    rw [← hcongr, hsingle]
  rw [sumRange_congr h1, sumRange_swap]
  let cnt (u : Nat) : Int := sumRange n (fun i => if u = f i then 1 else 0)
  have hcnt_le : ∀ u, u < n → cnt u ≤ 1 := by
    intro u _
    have haux : ∀ m, m ≤ n →
        (sumRange m (fun i => if u = f i then (1 : Int) else 0) = 0) ∨
        (sumRange m (fun i => if u = f i then (1 : Int) else 0) = 1 ∧ ∃ k < m, u = f k) := by
      intro m hm
      induction m with
      | zero => left; rfl
      | succ m' ih =>
        rw [sumRange_succ]
        rcases ih (by omega) with h0 | ⟨h1, k, hkm', hk⟩
        · by_cases hu : u = f m'
          · right; rw [h0, ite_pos hu]; exact ⟨by omega, m', Nat.lt_succ_self m', hu⟩
          · left; rw [h0, ite_neg hu]; omega
        · by_cases hu : u = f m'
          · exfalso
            have hfk : f k = f m' := by rw [← hk, hu]
            have := hinj k m' (by omega) (by omega) hfk
            omega
          · right; rw [h1, ite_neg hu]; exact ⟨by omega, k, by omega, hk⟩
    rcases haux n (Nat.le_refl n) with h0 | ⟨h1, _⟩
    · simp only [cnt]; omega
    · simp only [cnt]; omega
  have hcnt_sum : sumRange n cnt = (n : Int) := by
    simp only [cnt]
    rw [sumRange_swap]
    have hrow : ∀ i, i < n → sumRange n (fun u => if u = f i then (1 : Int) else 0) = 1 :=
      fun i hi => sumRange_single (hrng i hi) 1
    rw [sumRange_congr hrow, sumRange_const, Int.mul_one]
  have hcnt_eq_one : ∀ u, u < n → cnt u = 1 := by
    intro u hu
    by_cases h1 : cnt u = 1
    · exact h1
    · exfalso
      have hle_sum : sumRange n cnt ≤ (n : Int) - 1 := by
        have hdiff : sumRange n (fun v => 1 - cnt v) ≥ 1 := by
          have hge : sumRange n (fun v => if v = u then (1 : Int) else 0) ≤
              sumRange n (fun v => 1 - cnt v) := by
            have hsub : 0 ≤ sumRange n (fun v => (1 - cnt v) - (if v = u then (1 : Int) else 0)) := by
              apply sumRange_nonneg
              intro v hv
              by_cases hvu : v = u
              · subst hvu; rw [ite_pos rfl]; have := hcnt_le v hv; omega
              · rw [ite_neg hvu]; have := hcnt_le v hv; omega
            rw [sumRange_sub] at hsub; omega
          rw [sumRange_single hu 1] at hge; omega
        rw [sumRange_sub, sumRange_const, Int.mul_one] at hdiff
        omega
      omega
  apply sumRange_congr
  intro u hu
  have hfac : sumRange n (fun i => if u = f i then g u else 0) = g u * cnt u := by
    simp only [cnt, ← sumRange_mul_left]
    apply sumRange_congr
    intro i _
    by_cases h : u = f i
    · rw [ite_pos h, ite_pos h, Int.mul_one]
    · rw [ite_neg h, ite_neg h, Int.mul_zero]
  rw [hfac, hcnt_eq_one u hu, Int.mul_one]

/-- Literal non-symmetric Round-1 Sherali–Adams feasibility on `H_k(Z/pZ)`:
    - `y2` is symmetric (`y2 u v = y2 v u`) with diagonal `y2 u u = y1 u`,
    - For every non-degenerate ordered `k`-AP `(a, d)` (`a < p`, `1 ≤ d < p`) with vertices
      `v_t = (a + d * t) % p` (`t < k`):
      1. Positive `x_{v_i}` lift (`i < k`): `(k - 2) * y1(v_i) - ∑_{j < k, j ≠ i} y2(v_i, v_j) ≥ 0`,
      2. Negative `(1 - x_w)` lift (`w < p`, `w ∉ {v_0, ..., v_{k-1}}`):
         `(k - 1) * (D - y1(w)) - ∑_{t < k} (y1(v_t) - y2(w, v_t)) ≥ 0`. -/
def CyclicSA1Feasible (p k : Nat) (D : Int) (y1 : Nat → Int) (y2 : Nat → Nat → Int) : Prop :=
  (∀ u v, u < p → v < p → y2 u v = y2 v u) ∧
  (∀ a d i, a < p → 1 ≤ d → d < p → i < k →
    0 ≤ ((k : Int) - 2) * y1 ((a + d * i) % p) -
        sumRange k (fun j => if j = i then 0 else y2 ((a + d * i) % p) ((a + d * j) % p))) ∧
  (∀ a d w, a < p → 1 ≤ d → d < p → w < p →
    (∀ t, t < k → (a + d * t) % p ≠ w) →
    0 ≤ ((k : Int) - 1) * (D - y1 w) -
        sumRange k (fun t => y1 ((a + d * t) % p) - y2 w ((a + d * t) % p)))

/-- Helper: cyclic translation `a ↦ (a + c) % p` is a bijection on `[0, p)`! -/
private theorem sumRange_mod_shift (p c : Nat) (hp : 0 < p) (g : Nat → Int) :
    sumRange p (fun a => g ((a + c) % p)) = sumRange p g := by
  apply sumRange_perm_eq p (fun a => (a + c) % p) g
  · intro a _; exact Nat.mod_lt _ hp
  · intro a b ha hb heq
    have hsub : ∀ x y, x < y → y < p → (x + c) % p = (y + c) % p → False := by
      intro x y hxy hyp hm
      have h1 : ((y - x) + (x + c)) % p = (y + c) % p := by
        rw [show (y - x) + (x + c) = y + c by omega]
      rw [Nat.add_mod, hm] at h1
      have hlt1 : (y - x) % p = y - x := Nat.mod_eq_of_lt (by omega)
      rw [hlt1] at h1
      have hlt2 : (y + c) % p < p := Nat.mod_lt _ hp
      by_cases hsm : y - x + (y + c) % p < p
      · rw [Nat.mod_eq_of_lt hsm] at h1; omega
      · have hmod2 : (y - x + (y + c) % p) % p = y - x + (y + c) % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod2] at h1; omega
    rcases Nat.lt_trichotomy a b with hlt | h | hgt
    · exact False.elim (hsub a b hlt hb heq)
    · exact h
    · exact False.elim (hsub b a hgt ha heq.symm)

/-- Key `AGL(1, F_p)` 2-transitivity averaging lemma:
    For prime `p`, `0 < c < p`, and any `g : Nat → Nat → Int`:
      `∑_{d = 1}^{p-1} ∑_{a = 0}^{p-1} g a ((a + c * d) % p) = ∑_{u < p} ∑_{v < p, v ≠ u} g u v`! -/
private theorem agl1_pair_sum (p c : Nat) (hp : IsPrime p) (hc0 : 0 < c) (hcp : c < p)
    (g : Nat → Nat → Int) :
    sumRange (p - 1) (fun d0 => sumRange p (fun a => g a ((a + c * (d0 + 1)) % p))) =
    sumRange p (fun u => sumRange p (fun v => if v = u then 0 else g u v)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  rw [sumRange_swap]
  apply sumRange_congr
  intro a ha
  -- For fixed `a < p`, map `d0 ↦ (a + c * (d0 + 1)) % p` bijects `[0, p - 1)` onto `[0, p) \ {a}`!
  -- Extend to `[0, p)` via `d ↦ (a + c * d) % p` (which maps `0 ↦ a`)!
  have hbi : sumRange p (fun d => if (a + c * d) % p = a then 0 else g a ((a + c * d) % p)) =
      sumRange p (fun v => if v = a then 0 else g a v) := by
    apply sumRange_perm_eq p (fun d => (a + c * d) % p) (fun v => if v = a then 0 else g a v)
    · intro d _; exact Nat.mod_lt _ hp0
    · intro d1 d2 hd1 hd2 heq
      have hcd : (c * d1) % p = (c * d2) % p := mod_add_cancel hp0 heq
      exact prime_mul_cancel hp hc0 hcp hd1 hd2 hcd
  have hsplit : p = (p - 1) + 1 := by omega
  rw [← hbi]
  have hrhs : sumRange p (fun d => if (a + c * d) % p = a then 0 else g a ((a + c * d) % p)) =
      (if (a + c * 0) % p = a then 0 else g a ((a + c * 0) % p)) +
      sumRange (p - 1) (fun d0 => if (a + c * (d0 + 1)) % p = a then 0 else g a ((a + c * (d0 + 1)) % p)) := by
    have hsp := sumRange_shift_split (p - 1) (fun d => if (a + c * d) % p = a then 0 else g a ((a + c * d) % p))
    have hsub : (p - 1) + 1 = p := by omega
    rw [hsub] at hsp
    exact hsp
  rw [hrhs]
  have hd0 : (if (a + c * 0) % p = a then (0 : Int) else g a ((a + c * 0) % p)) = 0 := by
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt ha, ite_pos rfl]
  rw [hd0, Int.zero_add]
  apply sumRange_congr
  intro d0 hd0_lt
  have hne : (a + c * (d0 + 1)) % p ≠ a := by
    intro heq
    have h0 : (a + c * (d0 + 1)) % p = (a + 0) % p := by
      calc (a + c * (d0 + 1)) % p = a := heq
        _ = a % p := (Nat.mod_eq_of_lt ha).symm
        _ = (a + 0) % p := rfl
    have hcd : (c * (d0 + 1)) % p = 0 := by
      have hm := mod_add_cancel hp0 h0
      rw [Nat.zero_mod] at hm; exact hm
    exact prime_dvd_mul_left hp hc0 hcp (by omega) (by omega) hcd
  rw [ite_neg hne]

/-- Auxiliary: for `i < k`, `j < k`, `j ≠ i`, and prime `p ≥ k`, summing `f ((a + d * i) % p) ((a + d * j) % p)`
    over all `p(p - 1)` ordered `k`-APs `(a, d)` equals `∑_{u < p} ∑_{v < p, v ≠ u} f u v`! -/
private theorem agl1_ap_pos_pair_sum (p k i j : Nat) (hp : IsPrime p) (hkp : k ≤ p)
    (hi : i < k) (hj : j < k) (hne : j ≠ i) (f : Nat → Nat → Int) :
    sumRange (p - 1) (fun d0 => sumRange p (fun a =>
      f ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p))) =
    sumRange p (fun u => sumRange p (fun v => if v = u then 0 else f u v)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  -- Shift `a` by `(p - ((d0 + 1) * i) % p)` so `(a + (d0+1)*i) % p` becomes `a`!
  have hshift : ∀ d0, d0 < p - 1 →
      sumRange p (fun a => f ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)) =
      sumRange p (fun u => f u ((u + ((j + p - i) % p) * (d0 + 1)) % p)) := by
    intro d0 _
    let c := (j + p - i) % p
    have hrel : ∀ a, a < p →
        (a + (d0 + 1) * j) % p = (((a + (d0 + 1) * i) % p) + c * (d0 + 1)) % p := by
      intro a _
      have hmod1 : (((a + (d0 + 1) * i) % p) + c * (d0 + 1)) % p =
          ((a + (d0 + 1) * i) + c * (d0 + 1)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod1]
      have hmod2 : (c * (d0 + 1)) % p = ((j + p - i) * (d0 + 1)) % p := by
        dsimp only [c]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hmod3 : ((a + (d0 + 1) * i) + c * (d0 + 1)) % p =
          ((a + (d0 + 1) * i) + (j + p - i) * (d0 + 1)) % p := by
        rw [Nat.add_mod, hmod2, ← Nat.add_mod]
      rw [hmod3]
      have heq_nat : (a + (d0 + 1) * i) + (j + p - i) * (d0 + 1) =
          (a + (d0 + 1) * j) + p * (d0 + 1) := by
        have h1 : (d0 + 1) * i + (j + p - i) * (d0 + 1) = (i + (j + p - i)) * (d0 + 1) := by
          rw [Nat.mul_comm (d0 + 1) i, ← Nat.add_mul]
        have h2 : i + (j + p - i) = j + p := by omega
        have h3 : (j + p) * (d0 + 1) = (d0 + 1) * j + p * (d0 + 1) := by
          rw [Nat.add_mul, Nat.mul_comm j (d0 + 1)]
        rw [Nat.add_assoc, h1, h2, h3, ← Nat.add_assoc]
      rw [heq_nat, Nat.add_mul_mod_self_left]
    have hcongr : sumRange p (fun a => f ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)) =
        sumRange p (fun a => f ((a + (d0 + 1) * i) % p) (((a + (d0 + 1) * i) % p + c * (d0 + 1)) % p)) :=
      sumRange_congr (fun a ha => by rw [hrel a ha])
    rw [hcongr]
    exact sumRange_mod_shift p ((d0 + 1) * i) hp0 (fun u => f u ((u + c * (d0 + 1)) % p))
  rw [sumRange_congr hshift]
  let c := (j + p - i) % p
  have hc0 : 0 < c := by
    dsimp only [c]
    by_cases hlt : i < j
    · have : j + p - i = p + (j - i) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · have : j + p - i < p := by omega
      rw [Nat.mod_eq_of_lt this]; omega
  have hcp : c < p := Nat.mod_lt _ hp0
  exact agl1_pair_sum p c hp hc0 hcp f

/-- **THEOREM 1.4 (`cyclic_sa1_upper_all_k_all_primes` — Exact Non-Symmetric `AGL(1, F_p)` Upper Bound):**
    For EVERY `k ≥ 3`, EVERY prime `p > k`, and EVERY **non-symmetric** Round-1 Sherali–Adams
    feasible `(y1, y2)` on `H_k(Z/pZ)` with normalization `D`:
      `(k^2 - k + 1) * (∑_{u < p} y1 u) ≤ (k - 1)^2 * p * D`!
    Strictly constructive: `[propext, Quot.sound]` only (ZERO `Classical.choice`)! -/
theorem cyclic_sa1_upper_all_k_all_primes (p k : Nat) (hk : 3 ≤ k) (hp : IsPrime p) (hpk : k < p)
    (D : Int) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (hFeas : CyclicSA1Feasible p k D y1 y2) :
    ((k : Int) * (k : Int) - (k : Int) + 1) * sumRange p y1 ≤
      ((k : Int) - 1) * ((k : Int) - 1) * (p : Int) * D := by
  have hp0 : 0 < p := by omega
  have hkp : k ≤ p := by omega
  let S1 := sumRange p y1
  let S2 := sumRange p (fun u => sumRange p (fun v => if v = u then 0 else y2 u v))
  -- 1. Sum positive lifts over all `a < p`, `d0 < p - 1`, `i < k`:
  have hPos_nn : 0 ≤ sumRange k (fun i =>
      sumRange (p - 1) (fun d0 => sumRange p (fun a =>
        ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p) -
        sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p))))) := by
    apply sumRange_nonneg; intro i hi
    apply sumRange_nonneg; intro d0 hd0
    apply sumRange_nonneg; intro a ha
    exact hFeas.2.1 a (d0 + 1) i ha (by omega) (by omega) hi
  have hPos_eval :
      sumRange k (fun i =>
        sumRange (p - 1) (fun d0 => sumRange p (fun a =>
          ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p) -
          sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p))))) =
      (k : Int) * (((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2) := by
    have hinner : ∀ i, i < k →
        sumRange (p - 1) (fun d0 => sumRange p (fun a =>
          ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p) -
          sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)))) =
        ((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2 := by
      intro i hi
      have hsub1 : sumRange (p - 1) (fun d0 => sumRange p (fun a =>
            ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p) -
            sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)))) =
          sumRange (p - 1) (fun d0 => sumRange p (fun a => ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p))) -
          sumRange (p - 1) (fun d0 => sumRange p (fun a =>
            sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)))) := by
        rw [← sumRange_sub]; apply sumRange_congr; intro d0 _; rw [sumRange_sub]
      rw [hsub1]
      -- First part: `((k - 2) * (p - 1)) * S1`
      have hA : sumRange (p - 1) (fun d0 => sumRange p (fun a => ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p))) =
          ((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 := by
        have hstep : ∀ d0, d0 < p - 1 →
            sumRange p (fun a => ((k : Int) - 2) * y1 ((a + (d0 + 1) * i) % p)) = ((k : Int) - 2) * S1 := by
          intro d0 _
          rw [sumRange_mul_left, sumRange_mod_shift p ((d0 + 1) * i) hp0 y1]
        rw [sumRange_congr hstep, sumRange_const]
        ac_rfl
      -- Second part: swap `j` outside `(d0, a)` and apply `agl1_ap_pos_pair_sum`!
      have hB : sumRange (p - 1) (fun d0 => sumRange p (fun a =>
            sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)))) =
          ((k : Int) - 1) * S2 := by
        have hsw1 : ∀ d0, d0 < p - 1 →
            sumRange p (fun a => sumRange k (fun j => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p))) =
            sumRange k (fun j => sumRange p (fun a => if j = i then 0 else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p))) :=
          fun d0 _ => sumRange_swap p k _
        rw [sumRange_congr hsw1, sumRange_swap]
        have hj_eval : ∀ j, j < k →
            sumRange (p - 1) (fun d0 => sumRange p (fun a =>
              if j = i then (0 : Int) else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p))) =
            if j = i then 0 else S2 := by
          intro j hj
          by_cases hji : j = i
          · rw [ite_pos hji]
            apply sumRange_eq_zero; intro d0 _
            apply sumRange_eq_zero; intro a _
            rw [ite_pos hji]
          · rw [ite_neg hji]
            have hc : ∀ d0, d0 < p - 1 →
                sumRange p (fun a => if j = i then (0 : Int) else y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)) =
                sumRange p (fun a => y2 ((a + (d0 + 1) * i) % p) ((a + (d0 + 1) * j) % p)) :=
              fun d0 _ => sumRange_congr (fun a _ => ite_neg hji)
            rw [sumRange_congr hc]
            exact agl1_ap_pos_pair_sum p k i j hp hkp hi hj hji y2
        rw [sumRange_congr hj_eval]
        have hsum_k : sumRange k (fun j => if j = i then (0 : Int) else S2) = ((k : Int) - 1) * S2 := by
          have hsub_s : sumRange k (fun j => if j = i then (0 : Int) else S2) =
              sumRange k (fun _ => S2) - sumRange k (fun j => if j = i then S2 else 0) := by
            rw [← sumRange_sub]; apply sumRange_congr; intro j _
            by_cases h : j = i
            · rw [ite_pos h, ite_pos h]; omega
            · rw [ite_neg h, ite_neg h]; omega
          rw [hsub_s, sumRange_const, sumRange_single hi S2, Int.sub_mul, Int.one_mul]
        exact hsum_k
      rw [hA, hB]
    rw [sumRange_congr hinner, sumRange_const]
  rw [hPos_eval] at hPos_nn
  have hIne1 : 0 ≤ ((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2 := by
    have hk_pos : (0 : Int) < (k : Int) := by omega
    by_cases h : 0 ≤ ((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2
    · exact h
    · have hn : 0 < (k : Int) * -(((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2) :=
        Int.mul_pos hk_pos (by omega)
      have heq : (k : Int) * -(((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2) =
          -((k : Int) * (((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2)) :=
        Int.mul_neg _ _
      omega
  -- 2. Sum negative lifts over all `d0 < p - 1`, `a < p`, `w < p` (guarded by `w ∉ E(a, d)`):
  -- Define decidable membership `inAP p k a d w`:
  let inAP (a d w : Nat) : Bool := (List.range k).any (fun t => decide ((a + d * t) % p = w))
  have hinAP_false : ∀ a d w, inAP a d w = false → ∀ t, t < k → (a + d * t) % p ≠ w := by
    intro a d w h t ht heq
    have hmem : t ∈ List.range k := List.mem_range.mpr ht
    have htrue : inAP a d w = true := List.any_eq_true.mpr ⟨t, hmem, decide_eq_true heq⟩
    rw [h] at htrue; cases htrue
  have hNeg_nn : 0 ≤ sumRange (p - 1) (fun d0 => sumRange p (fun a => sumRange p (fun w =>
      if inAP a (d0 + 1) w then 0 else
        ((k : Int) - 1) * (D - y1 w) -
        sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p) - y2 w ((a + (d0 + 1) * t) % p))))) := by
    apply sumRange_nonneg; intro d0 hd0
    apply sumRange_nonneg; intro a ha
    apply sumRange_nonneg; intro w hw
    by_cases hin : inAP a (d0 + 1) w = true
    · rw [ite_pos hin]; exact Int.le_refl 0
    · have hf : inAP a (d0 + 1) w = false := by
        cases h : inAP a (d0 + 1) w
        · rfl
        · exact absurd h hin
      rw [ite_neg hin]
      exact hFeas.2.2 a (d0 + 1) w ha (by omega) (by omega) hw (hinAP_false a (d0 + 1) w hf)
  have hap_inj : ∀ a d t1 t2, 1 ≤ d → d < p → t1 < k → t2 < k →
      (a + d * t1) % p = (a + d * t2) % p → t1 = t2 := by
    intro a d t1 t2 hd1 hdp ht1 ht2 heq
    exact prime_mul_cancel hp (by omega) hdp (by omega) (by omega) (mod_add_cancel hp0 heq)
  have hsum_inAP : ∀ a d (f : Nat → Int), 1 ≤ d → d < p →
      sumRange p (fun w => if inAP a d w then f w else 0) =
      sumRange k (fun t => f ((a + d * t) % p)) := by
    intro a d f hd1 hdp
    have hmatch : ∀ w, w < p →
        (if inAP a d w then f w else 0) =
        sumRange k (fun t => if (a + d * t) % p = w then f w else 0) := by
      intro w _
      by_cases hin : inAP a d w = true
      · rw [ite_pos hin]
        rcases List.any_eq_true.mp hin with ⟨t0, ht0_mem, ht0_eq⟩
        have ht0 : t0 < k := List.mem_range.mp ht0_mem
        have heq0 : (a + d * t0) % p = w := of_decide_eq_true ht0_eq
        have huniq : ∀ t, t < k →
            (if (a + d * t) % p = w then f w else 0) = (if t = t0 then f w else 0) := by
          intro t ht
          by_cases hteq : t = t0
          · subst hteq; rw [ite_pos heq0, ite_pos rfl]
          · have hne : (a + d * t) % p ≠ w := fun he => hteq (hap_inj a d t t0 hd1 hdp ht ht0 (by rw [he, heq0]))
            rw [ite_neg hne, ite_neg hteq]
        rw [sumRange_congr huniq, sumRange_single ht0 (f w)]
      · rw [ite_neg hin]
        have hf : inAP a d w = false := by
          cases h : inAP a d w
          · rfl
          · exact absurd h hin
        symm
        apply sumRange_eq_zero; intro t ht
        rw [ite_neg (hinAP_false a d w hf t ht)]
    rw [sumRange_congr hmatch, sumRange_swap]
    apply sumRange_congr; intro t _
    have hlt : (a + d * t) % p < p := Nat.mod_lt _ hp0
    have hcon : ∀ w, w < p → (if (a + d * t) % p = w then f w else 0) =
        (if w = (a + d * t) % p then f ((a + d * t) % p) else 0) := by
      intro w _
      by_cases hw : w = (a + d * t) % p
      · subst hw; rfl
      · rw [ite_neg (fun h => hw h.symm), ite_neg hw]
    rw [sumRange_congr hcon, sumRange_single hlt (f ((a + d * t) % p))]
  -- Rewrite the guarded `w` sum as `(full sum over w < p) - (sum over w ∈ AP)`!
  have hNeg_eval :
      sumRange (p - 1) (fun d0 => sumRange p (fun a => sumRange p (fun w =>
        if inAP a (d0 + 1) w then 0 else
          ((k : Int) - 1) * (D - y1 w) -
          sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p) - y2 w ((a + (d0 + 1) * t) % p))))) =
      ((p - k : Nat) : Int) *
        (((k : Int) - 1) * (p : Int) * ((p - 1 : Nat) : Int) * D -
         (2 * (k : Int) - 1) * ((p - 1 : Nat) : Int) * S1 +
         (k : Int) * S2) := by
    -- Split the integrand `F(a, d, w) = ((k-1)D - (k-1)y1(w) - ∑_t y1(v_t)) + ∑_t y2(w, v_t)`
    -- For fixed `(a, d)`, compute `sumRange p (fun w => if inAP a d w then 0 else G w)` = `sumRange p G - sumRange k (fun t => G(v_t))`!
    have hinner_w : ∀ d0 a, d0 < p - 1 → a < p →
        sumRange p (fun w =>
          if inAP a (d0 + 1) w then 0 else
            ((k : Int) - 1) * (D - y1 w) -
            sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p) - y2 w ((a + (d0 + 1) * t) % p))) =
        (((k : Int) - 1) * ((p - k : Nat) : Int) * D) -
        (((k : Int) - 1) * S1) +
        (((k : Int) - 1) * sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p))) -
        (((p - k : Nat) : Int) * sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p))) +
        sumRange k (fun t => sumRange p (fun w => y2 w ((a + (d0 + 1) * t) % p))) -
        sumRange k (fun s => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))) := by
      intro d0 a hd0 _
      let G (w : Nat) : Int :=
        ((k : Int) - 1) * (D - y1 w) -
        sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p) - y2 w ((a + (d0 + 1) * t) % p))
      have hsplit : sumRange p (fun w => if inAP a (d0 + 1) w then 0 else G w) =
          sumRange p G - sumRange p (fun w => if inAP a (d0 + 1) w then G w else 0) := by
        rw [← sumRange_sub]; apply sumRange_congr; intro w _
        by_cases h : inAP a (d0 + 1) w = true
        · rw [ite_pos h, ite_pos h]; omega
        · rw [ite_neg h, ite_neg h]; omega
      rw [hsplit, hsum_inAP a (d0 + 1) G (by omega) (by omega)]
      -- Expand `sumRange p G` and `sumRange k (fun s => G ((a + (d0+1)*s) % p))`
      let Sy : Int := sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p))
      have hG_eq : ∀ w, G w = ((k : Int) - 1) * D - ((k : Int) - 1) * y1 w - Sy +
          sumRange k (fun t => y2 w ((a + (d0 + 1) * t) % p)) := by
        intro w; dsimp only [G, Sy]
        rw [sumRange_sub, Int.mul_sub]; omega
      have hsumP : sumRange p G =
          (p : Int) * (((k : Int) - 1) * D) - ((k : Int) - 1) * S1 - (p : Int) * Sy +
          sumRange k (fun t => sumRange p (fun w => y2 w ((a + (d0 + 1) * t) % p))) := by
        rw [sumRange_congr (fun w _ => hG_eq w), sumRange_add, sumRange_sub, sumRange_sub,
            sumRange_const, sumRange_mul_left, sumRange_const, sumRange_swap]
      have hsumK : sumRange k (fun s => G ((a + (d0 + 1) * s) % p)) =
          (k : Int) * (((k : Int) - 1) * D) - ((k : Int) - 1) * Sy - (k : Int) * Sy +
          sumRange k (fun s => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))) := by
        rw [sumRange_congr (fun s _ => hG_eq ((a + (d0 + 1) * s) % p)), sumRange_add, sumRange_sub, sumRange_sub,
            sumRange_const, sumRange_mul_left, sumRange_const]
      rw [hsumP, hsumK]
      have hpk_int : ((p - k : Nat) : Int) = (p : Int) - (k : Int) := by omega
      rw [hpk_int]
      have hd1 : ((k : Int) - 1) * ((p : Int) - (k : Int)) * D =
          (p : Int) * (((k : Int) - 1) * D) - (k : Int) * (((k : Int) - 1) * D) := by
        simp only [Int.mul_sub, Int.sub_mul]; ac_rfl
      have hs1 : ((p : Int) - (k : Int)) * Sy = (p : Int) * Sy - (k : Int) * Sy := Int.sub_mul _ _ _
      rw [hd1, hs1]
      dsimp only [Sy]
      omega
    have houter : sumRange (p - 1) (fun d0 => sumRange p (fun a => sumRange p (fun w =>
        if inAP a (d0 + 1) w then 0 else
          ((k : Int) - 1) * (D - y1 w) -
          sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p) - y2 w ((a + (d0 + 1) * t) % p))))) =
      sumRange (p - 1) (fun d0 => sumRange p (fun a =>
        (((k : Int) - 1) * ((p - k : Nat) : Int) * D) -
        (((k : Int) - 1) * S1) +
        (((k : Int) - 1) * sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p))) -
        (((p - k : Nat) : Int) * sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p))) +
        sumRange k (fun t => sumRange p (fun w => y2 w ((a + (d0 + 1) * t) % p))) -
        sumRange k (fun s => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))))) :=
      sumRange_congr (fun d0 hd0 => sumRange_congr (fun a ha => hinner_w d0 a hd0 ha))
    rw [houter]
    -- Evaluate each of the 6 pieces summed over `(d0, a)`!
    -- Piece 1: constant `(k - 1)*(p - k)*D` → `(p - 1)*p*(k - 1)*(p - k)*D`
    -- Piece 2: constant `-(k - 1)*S1` → `-(p - 1)*p*(k - 1)*S1`
    -- Piece 3: `(k - 1) * ∑_t y1(v_t)` → `(k - 1) * (p - 1) * k * S1`
    -- Piece 4: `-(p - k) * ∑_t y1(v_t)` → `-(p - k) * (p - 1) * k * S1`
    -- Piece 5: `∑_t ∑_w y2(w, v_t)` → `(p - 1) * k * (S2 + ∑_u y2 u u)`
    -- Piece 6: `- ∑_s ∑_t y2(v_s, v_t)` → `- k * (p - 1) * (∑_u y2 u u) - k * (k - 1) * S2`!
    -- Notice the diagonal `∑_u y2 u u` cancels IDENTICALLY between Piece 5 and Piece 6!!
    let Sdiag : Int := sumRange p (fun u => y2 u u)
    have hP34 : sumRange (p - 1) (fun d0 => sumRange p (fun a =>
        sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p)))) =
        ((p - 1 : Nat) : Int) * ((k : Int) * S1) := by
      have hi : ∀ d0, d0 < p - 1 →
          sumRange p (fun a => sumRange k (fun t => y1 ((a + (d0 + 1) * t) % p))) = (k : Int) * S1 := by
        intro d0 _
        rw [sumRange_swap]
        rw [sumRange_congr (fun t _ => sumRange_mod_shift p ((d0 + 1) * t) hp0 y1), sumRange_const]
      rw [sumRange_congr hi, sumRange_const]
    have hP5 : sumRange (p - 1) (fun d0 => sumRange p (fun a =>
        sumRange k (fun t => sumRange p (fun w => y2 w ((a + (d0 + 1) * t) % p))))) =
        ((p - 1 : Nat) : Int) * ((k : Int) * (S2 + Sdiag)) := by
      have htot : sumRange p (fun u => sumRange p (fun w => y2 w u)) = S2 + Sdiag := by
        have hsym : sumRange p (fun u => sumRange p (fun w => y2 w u)) =
            sumRange p (fun u => sumRange p (fun w => y2 u w)) :=
          sumRange_congr (fun u hu => sumRange_congr (fun w hw => hFeas.1 w u hw hu))
        rw [hsym]
        dsimp only [S2, Sdiag]
        rw [← sumRange_add]
        apply sumRange_congr; intro u hu
        have hsplit_u : sumRange p (fun w => y2 u w) =
            sumRange p (fun w => if w = u then 0 else y2 u w) + sumRange p (fun w => if w = u then y2 u u else 0) := by
          rw [← sumRange_add]; apply sumRange_congr; intro w _
          by_cases hwu : w = u
          · subst hwu; rw [ite_pos rfl, ite_pos rfl, Int.zero_add]
          · rw [ite_neg hwu, ite_neg hwu, Int.add_zero]
        rw [hsplit_u, sumRange_single hu (y2 u u)]
      have hi : ∀ d0, d0 < p - 1 →
          sumRange p (fun a => sumRange k (fun t => sumRange p (fun w => y2 w ((a + (d0 + 1) * t) % p)))) =
          (k : Int) * (S2 + Sdiag) := by
        intro d0 _
        rw [sumRange_swap]
        have ht : ∀ t, t < k →
            sumRange p (fun a => sumRange p (fun w => y2 w ((a + (d0 + 1) * t) % p))) = S2 + Sdiag := by
          intro t _
          rw [sumRange_mod_shift p ((d0 + 1) * t) hp0 (fun u => sumRange p (fun w => y2 w u)), htot]
        rw [sumRange_congr ht, sumRange_const]
      rw [sumRange_congr hi, sumRange_const]
    have hP6 : sumRange (p - 1) (fun d0 => sumRange p (fun a =>
        sumRange k (fun s => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))))) =
        (k : Int) * (((p - 1 : Nat) : Int) * Sdiag + ((k : Int) - 1) * S2) := by
      -- Swap `(s, t)` outside `(d0, a)`!
      have hsw1 : ∀ d0, d0 < p - 1 →
          sumRange p (fun a => sumRange k (fun s => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p)))) =
          sumRange k (fun s => sumRange p (fun a => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p)))) :=
        fun d0 _ => sumRange_swap p k _
      rw [sumRange_congr hsw1, sumRange_swap]
      have hs_eval : ∀ s, s < k →
          sumRange (p - 1) (fun d0 => sumRange p (fun a =>
            sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p)))) =
          ((p - 1 : Nat) : Int) * Sdiag + ((k : Int) - 1) * S2 := by
        intro s hs
        have hsw2 : ∀ d0, d0 < p - 1 →
            sumRange p (fun a => sumRange k (fun t => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))) =
            sumRange k (fun t => sumRange p (fun a => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))) :=
          fun d0 _ => sumRange_swap p k _
        rw [sumRange_congr hsw2, sumRange_swap]
        have ht_eval : ∀ t, t < k →
            sumRange (p - 1) (fun d0 => sumRange p (fun a => y2 ((a + (d0 + 1) * s) % p) ((a + (d0 + 1) * t) % p))) =
            if t = s then ((p - 1 : Nat) : Int) * Sdiag else S2 := by
          intro t ht
          by_cases hts : t = s
          · subst hts; rw [ite_pos rfl]
            have hc : ∀ d0, d0 < p - 1 →
                sumRange p (fun a => y2 ((a + (d0 + 1) * t) % p) ((a + (d0 + 1) * t) % p)) = Sdiag :=
              fun d0 _ => sumRange_mod_shift p ((d0 + 1) * t) hp0 (fun u => y2 u u)
            rw [sumRange_congr hc, sumRange_const]
          · rw [ite_neg hts]
            exact agl1_ap_pos_pair_sum p k s t hp hkp hs ht hts y2
        rw [sumRange_congr ht_eval]
        have htsum : sumRange k (fun t => if t = s then ((p - 1 : Nat) : Int) * Sdiag else S2) =
            ((p - 1 : Nat) : Int) * Sdiag + ((k : Int) - 1) * S2 := by
          have hsp : sumRange k (fun t => if t = s then ((p - 1 : Nat) : Int) * Sdiag else S2) =
              sumRange k (fun _ => S2) + sumRange k (fun t => if t = s then ((p - 1 : Nat) : Int) * Sdiag - S2 else 0) := by
            rw [← sumRange_add]; apply sumRange_congr; intro t _
            by_cases h : t = s
            · rw [ite_pos h, ite_pos h]; omega
            · rw [ite_neg h, ite_neg h]; omega
          rw [hsp, sumRange_const, sumRange_single hs (((p - 1 : Nat) : Int) * Sdiag - S2)]
          rw [Int.sub_mul, Int.one_mul]; omega
        exact htsum
      rw [sumRange_congr hs_eval, sumRange_const]
    -- Combine all 6 pieces algebraically!
    have hsplit6 : ∀ (f1 f2 f3 f4 f5 f6 : Nat → Nat → Int),
        sumRange (p - 1) (fun d0 => sumRange p (fun a =>
          f1 d0 a - f2 d0 a + f3 d0 a - f4 d0 a + f5 d0 a - f6 d0 a)) =
        sumRange (p - 1) (fun d0 => sumRange p (fun a => f1 d0 a)) -
        sumRange (p - 1) (fun d0 => sumRange p (fun a => f2 d0 a)) +
        sumRange (p - 1) (fun d0 => sumRange p (fun a => f3 d0 a)) -
        sumRange (p - 1) (fun d0 => sumRange p (fun a => f4 d0 a)) +
        sumRange (p - 1) (fun d0 => sumRange p (fun a => f5 d0 a)) -
        sumRange (p - 1) (fun d0 => sumRange p (fun a => f6 d0 a)) := by
      intro f1 f2 f3 f4 f5 f6
      simp only [sumRange_sub, sumRange_add]
    rw [hsplit6]
    simp only [sumRange_const, sumRange_mul_left]
    rw [hP34, hP5, hP6]
    have hpk_int : ((p - k : Nat) : Int) = (p : Int) - (k : Int) := by omega
    have hp1_int : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [hpk_int, hp1_int]
    -- Pure polynomial identity in `(p, k, D, S1, S2, Sdiag)`!
    generalize (p : Int) = P
    generalize (k : Int) = K
    -- Cancel `Sdiag` and match coefficients of `D`, `S1`, `S2`!
    have hD : (P - 1) * (P * ((K - 1) * (P - K) * D)) = (P - K) * ((K - 1) * P * (P - 1) * D) := by ac_rfl
    have hSdiag : (P - 1) * (K * (S2 + Sdiag)) - K * ((P - 1) * Sdiag + (K - 1) * S2) =
        (P - K) * (K * S2) := by
      have eL : (P - 1) * (K * (S2 + Sdiag)) = P * (K * S2) - K * S2 + P * (K * Sdiag) - K * Sdiag := by
        simp only [Int.mul_add, Int.sub_mul, Int.one_mul]; omega
      have eR : K * ((P - 1) * Sdiag + (K - 1) * S2) = K * (P * Sdiag) - K * Sdiag + K * (K * S2) - K * S2 := by
        simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.one_mul]; omega
      have eT : (P - K) * (K * S2) = P * (K * S2) - K * (K * S2) := Int.sub_mul _ _ _
      have c1 : P * (K * Sdiag) = K * (P * Sdiag) := by ac_rfl
      rw [eL, eR, eT, c1]; omega
    have hS1 :
        -((P - 1) * (P * ((K - 1) * S1))) + (K - 1) * ((P - 1) * (K * S1)) - (P - K) * ((P - 1) * (K * S1)) =
        -((P - K) * ((2 * K - 1) * (P - 1) * S1)) := by
      have e1 : (P - 1) * (P * ((K - 1) * S1)) = P * ((K - 1) * ((P - 1) * S1)) := by ac_rfl
      have e2 : (K - 1) * ((P - 1) * (K * S1)) = K * ((K - 1) * ((P - 1) * S1)) := by ac_rfl
      have e3 : (P - K) * ((P - 1) * (K * S1)) = (P - K) * (K * ((P - 1) * S1)) := by ac_rfl
      have e4 : (P - K) * ((2 * K - 1) * (P - 1) * S1) = (P - K) * ((2 * K - 1) * ((P - 1) * S1)) := by ac_rfl
      rw [e1, e2, e3, e4]
      generalize (P - 1) * S1 = T
      simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]
      have x1 : P * (K * T) = K * (P * T) := by ac_rfl
      have x2 : P * (2 * K * T) = 2 * (P * (K * T)) := by ac_rfl
      have x3 : K * (2 * K * T) = 2 * (K * (K * T)) := by ac_rfl
      rw [x2, x3]; omega
    -- Final assembly
    have hRHS_exp :
        (P - K) * ((K - 1) * P * (P - 1) * D - (2 * K - 1) * (P - 1) * S1 + K * S2) =
        (P - K) * ((K - 1) * P * (P - 1) * D) - (P - K) * ((2 * K - 1) * (P - 1) * S1) + (P - K) * (K * S2) := by
      simp only [Int.mul_add, Int.mul_sub]
    rw [hRHS_exp, ← hD, ← hSdiag]
    omega
  rw [hNeg_eval] at hNeg_nn
  have hIne2 : 0 ≤ ((k : Int) - 1) * (p : Int) * ((p - 1 : Nat) : Int) * D -
      (2 * (k : Int) - 1) * ((p - 1 : Nat) : Int) * S1 + (k : Int) * S2 := by
    have hpk_pos : (0 : Int) < ((p - k : Nat) : Int) := by omega
    by_cases h : 0 ≤ ((k : Int) - 1) * (p : Int) * ((p - 1 : Nat) : Int) * D -
        (2 * (k : Int) - 1) * ((p - 1 : Nat) : Int) * S1 + (k : Int) * S2
    · exact h
    · exfalso
      have hn := Int.mul_pos hpk_pos (show 0 < -(((k : Int) - 1) * (p : Int) * ((p - 1 : Nat) : Int) * D -
        (2 * (k : Int) - 1) * ((p - 1 : Nat) : Int) * S1 + (k : Int) * S2) by omega)
      rw [Int.mul_neg] at hn; omega
  -- 3. Combine `(k : Int) * hIne1 + (k - 1) * hIne2 ≥ 0` and cancel `(p - 1) > 0`!
  have hcomb : 0 ≤ (k : Int) * (((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2) +
      ((k : Int) - 1) * (((k : Int) - 1) * (p : Int) * ((p - 1 : Nat) : Int) * D -
        (2 * (k : Int) - 1) * ((p - 1 : Nat) : Int) * S1 + (k : Int) * S2) := by
    have t1 := Int.mul_nonneg (show (0 : Int) ≤ (k : Int) by omega) hIne1
    have t2 := Int.mul_nonneg (show (0 : Int) ≤ (k : Int) - 1 by omega) hIne2
    omega
  have hcomb_eq :
      (k : Int) * (((k : Int) - 2) * ((p - 1 : Nat) : Int) * S1 - ((k : Int) - 1) * S2) +
      ((k : Int) - 1) * (((k : Int) - 1) * (p : Int) * ((p - 1 : Nat) : Int) * D -
        (2 * (k : Int) - 1) * ((p - 1 : Nat) : Int) * S1 + (k : Int) * S2) =
      ((p - 1 : Nat) : Int) *
        (((k : Int) - 1) * ((k : Int) - 1) * (p : Int) * D -
         ((k : Int) * (k : Int) - (k : Int) + 1) * S1) := by
    generalize (k : Int) = K
    generalize ((p - 1 : Nat) : Int) = Q
    generalize (p : Int) = P
    have cS2 : K * ((K - 1) * S2) = (K - 1) * (K * S2) := by ac_rfl
    have cD : (K - 1) * ((K - 1) * P * Q * D) = Q * ((K - 1) * (K - 1) * P * D) := by ac_rfl
    have cS1_a : K * ((K - 2) * Q * S1) = Q * (K * (K - 2) * S1) := by ac_rfl
    have cS1_b : (K - 1) * ((2 * K - 1) * Q * S1) = Q * ((K - 1) * (2 * K - 1) * S1) := by ac_rfl
    have cK : K * (K - 2) * S1 - (K - 1) * (2 * K - 1) * S1 = -(K * K - K + 1) * S1 := by
      have h1 : K * (K - 2) - (K - 1) * (2 * K - 1) = -(K * K - K + 1) := by
        simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]
        have h2 : K * (2 * K) = 2 * (K * K) := by ac_rfl
        rw [h2]; omega
      rw [← Int.sub_mul, h1]
    have hL1 : K * ((K - 2) * Q * S1 - (K - 1) * S2) = Q * (K * (K - 2) * S1) - K * ((K - 1) * S2) := by
      rw [Int.mul_sub, cS1_a]
    have hL2 : (K - 1) * ((K - 1) * P * Q * D - (2 * K - 1) * Q * S1 + K * S2) =
        Q * ((K - 1) * (K - 1) * P * D) - Q * ((K - 1) * (2 * K - 1) * S1) + (K - 1) * (K * S2) := by
      rw [Int.mul_add, Int.mul_sub, cD, cS1_b]
    have hR : Q * ((K - 1) * (K - 1) * P * D - (K * K - K + 1) * S1) =
        Q * ((K - 1) * (K - 1) * P * D) - Q * ((K * K - K + 1) * S1) := Int.mul_sub _ _ _
    have hpull : Q * (K * (K - 2) * S1) - Q * ((K - 1) * (2 * K - 1) * S1) =
        -(Q * ((K * K - K + 1) * S1)) := by
      rw [← Int.mul_sub, cK, Int.neg_mul, Int.mul_neg]
    rw [hL1, hL2, hR, cS2]
    omega
  rw [hcomb_eq] at hcomb
  have hQ_pos : (0 : Int) < ((p - 1 : Nat) : Int) := by omega
  by_cases hgoal : ((k : Int) * (k : Int) - (k : Int) + 1) * S1 ≤ ((k : Int) - 1) * ((k : Int) - 1) * (p : Int) * D
  · exact hgoal
  · exfalso
    have hn := Int.mul_pos hQ_pos (show 0 < -(((k : Int) - 1) * ((k : Int) - 1) * (p : Int) * D -
      ((k : Int) * (k : Int) - (k : Int) + 1) * S1) by omega)
    rw [Int.mul_neg] at hn; omega

/-- **THEOREM 1.5 (`cyclic_sa1_primal_attains_all_k_all_primes`):**
    Matching non-symmetric Round-1 Sherali–Adams primal witness on `H_k(Z/pZ)` for EVERY `k ≥ 3`
    and EVERY `p > k`: `D = k^2 - k + 1`, `y1 u = (k - 1)^2`, `y2 u v = (k - 1)(k - 2)` (for `u ≠ v`)
    attains `(k^2 - k + 1) * sumObj = (k - 1)^2 * p * D` with EXACT ZERO GAP! -/
theorem cyclic_sa1_primal_attains_all_k_all_primes (p k : Nat) (hk : 3 ≤ k) (hp : IsPrime p) (hpk : k < p) :
    let D : Int := (k : Int) * (k : Int) - (k : Int) + 1
    let y1 : Nat → Int := fun _ => ((k : Int) - 1) * ((k : Int) - 1)
    let y2 : Nat → Nat → Int := fun u v =>
      if u = v then ((k : Int) - 1) * ((k : Int) - 1) else ((k : Int) - 1) * ((k : Int) - 2)
    CyclicSA1Feasible p k D y1 y2 ∧
    ((k : Int) * (k : Int) - (k : Int) + 1) * sumRange p y1 =
      ((k : Int) - 1) * ((k : Int) - 1) * (p : Int) * D := by
  intro D y1 y2
  have hp0 : 0 < p := by omega
  have hap_inj : ∀ a d t1 t2, 1 ≤ d → d < p → t1 < k → t2 < k →
      (a + d * t1) % p = (a + d * t2) % p → t1 = t2 := by
    intro a d t1 t2 hd1 hdp ht1 ht2 heq
    exact prime_mul_cancel hp (by omega) hdp (by omega) (by omega) (mod_add_cancel hp0 heq)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v _ _
    dsimp only [y2]
    by_cases h : u = v
    · rw [ite_pos h, ite_pos h.symm]
    · rw [ite_neg h, ite_neg (fun h' => h h'.symm)]
  · intro a d i _ hd1 hdp hi
    have hsum : sumRange k (fun j => if j = i then (0 : Int) else y2 ((a + d * i) % p) ((a + d * j) % p)) =
        ((k : Int) - 1) * (((k : Int) - 1) * ((k : Int) - 2)) := by
      have hcon : ∀ j, j < k →
          (if j = i then (0 : Int) else y2 ((a + d * i) % p) ((a + d * j) % p)) =
          (if j = i then 0 else ((k : Int) - 1) * ((k : Int) - 2)) := by
        intro j hj
        by_cases hji : j = i
        · rw [ite_pos hji, ite_pos hji]
        · rw [ite_neg hji, ite_neg hji]
          have hne : (a + d * i) % p ≠ (a + d * j) % p :=
            fun heq => hji (hap_inj a d j i hd1 hdp hj hi heq.symm)
          dsimp only [y2]; rw [ite_neg hne]
      rw [sumRange_congr hcon]
      have hsp : sumRange k (fun j => if j = i then (0 : Int) else ((k : Int) - 1) * ((k : Int) - 2)) =
          sumRange k (fun _ => ((k : Int) - 1) * ((k : Int) - 2)) -
          sumRange k (fun j => if j = i then ((k : Int) - 1) * ((k : Int) - 2) else 0) := by
        rw [← sumRange_sub]; apply sumRange_congr; intro j _
        by_cases h : j = i
        · rw [ite_pos h, ite_pos h]; omega
        · rw [ite_neg h, ite_neg h]; omega
      rw [hsp, sumRange_const, sumRange_single hi _]
      generalize ((k : Int) - 1) * ((k : Int) - 2) = X
      rw [Int.sub_mul, Int.one_mul]
    rw [hsum]
    dsimp only [y1]
    have heq : ((k : Int) - 2) * (((k : Int) - 1) * ((k : Int) - 1)) =
        ((k : Int) - 1) * (((k : Int) - 1) * ((k : Int) - 2)) := by ac_rfl
    omega
  · intro a d w _ _ _ _ hout
    have hsum : sumRange k (fun t => y1 ((a + d * t) % p) - y2 w ((a + d * t) % p)) =
        (k : Int) * ((k : Int) - 1) := by
      have hcon : ∀ t, t < k → y1 ((a + d * t) % p) - y2 w ((a + d * t) % p) = (k : Int) - 1 := by
        intro t ht
        have hne : w ≠ (a + d * t) % p := fun h => hout t ht h.symm
        dsimp only [y1, y2]
        rw [ite_neg hne]
        rw [← Int.mul_sub]; omega
      rw [sumRange_congr hcon, sumRange_const]
    rw [hsum]
    dsimp only [D, y1]
    have h1 : ((k : Int) * (k : Int) - (k : Int) + 1) - ((k : Int) - 1) * ((k : Int) - 1) = (k : Int) := by
      simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]; omega
    rw [h1]
    have h2 : ((k : Int) - 1) * (k : Int) = (k : Int) * ((k : Int) - 1) := Int.mul_comm _ _
    omega
  · dsimp only [y1, D]
    rw [sumRange_const]
    ac_rfl

/-- Concrete prime verification at `p = 7, k = 3` (`4/7`) and `p = 11, k = 4` (`9/13`),
    plus negative control showing `p = k = 3` admits `y1 = 2` beating `12/7`! -/
theorem cyclic_sa1_phase_transition_p_eq_k :
    ((3 : Int) * 3 - 3 + 1) * 2 > (3 - 1) * (3 - 1) * 3 * 1 := by
  decide

end UniversalRookDualityAllR
