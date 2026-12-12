-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026. Lean 4.35.0, core only.
/-!
# How many step sizes suffice at round two?
See BoundedStep.budget_iff, adaptive_necessity, adaptive_gap, interval_gap.
The full-interval input below is from 0thernes/erdos-142-atlas (Apache-2.0)
at 45a8987c0596feee4385531c4fed1047c25d05c6.
Only the required definitions and sum lemmas from lean/SA2DualSoundness.lean
are included. The proof from lean/SA2ExactLimit.lean is included through its
limit theorem. Removed file imports, opening commentary and trailing tests.
All proofs are re-elaborated in this file.
-/
set_option autoImplicit false


/-! ## Full-interval definitions and sums -/
section
namespace SA2DualSoundness
/-- Sum of `f 0 + ... + f (N - 1)`. -/
def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_add (a b : Nat) (f : Nat → Int) :
    sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumR]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumR, sumR, ih]
    omega

theorem sumR_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumR N f = sumR N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

structure SA2Feasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop where
  D_pos : 0 < D
  y2_symm : ∀ i j, i < N → j < N → y2 i j = y2 j i
  y2_diag : ∀ i, i < N → y2 i i = y1 i
  y3_symm12 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 j i k
  y3_symm23 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 i k j
  y3_diag12 : ∀ i k, i < N → k < N → y3 i i k = y2 i k
  -- 1-variable & 2-variable bounds
  lo1 : ∀ i, i < N → 0 ≤ y1 i
  hi1 : ∀ i, i < N → y1 i ≤ (D : Int)
  -- All 8 degree-3 Boolean atoms on any triple (i, j, k) in [0, N):
  atom111 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y3 i j k
  atom110 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y2 i j - y3 i j k
  atom100 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y1 i - y2 i j - y2 i k + y3 i j k
  atom000 : ∀ i j k, i < N → j < N → k < N →
      0 ≤ (D : Int) - y1 i - y1 j - y1 k + y2 i j + y2 i k + y2 j k - y3 i j k
  -- 3-AP exclusion: y_{a, a+d, a+2d} = 0
  ap_zero : ∀ a d, 0 < d → a + 2 * d < N → y3 a (a + d) (a + 2 * d) = 0
  -- Base 3-AP edge inequality: x_a + x_{a+d} + x_{a+2d} ≤ 2 D
  ap_edge : ∀ a d, 0 < d → a + 2 * d < N → y1 a + y1 (a + d) + y1 (a + 2 * d) ≤ 2 * (D : Int)
  -- Degree-3 lifted 3-AP inequalities (multiplied by x_u x_v, x_u (1 - x_v), (1 - x_u)(1 - x_v)):
  -- For any 3-AP (a, a+d, a+2d) and any site m, the single-variable lifts hold automatically
  -- from the atoms + ap_zero, and any higher-lift inequalities are translation-invariant:
  lift_1 : ∀ a d m, 0 < d → a + 2 * d < N → m < N →
      y2 a m + y2 (a + d) m + y2 (a + 2 * d) m ≤ 2 * y1 m
  lift_0 : ∀ a d m, 0 < d → a + 2 * d < N → m < N →
      (y1 a - y2 a m) + (y1 (a + d) - y2 (a + d) m) + (y1 (a + 2 * d) - y2 (a + 2 * d) m) ≤
        2 * ((D : Int) - y1 m)

/-- Objective sum `∑_{i < N} y1 i` (= `D * obj`). -/
def sumY1 (N : Nat) (y1 : Nat → Int) : Int := sumR N y1
end SA2DualSoundness
end


/-! ## Full-interval estimate -/
section
namespace SA2ExactLimit

open SA2DualSoundness

/-! ## Section 1. Full Round-2 Sherali-Adams Feasibility (`SA2FullFeasible`) & Atom Bounds -/

/-- Exact integer-scaled degree-3 pair-lifted 3-AP expression matching `GrokU.ap2Val`
    and `verify_sa_round2_certs.py`: `factor(kind, u, v) * (2 - x_a - x_b - x_c)`. -/
def ap2Term (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int)
    (a b c u v kind : Nat) : Int :=
  match kind with
  | 0 => 2 * y2 u v - y3 a u v - y3 b u v - y3 c u v
  | 1 => 2 * (y1 u - y2 u v)
      - (y2 a u - y3 a u v) - (y2 b u - y3 b u v) - (y2 c u - y3 c u v)
  | 2 => 2 * (y1 v - y2 u v)
      - (y2 a v - y3 a u v) - (y2 b v - y3 b u v) - (y2 c v - y3 c u v)
  | 3 => 2 * ((D : Int) - y1 u - y1 v + y2 u v)
      - (y1 a - y2 a u - y2 a v + y3 a u v)
      - (y1 b - y2 b u - y2 b v + y3 b u v)
      - (y1 c - y2 c u - y2 c v + y3 c u v)
  | _ => 0

/-- Full Round-2 Sherali-Adams feasibility (`UFull(N)`), including all pair-lifted `ap2`
    inequalities over arbitrary pairs `u < v < N` and all four kinds `0..3`. -/
structure SA2FullFeasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop extends SA2Feasible N D y1 y2 y3 where
  ap2_nonneg : ∀ a d u v kind, 0 < d → a + 2 * d < N → u < N → v < N → u < v → kind ≤ 3 →
      0 ≤ ap2Term D y1 y2 y3 a (a + d) (a + 2 * d) u v kind

theorem SA2FullFeasible.y3_symm13 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    y3 i j k = y3 k j i := by
  rw [h.y3_symm12 i j k hi hj hk, h.y3_symm23 j i k hj hi hk, h.y3_symm12 j k i hj hk hi]

theorem SA2FullFeasible.y3_diag13 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    y3 i j i = y2 i j := by
  rw [h.y3_symm23 i j i hi hj hi, h.y3_diag12 i j hi hj]

theorem SA2FullFeasible.y3_diag23 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    y3 i j j = y2 j i := by
  rw [h.y3_symm13 hi hj hj, h.y3_diag12 j i hj hi]

theorem SA2FullFeasible.y2_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    0 ≤ y2 i j ∧ y2 i j ≤ (D : Int) := by
  have h111 := h.atom111 i j j hi hj hj
  have h110 := h.atom110 i j j hi hj hj
  have h100 := h.atom100 i j j hi hj hj
  have hd := h.y3_diag23 hi hj
  have hs := h.y2_symm j i hj hi
  have hhi := h.hi1 i hi
  omega

theorem SA2FullFeasible.y3_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    0 ≤ y3 i j k ∧ y3 i j k ≤ (D : Int) := by
  have h111 := h.atom111 i j k hi hj hk
  have h110 := h.atom110 i j k hi hj hk
  have h2 := h.y2_bounds hi hj
  omega

/-! ## Section 2. Exact `6/13` Universal Primal Lower Bound (`UFull(N) ≥ 6N/13`) -/

def y1_6_13 (_ : Nat) : Int := 6

def y2_6_13 (i j : Nat) : Int := if i = j then 6 else 2

def y3_6_13 (i j k : Nat) : Int :=
  if i = j then y2_6_13 i k
  else if i = k then y2_6_13 i j
  else if j = k then y2_6_13 i j
  else 0

theorem sumY1_const (N : Nat) (c : Int) : sumY1 N (fun _ => c) = (N : Int) * c := by
  unfold sumY1
  induction N with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem y3_6_13_mem_pair {x u v : Nat} (huv : u ≠ v) :
    y3_6_13 x u v = if x = u ∨ x = v then 2 else 0 := by
  unfold y3_6_13 y2_6_13
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  · by_cases hxv : x = v
    · subst hxv; simp [hxu]
    · simp [hxu, hxv, huv]

private theorem ap2_6_13_nonneg (a b c u v kind : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (huv : u ≠ v) (hk : kind ≤ 3) :
    0 ≤ ap2Term 13 y1_6_13 y2_6_13 y3_6_13 a b c u v kind := by
  unfold ap2Term
  rw [y3_6_13_mem_pair huv, y3_6_13_mem_pair huv, y3_6_13_mem_pair huv]
  have h2eq : ∀ x y, y2_6_13 x y = if x = y then 6 else 2 := fun _ _ => rfl
  simp only [y1_6_13, h2eq]
  have h1 : (if u = v then (6 : Int) else 2) = 2 := by simp [huv]
  rw [h1]
  by_cases hau : a = u <;> by_cases hav : a = v <;>
  by_cases hbu : b = u <;> by_cases hbv : b = v <;>
  by_cases hcu : c = u <;> by_cases hcv : c = v
  all_goals
    try (exfalso; subst_vars; exact hab rfl)
    try (exfalso; subst_vars; exact hac rfl)
    try (exfalso; subst_vars; exact hbc rfl)
    try (exfalso; subst_vars; exact huv rfl)
  all_goals
    cases kind with
    | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
    | succ k1 =>
      cases k1 with
      | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
      | succ k2 =>
        cases k2 with
        | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
        | succ k3 =>
          cases k3 with
          | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
          | succ _ => omega

/-- For every `N : Nat`, `(D=13, y1=6, y2=2, y3=0)` is `SA2FullFeasible` with objective `6 * N`. -/
theorem sa2Full_lower_6_over_13 (N : Nat) :
    SA2FullFeasible N 13 y1_6_13 y2_6_13 y3_6_13 ∧ sumY1 N y1_6_13 = 6 * (N : Int) := by
  have hsum : sumY1 N y1_6_13 = 6 * (N : Int) := by
    rw [show y1_6_13 = (fun _ => (6 : Int)) from rfl, sumY1_const]; omega
  refine ⟨⟨?_, ?_⟩, hsum⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => by
          unfold y2_6_13
          by_cases h : i = j
          · subst h; rfl
          · have h' : j ≠ i := fun hc => h hc.symm; simp [h, h']
        y2_diag := fun i _ => by simp [y2_6_13, y1_6_13]
        y3_symm12 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp [hij, hik, hjk, Ne.symm]
        y3_symm23 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp [hij, hik, hjk, Ne.symm]
        y3_diag12 := fun i k _ _ => by simp [y3_6_13]
        lo1 := fun _ _ => by unfold y1_6_13; decide
        hi1 := fun _ _ => by unfold y1_6_13; decide
        atom111 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        atom110 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        atom100 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13 y1_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        atom000 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13 y1_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        ap_zero := fun a d hd _ => by
          unfold y3_6_13
          have h1 : d ≠ 0 := by omega
          have h2 : 2 * d ≠ 0 := by omega
          have h3 : d ≠ 2 * d := by omega
          simp [h1, h2, h3]
        ap_edge := fun _ _ _ _ => by unfold y1_6_13; decide
        lift_1 := fun a d m hd _ _ => by
          unfold y1_6_13 y2_6_13
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            first | (exfalso; omega) | (simp [h1, h2, h3]; try omega)
        lift_0 := fun a d m hd _ _ => by
          unfold y1_6_13 y2_6_13
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            first | (exfalso; omega) | (simp [h1, h2, h3]; try omega) }
  · intro a d u v kind hd _ _ _ huv hk
    exact ap2_6_13_nonneg a (a + d) (a + 2 * d) u v kind
      (by omega) (by omega) (by omega) (by omega) hk

/-! ## Section 3. Summation Helpers & Shift-Truncation Error Bounds -/

theorem sumR_add_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR]; rw [ih]; omega

theorem sumR_sub_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR]; rw [ih]; omega

theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR]; rw [ih, Int.mul_add]

theorem sumR_const_val (n : Nat) (c : Int) :
    sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR]; rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumR_zero_fn (n : Nat) : sumR n (fun _ => (0 : Int)) = 0 := by
  rw [sumR_const_val, Int.mul_zero]

theorem sumR_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumR_le_const {n : Nat} {f : Nat → Int} {C : Int} (h : ∀ i, i < n → f i ≤ C) :
    sumR n f ≤ (n : Int) * C := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumR_le_sumR {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumR_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumR m (fun i => sumR n (fun j => f i j)) = sumR n (fun j => sumR m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumR]
    exact (sumR_zero_fn n).symm
  | succ m ih =>
    simp only [sumR]
    rw [ih, ← sumR_add_fn]

/-- Exact 1D upward telescoping identity: `∑_{i < L} (g (i + 1) - g i) = g L - g 0`. -/
theorem sumR_telescope_up (L : Nat) (g : Nat → Int) :
    sumR L (fun i => g (i + 1) - g i) = g L - g 0 := by
  induction L with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    rw [ih]
    omega

/-- Exact 1D downward telescoping identity: `∑_{i < L} (g i - g (i + 1)) = g 0 - g L`. -/
theorem sumR_telescope_down (L : Nat) (g : Nat → Int) :
    sumR L (fun i => g i - g (i + 1)) = g 0 - g L := by
  induction L with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    rw [ih]
    omega

/-- Shift-truncation lemma: for any bounded nonnegative function `f : Nat → Int` (`0 ≤ f ≤ D`),
    any `N`, `W ≤ N`, and any offset `off ≤ W`:
    `sumR N f - W * D ≤ sumR (N - W) (fun t => f (t + off)) ≤ sumR N f`. -/
theorem sumR_shift_window_bounds {N W off : Nat} {D : Int} {f : Nat → Int}
    (hW : W ≤ N) (hoff : off ≤ W)
    (hlo : ∀ i, 0 ≤ f i) (hhi : ∀ i, f i ≤ D) :
    sumR N f - (W : Int) * D ≤ sumR (N - W) (fun t => f (t + off)) ∧
    sumR (N - W) (fun t => f (t + off)) ≤ sumR N f := by
  have hsplit : off + (N - W) + (W - off) = N := by omega
  have hsum : sumR N f =
      sumR off f + sumR (N - W) (fun t => f (off + t)) +
      sumR (W - off) (fun t => f (off + (N - W) + t)) := by
    have h1 : sumR (off + (N - W) + (W - off)) f =
        sumR off f + sumR (N - W) (fun t => f (off + t)) +
        sumR (W - off) (fun t => f (off + (N - W) + t)) := by
      rw [sumR_add, sumR_add]
    rw [hsplit] at h1
    exact h1
  have hcongr : sumR (N - W) (fun t => f (t + off)) = sumR (N - W) (fun t => f (off + t)) :=
    sumR_congr (fun t _ => by congr 1; omega)
  have ha_lo : 0 ≤ sumR off f := sumR_nonneg (fun i _ => hlo i)
  have hb_lo : 0 ≤ sumR (W - off) (fun t => f (off + (N - W) + t)) :=
    sumR_nonneg (fun i _ => hlo _)
  have ha_hi : sumR off f ≤ (off : Int) * D := sumR_le_const (fun i _ => hhi i)
  have hb_hi : sumR (W - off) (fun t => f (off + (N - W) + t)) ≤ ((W - off : Nat) : Int) * D :=
    sumR_le_const (fun i _ => hhi _)
  have hWsum : (off : Int) * D + ((W - off : Nat) : Int) * D = (W : Int) * D := by
    rw [← Int.add_mul]
    congr 1
    omega
  rw [hcongr]
  omega

/-! ## Section 4. The 8 Symmetrized Template Inequalities at Arbitrary Scale `s ≥ 1` -/

section FixedFeasible

variable {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}

/-- Zero-extended singletons `Y1`, pairs `Y2`, triples `Y3` on all of `Nat`. -/
def Y1 (N : Nat) (y1 : Nat → Int) (i : Nat) : Int :=
  if i < N then y1 i else 0

def Y2 (N : Nat) (y2 : Nat → Nat → Int) (i j : Nat) : Int :=
  if i < N ∧ j < N then y2 i j else 0

def Y3 (N : Nat) (y3 : Nat → Nat → Nat → Int) (i j k : Nat) : Int :=
  if i < N ∧ j < N ∧ k < N then y3 i j k else 0

theorem Y1_eq {i : Nat} (hi : i < N) : Y1 N y1 i = y1 i := by
  unfold Y1; simp [hi]

theorem Y2_eq {i j : Nat} (hi : i < N) (hj : j < N) : Y2 N y2 i j = y2 i j := by
  unfold Y2; simp [hi, hj]

theorem Y3_eq {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) : Y3 N y3 i j k = y3 i j k := by
  unfold Y3; simp [hi, hj, hk]

theorem Y1_bounds (h : SA2FullFeasible N D y1 y2 y3) (i : Nat) :
    0 ≤ Y1 N y1 i ∧ Y1 N y1 i ≤ (D : Int) := by
  unfold Y1
  by_cases hi : i < N
  · simp [hi, h.lo1 i hi, h.hi1 i hi]
  · simp [hi]

theorem Y2_bounds (h : SA2FullFeasible N D y1 y2 y3) (i j : Nat) :
    0 ≤ Y2 N y2 i j ∧ Y2 N y2 i j ≤ (D : Int) := by
  unfold Y2
  by_cases hij : i < N ∧ j < N
  · simp [hij, h.y2_bounds hij.1 hij.2]
  · simp [hij]

theorem Y3_bounds (h : SA2FullFeasible N D y1 y2 y3) (i j k : Nat) :
    0 ≤ Y3 N y3 i j k ∧ Y3 N y3 i j k ≤ (D : Int) := by
  unfold Y3
  by_cases hijk : i < N ∧ j < N ∧ k < N
  · simp [hijk, h.y3_bounds hijk.1 hijk.2.1 hijk.2.2]
  · simp [hijk]

theorem sumR_Y1_eq : sumR N (Y1 N y1) = sumY1 N y1 :=
  sumR_congr (fun _ hi => Y1_eq hi)

/-- Canonical shift-sums over `[0, N)` at distance `d` and scale `s`. -/
def Psum (N : Nat) (y2 : Nat → Nat → Int) (d : Nat) : Int :=
  sumR N (fun t => Y2 N y2 t (t + d))

def Q13sum (N : Nat) (y3 : Nat → Nat → Nat → Int) (s : Nat) : Int :=
  sumR N (fun t => Y3 N y3 t (t + s) (t + 4 * s))

def Q31sum (N : Nat) (y3 : Nat → Nat → Nat → Int) (s : Nat) : Int :=
  sumR N (fun t => Y3 N y3 t (t + 3 * s) (t + 4 * s))

def Q12sum (N : Nat) (y3 : Nat → Nat → Nat → Int) (s : Nat) : Int :=
  sumR N (fun t => Y3 N y3 t (t + s) (t + 3 * s))

def Q21sum (N : Nat) (y3 : Nat → Nat → Nat → Int) (s : Nat) : Int :=
  sumR N (fun t => Y3 N y3 t (t + 2 * s) (t + 3 * s))

theorem Psum_bounds (h : SA2FullFeasible N D y1 y2 y3) (d : Nat) :
    0 ≤ Psum N y2 d ∧ Psum N y2 d ≤ (N : Int) * (D : Int) :=
  ⟨sumR_nonneg (fun t _ => (Y2_bounds h t (t + d)).1),
   sumR_le_const (fun t _ => (Y2_bounds h t (t + d)).2)⟩

theorem Q12sum_bounds (h : SA2FullFeasible N D y1 y2 y3) (s : Nat) :
    0 ≤ Q12sum N y3 s ∧ Q12sum N y3 s ≤ (N : Int) * (D : Int) :=
  ⟨sumR_nonneg (fun t _ => (Y3_bounds h t (t + s) (t + 3 * s)).1),
   sumR_le_const (fun t _ => (Y3_bounds h t (t + s) (t + 3 * s)).2)⟩

theorem Q21sum_bounds (h : SA2FullFeasible N D y1 y2 y3) (s : Nat) :
    0 ≤ Q21sum N y3 s ∧ Q21sum N y3 s ≤ (N : Int) * (D : Int) :=
  ⟨sumR_nonneg (fun t _ => (Y3_bounds h t (t + 2 * s) (t + 3 * s)).1),
   sumR_le_const (fun t _ => (Y3_bounds h t (t + 2 * s) (t + 3 * s)).2)⟩

/-! ### Pointwise simplified forms of the 8 templates for `t + 10 * s < N` and `s > 0` -/

private theorem T1f_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ Y1 N y1 t - Y2 N y2 t (t + s) - Y2 N y2 t (t + 2 * s) - Y2 N y2 t (t + 4 * s)
        + Y3 N y3 t (t + s) (t + 4 * s) := by
  have hraw := h.ap2_nonneg t s t (t + 4 * s) 1 hs (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have hd0 : y2 t t = y1 t := h.y2_diag t (by omega)
  have h3_004 : y3 t t (t + 4 * s) = y2 t (t + 4 * s) := h.y3_diag12 t (t + 4 * s) (by omega) (by omega)
  have h3_104 : y3 (t + s) t (t + 4 * s) = y3 t (t + s) (t + 4 * s) :=
    h.y3_symm12 (t + s) t (t + 4 * s) (by omega) (by omega) (by omega)
  have h3_204 : y3 (t + 2 * s) t (t + 4 * s) = 0 := by
    rw [h.y3_symm12 (t + 2 * s) t (t + 4 * s) (by omega) (by omega) (by omega)]
    have hap := h.ap_zero t (2 * s) (by omega) (by omega)
    have e4 : t + 2 * (2 * s) = t + 4 * s := by omega
    rw [e4] at hap; exact hap
  have hs1 : y2 (t + s) t = y2 t (t + s) := h.y2_symm (t + s) t (by omega) (by omega)
  have hs2 : y2 (t + 2 * s) t = y2 t (t + 2 * s) := h.y2_symm (t + 2 * s) t (by omega) (by omega)
  rw [Y1_eq (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega)]
  rw [hd0, h3_004, h3_104, h3_204, hs1, hs2] at hraw
  omega

private theorem T1r_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ Y1 N y1 (t + 4 * s) - Y2 N y2 (t + 3 * s) (t + 4 * s) - Y2 N y2 (t + 2 * s) (t + 4 * s)
        - Y2 N y2 t (t + 4 * s) + Y3 N y3 t (t + 3 * s) (t + 4 * s) := by
  have hraw := h.ap2_nonneg (t + 2 * s) s t (t + 4 * s) 2 hs (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have e3 : t + 2 * s + s = t + 3 * s := by omega
  have e4 : t + 2 * s + 2 * s = t + 4 * s := by omega
  rw [e3, e4] at hraw
  have hd4 : y2 (t + 4 * s) (t + 4 * s) = y1 (t + 4 * s) := h.y2_diag (t + 4 * s) (by omega)
  have h3_404 : y3 (t + 4 * s) t (t + 4 * s) = y2 t (t + 4 * s) := by
    rw [h.y3_diag13 (by omega) (by omega), h.y2_symm (t + 4 * s) t (by omega) (by omega)]
  have h3_304 : y3 (t + 3 * s) t (t + 4 * s) = y3 t (t + 3 * s) (t + 4 * s) :=
    h.y3_symm12 (t + 3 * s) t (t + 4 * s) (by omega) (by omega) (by omega)
  have h3_204 : y3 (t + 2 * s) t (t + 4 * s) = 0 := by
    rw [h.y3_symm12 (t + 2 * s) t (t + 4 * s) (by omega) (by omega) (by omega)]
    have hap := h.ap_zero t (2 * s) (by omega) (by omega)
    have e4' : t + 2 * (2 * s) = t + 4 * s := by omega
    rw [e4'] at hap; exact hap
  rw [Y1_eq (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega)]
  rw [hd4, h3_404, h3_304, h3_204] at hraw
  omega

private theorem T2f_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ Y1 N y1 (t + s) - Y2 N y2 t (t + s) - Y2 N y2 (t + s) (t + 2 * s)
        - Y2 N y2 (t + s) (t + 3 * s) + Y3 N y3 t (t + s) (t + 3 * s) := by
  have hraw := h.ap2_nonneg t s (t + s) (t + 3 * s) 1 hs (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have hd1 : y2 (t + s) (t + s) = y1 (t + s) := h.y2_diag (t + s) (by omega)
  have h3_113 : y3 (t + s) (t + s) (t + 3 * s) = y2 (t + s) (t + 3 * s) :=
    h.y3_diag12 (t + s) (t + 3 * s) (by omega) (by omega)
  have h3_213 : y3 (t + 2 * s) (t + s) (t + 3 * s) = 0 := by
    rw [h.y3_symm12 (t + 2 * s) (t + s) (t + 3 * s) (by omega) (by omega) (by omega)]
    have hap := h.ap_zero (t + s) s (by omega) (by omega)
    have e2 : t + s + s = t + 2 * s := by omega
    have e3 : t + s + 2 * s = t + 3 * s := by omega
    rw [e2, e3] at hap; exact hap
  have hs21 : y2 (t + 2 * s) (t + s) = y2 (t + s) (t + 2 * s) :=
    h.y2_symm (t + 2 * s) (t + s) (by omega) (by omega)
  rw [Y1_eq (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega)]
  rw [hd1, h3_113, h3_213, hs21] at hraw
  omega

private theorem T2r_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ Y1 N y1 (t + 2 * s) - Y2 N y2 (t + 2 * s) (t + 3 * s) - Y2 N y2 (t + s) (t + 2 * s)
        - Y2 N y2 t (t + 2 * s) + Y3 N y3 t (t + 2 * s) (t + 3 * s) := by
  have hraw := h.ap2_nonneg (t + s) s t (t + 2 * s) 2 hs (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have e2 : t + s + s = t + 2 * s := by omega
  have e3 : t + s + 2 * s = t + 3 * s := by omega
  rw [e2, e3] at hraw
  have hd2 : y2 (t + 2 * s) (t + 2 * s) = y1 (t + 2 * s) := h.y2_diag (t + 2 * s) (by omega)
  have h3_202 : y3 (t + 2 * s) t (t + 2 * s) = y2 t (t + 2 * s) := by
    rw [h.y3_diag13 (by omega) (by omega), h.y2_symm (t + 2 * s) t (by omega) (by omega)]
  have h3_102 : y3 (t + s) t (t + 2 * s) = 0 := by
    rw [h.y3_symm12 (t + s) t (t + 2 * s) (by omega) (by omega) (by omega)]
    exact h.ap_zero t s hs (by omega)
  have h3_302 : y3 (t + 3 * s) t (t + 2 * s) = y3 t (t + 2 * s) (t + 3 * s) := by
    rw [h.y3_symm12 (t + 3 * s) t (t + 2 * s) (by omega) (by omega) (by omega),
        h.y3_symm23 t (t + 3 * s) (t + 2 * s) (by omega) (by omega) (by omega)]
  have hs32 : y2 (t + 3 * s) (t + 2 * s) = y2 (t + 2 * s) (t + 3 * s) :=
    h.y2_symm (t + 3 * s) (t + 2 * s) (by omega) (by omega)
  rw [Y1_eq (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega)]
  rw [hd2, h3_202, h3_102, h3_302, hs32] at hraw
  omega

private theorem T3f_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ 2 * (D : Int) - Y1 N y1 t - Y1 N y1 (t + s) - Y1 N y1 (t + 2 * s)
        - 2 * Y1 N y1 (t + 3 * s) - 2 * Y1 N y1 (t + 4 * s)
        + 2 * Y2 N y2 (t + 3 * s) (t + 4 * s) + Y2 N y2 (t + 2 * s) (t + 3 * s)
        + Y2 N y2 (t + s) (t + 3 * s) + Y2 N y2 (t + 2 * s) (t + 4 * s)
        + Y2 N y2 t (t + 3 * s) + Y2 N y2 (t + s) (t + 4 * s) + Y2 N y2 t (t + 4 * s)
        - Y3 N y3 t (t + 3 * s) (t + 4 * s) - Y3 N y3 (t + s) (t + 3 * s) (t + 4 * s) := by
  have hraw := h.ap2_nonneg t s (t + 3 * s) (t + 4 * s) 3 hs (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have h3_234 : y3 (t + 2 * s) (t + 3 * s) (t + 4 * s) = 0 := by
    have hap := h.ap_zero (t + 2 * s) s hs (by omega)
    have e3 : t + 2 * s + s = t + 3 * s := by omega
    have e4 : t + 2 * s + 2 * s = t + 4 * s := by omega
    rw [e3, e4] at hap; exact hap
  rw [Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega),
      Y3_eq (by omega) (by omega) (by omega)]
  rw [h3_234] at hraw
  omega

private theorem T3r_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ 2 * (D : Int) - 2 * Y1 N y1 t - 2 * Y1 N y1 (t + s) - Y1 N y1 (t + 2 * s)
        - Y1 N y1 (t + 3 * s) - Y1 N y1 (t + 4 * s)
        + 2 * Y2 N y2 t (t + s) + Y2 N y2 (t + s) (t + 2 * s) + Y2 N y2 t (t + 2 * s)
        + Y2 N y2 (t + s) (t + 3 * s) + Y2 N y2 t (t + 3 * s)
        + Y2 N y2 (t + s) (t + 4 * s) + Y2 N y2 t (t + 4 * s)
        - Y3 N y3 t (t + s) (t + 3 * s) - Y3 N y3 t (t + s) (t + 4 * s) := by
  have hraw := h.ap2_nonneg (t + 2 * s) s t (t + s) 3 hs (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have e3 : t + 2 * s + s = t + 3 * s := by omega
  have e4 : t + 2 * s + 2 * s = t + 4 * s := by omega
  rw [e3, e4] at hraw
  have h3_201 : y3 (t + 2 * s) t (t + s) = 0 := by
    rw [h.y3_symm12 (t + 2 * s) t (t + s) (by omega) (by omega) (by omega),
        h.y3_symm23 t (t + 2 * s) (t + s) (by omega) (by omega) (by omega)]
    exact h.ap_zero t s hs (by omega)
  have h3_301 : y3 (t + 3 * s) t (t + s) = y3 t (t + s) (t + 3 * s) := by
    rw [h.y3_symm12 (t + 3 * s) t (t + s) (by omega) (by omega) (by omega),
        h.y3_symm23 t (t + 3 * s) (t + s) (by omega) (by omega) (by omega)]
  have h3_401 : y3 (t + 4 * s) t (t + s) = y3 t (t + s) (t + 4 * s) := by
    rw [h.y3_symm12 (t + 4 * s) t (t + s) (by omega) (by omega) (by omega),
        h.y3_symm23 t (t + 4 * s) (t + s) (by omega) (by omega) (by omega)]
  have hs20 : y2 (t + 2 * s) t = y2 t (t + 2 * s) := h.y2_symm (t + 2 * s) t (by omega) (by omega)
  have hs21 : y2 (t + 2 * s) (t + s) = y2 (t + s) (t + 2 * s) := h.y2_symm (t + 2 * s) (t + s) (by omega) (by omega)
  have hs30 : y2 (t + 3 * s) t = y2 t (t + 3 * s) := h.y2_symm (t + 3 * s) t (by omega) (by omega)
  have hs31 : y2 (t + 3 * s) (t + s) = y2 (t + s) (t + 3 * s) := h.y2_symm (t + 3 * s) (t + s) (by omega) (by omega)
  have hs40 : y2 (t + 4 * s) t = y2 t (t + 4 * s) := h.y2_symm (t + 4 * s) t (by omega) (by omega)
  have hs41 : y2 (t + 4 * s) (t + s) = y2 (t + s) (t + 4 * s) := h.y2_symm (t + 4 * s) (t + s) (by omega) (by omega)
  rw [Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega),
      Y3_eq (by omega) (by omega) (by omega)]
  rw [h3_201, h3_301, h3_401, hs20, hs21, hs30, hs31, hs40, hs41] at hraw
  omega

private theorem T4f_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ 2 * (D : Int) - Y1 N y1 t - 2 * Y1 N y1 (t + s) - 2 * Y1 N y1 (t + 4 * s)
        - Y1 N y1 (t + 5 * s) - Y1 N y1 (t + 10 * s)
        + 2 * Y2 N y2 (t + s) (t + 4 * s) + Y2 N y2 t (t + s) + Y2 N y2 (t + 4 * s) (t + 5 * s)
        + Y2 N y2 t (t + 4 * s) + Y2 N y2 (t + s) (t + 5 * s)
        + Y2 N y2 (t + 4 * s) (t + 10 * s) + Y2 N y2 (t + s) (t + 10 * s)
        - Y3 N y3 t (t + s) (t + 4 * s) - Y3 N y3 (t + s) (t + 4 * s) (t + 5 * s)
        - Y3 N y3 (t + s) (t + 4 * s) (t + 10 * s) := by
  have hraw := h.ap2_nonneg t (5 * s) (t + s) (t + 4 * s) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have e10 : t + 2 * (5 * s) = t + 10 * s := by omega
  rw [e10] at hraw
  have h3_514 : y3 (t + 5 * s) (t + s) (t + 4 * s) = y3 (t + s) (t + 4 * s) (t + 5 * s) := by
    rw [h.y3_symm12 (t + 5 * s) (t + s) (t + 4 * s) (by omega) (by omega) (by omega),
        h.y3_symm23 (t + s) (t + 5 * s) (t + 4 * s) (by omega) (by omega) (by omega)]
  have h3_1014 : y3 (t + 10 * s) (t + s) (t + 4 * s) = y3 (t + s) (t + 4 * s) (t + 10 * s) := by
    rw [h.y3_symm12 (t + 10 * s) (t + s) (t + 4 * s) (by omega) (by omega) (by omega),
        h.y3_symm23 (t + s) (t + 10 * s) (t + 4 * s) (by omega) (by omega) (by omega)]
  have hs51 : y2 (t + 5 * s) (t + s) = y2 (t + s) (t + 5 * s) := h.y2_symm (t + 5 * s) (t + s) (by omega) (by omega)
  have hs54 : y2 (t + 5 * s) (t + 4 * s) = y2 (t + 4 * s) (t + 5 * s) := h.y2_symm (t + 5 * s) (t + 4 * s) (by omega) (by omega)
  have hs101 : y2 (t + 10 * s) (t + s) = y2 (t + s) (t + 10 * s) := h.y2_symm (t + 10 * s) (t + s) (by omega) (by omega)
  have hs104 : y2 (t + 10 * s) (t + 4 * s) = y2 (t + 4 * s) (t + 10 * s) := h.y2_symm (t + 10 * s) (t + 4 * s) (by omega) (by omega)
  rw [Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega),
      Y3_eq (by omega) (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega)]
  rw [h3_514, h3_1014, hs51, hs54, hs101, hs104] at hraw
  omega

private theorem T4r_pointwise (h : SA2FullFeasible N D y1 y2 y3) {s t : Nat}
    (hs : 0 < s) (ht : t + 10 * s < N) :
    0 ≤ 2 * (D : Int) - Y1 N y1 t - Y1 N y1 (t + 5 * s) - 2 * Y1 N y1 (t + 6 * s)
        - 2 * Y1 N y1 (t + 9 * s) - Y1 N y1 (t + 10 * s)
        + 2 * Y2 N y2 (t + 6 * s) (t + 9 * s) + Y2 N y2 (t + 5 * s) (t + 6 * s)
        + Y2 N y2 (t + 9 * s) (t + 10 * s) + Y2 N y2 (t + 5 * s) (t + 9 * s)
        + Y2 N y2 (t + 6 * s) (t + 10 * s) + Y2 N y2 t (t + 6 * s) + Y2 N y2 t (t + 9 * s)
        - Y3 N y3 t (t + 6 * s) (t + 9 * s) - Y3 N y3 (t + 5 * s) (t + 6 * s) (t + 9 * s)
        - Y3 N y3 (t + 6 * s) (t + 9 * s) (t + 10 * s) := by
  have hraw := h.ap2_nonneg t (5 * s) (t + 6 * s) (t + 9 * s) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  simp only [ap2Term] at hraw
  have e10 : t + 2 * (5 * s) = t + 10 * s := by omega
  rw [e10] at hraw
  have h3_1069 : y3 (t + 10 * s) (t + 6 * s) (t + 9 * s) = y3 (t + 6 * s) (t + 9 * s) (t + 10 * s) := by
    rw [h.y3_symm12 (t + 10 * s) (t + 6 * s) (t + 9 * s) (by omega) (by omega) (by omega),
        h.y3_symm23 (t + 6 * s) (t + 10 * s) (t + 9 * s) (by omega) (by omega) (by omega)]
  have hs106 : y2 (t + 10 * s) (t + 6 * s) = y2 (t + 6 * s) (t + 10 * s) := h.y2_symm (t + 10 * s) (t + 6 * s) (by omega) (by omega)
  have hs109 : y2 (t + 10 * s) (t + 9 * s) = y2 (t + 9 * s) (t + 10 * s) := h.y2_symm (t + 10 * s) (t + 9 * s) (by omega) (by omega)
  rw [Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega), Y1_eq (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega), Y2_eq (by omega) (by omega),
      Y2_eq (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega),
      Y3_eq (by omega) (by omega) (by omega), Y3_eq (by omega) (by omega) (by omega)]
  rw [h3_1069, hs106, hs109] at hraw
  omega

/-! ### Summed inequalities over `0 ≤ t < N - 10 * s` for each of the 8 templates -/

private theorem shift_Y1_bounds (h : SA2FullFeasible N D y1 y2 y3) {s off : Nat}
    (h10 : 10 * s ≤ N) (hoff : off ≤ 10 * s) :
    sumY1 N y1 - 10 * ((s : Int) * (D : Int)) ≤ sumR (N - 10 * s) (fun t => Y1 N y1 (t + off)) ∧
    sumR (N - 10 * s) (fun t => Y1 N y1 (t + off)) ≤ sumY1 N y1 := by
  have hb := sumR_shift_window_bounds (N := N) (W := 10 * s) (off := off) (D := (D : Int))
    (f := Y1 N y1) h10 hoff (fun i => (Y1_bounds h i).1) (fun i => (Y1_bounds h i).2)
  rw [sumR_Y1_eq] at hb
  have e : ((10 * s : Nat) : Int) * (D : Int) = 10 * ((s : Int) * (D : Int)) := by
    rw [Int.natCast_mul, Int.mul_assoc]; rfl
  rw [e] at hb
  exact hb

private theorem shift_Y2_ab (h : SA2FullFeasible N D y1 y2 y3) {s a b d : Nat}
    (h10 : 10 * s ≤ N) (ha : a ≤ 10 * s) (hb : b = a + d) :
    Psum N y2 d - 10 * ((s : Int) * (D : Int)) ≤ sumR (N - 10 * s) (fun t => Y2 N y2 (t + a) (t + b)) ∧
    sumR (N - 10 * s) (fun t => Y2 N y2 (t + a) (t + b)) ≤ Psum N y2 d := by
  have hcongr : sumR (N - 10 * s) (fun t => Y2 N y2 (t + a) (t + b)) =
      sumR (N - 10 * s) (fun t => Y2 N y2 (t + a) (t + a + d)) :=
    sumR_congr (fun t _ => by congr 1; omega)
  rw [hcongr]
  have h0 := sumR_shift_window_bounds (N := N) (W := 10 * s) (off := a) (D := (D : Int))
    (f := fun t => Y2 N y2 t (t + d)) h10 ha
    (fun i => (Y2_bounds h i (i + d)).1) (fun i => (Y2_bounds h i (i + d)).2)
  have e : ((10 * s : Nat) : Int) * (D : Int) = 10 * ((s : Int) * (D : Int)) := by
    rw [Int.natCast_mul, Int.mul_assoc]; rfl
  rw [e] at h0
  exact h0

private theorem shift_Y3_abc (h : SA2FullFeasible N D y1 y2 y3) {s a b c d1 d2 : Nat}
    (h10 : 10 * s ≤ N) (ha : a ≤ 10 * s) (hb : b = a + d1) (hc : c = a + d2) :
    sumR N (fun t => Y3 N y3 t (t + d1) (t + d2)) - 10 * ((s : Int) * (D : Int)) ≤
      sumR (N - 10 * s) (fun t => Y3 N y3 (t + a) (t + b) (t + c)) ∧
    sumR (N - 10 * s) (fun t => Y3 N y3 (t + a) (t + b) (t + c)) ≤
      sumR N (fun t => Y3 N y3 t (t + d1) (t + d2)) := by
  have hcongr : sumR (N - 10 * s) (fun t => Y3 N y3 (t + a) (t + b) (t + c)) =
      sumR (N - 10 * s) (fun t => Y3 N y3 (t + a) (t + a + d1) (t + a + d2)) :=
    sumR_congr (fun t _ => by congr 1 <;> omega)
  rw [hcongr]
  have h0 := sumR_shift_window_bounds (N := N) (W := 10 * s) (off := a) (D := (D : Int))
    (f := fun t => Y3 N y3 t (t + d1) (t + d2)) h10 ha
    (fun i => (Y3_bounds h i (i + d1) (i + d2)).1) (fun i => (Y3_bounds h i (i + d1) (i + d2)).2)
  have e : ((10 * s : Nat) : Int) * (D : Int) = 10 * ((s : Int) * (D : Int)) := by
    rw [Int.natCast_mul, Int.mul_assoc]; rfl
  rw [e] at h0
  exact h0

private theorem T1f_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ sumY1 N y1 - Psum N y2 s - Psum N y2 (2 * s) - Psum N y2 (4 * s) + Q13sum N y3 s
        + 30 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T1f_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn] at h0
  have a1 := shift_Y1_bounds h (off := 0) h10 (by omega)
  have a2 := shift_Y2_ab h (a := 0) (b := s) (d := s) h10 (by omega) (by omega)
  have a3 := shift_Y2_ab h (a := 0) (b := 2 * s) (d := 2 * s) h10 (by omega) (by omega)
  have a4 := shift_Y2_ab h (a := 0) (b := 4 * s) (d := 4 * s) h10 (by omega) (by omega)
  have a5 := shift_Y3_abc h (a := 0) (b := s) (c := 4 * s) (d1 := s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at a1 a2 a3 a4 a5
  have e1 : sumR (N - 10 * s) (Y1 N y1) = sumR (N - 10 * s) (fun t => Y1 N y1 t) := rfl
  unfold Q13sum
  omega

private theorem T1r_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ sumY1 N y1 - Psum N y2 s - Psum N y2 (2 * s) - Psum N y2 (4 * s) + Q31sum N y3 s
        + 30 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T1r_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn] at h0
  have a1 := shift_Y1_bounds h (off := 4 * s) h10 (by omega)
  have a2 := shift_Y2_ab h (a := 3 * s) (b := 4 * s) (d := s) h10 (by omega) (by omega)
  have a3 := shift_Y2_ab h (a := 2 * s) (b := 4 * s) (d := 2 * s) h10 (by omega) (by omega)
  have a4 := shift_Y2_ab h (a := 0) (b := 4 * s) (d := 4 * s) h10 (by omega) (by omega)
  have a5 := shift_Y3_abc h (a := 0) (b := 3 * s) (c := 4 * s) (d1 := 3 * s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at a4 a5
  unfold Q31sum
  omega

private theorem T2f_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ sumY1 N y1 - 2 * Psum N y2 s - Psum N y2 (2 * s) + Q12sum N y3 s
        + 30 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T2f_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn] at h0
  have a1 := shift_Y1_bounds h (off := s) h10 (by omega)
  have a2 := shift_Y2_ab h (a := 0) (b := s) (d := s) h10 (by omega) (by omega)
  have a3 := shift_Y2_ab h (a := s) (b := 2 * s) (d := s) h10 (by omega) (by omega)
  have a4 := shift_Y2_ab h (a := s) (b := 3 * s) (d := 2 * s) h10 (by omega) (by omega)
  have a5 := shift_Y3_abc h (a := 0) (b := s) (c := 3 * s) (d1 := s) (d2 := 3 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at a2 a5
  unfold Q12sum
  omega

private theorem T2r_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ sumY1 N y1 - 2 * Psum N y2 s - Psum N y2 (2 * s) + Q21sum N y3 s
        + 30 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T2r_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn] at h0
  have a1 := shift_Y1_bounds h (off := 2 * s) h10 (by omega)
  have a2 := shift_Y2_ab h (a := 2 * s) (b := 3 * s) (d := s) h10 (by omega) (by omega)
  have a3 := shift_Y2_ab h (a := s) (b := 2 * s) (d := s) h10 (by omega) (by omega)
  have a4 := shift_Y2_ab h (a := 0) (b := 2 * s) (d := 2 * s) h10 (by omega) (by omega)
  have a5 := shift_Y3_abc h (a := 0) (b := 2 * s) (c := 3 * s) (d1 := 2 * s) (d2 := 3 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at a4 a5
  unfold Q21sum
  omega

private theorem T3f_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ 2 * ((N : Int) * (D : Int)) - 7 * sumY1 N y1
        + 3 * Psum N y2 s + 2 * Psum N y2 (2 * s) + 2 * Psum N y2 (3 * s) + Psum N y2 (4 * s)
        - Q31sum N y3 s - Q21sum N y3 s + 90 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T3f_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn, sumR_mul_left, sumR_const_val] at h0
  have hKD : 2 * (((N - 10 * s : Nat) : Int) * (D : Int)) ≤ 2 * ((N : Int) * (D : Int)) := by
    have h1 : ((N - 10 * s : Nat) : Int) ≤ (N : Int) := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (D : Int))
    omega
  have y0 : sumY1 N y1 - 10 * ((s : Int) * (D : Int)) ≤ sumR (N - 10 * s) (Y1 N y1) ∧
      sumR (N - 10 * s) (Y1 N y1) ≤ sumY1 N y1 := by
    simpa [Nat.add_zero] using shift_Y1_bounds h (off := 0) h10 (by omega)
  have y1b := shift_Y1_bounds h (off := s) h10 (by omega)
  have y2b := shift_Y1_bounds h (off := 2 * s) h10 (by omega)
  have y3b := shift_Y1_bounds h (off := 3 * s) h10 (by omega)
  have y4b := shift_Y1_bounds h (off := 4 * s) h10 (by omega)
  have p1 := shift_Y2_ab h (a := 3 * s) (b := 4 * s) (d := s) h10 (by omega) (by omega)
  have p2 := shift_Y2_ab h (a := 2 * s) (b := 3 * s) (d := s) h10 (by omega) (by omega)
  have p3 := shift_Y2_ab h (a := s) (b := 3 * s) (d := 2 * s) h10 (by omega) (by omega)
  have p4 := shift_Y2_ab h (a := 2 * s) (b := 4 * s) (d := 2 * s) h10 (by omega) (by omega)
  have p5 := shift_Y2_ab h (a := 0) (b := 3 * s) (d := 3 * s) h10 (by omega) (by omega)
  have p6 := shift_Y2_ab h (a := s) (b := 4 * s) (d := 3 * s) h10 (by omega) (by omega)
  have p7 := shift_Y2_ab h (a := 0) (b := 4 * s) (d := 4 * s) h10 (by omega) (by omega)
  have q1 := shift_Y3_abc h (a := 0) (b := 3 * s) (c := 4 * s) (d1 := 3 * s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  have q2 := shift_Y3_abc h (a := s) (b := 3 * s) (c := 4 * s) (d1 := 2 * s) (d2 := 3 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at y0 p5 p7 q1
  unfold Q31sum Q21sum
  omega

private theorem T3r_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ 2 * ((N : Int) * (D : Int)) - 7 * sumY1 N y1
        + 3 * Psum N y2 s + 2 * Psum N y2 (2 * s) + 2 * Psum N y2 (3 * s) + Psum N y2 (4 * s)
        - Q12sum N y3 s - Q13sum N y3 s + 90 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T3r_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn, sumR_mul_left, sumR_const_val] at h0
  have hKD : 2 * (((N - 10 * s : Nat) : Int) * (D : Int)) ≤ 2 * ((N : Int) * (D : Int)) := by
    have h1 : ((N - 10 * s : Nat) : Int) ≤ (N : Int) := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (D : Int))
    omega
  have y0 : sumY1 N y1 - 10 * ((s : Int) * (D : Int)) ≤ sumR (N - 10 * s) (Y1 N y1) ∧
      sumR (N - 10 * s) (Y1 N y1) ≤ sumY1 N y1 := by
    simpa [Nat.add_zero] using shift_Y1_bounds h (off := 0) h10 (by omega)
  have y1b := shift_Y1_bounds h (off := s) h10 (by omega)
  have y2b := shift_Y1_bounds h (off := 2 * s) h10 (by omega)
  have y3b := shift_Y1_bounds h (off := 3 * s) h10 (by omega)
  have y4b := shift_Y1_bounds h (off := 4 * s) h10 (by omega)
  have p1 := shift_Y2_ab h (a := 0) (b := s) (d := s) h10 (by omega) (by omega)
  have p2 := shift_Y2_ab h (a := s) (b := 2 * s) (d := s) h10 (by omega) (by omega)
  have p3 := shift_Y2_ab h (a := 0) (b := 2 * s) (d := 2 * s) h10 (by omega) (by omega)
  have p4 := shift_Y2_ab h (a := s) (b := 3 * s) (d := 2 * s) h10 (by omega) (by omega)
  have p5 := shift_Y2_ab h (a := 0) (b := 3 * s) (d := 3 * s) h10 (by omega) (by omega)
  have p6 := shift_Y2_ab h (a := s) (b := 4 * s) (d := 3 * s) h10 (by omega) (by omega)
  have p7 := shift_Y2_ab h (a := 0) (b := 4 * s) (d := 4 * s) h10 (by omega) (by omega)
  have q1 := shift_Y3_abc h (a := 0) (b := s) (c := 3 * s) (d1 := s) (d2 := 3 * s) h10 (by omega) (by omega) (by omega)
  have q2 := shift_Y3_abc h (a := 0) (b := s) (c := 4 * s) (d1 := s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at y0 p1 p3 p5 p7 q1 q2
  unfold Q12sum Q13sum
  omega

private theorem T4f_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ 2 * ((N : Int) * (D : Int)) - 7 * sumY1 N y1
        + 2 * Psum N y2 s + 2 * Psum N y2 (3 * s) + 2 * Psum N y2 (4 * s)
        + Psum N y2 (6 * s) + Psum N y2 (9 * s)
        - Q13sum N y3 s - Q31sum N y3 s - Q12sum N y3 (3 * s) + 100 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T4f_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn, sumR_mul_left, sumR_const_val] at h0
  have hKD : 2 * (((N - 10 * s : Nat) : Int) * (D : Int)) ≤ 2 * ((N : Int) * (D : Int)) := by
    have h1 : ((N - 10 * s : Nat) : Int) ≤ (N : Int) := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (D : Int))
    omega
  have y0 : sumY1 N y1 - 10 * ((s : Int) * (D : Int)) ≤ sumR (N - 10 * s) (Y1 N y1) ∧
      sumR (N - 10 * s) (Y1 N y1) ≤ sumY1 N y1 := by
    simpa [Nat.add_zero] using shift_Y1_bounds h (off := 0) h10 (by omega)
  have y1b := shift_Y1_bounds h (off := s) h10 (by omega)
  have y4b := shift_Y1_bounds h (off := 4 * s) h10 (by omega)
  have y5b := shift_Y1_bounds h (off := 5 * s) h10 (by omega)
  have y10b := shift_Y1_bounds h (off := 10 * s) h10 (by omega)
  have p1 := shift_Y2_ab h (a := s) (b := 4 * s) (d := 3 * s) h10 (by omega) (by omega)
  have p2 := shift_Y2_ab h (a := 0) (b := s) (d := s) h10 (by omega) (by omega)
  have p3 := shift_Y2_ab h (a := 4 * s) (b := 5 * s) (d := s) h10 (by omega) (by omega)
  have p4 := shift_Y2_ab h (a := 0) (b := 4 * s) (d := 4 * s) h10 (by omega) (by omega)
  have p5 := shift_Y2_ab h (a := s) (b := 5 * s) (d := 4 * s) h10 (by omega) (by omega)
  have p6 := shift_Y2_ab h (a := 4 * s) (b := 10 * s) (d := 6 * s) h10 (by omega) (by omega)
  have p7 := shift_Y2_ab h (a := s) (b := 10 * s) (d := 9 * s) h10 (by omega) (by omega)
  have q1 := shift_Y3_abc h (a := 0) (b := s) (c := 4 * s) (d1 := s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  have q2 := shift_Y3_abc h (a := s) (b := 4 * s) (c := 5 * s) (d1 := 3 * s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  have q3 := shift_Y3_abc h (a := s) (b := 4 * s) (c := 10 * s) (d1 := 3 * s) (d2 := 3 * (3 * s)) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at y0 p2 p4 q1
  unfold Q13sum Q31sum Q12sum
  omega

private theorem T4r_sum (h : SA2FullFeasible N D y1 y2 y3) {s : Nat} (hs : 0 < s) (h10 : 10 * s ≤ N) :
    0 ≤ 2 * ((N : Int) * (D : Int)) - 7 * sumY1 N y1
        + 2 * Psum N y2 s + 2 * Psum N y2 (3 * s) + 2 * Psum N y2 (4 * s)
        + Psum N y2 (6 * s) + Psum N y2 (9 * s)
        - Q21sum N y3 (3 * s) - Q13sum N y3 s - Q31sum N y3 s + 100 * ((s : Int) * (D : Int)) := by
  have h0 := sumR_nonneg (n := N - 10 * s) (fun t ht => T4r_pointwise h hs (by omega : t + 10 * s < N))
  simp only [sumR_add_fn, sumR_sub_fn, sumR_mul_left, sumR_const_val] at h0
  have hKD : 2 * (((N - 10 * s : Nat) : Int) * (D : Int)) ≤ 2 * ((N : Int) * (D : Int)) := by
    have h1 : ((N - 10 * s : Nat) : Int) ≤ (N : Int) := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (D : Int))
    omega
  have y0 : sumY1 N y1 - 10 * ((s : Int) * (D : Int)) ≤ sumR (N - 10 * s) (Y1 N y1) ∧
      sumR (N - 10 * s) (Y1 N y1) ≤ sumY1 N y1 := by
    simpa [Nat.add_zero] using shift_Y1_bounds h (off := 0) h10 (by omega)
  have y5b := shift_Y1_bounds h (off := 5 * s) h10 (by omega)
  have y6b := shift_Y1_bounds h (off := 6 * s) h10 (by omega)
  have y9b := shift_Y1_bounds h (off := 9 * s) h10 (by omega)
  have y10b := shift_Y1_bounds h (off := 10 * s) h10 (by omega)
  have p1 := shift_Y2_ab h (a := 6 * s) (b := 9 * s) (d := 3 * s) h10 (by omega) (by omega)
  have p2 := shift_Y2_ab h (a := 5 * s) (b := 6 * s) (d := s) h10 (by omega) (by omega)
  have p3 := shift_Y2_ab h (a := 9 * s) (b := 10 * s) (d := s) h10 (by omega) (by omega)
  have p4 := shift_Y2_ab h (a := 5 * s) (b := 9 * s) (d := 4 * s) h10 (by omega) (by omega)
  have p5 := shift_Y2_ab h (a := 6 * s) (b := 10 * s) (d := 4 * s) h10 (by omega) (by omega)
  have p6 := shift_Y2_ab h (a := 0) (b := 6 * s) (d := 6 * s) h10 (by omega) (by omega)
  have p7 := shift_Y2_ab h (a := 0) (b := 9 * s) (d := 9 * s) h10 (by omega) (by omega)
  have q1 := shift_Y3_abc h (a := 0) (b := 6 * s) (c := 9 * s) (d1 := 2 * (3 * s)) (d2 := 3 * (3 * s)) h10 (by omega) (by omega) (by omega)
  have q2 := shift_Y3_abc h (a := 5 * s) (b := 6 * s) (c := 9 * s) (d1 := s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  have q3 := shift_Y3_abc h (a := 6 * s) (b := 9 * s) (c := 10 * s) (d1 := 3 * s) (d2 := 4 * s) h10 (by omega) (by omega) (by omega)
  simp only [Nat.add_zero] at y0 p6 p7 q1
  unfold Q13sum Q31sum Q21sum
  omega

/-- **Scale-`s` Master Telescoping Inequality**:
    Combining `5*(T1f+T1r) + 3*(T2f+T2r) + (T3f+T3r) + 2*(T4f+T4r)` eliminates ALL `Q13(s)`,
    ALL `Q31(s)`, and ALL `P(4s)` identically, leaving pure difference operators in `2s` and `3s`. -/
theorem scale_s_master_ineq (h : SA2FullFeasible N D y1 y2 y3) {s : Nat}
    (hs : 0 < s) (h10 : 10 * s ≤ N) :
    26 * sumY1 N y1 ≤
      12 * ((N : Int) * (D : Int))
      + 4 * (Psum N y2 (9 * s) - Psum N y2 (3 * s))
      + 4 * (Psum N y2 (6 * s) - Psum N y2 (2 * s))
      + 16 * (Psum N y2 (3 * s) - Psum N y2 s)
      + 8 * (Psum N y2 s - Psum N y2 (2 * s))
      + 2 * (Q12sum N y3 s - Q12sum N y3 (3 * s))
      + 2 * (Q21sum N y3 s - Q21sum N y3 (3 * s))
      + 1060 * ((s : Int) * (D : Int)) := by
  have h1f := T1f_sum h hs h10
  have h1r := T1r_sum h hs h10
  have h2f := T2f_sum h hs h10
  have h2r := T2r_sum h hs h10
  have h3f := T3f_sum h hs h10
  have h3r := T3r_sum h hs h10
  have h4f := T4f_sum h hs h10
  have h4r := T4r_sum h hs h10
  omega

end FixedFeasible

/-! ## Section 5. 2D Multiplicative Følner Box Summation (`s = 2^a 3^b`) -/

private theorem pow2_pos (a : Nat) : 0 < 2 ^ a := by
  induction a with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow3_pos (b : Nat) : 0 < 3 ^ b := by
  induction b with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow2_mono {a1 a2 : Nat} (h : a1 ≤ a2) : 2 ^ a1 ≤ 2 ^ a2 :=
  Nat.pow_le_pow_right (by decide) h

private theorem pow3_mono {b1 b2 : Nat} (h : b1 ≤ b2) : 3 ^ b1 ≤ 3 ^ b2 :=
  Nat.pow_le_pow_right (by decide) h

private theorem mul9_2a3b (a b : Nat) : 9 * (2 ^ a * 3 ^ b) = 3 * (2 ^ a * 3 ^ (b + 1)) := by
  rw [Nat.pow_succ]; have : 9 = 3 * 3 := rfl; rw [this]; ac_rfl

private theorem mul6_2a3b (a b : Nat) : 6 * (2 ^ a * 3 ^ b) = 2 * (2 ^ a * 3 ^ (b + 1)) := by
  rw [Nat.pow_succ]; have : 6 = 2 * 3 := rfl; rw [this]; ac_rfl

private theorem mul3_2a3b (a b : Nat) : 3 * (2 ^ a * 3 ^ b) = 2 ^ a * 3 ^ (b + 1) := by
  rw [Nat.pow_succ]; ac_rfl

private theorem mul2_2a3b (a b : Nat) : 2 * (2 ^ a * 3 ^ b) = 2 ^ (a + 1) * 3 ^ b := by
  rw [Nat.pow_succ]; ac_rfl

private theorem sumR_pow2 (A : Nat) : sumR A (fun a => ((2 ^ a : Nat) : Int)) = ((2 ^ A : Nat) : Int) - 1 := by
  induction A with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    rw [ih, Nat.pow_succ]
    omega

private theorem sumR_pow3 (B : Nat) : 2 * sumR B (fun b => ((3 ^ b : Nat) : Int)) = ((3 ^ B : Nat) : Int) - 1 := by
  induction B with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    rw [Int.mul_add, ih, Nat.pow_succ]
    omega

private theorem sumR_2a3b_le (A B : Nat) :
    sumR A (fun a => sumR B (fun b => ((2 ^ a * 3 ^ b : Nat) : Int))) ≤ ((2 ^ A * 3 ^ B : Nat) : Int) := by
  have hfactor : ∀ a, a < A →
      sumR B (fun b => ((2 ^ a * 3 ^ b : Nat) : Int)) =
      ((2 ^ a : Nat) : Int) * sumR B (fun b => ((3 ^ b : Nat) : Int)) := by
    intro a _
    rw [← sumR_mul_left]
    exact sumR_congr (fun b _ => by rw [Int.natCast_mul])
  rw [sumR_congr hfactor]
  have houter : sumR A (fun a => ((2 ^ a : Nat) : Int) * sumR B (fun b => ((3 ^ b : Nat) : Int))) =
      sumR B (fun b => ((3 ^ b : Nat) : Int)) * sumR A (fun a => ((2 ^ a : Nat) : Int)) := by
    rw [← sumR_mul_left]
    exact sumR_congr (fun a _ => Int.mul_comm _ _)
  rw [houter, sumR_pow2]
  have h3 := sumR_pow3 B
  have h3_nn : 0 ≤ sumR B (fun b => ((3 ^ b : Nat) : Int)) :=
    sumR_nonneg (fun b _ => Int.natCast_nonneg (3 ^ b))
  have h3_le : sumR B (fun b => ((3 ^ b : Nat) : Int)) ≤ ((3 ^ B : Nat) : Int) := by omega
  have h2_le : ((2 ^ A : Nat) : Int) - 1 ≤ ((2 ^ A : Nat) : Int) := by omega
  have hstep1 := Int.mul_le_mul_of_nonneg_left h2_le h3_nn
  have hstep2 := Int.mul_le_mul_of_nonneg_right h3_le (Int.natCast_nonneg (2 ^ A))
  have ecomm : ((3 ^ B : Nat) : Int) * ((2 ^ A : Nat) : Int) = ((2 ^ A * 3 ^ B : Nat) : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  omega

/-- **Explicit Finite-`N` Følner Upper Bound for `SA2FullFeasible` (`UFull(N)`)**:
    For EVERY `N, D`, EVERY `SA2FullFeasible N D y1 y2 y3`, and EVERY `A, B` with
    `10 * 2^A * 3^B ≤ N`:
    `26 * A * B * sumY1 N y1 ≤ (12 * A * B + 28 * A + 8 * B) * N * D + 1060 * 2^A * 3^B * D`. -/
theorem sa2Full_folner_upper {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {A B : Nat} (hN : 10 * (2 ^ A * 3 ^ B) ≤ N) :
    26 * (A : Int) * (B : Int) * sumY1 N y1 ≤
      (12 * (A : Int) * (B : Int) + 28 * (A : Int) + 8 * (B : Int)) * (N : Int) * (D : Int)
      + 1060 * ((2 ^ A * 3 ^ B : Nat) : Int) * (D : Int) := by
  have hpt : ∀ a, a < A → ∀ b, b < B →
      26 * sumY1 N y1 ≤
        12 * ((N : Int) * (D : Int))
        + 4 * (Psum N y2 (9 * (2 ^ a * 3 ^ b)) - Psum N y2 (3 * (2 ^ a * 3 ^ b)))
        + 4 * (Psum N y2 (6 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 * (2 ^ a * 3 ^ b)))
        + 16 * (Psum N y2 (3 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 ^ a * 3 ^ b))
        + 8 * (Psum N y2 (2 ^ a * 3 ^ b) - Psum N y2 (2 * (2 ^ a * 3 ^ b)))
        + 2 * (Q12sum N y3 (2 ^ a * 3 ^ b) - Q12sum N y3 (3 * (2 ^ a * 3 ^ b)))
        + 2 * (Q21sum N y3 (2 ^ a * 3 ^ b) - Q21sum N y3 (3 * (2 ^ a * 3 ^ b)))
        + 1060 * (((2 ^ a * 3 ^ b : Nat) : Int) * (D : Int)) := by
    intro a ha b hb
    have hpos : 0 < 2 ^ a * 3 ^ b := Nat.mul_pos (pow2_pos a) (pow3_pos b)
    have hle : 2 ^ a * 3 ^ b ≤ 2 ^ A * 3 ^ B :=
      Nat.mul_le_mul (pow2_mono (Nat.le_of_lt ha)) (pow3_mono (Nat.le_of_lt hb))
    exact scale_s_master_ineq h hpos (by omega)
  have hsum := sumR_le_sumR (n := A) (fun a ha => sumR_le_sumR (n := B) (fun b hb => hpt a ha b hb))
  have hLHS : sumR A (fun _ => sumR B (fun _ => 26 * sumY1 N y1)) =
      26 * (A : Int) * (B : Int) * sumY1 N y1 := by
    rw [sumR_congr (fun _ _ => sumR_const_val B _), sumR_const_val]
    ac_rfl
  rw [hLHS] at hsum
  simp only [sumR_add_fn, sumR_mul_left] at hsum
  -- Term 1
  have hT1 : 12 * ((N : Int) * sumR A (fun _ => sumR B (fun _ => (D : Int)))) =
      12 * (A : Int) * (B : Int) * (N : Int) * (D : Int) := by
    rw [sumR_congr (fun _ _ => sumR_const_val B _), sumR_const_val]
    ac_rfl
  -- Term 2: 4 * ∑_a ∑_b (P(9s) - P(3s)) ≤ 4 * A * N * D
  have hT2 : 4 * sumR A (fun a => sumR B (fun b =>
      Psum N y2 (9 * (2 ^ a * 3 ^ b)) - Psum N y2 (3 * (2 ^ a * 3 ^ b)))) ≤
      4 * (A : Int) * (N : Int) * (D : Int) := by
    have hinner : ∀ a, a < A →
        sumR B (fun b => Psum N y2 (9 * (2 ^ a * 3 ^ b)) - Psum N y2 (3 * (2 ^ a * 3 ^ b))) ≤
        (N : Int) * (D : Int) := by
      intro a _
      have heq : sumR B (fun b => Psum N y2 (9 * (2 ^ a * 3 ^ b)) - Psum N y2 (3 * (2 ^ a * 3 ^ b))) =
          sumR B (fun b => Psum N y2 (3 * (2 ^ a * 3 ^ (b + 1))) - Psum N y2 (3 * (2 ^ a * 3 ^ b))) :=
        sumR_congr (fun b _ => by rw [mul9_2a3b])
      rw [heq, sumR_telescope_up B (fun b => Psum N y2 (3 * (2 ^ a * 3 ^ b)))]
      have hb1 := Psum_bounds h (3 * (2 ^ a * 3 ^ B))
      have hb2 := Psum_bounds h (3 * (2 ^ a * 3 ^ 0))
      omega
    have h2 := sumR_le_const hinner
    have e2 : 4 * ((A : Int) * ((N : Int) * (D : Int))) = 4 * (A : Int) * (N : Int) * (D : Int) := by ac_rfl
    omega
  -- Term 3: 4 * ∑_a ∑_b (P(6s) - P(2s)) ≤ 4 * A * N * D
  have hT3 : 4 * sumR A (fun a => sumR B (fun b =>
      Psum N y2 (6 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 * (2 ^ a * 3 ^ b)))) ≤
      4 * (A : Int) * (N : Int) * (D : Int) := by
    have hinner : ∀ a, a < A →
        sumR B (fun b => Psum N y2 (6 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 * (2 ^ a * 3 ^ b))) ≤
        (N : Int) * (D : Int) := by
      intro a _
      have heq : sumR B (fun b => Psum N y2 (6 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 * (2 ^ a * 3 ^ b))) =
          sumR B (fun b => Psum N y2 (2 * (2 ^ a * 3 ^ (b + 1))) - Psum N y2 (2 * (2 ^ a * 3 ^ b))) :=
        sumR_congr (fun b _ => by rw [mul6_2a3b])
      rw [heq, sumR_telescope_up B (fun b => Psum N y2 (2 * (2 ^ a * 3 ^ b)))]
      have hb1 := Psum_bounds h (2 * (2 ^ a * 3 ^ B))
      have hb2 := Psum_bounds h (2 * (2 ^ a * 3 ^ 0))
      omega
    have h2 := sumR_le_const hinner
    have e2 : 4 * ((A : Int) * ((N : Int) * (D : Int))) = 4 * (A : Int) * (N : Int) * (D : Int) := by ac_rfl
    omega
  -- Term 4: 16 * ∑_a ∑_b (P(3s) - P(s)) ≤ 16 * A * N * D
  have hT4 : 16 * sumR A (fun a => sumR B (fun b =>
      Psum N y2 (3 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 ^ a * 3 ^ b))) ≤
      16 * (A : Int) * (N : Int) * (D : Int) := by
    have hinner : ∀ a, a < A →
        sumR B (fun b => Psum N y2 (3 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 ^ a * 3 ^ b)) ≤
        (N : Int) * (D : Int) := by
      intro a _
      have heq : sumR B (fun b => Psum N y2 (3 * (2 ^ a * 3 ^ b)) - Psum N y2 (2 ^ a * 3 ^ b)) =
          sumR B (fun b => Psum N y2 (2 ^ a * 3 ^ (b + 1)) - Psum N y2 (2 ^ a * 3 ^ b)) :=
        sumR_congr (fun b _ => by rw [mul3_2a3b])
      rw [heq, sumR_telescope_up B (fun b => Psum N y2 (2 ^ a * 3 ^ b))]
      have hb1 := Psum_bounds h (2 ^ a * 3 ^ B)
      have hb2 := Psum_bounds h (2 ^ a * 3 ^ 0)
      omega
    have h2 := sumR_le_const hinner
    have e2 : 16 * ((A : Int) * ((N : Int) * (D : Int))) = 16 * (A : Int) * (N : Int) * (D : Int) := by ac_rfl
    omega
  -- Term 5: 8 * ∑_a ∑_b (P(s) - P(2s)) ≤ 8 * B * N * D
  have hT5 : 8 * sumR A (fun a => sumR B (fun b =>
      Psum N y2 (2 ^ a * 3 ^ b) - Psum N y2 (2 * (2 ^ a * 3 ^ b)))) ≤
      8 * (B : Int) * (N : Int) * (D : Int) := by
    rw [sumR_swap]
    have hinner : ∀ b, b < B →
        sumR A (fun a => Psum N y2 (2 ^ a * 3 ^ b) - Psum N y2 (2 * (2 ^ a * 3 ^ b))) ≤
        (N : Int) * (D : Int) := by
      intro b _
      have heq : sumR A (fun a => Psum N y2 (2 ^ a * 3 ^ b) - Psum N y2 (2 * (2 ^ a * 3 ^ b))) =
          sumR A (fun a => Psum N y2 (2 ^ a * 3 ^ b) - Psum N y2 (2 ^ (a + 1) * 3 ^ b)) :=
        sumR_congr (fun a _ => by rw [mul2_2a3b])
      rw [heq, sumR_telescope_down A (fun a => Psum N y2 (2 ^ a * 3 ^ b))]
      have hb1 := Psum_bounds h (2 ^ 0 * 3 ^ b)
      have hb2 := Psum_bounds h (2 ^ A * 3 ^ b)
      omega
    have h2 := sumR_le_const hinner
    have e2 : 8 * ((B : Int) * ((N : Int) * (D : Int))) = 8 * (B : Int) * (N : Int) * (D : Int) := by ac_rfl
    omega
  -- Term 6: 2 * ∑_a ∑_b (Q12(s) - Q12(3s)) ≤ 2 * A * N * D
  have hT6 : 2 * sumR A (fun a => sumR B (fun b =>
      Q12sum N y3 (2 ^ a * 3 ^ b) - Q12sum N y3 (3 * (2 ^ a * 3 ^ b)))) ≤
      2 * (A : Int) * (N : Int) * (D : Int) := by
    have hinner : ∀ a, a < A →
        sumR B (fun b => Q12sum N y3 (2 ^ a * 3 ^ b) - Q12sum N y3 (3 * (2 ^ a * 3 ^ b))) ≤
        (N : Int) * (D : Int) := by
      intro a _
      have heq : sumR B (fun b => Q12sum N y3 (2 ^ a * 3 ^ b) - Q12sum N y3 (3 * (2 ^ a * 3 ^ b))) =
          sumR B (fun b => Q12sum N y3 (2 ^ a * 3 ^ b) - Q12sum N y3 (2 ^ a * 3 ^ (b + 1))) :=
        sumR_congr (fun b _ => by rw [mul3_2a3b])
      rw [heq, sumR_telescope_down B (fun b => Q12sum N y3 (2 ^ a * 3 ^ b))]
      have hb1 := Q12sum_bounds h (2 ^ a * 3 ^ 0)
      have hb2 := Q12sum_bounds h (2 ^ a * 3 ^ B)
      omega
    have h2 := sumR_le_const hinner
    have e2 : 2 * ((A : Int) * ((N : Int) * (D : Int))) = 2 * (A : Int) * (N : Int) * (D : Int) := by ac_rfl
    omega
  -- Term 7: 2 * ∑_a ∑_b (Q21(s) - Q21(3s)) ≤ 2 * A * N * D
  have hT7 : 2 * sumR A (fun a => sumR B (fun b =>
      Q21sum N y3 (2 ^ a * 3 ^ b) - Q21sum N y3 (3 * (2 ^ a * 3 ^ b)))) ≤
      2 * (A : Int) * (N : Int) * (D : Int) := by
    have hinner : ∀ a, a < A →
        sumR B (fun b => Q21sum N y3 (2 ^ a * 3 ^ b) - Q21sum N y3 (3 * (2 ^ a * 3 ^ b))) ≤
        (N : Int) * (D : Int) := by
      intro a _
      have heq : sumR B (fun b => Q21sum N y3 (2 ^ a * 3 ^ b) - Q21sum N y3 (3 * (2 ^ a * 3 ^ b))) =
          sumR B (fun b => Q21sum N y3 (2 ^ a * 3 ^ b) - Q21sum N y3 (2 ^ a * 3 ^ (b + 1))) :=
        sumR_congr (fun b _ => by rw [mul3_2a3b])
      rw [heq, sumR_telescope_down B (fun b => Q21sum N y3 (2 ^ a * 3 ^ b))]
      have hb1 := Q21sum_bounds h (2 ^ a * 3 ^ 0)
      have hb2 := Q21sum_bounds h (2 ^ a * 3 ^ B)
      omega
    have h2 := sumR_le_const hinner
    have e2 : 2 * ((A : Int) * ((N : Int) * (D : Int))) = 2 * (A : Int) * (N : Int) * (D : Int) := by ac_rfl
    omega
  -- Term 8: 1060 * ∑_a ∑_b (2^a 3^b * D) ≤ 1060 * 2^A * 3^B * D
  have hT8 : 1060 * sumR A (fun a => sumR B (fun b => ((2 ^ a * 3 ^ b : Nat) : Int) * (D : Int))) ≤
      1060 * ((2 ^ A * 3 ^ B : Nat) : Int) * (D : Int) := by
    have hfac : sumR A (fun a => sumR B (fun b => ((2 ^ a * 3 ^ b : Nat) : Int) * (D : Int))) =
        (D : Int) * sumR A (fun a => sumR B (fun b => ((2 ^ a * 3 ^ b : Nat) : Int))) := by
      rw [← sumR_mul_left]
      exact sumR_congr (fun a _ => by
        rw [← sumR_mul_left]
        exact sumR_congr (fun b _ => Int.mul_comm _ _))
    rw [hfac]
    have h2 := Int.mul_le_mul_of_nonneg_left (sumR_2a3b_le A B) (by omega : (0 : Int) ≤ (D : Int))
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 1060)
    have e2 : 1060 * ((D : Int) * ((2 ^ A * 3 ^ B : Nat) : Int)) =
        1060 * ((2 ^ A * 3 ^ B : Nat) : Int) * (D : Int) := by ac_rfl
    omega
  have hcomb :
      12 * (A : Int) * (B : Int) * (N : Int) * (D : Int)
      + 4 * (A : Int) * (N : Int) * (D : Int)
      + 4 * (A : Int) * (N : Int) * (D : Int)
      + 16 * (A : Int) * (N : Int) * (D : Int)
      + 8 * (B : Int) * (N : Int) * (D : Int)
      + 2 * (A : Int) * (N : Int) * (D : Int)
      + 2 * (A : Int) * (N : Int) * (D : Int) =
      (12 * (A : Int) * (B : Int) + 28 * (A : Int) + 8 * (B : Int)) * (N : Int) * (D : Int) := by
    have eA : ∀ c : Int, c * (A : Int) * (N : Int) * (D : Int) = c * ((A : Int) * (N : Int) * (D : Int)) :=
      fun c => by ac_rfl
    rw [eA 4, eA 16, eA 2, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, eA 28]
    omega
  rw [hT1] at hsum
  omega

/-! ## Section 6. Exact `ε`-`N` Limit Theorem: `lim_{N → ∞} UFull(N) / N = 6 / 13` -/

private theorem pow2_mul_pow3_eq_pow6 (L : Nat) : 2 ^ L * 3 ^ L = 6 ^ L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ← ih]
    have h6 : 2 * 3 = 6 := rfl
    rw [← h6]
    ac_rfl

/-- **MAIN THEOREM (COMPLETELY CLOSES OPEN PROBLEM `Q6` TO ZERO GAP)**:
    1. **Exact Lower Bound (all `N`)**: `UFull(N) ≥ (6 / 13) * N` for every `N : Nat`.
    2. **Exact Matching Asymptotic Upper Bound (`ε`-`N` form)**: for every target accuracy
       `1 / m` (`m ≥ 1`), setting explicit threshold `N₀ = 1060 * 6 ^ (3 * m)`, every `N ≥ N₀`
       and every `SA2FullFeasible N D y1 y2 y3` obeys
       `13 * m * sumY1 N y1 ≤ (6 * m + 13) * N * D`, i.e. `UFull(N) / N ≤ 6 / 13 + 1 / m`.
    Together, (1) and (2) establish `lim_{N → ∞} UFull(N) / N = 6 / 13` unconditionally with
    standard axioms `[propext, Classical.choice, Quot.sound]` only. -/
theorem sa2Full_exact_limit_6_over_13 :
    (∀ N : Nat, ∃ y1 y2 y3, SA2FullFeasible N 13 y1 y2 y3 ∧ sumY1 N y1 = 6 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 1060 * 6 ^ (3 * m) ≤ N →
        ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
          SA2FullFeasible N D y1 y2 y3 →
            13 * (m : Int) * sumY1 N y1 ≤ (6 * (m : Int) + 13) * (N : Int) * (D : Int)) := by
  refine ⟨fun N => ⟨y1_6_13, y2_6_13, y3_6_13, sa2Full_lower_6_over_13 N⟩, ?_⟩
  intro m hm N hN D y1 y2 y3 h
  have h6 : 2 ^ (3 * m) * 3 ^ (3 * m) = 6 ^ (3 * m) := pow2_mul_pow3_eq_pow6 (3 * m)
  have hN10 : 10 * (2 ^ (3 * m) * 3 ^ (3 * m)) ≤ N := by
    rw [h6]
    have : 10 * 6 ^ (3 * m) ≤ 1060 * 6 ^ (3 * m) := Nat.mul_le_mul_right _ (by decide)
    omega
  have hfol := sa2Full_folner_upper h (A := 3 * m) (B := 3 * m) hN10
  rw [h6] at hfol
  have hD_nn : (0 : Int) ≤ (D : Int) := by omega
  have h6_le_N : 1060 * ((6 ^ (3 * m) : Nat) : Int) ≤ (N : Int) := by
    have : ((1060 * 6 ^ (3 * m) : Nat) : Int) ≤ (N : Int) := by omega
    simpa [Int.natCast_mul] using this
  have hedge : 1060 * ((6 ^ (3 * m) : Nat) : Int) * (D : Int) ≤ (N : Int) * (D : Int) :=
    Int.mul_le_mul_of_nonneg_right h6_le_N hD_nn
  have hmid : 26 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) * sumY1 N y1 ≤
      (12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) + 36 * ((3 * m : Nat) : Int) + 1) *
        (N : Int) * (D : Int) := by
    have h1 : (12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) +
          28 * ((3 * m : Nat) : Int) + 8 * ((3 * m : Nat) : Int)) * (N : Int) * (D : Int)
        + (N : Int) * (D : Int) =
        (12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) + 36 * ((3 * m : Nat) : Int) + 1) *
          (N : Int) * (D : Int) := by
      have e1 : ((12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) +
          28 * ((3 * m : Nat) : Int) + 8 * ((3 * m : Nat) : Int)) + 1) * ((N : Int) * (D : Int)) =
          (12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) +
          28 * ((3 * m : Nat) : Int) + 8 * ((3 * m : Nat) : Int)) * ((N : Int) * (D : Int)) +
          1 * ((N : Int) * (D : Int)) := Int.add_mul _ _ _
      rw [Int.one_mul] at e1
      have e2 : 12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) +
          28 * ((3 * m : Nat) : Int) + 8 * ((3 * m : Nat) : Int) + 1 =
          12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) + 36 * ((3 * m : Nat) : Int) + 1 := by omega
      rw [e2] at e1
      simpa [Int.mul_assoc] using e1.symm
    omega
  have hL_eq : ((3 * m : Nat) : Int) = 3 * (m : Int) := by rw [Int.natCast_mul]; rfl
  have hpoly : 12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) + 36 * ((3 * m : Nat) : Int) + 1 ≤
      18 * (m : Int) * (6 * (m : Int) + 13) := by
    rw [hL_eq]
    have h1 : 12 * (3 * (m : Int)) * (3 * (m : Int)) = 108 * ((m : Int) * (m : Int)) := by ac_rfl
    have h2 : 18 * (m : Int) * (6 * (m : Int) + 13) =
        108 * ((m : Int) * (m : Int)) + 234 * (m : Int) := by
      rw [Int.mul_add]
      have a1 : 18 * (m : Int) * (6 * (m : Int)) = 108 * ((m : Int) * (m : Int)) := by ac_rfl
      have a2 : 18 * (m : Int) * 13 = 234 * (m : Int) := by ac_rfl
      rw [a1, a2]
    rw [h1, h2]
    omega
  have hND_nn : (0 : Int) ≤ (N : Int) * (D : Int) := Int.mul_nonneg (by omega) hD_nn
  have hpoly_ND : (12 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) + 36 * ((3 * m : Nat) : Int) + 1) *
      (N : Int) * (D : Int) ≤
      18 * (m : Int) * (6 * (m : Int) + 13) * (N : Int) * (D : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hpoly hND_nn
    simpa [Int.mul_assoc] using h1
  have hfinal := Int.le_trans hmid hpoly_ND
  have hLHS_fac : 26 * ((3 * m : Nat) : Int) * ((3 * m : Nat) : Int) * sumY1 N y1 =
      (18 * (m : Int)) * (13 * (m : Int) * sumY1 N y1) := by
    rw [hL_eq]; ac_rfl
  have hRHS_fac : 18 * (m : Int) * (6 * (m : Int) + 13) * (N : Int) * (D : Int) =
      (18 * (m : Int)) * ((6 * (m : Int) + 13) * (N : Int) * (D : Int)) := by
    ac_rfl
  rw [hLHS_fac, hRHS_fac] at hfinal
  have h18m_pos : (0 : Int) < 18 * (m : Int) := by omega
  exact Int.le_of_mul_le_mul_left hfinal h18m_pos

#print axioms sa2Full_exact_limit_6_over_13
end SA2ExactLimit
end


/-! ## Sparse -/
section
-- SA2DualSoundness and SA2ExactLimit with edge constraints restricted to S.
set_option autoImplicit false
namespace BoundedStep
open SA2DualSoundness SA2ExactLimit

structure Sparse (S : Nat → Prop) (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop where
  D_pos : 0 < D
  y2_symm : ∀ i j, i < N → j < N → y2 i j = y2 j i
  y2_diag : ∀ i, i < N → y2 i i = y1 i
  y3_symm12 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 j i k
  y3_symm23 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 i k j
  y3_diag12 : ∀ i k, i < N → k < N → y3 i i k = y2 i k
  lo1 : ∀ i, i < N → 0 ≤ y1 i
  hi1 : ∀ i, i < N → y1 i ≤ (D : Int)
  atom111 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y3 i j k
  atom110 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y2 i j - y3 i j k
  atom100 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y1 i - y2 i j - y2 i k + y3 i j k
  atom000 : ∀ i j k, i < N → j < N → k < N →
      0 ≤ (D : Int) - y1 i - y1 j - y1 k + y2 i j + y2 i k + y2 j k - y3 i j k
  ap_zero : ∀ a d, 0 < d → S d → a + 2 * d < N → y3 a (a + d) (a + 2 * d) = 0
  ap_edge : ∀ a d, 0 < d → S d → a + 2 * d < N → y1 a + y1 (a + d) + y1 (a + 2 * d) ≤ 2 * (D : Int)
  lift_1 : ∀ a d m, 0 < d → S d → a + 2 * d < N → m < N →
      y2 a m + y2 (a + d) m + y2 (a + 2 * d) m ≤ 2 * y1 m
  lift_0 : ∀ a d m, 0 < d → S d → a + 2 * d < N → m < N →
      (y1 a - y2 a m) + (y1 (a + d) - y2 (a + d) m) + (y1 (a + 2 * d) - y2 (a + 2 * d) m) ≤
        2 * ((D : Int) - y1 m)

  ap2_nonneg : ∀ a d u v kind, 0 < d → S d → a + 2 * d < N → u < N → v < N → u < v → kind ≤ 3 →
      0 ≤ ap2Term D y1 y2 y3 a (a + d) (a + 2 * d) u v kind
end BoundedStep
end


/-! ## Dilation -/
section
-- Simultaneous modular dilation with a uniform lower bound on listed steps.
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Dilation

private theorem sizes (p : Nat → Bool) (L : List Nat) :
    (L.filter p).length + (L.filter fun x => !(p x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases hx : p x <;> simp [List.filter, hx] <;> omega

/-- Pigeonhole step retaining the order (and thus distinctness) of rows. -/
private theorem bin (f : Nat → Nat) (n b : Nat) (L : List Nat)
    (bound : ∀ x ∈ L, f x < n) (many : n*b < L.length) :
    ∃ Y : List Nat, Y.Sublist L ∧ b < Y.length ∧ ∀ x ∈ Y, ∀ y ∈ Y, f x = f y := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp at many
    | cons x xs => exact False.elim (Nat.not_lt_zero _ (bound x (by simp)))
  | succ n ih =>
    let p := fun x => decide (f x = n)
    by_cases ha : b < (L.filter p).length
    · refine ⟨_, List.filter_sublist, ha, ?_⟩
      intro x hx y hy
      have ex : f x = n := of_decide_eq_true (List.mem_filter.mp hx).2
      have ey : f y = n := of_decide_eq_true (List.mem_filter.mp hy).2
      exact ex.trans ey.symm
    let B := L.filter fun x => !(p x)
    have small : ∀ x ∈ B, f x < n := by
      intro x hx
      obtain ⟨hx, hn⟩ := List.mem_filter.mp hx
      have := bound x hx
      simp [p] at hn
      omega
    have count : n*b < B.length := by
      have h := sizes p L
      rw [Nat.succ_mul] at many
      unfold B
      omega
    obtain ⟨Y,hy,hb,he⟩ := ih B small count
    exact ⟨Y,hy.trans List.filter_sublist,hb,he⟩

/-- One hundred bins per coordinate, applied successively. -/
private theorem commonCell (M : Nat) (hM : 0 < M) (ds : List Nat) (b : Nat)
    (L : List Nat) (many : 100^ds.length*b < L.length) :
    ∃ Y : List Nat, Y.Sublist L ∧ b < Y.length ∧
      ∀ d ∈ ds, ∀ x ∈ Y, ∀ y ∈ Y, x*d%M ≤ y*d%M + M/100 := by
  induction ds generalizing L with
  | nil => exact ⟨L,List.Sublist.refl L,by simpa using many,by simp⟩
  | cons d ds ih =>
    let w := M/100+1
    have hw : 0 < w := Nat.succ_pos _
    let f := fun x : Nat => (x*d%M)/w
    have h : ∀ x ∈ L, f x < 100 := by
      intro x _
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      have := Nat.mod_lt (x*d) hM
      unfold w
      omega
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (100^ds.length) 100,Nat.mul_assoc] at many
    obtain ⟨Y,hy,lY,fy⟩ := bin f 100 (100^ds.length*b) L h many
    obtain ⟨Z,hz,lZ,fz⟩ := ih Y lY
    refine ⟨Z,hz.trans hy,lZ,?_⟩
    intro e he x hx y hy'
    rcases List.mem_cons.mp he with he|he
    · subst e
      have hdiv := fy x (hz.subset hx) y (hz.subset hy')
      have h1 := Nat.div_add_mod (x*d%M) w
      have h2 := Nat.mul_div_le (y*d%M) w
      have h3 := Nat.mod_lt (x*d%M) hw
      unfold f at hdiv
      rw [hdiv] at h1
      have hw' : w = M/100+1 := rfl
      omega
    · exact fz e he x hx y hy'

private theorem mapDistinct {L : List Nat} {f : Nat → Nat} (hn : L.Nodup)
    (h : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x L ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have t := h y (List.mem_cons_of_mem _ hy) x (by simp) he
      exact hx (t ▸ hy)
    · exact ih hl (fun u hu v hv => h u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv))

/-- Each column excludes at most 2T+1 rows by injectivity. -/
private theorem outside (M T x : Nat) (ds : List Nat) (L : List Nat)
    (hn : L.Nodup) (hm : ∀ j ∈ L, j < M)
    (hinj : ∀ d ∈ ds, ∀ u v : Nat, u < M → v < M → u*d%M = v*d%M → u = v)
    (many : (2*T+1)*ds.length < L.length) :
    ∃ y ∈ L, ∀ d ∈ ds, x*d%M+T < y*d%M ∨ y*d%M+T < x*d%M := by
  induction ds generalizing L with
  | nil =>
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil L (List.length_pos_iff.mp (by omega))
    exact ⟨y,hy,by simp⟩
  | cons d ds ih =>
    let r := x*d%M
    let p := fun y : Nat => decide (y*d%M ≤ r+T ∧ r ≤ y*d%M+T)
    let A := L.filter p
    let B := L.filter fun y => !(p y)
    have sub : A.Sublist L := List.filter_sublist
    have sub' : B.Sublist L := List.filter_sublist
    let f := fun y : Nat => y*d%M
    have distinct : (A.map f).Nodup := by
      apply mapDistinct (hn.sublist sub)
      intro u hu v hv
      exact hinj d (by simp) u v (hm u (sub.subset hu)) (hm v (sub.subset hv))
    have incl : A.map f ⊆ List.range' (r-T) (2*T+1) := by
      intro a ha
      obtain ⟨y,hy,he⟩ := List.mem_map.mp ha
      have h : y*d%M ≤ r+T ∧ r ≤ y*d%M+T := of_decide_eq_true (List.mem_filter.mp hy).2
      unfold f at he
      apply List.mem_range'.mpr
      refine ⟨a-(r-T),by omega,by omega⟩
    have count := distinct.length_le_of_subset incl
    rw [List.length_map,List.length_range'] at count
    have left : (2*T+1)*ds.length < B.length := by
      have h : A.length + B.length = L.length := sizes p L
      rw [List.length_cons,Nat.mul_succ] at many
      omega
    obtain ⟨y,hy,good⟩ := ih B (hn.sublist sub') (fun j hj => hm j (sub'.subset hj))
      (fun e he => hinj e (List.mem_cons_of_mem _ he)) left
    refine ⟨y,sub'.subset hy,?_⟩
    intro e he
    rcases List.mem_cons.mp he with he|he
    · subst e
      have bad := (List.mem_filter.mp hy).2
      simp [p,r] at bad
      omega
    · exact good e he

/-- A common multiple strictly larger than the entire input interval. -/
private theorem multiple (N : Nat) :
    ∃ T : Nat, N < T ∧ ∀ d : Nat, 0 < d → d ≤ N → ∃ q : Nat, d*q = T := by
  induction N with
  | zero => exact ⟨1, by omega, by intro d hd he; omega⟩
  | succ n ih =>
    obtain ⟨T,hT,ht⟩ := ih
    refine ⟨(n+1)*(T+T),?_,?_⟩
    · have h := Nat.mul_lt_mul_of_pos_left (show 1 < T+T by omega) (show 0 < n+1 by omega)
      simpa using h
    intro d hd he
    by_cases hh : d = n+1
    · exact ⟨T+T,by rw [hh]⟩
    obtain ⟨q,hq⟩ := ht d hd (by omega)
    refine ⟨(n+1)*(q+q),?_⟩
    rw [Nat.mul_left_comm, Nat.mul_add, hq]

/-- A zero product modulo M = d*q+1 forces the other factor to vanish. -/
private theorem cancelZero (M d q u : Nat) (e : d*q+1 = M)
    (hu : u < M) (h : u*d%M = 0) : u = 0 := by
  have hs : u*d*q%M = 0 := by rw [← Nat.mod_mul_mod, h]; simp
  have he : u*d*q+u = M*u := by rw [← e]; grind
  have hh := Nat.add_mod (u*d*q) u M
  rw [he, Nat.mul_mod_right, hs, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu] at hh
  exact hh.symm

private theorem cancelSmall (M d q u v : Nat) (e : d*q+1 = M)
    (hu : u < M) (hv : v < M) (h : u*d%M = v*d%M) : u = v := by
  have aux : ∀ x y : Nat, x < M → y ≤ x → x*d%M = y*d%M → x = y := by
    intro x y hx hy hh
    have hz : (x-y)*d%M = 0 := by
      rw [Nat.sub_mul]
      have fx := Nat.div_add_mod (x*d) M
      have fy := Nat.div_add_mod (y*d) M
      have he : x*d-y*d = M*(x*d/M)-M*(y*d/M) := by omega
      rw [he, ← Nat.mul_sub, Nat.mul_mod_right]
    have := cancelZero M d q (x-y) e (by omega) hz
    omega
  by_cases hxy : v ≤ u
  · exact aux u v hu hxy h
  · exact (aux v u hv (by omega) h.symm).symm

/-- Two well separated rows of the same cell give a single signed difference
in each coordinate. The smaller row is taken first to keep a positive. -/
private theorem takeGap (M T C : Nat) (ds : List Nat) (hc : 0 < C)
    (he : C*T+1 = M) (x y : Nat) (h : x < y) (hy : y < M)
    (near : ∀ d ∈ ds, x*d%M ≤ y*d%M + M/100 ∧ y*d%M ≤ x*d%M + M/100)
    (far : ∀ d ∈ ds, x*d%M+T < y*d%M ∨ y*d%M+T < x*d%M) :
    ∃ a : Nat, 0 < a ∧ a < M ∧
      ∀ d ∈ ds, ∃ z : Int, z % (M : Int) = ((a*d : Nat) : Int) % (M : Int) ∧
        M ≤ C*z.natAbs ∧ 50*z.natAbs ≤ M := by
  refine ⟨y-x,by omega,by omega,?_⟩
  intro d hd
  let z := ((y*d%M : Nat) : Int) - ((x*d%M : Nat) : Int)
  refine ⟨z,?_,?_,?_⟩
  · unfold z
    rw [Int.natCast_emod, Int.natCast_emod, ← Int.sub_emod, Nat.sub_mul,
      Int.ofNat_sub (Nat.mul_le_mul_right _ (Nat.le_of_lt h))]
  · have hg := far d hd
    have hz : T+1 ≤ z.natAbs := by unfold z; omega
    have hl := Nat.mul_le_mul_left C hz
    rw [Nat.mul_succ] at hl
    omega
  · have hn := near d hd
    unfold z
    omega

/-- The list may repeat steps, and need not be increasing. The same positive
dilation works simultaneously for all of them, injectively on 0 through N. -/
theorem exists_dilation (N : Nat) (ds : List Nat)
    (hds : ∀ d ∈ ds, 0 < d ∧ d ≤ N) :
    ∃ M a : Nat, N < M ∧ M%2=1 ∧ 0 < a ∧ a < M ∧
      (∀ x y : Nat, x ≤ N → y ≤ N → a*x % M = a*y % M → x = y) ∧
      (∀ d ∈ ds, ∃ z : Int, z % (M : Int) = ((a*d : Nat) : Int) % (M : Int) ∧
        M ≤ ((4*ds.length+4)*100^ds.length)*z.natAbs ∧ 50*z.natAbs ≤ M) := by
  by_cases emp : ds = []
  · subst ds
    refine ⟨2*N+3,1,by omega,by omega,by omega,by omega,?_,by simp⟩
    intro x y hx hy h
    rw [Nat.one_mul, Nat.one_mul, Nat.mod_eq_of_lt (show x < 2*N+3 by omega),
      Nat.mod_eq_of_lt (show y < 2*N+3 by omega)] at h
    exact h
  obtain ⟨T,ht,hdiv⟩ := multiple N
  let m := ds.length
  let C := (4*m+4)*100^m
  let M := C*T+1
  have hc : 0 < C := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have big : N < M := by
    have := Nat.le_mul_of_pos_left T hc
    unfold M
    omega
  have odd : M%2 = 1 := by
    have h : M = 2*((2*m+2)*100^m*T)+1 := by unfold M C; grind
    omega
  have inv : ∀ d : Nat, 0 < d → d ≤ N → ∃ q, d*q+1 = M := by
    intro d hd hn
    obtain ⟨q,hq⟩ := hdiv d hd hn
    refine ⟨C*q,?_⟩
    rw [Nat.mul_left_comm, hq]
  have count : 100^m*((2*T+1)*m) < M := by
    have b := Nat.mul_le_mul_right m (show 2*T+1 ≤ 4*T by omega)
    have w := Nat.mul_le_mul_right T (show 4*m ≤ 4*m+4 by omega)
    have e : 4*T*m = 4*m*T := by grind
    have h := Nat.mul_le_mul_left (100^m) (show (2*T+1)*m ≤ (4*m+4)*T by omega)
    have eq : 100^m*((4*m+4)*T) = C*T := by unfold C; grind
    unfold M
    omega
  obtain ⟨Y,hY,large,cell⟩ := commonCell M (by omega) ds ((2*T+1)*m)
    (List.range M) (by rw [List.length_range]; exact count)
  have small : ∀ j ∈ Y, j < M := fun j hj => List.mem_range.mp (hY.subset hj)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil Y (List.length_pos_iff.mp (by omega))
  have inj : ∀ d ∈ ds, ∀ u v : Nat, u < M → v < M → u*d%M = v*d%M → u = v := by
    intro d hd u v
    obtain ⟨q,hq⟩ := inv d (hds d hd).1 (hds d hd).2
    exact cancelSmall M d q u v hq
  obtain ⟨y,hy,far⟩ := outside M T x ds Y (List.nodup_range.sublist hY) small inj large
  have hxy : x ≠ y := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil ds emp
    intro e
    have f := far d hd
    rw [e] at f
    omega
  have good : ∃ a : Nat, 0 < a ∧ a < M ∧
      ∀ d ∈ ds, ∃ z : Int, z % (M : Int) = ((a*d : Nat) : Int) % (M : Int) ∧
        M ≤ C*z.natAbs ∧ 50*z.natAbs ≤ M := by
    by_cases e : x < y
    · exact takeGap M T C ds hc rfl x y e (small y hy)
        (fun d hd => ⟨cell d hd x hx y hy,cell d hd y hy x hx⟩) far
    · exact takeGap M T C ds hc rfl y x (by omega) (small x hx)
        (fun d hd => ⟨cell d hd y hy x hx,cell d hd x hx y hy⟩)
        (fun d hd => (far d hd).symm)
  obtain ⟨a,ha,ha',steps⟩ := good
  refine ⟨M,a,big,odd,ha,ha',?_,steps⟩
  intro u v hu hv h
  have aux : ∀ i j : Nat, i ≤ N → j < i → a*i%M = a*j%M → False := by
    intro i j hi hj hh
    obtain ⟨q,hq⟩ := inv (i-j) (by omega) (by omega)
    have hz : a*(i-j)%M = 0 := by
      rw [Nat.mul_sub]
      have fx := Nat.div_add_mod (a*i) M
      have fy := Nat.div_add_mod (a*j) M
      have he : a*i-a*j = M*(a*i/M)-M*(a*j/M) := by omega
      rw [he, ← Nat.mul_sub, Nat.mul_mod_right]
    have := cancelZero M (i-j) q a hq ha' hz
    omega
  by_cases e : u = v
  · exact e
  by_cases hlt : v < u
  · exact False.elim (aux u v hu hlt h)
  · exact False.elim (aux v u hv (by omega) h.symm)

#print axioms exists_dilation
end Dilation
end


/-! ## Core -/
section
-- Centred representatives of residues and their metric estimates.
set_option autoImplicit false

namespace BoundedStep

/-- The representative in the half-open interval [-M/2, M/2) when M > 0.
    For even M the half-turn is represented by its negative value. -/
def disp (M x : Int) : Int :=
  if 2*(x%M) < M then x%M else x%M-M

theorem disp_small (M x : Int) (h : -M < 2*x ∧ 2*x < M) :
    disp M x = x := by
  unfold disp
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)]
    exact ite_eq_left h.2
  have hshift : (x+M)%M = x%M := by rw [Int.add_emod]; simp
  have r : x%M = x+M := hshift.symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
  rw [r, ite_eq_right (by omega)]
  omega

theorem disp_half_open (M x : Int) (hp : 0 < M) :
    -M ≤ 2*disp M x ∧ 2*disp M x < M := by
  have r0 := Int.emod_nonneg x (show M ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos x hp
  unfold disp
  split <;> omega

theorem disp_bound (M x : Int) (hp : 0 < M) (ho : M%2=1) :
    -M < 2*disp M x ∧ 2*disp M x < M := by
  have b := disp_half_open M x hp
  omega

theorem disp_mod (M x : Int) (hp : 0 < M) : disp M x % M = x%M := by
  have r0 := Int.emod_nonneg x (show M ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos x hp
  unfold disp
  split
  · exact Int.emod_eq_of_lt r0 r1
  · rw [Int.sub_emod]
    simp

theorem disp_congr (M x y : Int) (h : x%M = y%M) :
    disp M x = disp M y := by
  unfold disp
  rw [h]

theorem disp_add (M x y : Int) (hp : 0 < M) :
    disp M (disp M x + disp M y) = disp M (x+y) := by
  apply disp_congr
  rw [Int.add_emod (disp M x) (disp M y), disp_mod M x hp, disp_mod M y hp]
  exact (Int.add_emod x y M).symm

theorem disp_sub (M x y : Int) (hp : 0 < M) :
    disp M (disp M x - disp M y) = disp M (x-y) := by
  apply disp_congr
  rw [Int.sub_emod (disp M x) (disp M y), disp_mod M x hp, disp_mod M y hp]
  exact (Int.sub_emod x y M).symm

theorem disp_neg (M x : Int) (hp : 0 < M) (ho : M%2 = 1) :
    disp M (-x) = -disp M x := by
  have b := disp_bound M x hp ho
  have d := disp_sub M 0 x hp
  rw [disp_small M 0 (by omega), Int.zero_sub, Int.zero_sub] at d
  exact d.symm.trans (disp_small M (-disp M x) (by omega))

/-- The centered representative minimizes squared distance from zero,
    including the even-modulus ties. -/
theorem disp_sq_le (M x : Int) (hp : 0 < M) : (disp M x)^2 ≤ x^2 := by
  by_cases h : -M < 2*x ∧ 2*x < M
  · rw [disp_small M x h]
    exact Int.le_refl _
  have b := disp_half_open M x hp
  have diff : 0 ≤ (x-disp M x)*(x+disp M x) := by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg (by omega) (by omega)
    · have r := Int.mul_nonneg (show 0 ≤ -(x-disp M x) by omega)
        (show 0 ≤ -(x+disp M x) by omega)
      simpa only [Int.neg_mul_neg] using r
  have fact : (x-disp M x)*(x+disp M x) = x^2-(disp M x)^2 := by grind
  omega

#print axioms disp_small
#print axioms disp_bound
#print axioms disp_mod
#print axioms disp_add
#print axioms disp_sub
#print axioms disp_neg
#print axioms disp_sq_le
end BoundedStep
end


/-! ## G -/
section
-- Three-site perturbation on a line, in integer coordinates.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace BoundedStep

/-- Span of {0,x,y}. -/
def span (x y : Int) : Int := max 0 (max x y) - min 0 (min x y)

/-- On three distinct sites, one point is the midpoint. -/
abbrev progression (x y : Int) : Prop := 2*x=y ∨ 2*y=x ∨ x+y=0

/-- On three distinct sites, one point divides the span in ratio 1:3. -/
abbrev quarter (x y : Int) : Prop :=
  4*x=y ∨ 4*x=3*y ∨ 4*y=x ∨ 4*y=3*x ∨ y= -3*x ∨ x= -3*y

/-- Increment of the occupied triple moment, with the pair coefficient 336. -/
def triple (x y : Int) : Int :=
  if progression x y then 0
  else if quarter x y then 441*(span x y)^2
  else 256*(x^2+y^2+(x-y)^2)

private theorem nonneg_sq (x : Int) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have e : x*x = x^2 := by grind
    have := Int.mul_nonneg h h
    omega
  · have e : (-x)*(-x) = x^2 := by grind
    have hn : 0 ≤ -x := by omega
    have := Int.mul_nonneg hn hn
    omega

theorem quarter_formula (x y : Int) (hq : quarter x y) :
    8*(x^2+y^2+(x-y)^2)=13*(span x y)^2 := by
  rcases hq with h | h | h | h | h | h
  · have s : span x y = y ∨ span x y = -y := by unfold span; omega
    rcases s with s | s <;> rw [s, ← h] <;> grind
  · have s : span x y = y ∨ span x y = -y := by unfold span; omega
    have p : 8*(x^2+y^2+(x-y)^2)-13*y^2=(4*x-3*y)*(4*x-y) := by grind
    have t : 4*x-3*y=0 := by omega
    rw [t, Int.zero_mul] at p
    have sq : (span x y)^2 = y^2 := by rcases s with s | s <;> rw [s] <;> grind
    rw [sq]
    omega
  · have s : span x y = x ∨ span x y = -x := by unfold span; omega
    rcases s with s | s <;> rw [s, ← h] <;> grind
  · have s : span x y = x ∨ span x y = -x := by unfold span; omega
    have p : 8*(x^2+y^2+(x-y)^2)-13*x^2=(4*y-3*x)*(4*y-x) := by grind
    have t : 4*y-3*x=0 := by omega
    rw [t, Int.zero_mul] at p
    have sq : (span x y)^2 = x^2 := by rcases s with s | s <;> rw [s] <;> grind
    rw [sq]
    omega
  · have s : span x y = x-y ∨ span x y = y-x := by unfold span; omega
    rcases s with s | s <;> rw [s, h] <;> grind
  · have s : span x y = x-y ∨ span x y = y-x := by unfold span; omega
    rcases s with s | s <;> rw [s, h] <;> grind

theorem regular_lower (x y : Int) (hp : ¬ progression x y) :
    256*(x^2+y^2+(x-y)^2) ≤ triple x y := by
  unfold triple
  rw [ite_eq_right hp]
  split
  next hq =>
    have := quarter_formula x y hq
    have := nonneg_sq (span x y)
    omega
  next => exact Int.le_refl _

/-- A uniform margin remains unless one triple is a progression. -/
theorem endpoint_regular (d y : Int) (h1 : ¬ progression d y) (h2 : ¬ progression (2*d) y) :
    336*(y^2+5*d^2)+16*d^2 ≤ triple d y + triple (2*d) y := by
  have e : 43 * (256*(d^2+y^2+(d-y)^2) + 256*((2*d)^2+y^2+(2*d-y)^2) -
      336*(y^2+5*d^2) - 16*d^2) = 16*((43*y-48*d)^2 + 18*d^2) := by grind
  have := nonneg_sq (43*y-48*d)
  have := nonneg_sq d
  have := regular_lower d y h1
  have := regular_lower (2*d) y h2
  omega

theorem center_regular (d y : Int) (h1 : ¬ progression d y) (h2 : ¬ progression (-d) y) :
    336*(y^2+2*d^2)+16*d^2 ≤ triple d y + triple (-d) y := by
  have e : 256*(d^2+y^2+(d-y)^2) + 256*((-d)^2+y^2+(-d-y)^2) -
      336*(y^2+2*d^2) = 688*y^2 + 352*d^2 := by grind
  have := nonneg_sq d
  have := nonneg_sq y
  have := regular_lower d y h1
  have := regular_lower (-d) y h2
  omega

private theorem special_quarter (x y : Int) (hp : ¬ progression x y)
    (hq : quarter x y) (s : Int) (hs : span x y = s) : triple x y = 441*s^2 := by
  unfold triple
  rw [ite_eq_right hp, ite_eq_left hq, hs]

theorem endpoint (d y : Int) (hd : 0 < d) (_h0 : y ≠ 0) (h1 : y ≠ d) (h2 : y ≠ 2*d) :
    336*(y^2 + 5*d^2) ≤ triple d y + triple (2*d) y := by
  by_cases h : progression d y
  · have zero : triple d y = 0 := ite_eq_left h
    rw [zero, Int.zero_add]
    rcases h with h | h | h
    · exact False.elim (h2 h.symm)
    · subst d
      rw [special_quarter (2*(2*y)) y (by unfold progression; omega) (by unfold quarter; omega)
        (4*y) (by unfold span; omega)]
      grind
    · have hy : y = -d := by omega
      rw [hy]
      have t := regular_lower (2*d) (-d) (by unfold progression; omega)
      have e : 256*((2*d)^2+(-d)^2+(2*d- -d)^2)-336*((-d)^2+5*d^2)
          = 1568*d^2 := by grind
      have := nonneg_sq d
      omega
  by_cases p : progression (2*d) y
  · have zero : triple (2*d) y = 0 := ite_eq_left p
    rw [zero, Int.add_zero]
    rcases p with p | p | p
    · have hy : y = 4*d := by omega
      rw [hy, special_quarter d (4*d) (by unfold progression; omega) (by unfold quarter; omega)
        (4*d) (by unfold span; omega)]
      grind
    · exact False.elim (h1 (by omega))
    · have hy : y = -2*d := by omega
      rw [hy]
      have t := regular_lower d (-2*d) (by unfold progression; omega)
      have e : 256*(d^2+(-2*d)^2+(d- -2*d)^2)-336*((-2*d)^2+5*d^2)
          = 560*d^2 := by grind
      have := nonneg_sq d
      omega
  have := endpoint_regular d y h p
  have := nonneg_sq d
  omega

theorem center (d y : Int) (hd : 0 < d) (h0 : y ≠ 0) (h1 : y ≠ d) (hm : y ≠ -d) :
    336*(y^2 + 2*d^2) ≤ triple d y + triple (-d) y := by
  by_cases h : progression d y
  · have zero : triple d y = 0 := ite_eq_left h
    rw [zero, Int.zero_add]
    have t := regular_lower (-d) y (by unfold progression at *; omega)
    rcases h with h | h | h
    · subst y
      have e : 256*((-d)^2+(2*d)^2+(-d-2*d)^2)-336*((2*d)^2+2*d^2)
          = 1568*d^2 := by grind
      have := nonneg_sq d
      omega
    · subst d
      have e : 256*((-(2*y))^2+y^2+(-(2*y)-y)^2)-336*(y^2+2*(2*y)^2)
          = 560*y^2 := by grind
      have := nonneg_sq y
      omega
    · exact False.elim (hm (by omega))
  by_cases p : progression (-d) y
  · have zero : triple (-d) y = 0 := ite_eq_left p
    rw [zero, Int.add_zero]
    have t := regular_lower d y h
    rcases p with p | p | p
    · subst y
      have e : 256*(d^2+(2*(-d))^2+(d-2*(-d))^2)-336*((2*(-d))^2+2*d^2)
          = 1568*d^2 := by grind
      have := nonneg_sq d
      omega
    · have hd' : d = -2*y := by omega
      rw [hd'] at t ⊢
      have e : 256*((-2*y)^2+y^2+(-2*y-y)^2)-336*(y^2+2*(-2*y)^2)
          = 560*y^2 := by grind
      have := nonneg_sq y
      omega
    · exact False.elim (h1 (by omega))
  have := center_regular d y h p
  have := nonneg_sq d
  omega

private theorem triple_congr (x y u v : Int)
    (hp : progression x y ↔ progression u v)
    (hq : quarter x y ↔ quarter u v)
    (hs : span x y = span u v)
    (he : x^2+y^2+(x-y)^2 = u^2+v^2+(u-v)^2) :
    triple x y = triple u v := by
  simp only [triple, hp, hq, hs, he]

/-- Swap the two nonzero coordinates. -/
theorem triple_symm (x y : Int) : triple x y = triple y x := by
  apply triple_congr
  · unfold progression; omega
  · unfold quarter; omega
  · unfold span; omega
  · grind

/-- Reflect all three sites. -/
theorem triple_neg (x y : Int) : triple (-x) (-y) = triple x y := by
  apply triple_congr
  · unfold progression; omega
  · unfold quarter; omega
  · unfold span; omega
  · grind

/-- Move the origin to x. Together with triple_symm this gives all permutations. -/
theorem triple_shift (x y : Int) : triple (-x) (y-x) = triple x y := by
  apply triple_congr
  · unfold progression; omega
  · unfold quarter; omega
  · unfold span; omega
  · grind

theorem triple_pos (x y : Int) : 0 ≤ triple x y := by
  by_cases hp : progression x y
  · unfold triple
    rw [ite_eq_left hp]
    exact Int.le_refl _
  · have := regular_lower x y hp
    have := nonneg_sq x
    have := nonneg_sq y
    have := nonneg_sq (x-y)
    omega

private theorem sq_bound (x m : Int) (h : -m ≤ x ∧ x ≤ m) : x^2 ≤ m^2 := by
  have hprod := Int.mul_nonneg (show 0 ≤ m-x by omega) (show 0 ≤ m+x by omega)
  have e : (m-x)*(m+x) = m^2-x^2 := by grind
  omega

theorem triple_upper (x y m : Int) (hm : 0 ≤ m)
    (hx : -m ≤ x ∧ x ≤ m) (hy : -m ≤ y ∧ y ≤ m) (hz : -m ≤ x-y ∧ x-y ≤ m) :
    triple x y ≤ 1000*m^2 := by
  have mx := sq_bound x m hx
  have my' := sq_bound y m hy
  have mz := sq_bound (x-y) m hz
  have ms : 0 ≤ m^2 := by
    have := Int.mul_nonneg hm hm
    have e : m*m = m^2 := by grind
    omega
  unfold triple
  split
  next => omega
  next =>
    split
    next hq =>
      have := quarter_formula x y hq
      omega
    next => omega

#print axioms triple_symm
#print axioms triple_neg
#print axioms triple_shift
#print axioms triple_pos
#print axioms triple_upper
#print axioms quarter_formula
#print axioms regular_lower
#print axioms endpoint_regular
#print axioms center_regular
#print axioms endpoint
#print axioms center
end BoundedStep
end


/-! ## H -/
section
-- Vacancy-pair rows for the bounded-step separation.

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace BoundedStep

/-- Local contribution of one free site in a row with two exterior pins.
    The pins are 0 and s. The formula extends algebraically to all z. -/
def h (s z : Int) : Int :=
  224*s^2 + 336*(z^2+(z-s)^2) - triple s z

private abbrev innerQuarter (s z : Int) : Prop := 4*z = s ∨ 4*z = 3*s

private theorem hSquare (x : Int) : 0 ≤ x^2 := by
  have aux : x^2 = x*x := by grind
  rw [aux]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have r := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa only [Int.neg_mul_neg] using r

private theorem hFarSquare (x d : Int) (hd : 0 < d)
    (hx : x ≤ -d ∨ d ≤ x) : d^2 ≤ x^2 := by
  have pos : 0 ≤ (x-d)*(x+d) := by
    rcases hx with hx | hx
    · have t := Int.mul_nonneg (show 0 ≤ -(x-d) by omega) (show 0 ≤ -(x+d) by omega)
      simpa only [Int.neg_mul_neg] using t
    · exact Int.mul_nonneg (by omega) (by omega)
  have fact : (x-d)*(x+d) = x^2 - d^2 := by grind
  omega

private theorem hProgression (s z : Int) (hp : progression s z) :
    h s z = 392*s^2+168*(2*z-s)^2 := by
  simp only [h, triple, ite_eq_left hp]
  grind

private theorem hQuarter (s z : Int) (hp : ¬ progression s z) (hq : quarter s z) :
    13*h s z = -196*s^2+420*(2*z-s)^2 := by
  have f := quarter_formula s z hq
  simp only [h, triple, ite_eq_right hp, ite_eq_left hq]
  grind

private theorem hOther (s z : Int) (hp : ¬ progression s z) (hq : ¬ quarter s z) :
    h s z = 8*s^2+40*(2*z-s)^2 := by
  simp only [h, triple, ite_eq_right hp, ite_eq_right hq]
  grind

/-- Outside the two inner quarters the contribution retains quadratic growth. -/
theorem h_noninner (s z : Int) (hs : 0 < s) (hn : ¬ (4*z = s ∨ 4*z = 3*s)) :
    8*s^2+24*(2*z-s)^2 ≤ h s z := by
  have ss := hSquare s
  have tt := hSquare (2*z-s)
  by_cases hp : progression s z
  · rw [hProgression s z hp]
    omega
  by_cases hq : quarter s z
  · have x := hQuarter s z hp hq
    have far : 3*(2*z-s) ≤ -(5*s) ∨ 5*s ≤ 3*(2*z-s) := by
      unfold quarter at hq
      omega
    have r := hFarSquare (3*(2*z-s)) (5*s) (by omega) far
    have a : (5*s)^2 = 25*s^2 := by grind
    have b : (3*(2*z-s))^2 = 9*(2*z-s)^2 := by grind
    omega
  rw [hOther s z hp hq]
  omega

theorem h_eight (s z : Int) (hs : 0 < s) (hn : ¬ (4*z = s ∨ 4*z = 3*s)) :
    8*s^2 ≤ h s z := by
  have p := h_noninner s z hs hn
  have r := hSquare (2*z-s)
  omega

theorem h_floor (s z : Int) (hs : 0 < s) : -7*s^2 ≤ h s z := by
  by_cases hi : innerQuarter s z
  · have hp : ¬ progression s z := by
      unfold innerQuarter at hi
      unfold progression
      omega
    have hq : quarter s z := by
      unfold innerQuarter at hi
      unfold quarter
      omega
    have t := hQuarter s z hp hq
    have e : 4*(2*z-s)^2 = s^2 := by
      rcases hi with r | r <;> grind
    omega
  have y := h_noninner s z hs hi
  have ss := hSquare s
  have tt := hSquare (2*z-s)
  omega


/-- The envelope needed for arbitrary summands, including boundary cases
    where the exact polynomial formula need not apply. -/
def Valid (s z v : Int) : Prop :=
  (-7*s^2 ≤ v) ∧
  (¬ (4*z=s ∨ 4*z=3*s) → 8*s^2+24*(2*z-s)^2 ≤ v) ∧
  (2*z=s → 392*s^2 ≤ v)

theorem h_valid (s z : Int) (hs : 0 < s) : Valid s z (h s z) := by
  refine ⟨h_floor s z hs, h_noninner s z hs, ?_⟩
  intro hc
  have hp : progression s z := Or.inr (Or.inl hc)
  rw [hProgression s z hp]
  have tt := hSquare (2*z-s)
  omega

private theorem hBig (s z v : Int) (hs : 0 < s) (hV : Valid s z v)
    (hz : z ≤ 0 ∨ s ≤ z ∨ 2*z = s) : 32*s^2 ≤ v := by
  by_cases hc : 2*z = s
  · have w := hV.2.2 hc
    have ss := hSquare s
    omega
  have x := hV.2.1 (by omega)
  have y := hFarSquare (2*z-s) s hs (by omega)
  omega

private theorem hPair (s d u v l r : Int) (_hs : 0 < s) (hd : 0 < d)
    (hl : Valid s u l) (hr : Valid s v r)
    (hu : ¬ innerQuarter s u) (hv : ¬ innerQuarter s v) (huv : u+d ≤ v) :
    16*s^2+24*d^2 ≤ l+r := by
  have p := hl.2.1 hu
  have q := hr.2.1 hv
  have su := hSquare (2*u-s)
  have sv := hSquare (2*v-s)
  by_cases t : 2*u-s ≤ -d
  · have w := hFarSquare (2*u-s) d hd (Or.inl t)
    omega
  · have w := hFarSquare (2*v-s) d hd (by omega)
    omega

private theorem hDouble (s d z v : Int) (hs : 0 < s) (hd : 0 < d)
    (hV : Valid s z v) (ht : 2*d ≤ s) (hz : z ≤ 0 ∨ s ≤ z ∨ 2*z = s) :
    14*s^2+24*d^2 ≤ v := by
  have f := hBig s z v hs hV hz
  have g := hFarSquare s (2*d) (by omega) (Or.inr ht)
  have b : (2*d)^2 = 4*d^2 := by grind
  have ss := hSquare s
  omega

/-- Either two points avoid the inner quarters and are separated by at
    least d, or the remaining point is exterior or exactly the midpoint. -/
theorem h_generic (s a d l m r : Int) (hs : 0 < s) (hd : 0 < d)
    (hl : Valid s (a-d) l) (hm : Valid s a m) (hr : Valid s (a+d) r) :
    24*d^2 ≤ l+m+r := by
  have lo := hl.1
  have mid := hm.1
  have hi := hr.1
  have ss := hSquare s
  by_cases x : innerQuarter s (a-d)
  · by_cases y : innerQuarter s a
    · unfold innerQuarter at x y
      have g := hDouble s d (a+d) r hs hd hr (by omega) (by omega)
      omega
    by_cases z : innerQuarter s (a+d)
    · unfold innerQuarter at x z
      have g := hDouble s d a m hs hd hm (by omega) (by omega)
      omega
    have g := hPair s d a (a+d) m r hs hd hm hr y z (by omega)
    omega
  by_cases y : innerQuarter s a
  · by_cases z : innerQuarter s (a+d)
    · unfold innerQuarter at y z
      have g := hDouble s d (a-d) l hs hd hl (by omega) (by omega)
      omega
    have g := hPair s d (a-d) (a+d) l r hs hd hl hr x z (by omega)
    omega
  have g := hPair s d (a-d) a l m hs hd hl hm x y (by omega)
  omega

/-- Two exterior vacancy pins. The polynomial extension also obeys
    the bound when a site coincides with a pin. -/
theorem h_sum (s a d : Int) (hs : 0 < s) (hd : 0 < d) :
    24*d^2 ≤ h s (a-d) + h s a + h s (a+d) :=
  h_generic s a d _ _ _ hs hd (h_valid s (a-d) hs) (h_valid s a hs)
    (h_valid s (a+d) hs)

#print axioms h_noninner
#print axioms h_eight
#print axioms h_floor
#print axioms h_valid
#print axioms h_generic
#print axioms h_sum
end BoundedStep
end


/-! ## Chart -/
section
-- Local line charts and their complement on a large circle.
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace BoundedStep

theorem sq0 (x : Int) : 0 ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · have : 0 ≤ x*x := Int.mul_nonneg hx hx
    rw [show x^2=x*x by grind]; exact this
  · have hn : 0 ≤ -x := by omega
    have hw := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hw
    rw [show x^2=x*x by grind]; exact hw

theorem sqle {x y : Int} (h : -y ≤ x ∧ x ≤ y) : x^2 ≤ y^2 := by
  have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  have he : (y-x)*(y+x)=y^2-x^2 := by grind
  omega

structure Chart (V : Type) where
  M : Int
  D : Int
  pos : 0 < D
  room : 50*D ≤ M
  r : V → V → Int
  anti : ∀ x y, r y x = -r x y
  inj : ∀ x y z, r x y = r x z → y = z
  bounded : ∀ x y, -M ≤ r x y ∧ r x y ≤ M
  chain : ∀ x y z, -24*D ≤ r x y + r y z ∧ r x y + r y z ≤ 24*D →
    r x z = r x y + r y z
  metric : ∀ x y z, (r x z)^2 ≤ (r x y+r y z)^2

variable {V : Type}
namespace Chart
variable (A : Chart V)
def close (x y : V) : Prop := -10*A.D ≤ A.r x y ∧ A.r x y ≤ 10*A.D
def local3 (x y z : V) : Prop := A.close x y ∧ A.close x z ∧ A.close y z
instance (x y z : V) : Decidable (A.local3 x y z) := by unfold local3 close; infer_instance

def inc (x y z : V) : Int :=
  if A.local3 x y z then triple (A.r x y) (A.r x z)
  else 256*((A.r x y)^2 + (A.r x z)^2 + (A.r y z)^2)

theorem zero (x : V) : A.r x x = 0 := by have := A.anti x x; omega
theorem nz {x y : V} (h : x ≠ y) : A.r x y ≠ 0 := by
  intro p; exact h (A.inj x x y (by rw [A.zero, p]))

theorem sqrev (x y : V) : (A.r y x)^2 = (A.r x y)^2 := by
  rw [A.anti x y]; grind

theorem change (x y z : V) (hb : -12*A.D ≤ A.r x y ∧ A.r x y ≤ 12*A.D)
    (hc : -12*A.D ≤ A.r x z ∧ A.r x z ≤ 12*A.D) :
    A.r y z = A.r x z - A.r x y := by
  rw [A.chain y x z (by rw [A.anti x y]; omega), A.anti x y]; omega

theorem local_change (x y z : V) (h : A.local3 x y z) :
    A.r y z = A.r x z - A.r x y := by
  unfold local3 close at h
  apply A.change <;> omega

theorem inc_last (x y z : V) : A.inc x z y = A.inc x y z := by
  have he : A.local3 x z y ↔ A.local3 x y z := by
    unfold local3 close; rw [A.anti y z]; omega
  unfold inc
  by_cases h : A.local3 x y z
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, triple_symm]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h, A.sqrev y z]
    omega

theorem inc_first (x y z : V) : A.inc y x z = A.inc x y z := by
  have he : A.local3 y x z ↔ A.local3 x y z := by
    unfold local3 close; rw [A.anti x y]; omega
  unfold inc
  by_cases h : A.local3 x y z
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, A.anti x y, A.local_change x y z h, triple_shift]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h, A.sqrev x y]
    omega

theorem inc_bounds (x y z : V) : 0 ≤ A.inc x y z ∧ A.inc x y z ≤ 1000*A.M^2 := by
  have hx := A.bounded x y
  have hy := A.bounded x z
  have hz := A.bounded y z
  unfold inc
  split
  next h =>
    have he := A.local_change x y z h
    exact ⟨triple_pos _ _, triple_upper _ _ _ (by omega) hx hy (by omega)⟩
  next =>
    have := sqle hx
    have := sqle hy
    have := sqle hz
    have := sq0 (A.r x y)
    have := sq0 (A.r x z)
    have := sq0 (A.r y z)
    omega

-- A pin with two neighboring edge sites. This covers G, including both signs.
theorem near_value {x y v : V} (h : -2*A.D ≤ A.r x y ∧ A.r x y ≤ 2*A.D)
    (hv : -4*A.D ≤ A.r x v ∧ A.r x v ≤ 4*A.D) :
    A.inc x y v = triple (A.r x y) (A.r x v) := by
  have e := A.change x y v (by omega) (by omega)
  exact ite_eq_left (show A.local3 x y v by unfold local3 close; omega)

theorem far_value {x y v : V} (h : -2*A.D ≤ A.r x y ∧ A.r x y ≤ 2*A.D)
    (hv : ¬ (-4*A.D ≤ A.r x v ∧ A.r x v ≤ 4*A.D)) :
    256*(A.r x v)^2 ≤ A.inc x y v := by
  have := sq0 (A.r x y)
  unfold inc
  split
  next =>
    have := regular_lower (A.r x y) (A.r x v) (by unfold progression; omega)
    have := sq0 (A.r x y-A.r x v)
    omega
  next => have := sq0 (A.r y v); omega

theorem Gbound (x y z v : V) (h0 : x ≠ v) (h1 : y ≠ v) (h2 : z ≠ v)
    (hu : -A.D ≤ A.r x y ∧ A.r x y ≤ A.D)
    (he : A.r x z = 2*A.r x y ∨ A.r x z = -A.r x y) (hn : A.r x y ≠ 0) :
    336*((A.r x v)^2+(A.r x y)^2+(A.r x z)^2) ≤ A.inc x y v + A.inc x z v := by
  by_cases h : -4*A.D ≤ A.r x v ∧ A.r x v ≤ 4*A.D
  · rw [A.near_value (by omega) h, A.near_value (by omega) h]
    have hv := A.nz h0
    have hy : A.r x v ≠ A.r x y := fun e => h1 (A.inj x y v e.symm)
    have hz : A.r x v ≠ A.r x z := fun e => h2 (A.inj x z v e.symm)
    rcases he with he | he
    · rw [he]
      have e : (2*A.r x y)^2 = 4*(A.r x y)^2 := by grind
      by_cases pos : 0 < A.r x y
      · have := endpoint (A.r x y) (A.r x v) pos hv hy (by omega)
        omega
      · have p := endpoint (-(A.r x y)) (-(A.r x v)) (by omega) (by omega) (by omega) (by omega)
        rw [show 2*(-A.r x y) = -(2*A.r x y) by omega, triple_neg, triple_neg,
            show (-A.r x y)^2 = (A.r x y)^2 by grind,
            show (-A.r x v)^2 = (A.r x v)^2 by grind] at p
        omega
    · rw [he]
      have e : (-A.r x y)^2 = (A.r x y)^2 := by grind
      by_cases pos : 0 < A.r x y
      · have := center (A.r x y) (A.r x v) pos hv hy (by omega)
        omega
      · have := center (-A.r x y) (A.r x v) (by omega) hv (by omega) (by omega)
        simp only [Int.neg_neg] at this
        omega
  · have farY := A.far_value (x:=x) (y:=y) (v:=v) (by omega) h
    have farZ := A.far_value (x:=x) (y:=z) (v:=v) (by omega) h
    have nearY := sqle hu
    have posD := sq0 A.D
    have h2d := sqle (x:=A.r x z) (y:=2*A.D) (by omega)
    have h4d : (4*A.D)^2 ≤ (A.r x v)^2 := by
      by_cases hh : 0 ≤ A.r x v
      · exact sqle (by omega)
      · rw [show (A.r x v)^2 = (-A.r x v)^2 by grind]; exact sqle (by omega)
    rw [show (2*A.D)^2=4*A.D^2 by grind] at h2d
    rw [show (4*A.D)^2=16*A.D^2 by grind] at h4d
    omega

end Chart
end BoundedStep
end


/-! ## Rows -/
section
-- Lifting the two-vacancy calculation through the circular chart.
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace BoundedStep.Chart
variable {V : Type} (A : Chart V)

def term (u v x : V) : Int :=
  224*(A.r u v)^2 + 336*((A.r u x)^2+(A.r v x)^2) - A.inc u v x

theorem term_swap (u v x : V) : A.term v u x = A.term u v x := by
  unfold term
  rw [A.sqrev u v, A.inc_first u v x]
  omega

theorem valid_term (u v x : V) (hs : 0 < A.r u v) (hb : A.r u v ≤ 10*A.D)
    (hr : -12*A.D ≤ A.r u x ∧ A.r u x ≤ 12*A.D) :
    Valid (A.r u v) (A.r u x) (A.term u v x) := by
  have e := A.change u v x (by omega) hr
  unfold term inc
  by_cases hloc : A.local3 u v x
  · rw [ite_eq_left hloc, e]
    exact h_valid _ _ hs
  · rw [ite_eq_right hloc, e]
    have eq : ∀ s z : Int, 224*s^2+336*(z^2+(z-s)^2)-256*(s^2+z^2+(z-s)^2)
        = 8*s^2+40*(2*z-s)^2 := by intros; grind
    rw [eq]
    have := sq0 (A.r u v)
    have := sq0 (2*A.r u x - A.r u v)
    unfold local3 close at hloc
    unfold Valid
    omega

theorem outside_term (u v x : V) (p : ¬ A.local3 u v x) :
    8*A.D^2 ≤ A.term u v x := by
  have tri := A.metric u x v
  rw [A.anti v x] at tri
  have hs := sq0 (A.r u x + A.r v x)
  have par : (A.r u x + -A.r v x)^2 + (A.r u x + A.r v x)^2 =
      2*((A.r u x)^2+(A.r v x)^2) := by grind
  have hx := sq0 (A.r u x)
  have hv := sq0 (A.r v x)
  have large : ∀ a b : V, ¬ A.close a b → A.D^2 ≤ (A.r a b)^2 := by
    intro a b hh
    unfold close at hh
    have := A.pos
    by_cases hpos : 0 ≤ A.r a b
    · exact sqle (by omega)
    · rw [show (A.r a b)^2 = (-A.r a b)^2 by grind]
      exact sqle (by omega)
  unfold term inc
  rw [ite_eq_right p]
  by_cases h0 : A.close u v
  · by_cases h1 : A.close u x
    · have := large v x (fun h2 => p ⟨h0,h1,h2⟩); omega
    · have := large u x h1; omega
  · have := large u v h0; omega

theorem Hforward (x y z u v : V) (d : Int) (hd : 0 < d) (hb : d ≤ A.D)
    (h1 : A.r x y = d) (h2 : A.r y z = d) (hs : 0 < A.r u v) :
    24*d^2 ≤ A.term u v x + A.term u v y + A.term u v z := by
  by_cases hloc : A.local3 u v x ∨ A.local3 u v y ∨ A.local3 u v z
  · have hnear : A.r u v ≤ 10*A.D ∧ -11*A.D ≤ A.r u y ∧ A.r u y ≤ 11*A.D := by
      unfold local3 close at hloc
      rcases hloc with hx | hy | hz
      · have := A.chain u x y (by omega); omega
      · omega
      · have := A.anti y z
        have := A.chain u z y (by omega)
        omega
    have e0 := A.anti x y
    have e1 := A.chain u y x (by omega)
    have e2 := A.chain u y z (by omega)
    apply h_generic (A.r u v) (A.r u y) d _ _ _ hs hd
    · rw [show A.r u y-d = A.r u x by omega]
      exact A.valid_term u v x hs hnear.1 (by omega)
    · exact A.valid_term u v y hs hnear.1 (by omega)
    · rw [show A.r u y+d = A.r u z by omega]
      exact A.valid_term u v z hs hnear.1 (by omega)
  · have a := A.outside_term u v x (fun h => hloc (.inl h))
    have b := A.outside_term u v y (fun h => hloc (.inr (.inl h)))
    have c := A.outside_term u v z (fun h => hloc (.inr (.inr h)))
    have := sqle (x:=d) (y:=A.D) (by omega)
    omega

theorem Hbound (x y z u v : V) (d : Int) (hd : 0 < d) (hb : d ≤ A.D)
    (h1 : A.r x y = d) (h2 : A.r y z = d) (huv : u ≠ v) :
    24*d^2 ≤ A.term u v x + A.term u v y + A.term u v z := by
  by_cases hs : 0 < A.r u v
  · exact A.Hforward x y z u v d hd hb h1 h2 hs
  · have := A.nz huv
    have := A.anti u v
    rw [A.term_swap v u x, A.term_swap v u y, A.term_swap v u z]
    exact A.Hforward x y z v u d hd hb h1 h2 (by omega)

theorem Fbound (x y z : V) (d : Int) (hd : 0 < d) (hb : d ≤ A.D)
    (h1 : A.r x y = d) (h2 : A.r y z = d) : A.inc x y z = 0 := by
  have e := A.chain x y z (by omega)
  rw [A.near_value (by omega) (by omega)]
  exact ite_eq_left (show progression (A.r x y) (A.r x z) by unfold progression; omega)
end BoundedStep.Chart
end


/-! ## Map -/
section
-- Realizing charts by dilation in an odd cyclic group.
set_option autoImplicit false

namespace BoundedStep

private theorem disp_cancel (M x y z : Int) (hp : 0 < M)
    (e : disp M (y-x) = disp M (z-x)) : y % M = z % M := by
  have h := congrArg (fun t => t % M) e
  change disp M (y-x) % M = disp M (z-x) % M at h
  rw [disp_mod M _ hp, disp_mod M _ hp] at h
  have a := Int.add_emod (y-x) x M
  have b := Int.add_emod (z-x) x M
  rw [show y-x+x=y by omega, h] at a
  rw [show z-x+x=z by omega] at b
  exact a.trans b.symm

private theorem disp_chain (M x y z : Int) (hp : 0 < M) :
    disp M (z-x) = disp M (disp M (y-x) + disp M (z-y)) := by
  rw [disp_add _ _ _ hp, show y-x+(z-y) = z-x by omega]

/-- Dilation by a multiplier that is injective on the input interval. -/
def mkChart (N M a : Nat) (hm : 50 ≤ M) (ho : M%2=1)
    (hi : ∀ x y : Nat, x ≤ N → y ≤ N → a*x % M = a*y % M → x=y) :
    Chart (Fin (N+1)) where
  M := M
  D := (M : Int)/50
  pos := by omega
  room := by omega
  r x y := disp M (((a*y.val : Nat) : Int) - ((a*x.val : Nat) : Int))
  anti x y := by
    rw [← disp_neg _ _ (by omega) (by omega)]
    congr 1
    omega
  inj x y z h := by
    have hmod := disp_cancel _ _ _ _ (by omega) h
    apply Fin.ext
    apply hi _ _ (by omega) (by omega)
    omega
  bounded x y := by
    have h := disp_half_open (M : Int) (((a*y.val : Nat) : Int) - ((a*x.val : Nat) : Int))
      (by omega)
    omega
  chain x y z h := by
    rw [disp_chain (M : Int) _ ((a*y.val : Nat) : Int) _ (by omega)]
    exact disp_small _ _ (by omega)
  metric x y z := by
    rw [disp_chain (M : Int) _ ((a*y.val : Nat) : Int) _ (by omega)]
    exact disp_sq_le _ _ (by omega)

/-- The step represented by a short signed residue is exactly that residue. -/
theorem mkChart_step (N M a : Nat) (hm : 50 ≤ M) (ho : M%2=1)
    (hi : ∀ x y : Nat, x ≤ N → y ≤ N → a*x % M = a*y % M → x=y)
    (x y : Fin (N+1)) (d : Nat) (z : Int) (hy : y.val=x.val+d)
    (hz : 50*z.natAbs≤M) (he : z % (M:Int) = ((a*d:Nat):Int) % (M:Int)) :
    (mkChart N M a hm ho hi).r x y = z := by
  change disp M (((a*y.val : Nat) : Int) - ((a*x.val : Nat) : Int)) = z
  rw [hy, Nat.mul_add,
    show ((a*x.val + a*d : Nat) : Int) - ((a*x.val : Nat) : Int) =
      ((a*d : Nat) : Int) by omega, ← disp_congr _ _ _ he]
  exact disp_small _ _ (by omega)

#print axioms mkChart
#print axioms mkChart_step
end BoundedStep
end


/-! ## Pos -/
section
-- Integer-scaled nonnegative atoms and bounds for the slack lift cases.
set_option autoImplicit false
namespace BoundedStep

/-- Occupancy moments on three distinct sites. The singleton mass is a,
the pair masses in order (12,13,23) are b,c,d, and the triple mass is t.
All masses are scaled by a common denominator 13*(100000*m). -/
def Box (m a b c d t : Int) : Prop :=
  0 < m ∧
  6*(100000*m) ≤ a ∧ a ≤ 6*(100000*m)+m ∧
  2*(100000*m) ≤ b ∧ b ≤ 2*(100000*m)+336*m ∧
  2*(100000*m) ≤ c ∧ c ≤ 2*(100000*m)+336*m ∧
  2*(100000*m) ≤ d ∧ d ≤ 2*(100000*m)+336*m ∧
  0 ≤ t ∧ t ≤ 1000*m

/-- The Boolean atoms in order 111, 110, 101, 011, 100, 010, 001, 000. -/
def Atoms (n a b c d t : Int) : Prop :=
  0 ≤ t ∧ 0 ≤ b-t ∧ 0 ≤ c-t ∧ 0 ≤ d-t ∧
  0 ≤ a-b-c+t ∧ 0 ≤ a-b-d+t ∧ 0 ≤ a-c-d+t ∧
  0 ≤ n-3*a+b+c+d-t

/-- The pinned pair is (1,2). These inequalities bound the contribution
of the third site under pins 11, 10, 10 and 00 respectively. -/
def Loose (n a b c d t : Int) : Prop :=
  2*t ≤ b ∧ 3*(c-t) ≤ 2*(a-b) ∧ c-t ≤ a-b ∧
  a-c-d+t ≤ n-2*a+b

theorem atoms {m a b c d t : Int} (h : Box m a b c d t) :
    Atoms (13*(100000*m)) a b c d t := by
  unfold Box at h
  unfold Atoms
  omega

theorem loose {m a b c d t : Int} (h : Box m a b c d t) :
    Loose (13*(100000*m)) a b c d t := by
  unfold Box at h
  unfold Loose
  omega

theorem atom_sum (n a b c d t : Int) :
    t + (b-t) + (c-t) + (d-t) + (a-b-c+t) + (a-b-d+t) +
    (a-c-d+t) + (n-3*a+b+c+d-t) = n := by omega

#print axioms atoms
#print axioms loose
#print axioms atom_sum
end BoundedStep
end


/-! ## Spec -/
section
set_option autoImplicit false
namespace BoundedStep

structure Law (V : Type) where
  n : Int
  a : Int
  b : V → V → Int
  t : V → V → V → Int
  pos : 0 < n
  one : 0 ≤ a ∧ a ≤ n ∧ 3*a ≤ 2*n
  pair : ∀ u v, 0 ≤ b u v ∧ 2*b u v ≤ a ∧ 0 ≤ n-2*a+b u v ∧ 3*(a-b u v) ≤ 2*(n-a)
  sym : ∀ u v, b v u = b u v
  first : ∀ u v w, t v u w = t u v w
  last : ∀ u v w, t u w v = t u v w
  atom : ∀ u v w, Atoms n a (b u v) (b u w) (b v w) (t u v w)
  slack : ∀ u v w, Loose n a (b u v) (b u w) (b v w) (t u v w)

namespace Law
variable {V : Type} (P : Law V)

def G (x y z : V) : Prop :=
  ∀ v, x ≠ v → y ≠ v → z ≠ v →
    P.b x v + P.b x y + P.b x z ≤ P.a + P.t x y v + P.t x z v

structure Good (x y z : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  F : P.t x y z = 0
  Gx : P.G x y z
  Gy : P.G y x z
  Gz : P.G z y x
  H : ∀ u v, u ≠ v →
    7*P.a + P.t u v x + P.t u v y + P.t u v z ≤
      2*P.n + 2*P.b u v + P.b u x + P.b v x + P.b u y + P.b v y + P.b u z + P.b v z
end Law
end BoundedStep
end


/-! ## Model -/
section
-- Homogeneous integer moments. Only distinct-site entries of b and t are used.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace BoundedStep
variable {V : Type}

theorem Law.Good.reverse {P : Law V} {x y z : V} (h : P.Good x y z) :
    P.Good z y x := by
  refine ⟨Ne.symm h.yz, Ne.symm h.xz, Ne.symm h.xy, ?_, h.Gz, ?_, h.Gx, ?_⟩
  · rw [P.first y z x, P.last y x z, P.first x y z, h.F]
  · intro w ha hb hc
    have := h.Gy w ha hc hb
    omega
  · intro u v e
    have := h.H u v e
    omega

namespace Chart
variable (A : Chart V) (R e : Int) (hR : 0 < R) (he : 0 < e) (hle : e ≤ R*A.M^2)

def scale : Int := R*A.M^2
def single : Int := 6*(100000*(A.scale R))+e
def dbl (x y : V) : Int := 2*(100000*(A.scale R))+336*(R*(A.r x y)^2)
def tri (x y z : V) : Int := R*A.inc x y z

theorem pair_bounds (x y : V) (hr : 0 < R) :
    2*(100000*(A.scale R)) ≤ A.dbl R x y ∧
      A.dbl R x y ≤ 2*(100000*(A.scale R))+336*(A.scale R) := by
  have lo := Int.mul_nonneg (show 0 ≤ R by omega) (sq0 (A.r x y))
  have hi := Int.mul_le_mul_of_nonneg_left (sqle (A.bounded x y)) (show 0 ≤ R by omega)
  unfold dbl scale
  omega

include hR he hle in
theorem box (x y z : V) : Box (A.scale R) (A.single R e) (A.dbl R x y)
    (A.dbl R x z) (A.dbl R y z) (A.tri R x y z) := by
  have hx := A.pair_bounds R x y hR
  have hy := A.pair_bounds R x z hR
  have hz := A.pair_bounds R y z hR
  have ht := A.inc_bounds x y z
  have hp := Int.mul_nonneg (show 0 ≤ R by omega) ht.1
  have hb := Int.mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ R by omega)
  rw [show R * (1000*A.M^2) = 1000*(R*A.M^2) by grind] at hb
  unfold Box single tri
  unfold scale at *
  omega

def law : Law V where
  n := 13*(100000*(A.scale R))
  a := A.single R e
  b := A.dbl R
  t := A.tri R
  pos := by unfold scale; omega
  one := by unfold single scale; omega
  pair x y := by
    have h := A.pair_bounds R x y hR
    unfold single
    unfold scale at *
    omega
  sym x y := by unfold dbl; rw [A.sqrev x y]
  first u v w := by unfold tri; rw [A.inc_first u v w]
  last u v w := by unfold tri; rw [A.inc_last u v w]
  atom x y z := atoms (A.box R e hR he hle x y z)
  slack x y z := loose (A.box R e hR he hle x y z)

theorem G_row (x y z : V) (hu : -A.D ≤ A.r x y ∧ A.r x y ≤ A.D)
    (hz : A.r x z = 2*A.r x y ∨ A.r x z = -A.r x y) (hn : A.r x y ≠ 0) :
    (A.law R e hR he hle).G x y z := by
  intro v h0 h1 h2
  have h := Int.mul_le_mul_of_nonneg_left (A.Gbound x y z v h0 h1 h2 hu hz hn)
    (show 0 ≤ R by omega)
  simp only [law, dbl, single, tri]
  simp only [Int.mul_left_comm R 336, Int.mul_add] at h
  omega

theorem good_pos (x y z : V) (d : Int) (hd : 0 < d) (hb : d ≤ A.D)
    (h1 : A.r x y = d) (h2 : A.r y z = d) (hmin : e ≤ R*d^2) :
    (A.law R e hR he hle).Good x y z := by
  have h3 := A.chain x y z (by omega)
  have h4 := A.anti x y
  have h5 := A.anti y z
  have h6 := A.anti x z
  refine ⟨?_, ?_, ?_, ?_, A.G_row R e hR he hle x y z (by omega) (by omega) (by omega),
    A.G_row R e hR he hle y x z (by omega) (by omega) (by omega),
    A.G_row R e hR he hle z y x (by omega) (by omega) (by omega), ?_⟩
  · intro hx; subst y; rw [A.zero] at h1; omega
  · intro hx; subst z; rw [A.zero] at h3; omega
  · intro hx; subst z; rw [A.zero] at h2; omega
  · simp only [law, tri, A.Fbound x y z d hd hb h1 h2, Int.mul_zero]
  · intro u v huv
    have h := Int.mul_le_mul_of_nonneg_left (A.Hbound x y z u v d hd hb h1 h2 huv)
      (show 0 ≤ R by omega)
    unfold term at h
    simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm R 24, Int.mul_left_comm R 224,
      Int.mul_left_comm R 336] at h
    simp only [law, single, dbl, tri]
    omega

theorem good_signed (x y z : V) (d : Int) (hb : -A.D ≤ d ∧ d ≤ A.D)
    (h1 : A.r x y = d) (h2 : A.r y z = d) (hmin : e ≤ R*d^2) :
    (A.law R e hR he hle).Good x y z := by
  by_cases hd : 0 < d
  · exact A.good_pos R e hR he hle x y z d hd hb.2 h1 h2 hmin
  · have hn : d ≠ 0 := by intro hz; simp [hz] at hmin; omega
    have := A.anti x y
    have := A.anti y z
    apply Law.Good.reverse
    apply A.good_pos R e hR he hle z y x (-d) (by omega) (by omega) (by omega) (by omega)
    rw [show (-d)^2=d^2 by grind]
    exact hmin

#print axioms good_signed
end Chart
end BoundedStep
end


/-! ## Lifts -/
section
-- Repeated-site reduction and all literal lifts of a three-site edge.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace BoundedStep.Law
variable {V : Type} [DecidableEq V] (P : Law V) {x y z : V}

def pairAt (i j : V) : Int := if i=j then P.a else P.b i j

def triAt (i j k : V) : Int :=
  if i=j then P.pairAt i k else if i=k then P.b i j else if j=k then P.b i j else P.t i j k

omit [DecidableEq V] in
theorem lift_base (_h : P.Good x y z) : P.a + P.a + P.a ≤ 2*P.n := by
  have := P.one
  omega

theorem lift_1 (h : P.Good x y z) (u : V) :
    P.pairAt x u + P.pairAt y u + P.pairAt z u ≤ 2 * P.a := by
  have hx := P.pair x u
  have hy := P.pair y u
  have hz := P.pair z u
  have hxy := h.xy
  have hxz := h.xz
  have hyz := h.yz
  unfold pairAt
  split <;> split <;> split <;> first | omega | grind

theorem lift_0 (_h : P.Good x y z) (u : V) :
    (P.a-P.pairAt x u)+(P.a-P.pairAt y u)+(P.a-P.pairAt z u) ≤ 2*(P.n-P.a) := by
  have hx := P.pair x u
  have hy := P.pair y u
  have hz := P.pair z u
  have := P.one
  unfold pairAt
  split <;> split <;> split <;> omega

private theorem pairFree {w u : V} (hw : w ≠ u) : P.pairAt w u = P.b u w := by
  rw [pairAt, ite_eq_right hw, P.sym u w]

private theorem triFree {w u v : V} (huv : u ≠ v) (hu : w ≠ u) (hv : w ≠ v) :
    P.triAt w u v = P.t u v w := by
  rw [triAt, ite_eq_right hu, ite_eq_right hv, ite_eq_right huv, P.first u w v, P.last u v w]

private theorem triLeft {u v : V} (huv : u ≠ v) : P.triAt u u v = P.b u v := by
  simp [triAt, pairAt, huv]

private theorem triRight {u v : V} (huv : u ≠ v) : P.triAt v u v = P.b u v := by
  rw [triAt, ite_eq_right huv.symm, ite_eq_left rfl, P.sym u v]

private theorem triSwap (w : V) {u v : V} (huv : u ≠ v) :
    P.triAt w v u = P.triAt w u v := by
  by_cases h : w = u
  · subst w; rw [P.triLeft huv, P.triRight huv.symm, P.sym u v]
  by_cases g : w = v
  · subst w; rw [P.triRight huv, P.triLeft huv.symm, P.sym u v]
  rw [P.triFree huv h g, P.triFree huv.symm g h, P.first u v w]

private theorem triBound (w : V) {u v : V} (huv : u ≠ v)
    (h : w ≠ u) (g : w ≠ v) : 2*P.triAt w u v ≤ P.b u v := by
  rw [P.triFree huv h g]
  exact (P.slack u v w).1

private theorem occupiedInside {u v : V} (huv : u ≠ v)
    (hyz : y ≠ z) (hy : y ≠ u) (hz : z ≠ u) (hf : P.t u y z = 0) :
    P.triAt u u v + P.triAt y u v + P.triAt z u v ≤ 2*P.b u v := by
  rw [P.triLeft huv]
  by_cases h : y = v
  · subst y
    have e : z ≠ v := hyz.symm
    rw [P.triRight huv, P.triFree huv hz e, hf]
    omega
  by_cases g : z = v
  · subst z
    rw [P.triRight huv, P.triFree huv hy h, P.last u y v, hf]
    omega
  have a := P.triBound y huv hy h
  have b := P.triBound z huv hz g
  omega

private theorem occupiedOn (h : P.Good x y z) {u v : V} (huv : u ≠ v)
    (inside : x = u ∨ y = u ∨ z = u) :
    P.triAt x u v + P.triAt y u v + P.triAt z u v ≤ 2*P.b u v := by
  rcases inside with hx | hy | hz
  · subst u
    exact P.occupiedInside huv h.yz h.xy.symm h.xz.symm h.F
  · subst u
    have hf : P.t y x z = 0 := by rw [P.first x y z, h.F]
    have := P.occupiedInside huv h.xz h.xy h.yz.symm hf
    omega
  · subst u
    have hf : P.t z x y = 0 := by rw [P.first x z y, P.last x y z, h.F]
    have := P.occupiedInside huv h.xy h.xz h.yz hf
    omega

theorem lift11 (h : P.Good x y z) (u v : V) (huv : u ≠ v) :
    0 ≤ 2 * P.pairAt u v - P.triAt x u v - P.triAt y u v - P.triAt z u v := by
  rw [pairAt, ite_eq_right huv]
  by_cases hu : x = u ∨ y = u ∨ z = u
  · have := P.occupiedOn h huv hu; omega
  by_cases hv : x = v ∨ y = v ∨ z = v
  · have := P.occupiedOn h huv.symm hv
    rw [P.triSwap x huv, P.triSwap y huv, P.triSwap z huv, P.sym u v] at this
    omega
  have hx := P.triBound x huv (fun e => hu (.inl e)) (fun e => hv (.inl e))
  have hy := P.triBound y huv (fun e => hu (.inr (.inl e))) (fun e => hv (.inr (.inl e)))
  have hz := P.triBound z huv (fun e => hu (.inr (.inr e))) (fun e => hv (.inr (.inr e)))
  have := P.pair u v
  omega

private theorem mixedBound (w : V) {u v : V} (huv : u ≠ v) :
    P.pairAt w u - P.triAt w u v ≤ P.a - P.b u v ∧
    (w ≠ u → 3*(P.pairAt w u-P.triAt w u v) ≤ 2*(P.a-P.b u v)) ∧
    (w = v → P.pairAt w u-P.triAt w u v = 0) := by
  have := P.pair u v
  by_cases hw : w = u
  · subst w
    rw [P.triLeft huv, pairAt, ite_eq_left rfl]
    exact ⟨Int.le_refl _, fun e => (e rfl).elim, fun e => (huv e).elim⟩
  rw [P.pairFree hw]
  by_cases hg : w = v
  · subst w; rw [P.triRight huv]; omega
  rw [P.triFree huv hw hg]
  have h := P.slack u v w
  exact ⟨h.2.2.1, fun _ => h.2.1, fun e => (hg e).elim⟩

private theorem mixedInside {u v : V} (huv : u ≠ v) (hy : y ≠ u) (hz : z ≠ u)
    (hv : y ≠ v) (hw : z ≠ v) (hg : P.G u y z) :
    (P.pairAt u u-P.triAt u u v)+(P.pairAt y u-P.triAt y u v)+
    (P.pairAt z u-P.triAt z u v) ≤ 2*(P.a-P.b u v) := by
  have := hg v huv hv hw
  rw [P.triLeft huv, P.pairFree hy, P.pairFree hz, P.triFree huv hy hv, P.triFree huv hz hw,
      P.last u y v, P.last u z v, pairAt, ite_eq_left rfl]
  omega

theorem lift10 (h : P.Good x y z) (u v : V) (huv : u ≠ v) :
    0 ≤ 2*(P.a-P.pairAt u v) - (P.pairAt x u-P.triAt x u v) -
    (P.pairAt y u-P.triAt y u v) - (P.pairAt z u-P.triAt z u v) := by
  rw [pairAt, ite_eq_right huv]
  have bx := P.mixedBound x huv
  have by' := P.mixedBound y huv
  have bz := P.mixedBound z huv
  by_cases hv : x = v ∨ y = v ∨ z = v
  · rcases hv with hx | hy | hz
    · have := bx.2.2 hx; omega
    · have := by'.2.2 hy; omega
    · have := bz.2.2 hz; omega
  have hx : x ≠ v := fun e => hv (.inl e)
  have hy : y ≠ v := fun e => hv (.inr (.inl e))
  have hz : z ≠ v := fun e => hv (.inr (.inr e))
  by_cases xeq : x = u
  · subst u
    have := P.mixedInside huv h.xy.symm h.xz.symm hy hz h.Gx
    omega
  by_cases yeq : y = u
  · subst u
    have := P.mixedInside huv h.xy h.yz.symm hx hz h.Gy
    omega
  by_cases zeq : z = u
  · subst u
    have := P.mixedInside huv h.yz h.xz hy hx h.Gz
    omega
  have tx := bx.2.1 xeq
  have ty := by'.2.1 yeq
  have tz := bz.2.1 zeq
  omega

theorem lift01 (h : P.Good x y z) (u v : V) (huv : u ≠ v) :
    0 ≤ 2*(P.a-P.pairAt u v) - (P.pairAt x v-P.triAt x u v) -
    (P.pairAt y v-P.triAt y u v) - (P.pairAt z v-P.triAt z u v) := by
  have e := P.lift10 h v u huv.symm
  rw [P.triSwap x huv, P.triSwap y huv, P.triSwap z huv, P.pairFree huv.symm] at e
  rw [pairAt, ite_eq_right huv]
  exact e

private theorem vacancyBound (w : V) {u v : V} (huv : u ≠ v) :
    P.a-P.pairAt w u-P.pairAt w v+P.triAt w u v ≤ P.n-2*P.a+P.b u v ∧
    (w = u ∨ w = v → P.a-P.pairAt w u-P.pairAt w v+P.triAt w u v = 0) := by
  have := P.pair u v
  by_cases hw : w = u
  · subst w
    rw [P.triLeft huv, pairAt, ite_eq_left rfl, pairAt, ite_eq_right huv]
    omega
  rw [P.pairFree hw]
  by_cases hg : w = v
  · subst w; rw [P.triRight huv, pairAt, ite_eq_left rfl]; omega
  rw [P.pairFree hg, P.triFree huv hw hg]
  exact ⟨(P.slack u v w).2.2.2, fun e => (e.elim hw hg).elim⟩

theorem lift00 (h : P.Good x y z) (u v : V) (huv : u ≠ v) :
    0 ≤ 2*(P.n-P.a-P.a+P.pairAt u v) -
    (P.a-P.pairAt x u-P.pairAt x v+P.triAt x u v) -
    (P.a-P.pairAt y u-P.pairAt y v+P.triAt y u v) -
    (P.a-P.pairAt z u-P.pairAt z v+P.triAt z u v) := by
  rw [pairAt, ite_eq_right huv]
  have bx := P.vacancyBound x huv
  have by' := P.vacancyBound y huv
  have bz := P.vacancyBound z huv
  by_cases hx : x = u ∨ x = v
  · have := bx.2 hx; omega
  by_cases hy : y = u ∨ y = v
  · have := by'.2 hy; omega
  by_cases hz : z = u ∨ z = v
  · have := bz.2 hz; omega
  have xu : x ≠ u := fun e => hx (.inl e)
  have xv : x ≠ v := fun e => hx (.inr e)
  have yu : y ≠ u := fun e => hy (.inl e)
  have yv : y ≠ v := fun e => hy (.inr e)
  have zu : z ≠ u := fun e => hz (.inl e)
  have zv : z ≠ v := fun e => hz (.inr e)
  rw [P.pairFree xu, P.pairFree xv, P.pairFree yu, P.pairFree yv, P.pairFree zu, P.pairFree zv,
      P.triFree huv xu xv, P.triFree huv yu yv, P.triFree huv zu zv]
  have := h.H u v huv
  omega

#print axioms lift_base
#print axioms lift_1
#print axioms lift_0
#print axioms lift11
#print axioms lift10
#print axioms lift01
#print axioms lift00
end BoundedStep.Law
end


/-! ## Convert -/
section
-- Reduce repeated variables to the corresponding moments on distinct sites.
set_option autoImplicit false
namespace BoundedStep
namespace Law
variable {V : Type} [DecidableEq V] (P : Law V)

private theorem pair_exchange (i j : V) : P.pairAt i j = P.pairAt j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [pairAt, ite_eq_right h, ite_eq_right (Ne.symm h), P.sym i j]

private theorem tri_exchange12 (i j k : V) : P.triAt i j k = P.triAt j i k := by
  by_cases h : i = j
  · rw [h]
  · simp only [triAt, ite_eq_right h, ite_eq_right (Ne.symm h), P.sym i j, P.first i j k]
    split <;> split <;> rfl

private theorem tri_exchange23 (i j k : V) : P.triAt i j k = P.triAt i k j := by
  by_cases a : i = j
  · subst j; simp [triAt, pairAt]
  by_cases b : i = k
  · subst k; simp [triAt, pairAt]
  by_cases c : j = k
  · subst k; rfl
  simp only [triAt, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right (Ne.symm c), P.last i j k]

private theorem all_atoms (i j k : V) :
    Atoms P.n P.a (P.pairAt i j) (P.pairAt i k) (P.pairAt j k) (P.triAt i j k) := by
  have ho := P.one
  by_cases a : i = j
  · subst j
    have h := P.pair i k
    simp only [Atoms, triAt, pairAt, ↓reduceIte]
    split <;> omega
  by_cases b : i = k
  · subst k
    have h := P.pair i j
    simp only [Atoms, triAt, pairAt, ↓reduceIte, ite_eq_right a, ite_eq_right (Ne.symm a), P.sym i j]
    omega
  by_cases c : j = k
  · subst k
    have h := P.pair i j
    simp only [Atoms, triAt, pairAt, ↓reduceIte, ite_eq_right a]
    omega
  simp only [triAt, pairAt, ite_eq_right a, ite_eq_right b, ite_eq_right c]
  exact P.atom i j k

end Law

private def site (N i : Nat) : Fin (N+1) :=
  ⟨i % (N+1), Nat.mod_lt i (Nat.succ_pos _)⟩

private theorem site_val {N i : Nat} (h : i < N+1) : (site N i).val = i :=
  Nat.mod_eq_of_lt h

/-- The abstract cylinder bounds give the sparse Atlas formulation, including
all repeated-site constraints and all four two-literal lifts. -/
theorem realize {N : Nat} (S : Nat → Prop) (P : Law (Fin (N+1)))
    (good : ∀ (x y z : Fin (N+1)) (d : Nat), 0 < d → S d →
      y.val = x.val+d → z.val = y.val+d → P.Good x y z) :
    ∃ y2 y3, Sparse S (N+1) P.n.toNat (fun _ => P.a) y2 y3 := by
  have hp := P.pos
  have he : (P.n.toNat : Int) = P.n := by omega
  have hgood : ∀ a d : Nat, 0 < d → S d → a+2*d < N+1 →
      P.Good (site N a) (site N (a+d)) (site N (a+2*d)) := by
    intro a d hd hs ha
    have h1 := site_val (N:=N) (i:=a) (by omega)
    have h2 := site_val (N:=N) (i:=a+d) (by omega)
    have h3 := site_val ha
    exact good _ _ _ d hd hs (by omega) (by omega)
  refine ⟨fun i j => P.pairAt (site N i) (site N j),
    fun i j k => P.triAt (site N i) (site N j) (site N k), ?_⟩
  constructor
  · omega
  · intro i j _ _
    exact P.pair_exchange _ _
  · intro i _
    simp only [Law.pairAt, ↓reduceIte]
  · intro i j k _ _ _
    exact P.tri_exchange12 _ _ _
  · intro i j k _ _ _
    exact P.tri_exchange23 _ _ _
  · intro i k _ _
    simp only [Law.triAt, ↓reduceIte]
  · intro i _
    exact P.one.1
  · intro i _
    rw [he]
    exact P.one.2.1
  · intro i j k _ _ _
    exact (P.all_atoms (site N i) (site N j) (site N k)).1
  · intro i j k _ _ _
    exact (P.all_atoms (site N i) (site N j) (site N k)).2.1
  · intro i j k _ _ _
    exact (P.all_atoms (site N i) (site N j) (site N k)).2.2.2.2.1
  · intro i j k _ _ _
    have h := P.all_atoms (site N i) (site N j) (site N k)
    unfold Atoms at h
    omega
  · intro a d hd hs ha
    have h := hgood a d hd hs ha
    simp only [Law.triAt, ite_eq_right h.xy, ite_eq_right h.xz, ite_eq_right h.yz]
    exact h.F
  · intro a d hd hs ha
    rw [he]
    exact P.lift_base (hgood a d hd hs ha)
  · intro a d m hd hs ha _
    exact P.lift_1 (hgood a d hd hs ha) (site N m)
  · intro a d m hd hs ha _
    rw [he]
    exact P.lift_0 (hgood a d hd hs ha) (site N m)
  · intro a d u v kind hd hs ha hu hv huv hk
    have h := hgood a d hd hs ha
    have hne : site N u ≠ site N v := by
      intro eq
      have e := congrArg Fin.val eq
      rw [site_val hu, site_val hv] at e
      omega
    have hkind : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
    rcases hkind with rfl | rfl | rfl | rfl
    · exact P.lift11 h _ _ hne
    · exact P.lift10 h _ _ hne
    · exact P.lift01 h _ _ hne
    · simp only [SA2ExactLimit.ap2Term, he]
      exact P.lift00 h _ _ hne

#print axioms realize
end BoundedStep
end


/-! ## Lower -/
section
-- A uniform obstruction for adaptive lists and a stronger bound for short steps.
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace BoundedStep

def cost (m : Nat) : Nat := (4*m+4)*100^m

theorem cost_pos (m : Nat) : 0 < cost m :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

/-- The normalized objective a/n equals 6/13 + 1/(1300000*C^2). -/
def Gap {V : Type} (P : Law V) (C : Nat) : Prop :=
  0 < C ∧ 6*P.n < 13*P.a ∧ 1300000*(C:Int)^2 * (13*P.a-6*P.n) = 13*P.n

theorem gap_chart {V : Type} (A : Chart V) (C : Nat) (hc : 0 < C) :
    ∃ P : Law V, Gap P C ∧ ∀ (x y z : V) (d : Int),
      -A.D ≤ d → d ≤ A.D → A.r x y = d → A.r y z = d →
      A.M ≤ (C:Int)*(d.natAbs:Int) → P.Good x y z := by
  have hm : 0 < A.M := by have := A.pos; have := A.room; omega
  have he : 0 < A.M^2 := by
    rw [show A.M^2=A.M*A.M by grind]
    exact Int.mul_pos hm hm
  have hr : 0 < (C:Int)^2 := by
    rw [show (C:Int)^2=(C:Int)*C by grind]
    exact Int.mul_pos (by omega) (by omega)
  have hl : A.M^2 ≤ (C:Int)^2*A.M^2 := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (C:Int)^2 by omega)
      (show 0 ≤ A.M^2 by omega)
    simpa using h
  refine ⟨A.law ((C:Int)^2) (A.M^2) hr he hl, ⟨hc, ?_, ?_⟩, ?_⟩
  · simp only [Chart.law, Chart.single]; omega
  · simp only [Chart.law, Chart.single, Chart.scale]; grind
  · intro x y z d lo hi h1 h2 hmin
    apply A.good_signed _ _ hr he hl x y z d ⟨lo,hi⟩ h1 h2
    have sq := sqle (x:=A.M) (y:=(C:Int)*(d.natAbs:Int)) (by omega)
    have hd : (d.natAbs:Int) = d ∨ (d.natAbs:Int) = -d := by omega
    have eq : ((C:Int)*(d.natAbs:Int))^2 = (C:Int)^2*d^2 := by
      rcases hd with h | h <;> rw [h] <;> grind
    omega

theorem placed (N M a C : Nat) (S : Nat → Prop) (hm : 50 ≤ M) (ho : M%2=1)
    (hi : ∀ x y : Nat, x ≤ N → y ≤ N → a*x % M = a*y % M → x=y) (hc : 0 < C)
    (hs : ∀ d : Nat, 0 < d → d ≤ N → S d →
      ∃ z : Int, z % (M:Int) = ((a*d:Nat):Int) % (M:Int) ∧
        M ≤ C*z.natAbs ∧ 50*z.natAbs ≤ M) :
    ∃ P : Law (Fin (N+1)), Gap P C ∧
      ∀ (x y z : Fin (N+1)) (d : Nat), 0 < d → S d →
        y.val = x.val+d → z.val = y.val+d → P.Good x y z := by
  obtain ⟨P,hg,ok⟩ := gap_chart (mkChart N M a hm ho hi) C hc
  refine ⟨P,hg,?_⟩
  intro x y z d hd hsd hy hz
  obtain ⟨r,hr,hl,hu⟩ := hs d hd (by omega) hsd
  exact ok x y z r (by change -((M:Int)/50) ≤ r; omega)
    (by change r ≤ (M:Int)/50; omega)
    (mkChart_step N M a hm ho hi x y d r hy hu hr)
    (mkChart_step N M a hm ho hi y z d r hz hu hr)
    (by change (M:Int) ≤ (C:Int)*(r.natAbs:Int); omega)

theorem separated (N : Nat) (ds : List Nat) (hds : ∀ d ∈ ds, 0 < d ∧ d ≤ N) :
    ∃ P : Law (Fin (N+1)), Gap P (cost ds.length) ∧
      ∀ (x y z : Fin (N+1)) (d : Nat), 0 < d → d ∈ ds →
        y.val = x.val+d → z.val = y.val+d → P.Good x y z := by
  obtain ⟨M,a,hm,ho,_,_,hi,hs⟩ := Dilation.exists_dilation (N+50) ds
    (by intro d h; have := hds d h; omega)
  exact placed N M a (cost ds.length) (fun d => d ∈ ds) (by omega) ho
    (fun x y hx hy => hi x y (by omega) (by omega)) (cost_pos _)
    (fun d _ _ h => hs d h)

theorem full_gap (N : Nat) :
    ∃ P : Law (Fin (N+1)), Gap P (50*N+51) ∧
      ∀ (x y z : Fin (N+1)) (d : Nat), 0 < d → True →
        y.val = x.val+d → z.val = y.val+d → P.Good x y z := by
  apply placed N (50*N+51) 1 (50*N+51) (fun _ => True) (by omega) (by omega) _ (by omega)
  · intro d hd _ _
    refine ⟨d, by simp, ?_, by omega⟩
    simpa using Nat.le_mul_of_pos_right (50*N+51) hd
  · intro x y hx hy he
    rw [Nat.one_mul, Nat.one_mul, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
    exact he

#print axioms separated
#print axioms full_gap
end BoundedStep
end


/-! ## Blocks -/
section
-- Sparse simultaneous blocks for arbitrary, possibly nonmonotone, budgets.
set_option autoImplicit false
namespace BoundedStep

private theorem rectangle (s : Nat → Nat) (m : Nat) (rows : List Nat) :
    (rows.flatMap fun L => (List.range m).map fun i => s L * i).length = rows.length * m := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Delay block L until the budget forever covers the square (L+1)².
Every step visible by N then comes from a pair (L,i) strictly below
sqrt(b N) in both coordinates. Overlaps between blocks cost nothing. -/
theorem blocks (b : Nat → Nat) (hb : ∀ k : Nat, ∃ n, ∀ N, n ≤ N → k ≤ b N) :
    ∃ S : Nat → Prop, (∀ N : Nat, ∃ ds : List Nat, ds.Nodup ∧ ds.length ≤ b N ∧
      ∀ d : Nat, d ∈ ds ↔ (0 < d ∧ d ≤ N ∧ S d)) ∧
      (∀ L : Nat, ∃ a : Nat, 0 < a ∧ ∀ i : Nat, 0 < i → i ≤ L → S (a*i)) := by
  classical
  obtain ⟨cut,hcut⟩ := Classical.axiomOfChoice hb
  let s := fun L : Nat => cut ((L+1)*(L+1)) + 1
  let S := fun d : Nat => ∃ L i : Nat, 0 < i ∧ i ≤ L ∧ d = s L * i
  refine ⟨S,?_,fun L => ⟨s L,Nat.succ_pos _,fun i hi hL => ⟨L,i,hi,hL,rfl⟩⟩⟩
  intro N
  let ds := (List.range (N+1)).filter fun d => decide (0 < d ∧ S d)
  have nodup : ds.Nodup := List.nodup_range.sublist List.filter_sublist
  have mem : ∀ d : Nat, d ∈ ds ↔ (0 < d ∧ d ≤ N ∧ S d) := by
    intro d
    simp only [ds,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun ⟨hN,hp,hs⟩ => ⟨hp,by omega,hs⟩, fun ⟨hp,hN,hs⟩ => ⟨by omega,hp,hs⟩⟩
  refine ⟨ds,nodup,?_,mem⟩
  let m := (b N).sqrt
  let candidates := (List.range m).flatMap fun L => (List.range m).map fun i => s L * i
  have sub : ds ⊆ candidates := by
    intro d hd
    obtain ⟨_,hN,L,i,hi,hL,e⟩ := (mem d).mp hd
    have vis := Nat.le_mul_of_pos_right (s L) hi
    have ok := hcut ((L+1)*(L+1)) N (by unfold s at vis e; omega)
    have bound : L < m := by
      by_cases hl : L < m
      · exact hl
      have t := Nat.mul_le_mul (show m+1 ≤ L+1 by omega) (show m+1 ≤ L+1 by omega)
      have top : b N < (m+1)*(m+1) := Nat.lt_succ_sqrt (b N)
      omega
    exact List.mem_flatMap.mpr ⟨L,List.mem_range.mpr bound,
      List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),e.symm⟩⟩
  have len : candidates.length = m*m := by unfold candidates; rw [rectangle,List.length_range]
  have le := nodup.length_le_of_subset sub
  rw [len] at le
  exact Nat.le_trans le (Nat.sqrt_le (b N))

#print axioms blocks
end BoundedStep
end


/-! ## Upper -/
section
-- Import the verified full-interval estimate, then average over a dilated block.
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BoundedStep
open SA2DualSoundness SA2ExactLimit
variable {N D : Nat} {S : Nat → Prop} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
  {y3 : Nat → Nat → Nat → Int}

theorem restrict_ap (h : Sparse S N D y1 y2 y3) (a L t : Nat)
    (ha : 0 < a) (hs : ∀ i : Nat, 0 < i → i ≤ L → S (a*i)) (ht : t+a*L ≤ N) :
    SA2FullFeasible L D (fun i => y1 (t+a*i))
      (fun i j => y2 (t+a*i) (t+a*j)) (fun i j k => y3 (t+a*i) (t+a*j) (t+a*k)) := by
  let f := fun i : Nat => t+a*i
  have hf : ∀ i, i < L → f i < N := by
    intro i hi
    have := Nat.mul_lt_mul_of_pos_left hi ha
    unfold f; omega
  have e1 : ∀ x d, f x + a*d = f (x+d) := by intros; unfold f; grind
  have e2 : ∀ x d, f x + 2*(a*d) = f (x+2*d) := by intros; unfold f; grind
  have ok : ∀ x d, x+2*d < L → f x + 2*(a*d) < N :=
    fun x d hlt => by rw [e2]; exact hf _ hlt
  refine {
    D_pos := h.D_pos
    y2_symm := fun i j hi hj => h.y2_symm _ _ (hf i hi) (hf j hj)
    y2_diag := fun i hi => h.y2_diag _ (hf i hi)
    y3_symm12 := fun i j k hi hj hk => h.y3_symm12 _ _ _ (hf i hi) (hf j hj) (hf k hk)
    y3_symm23 := fun i j k hi hj hk => h.y3_symm23 _ _ _ (hf i hi) (hf j hj) (hf k hk)
    y3_diag12 := fun i k hi hk => h.y3_diag12 _ _ (hf i hi) (hf k hk)
    lo1 := fun i hi => h.lo1 _ (hf i hi)
    hi1 := fun i hi => h.hi1 _ (hf i hi)
    atom111 := fun i j k hi hj hk => h.atom111 _ _ _ (hf i hi) (hf j hj) (hf k hk)
    atom110 := fun i j k hi hj hk => h.atom110 _ _ _ (hf i hi) (hf j hj) (hf k hk)
    atom100 := fun i j k hi hj hk => h.atom100 _ _ _ (hf i hi) (hf j hj) (hf k hk)
    atom000 := fun i j k hi hj hk => h.atom000 _ _ _ (hf i hi) (hf j hj) (hf k hk)
    ap_zero := ?_, ap_edge := ?_, lift_1 := ?_, lift_0 := ?_, ap2_nonneg := ?_ }
  · intro x d hd hl
    have p := h.ap_zero (f x) (a*d) (Nat.mul_pos ha hd) (hs d hd (by omega)) (ok x d hl)
    rw [e1,e2] at p; exact p
  · intro x d hd hl
    have p := h.ap_edge (f x) (a*d) (Nat.mul_pos ha hd) (hs d hd (by omega)) (ok x d hl)
    rw [e1,e2] at p; exact p
  · intro x d m hd hl hm
    have p := h.lift_1 (f x) (a*d) (f m) (Nat.mul_pos ha hd) (hs d hd (by omega))
      (ok x d hl) (hf m hm)
    rw [e1,e2] at p; exact p
  · intro x d m hd hl hm
    have p := h.lift_0 (f x) (a*d) (f m) (Nat.mul_pos ha hd) (hs d hd (by omega))
      (ok x d hl) (hf m hm)
    rw [e1,e2] at p; exact p
  · intro x d u v k hd hl hu hv huv hk
    have inc : f u < f v := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left huv ha) t
    have p := h.ap2_nonneg (f x) (a*d) (f u) (f v) k (Nat.mul_pos ha hd) (hs d hd (by omega))
      (ok x d hl) (hf u hu) (hf v hv) inc hk
    rw [e1,e2] at p
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> exact p

theorem block_upper (h : Sparse S N D y1 y2 y3) (m a L : Nat) (hm : 1 ≤ m)
    (hL : 1060 * 6 ^ (3*m) ≤ L) (ha : 0 < a) (hs : ∀ i, 0 < i → i ≤ L → S (a*i))
    (hN : m*(a*L) ≤ N) :
    13*(m:Int)*sumY1 N y1 ≤ (6*(m:Int)+26)*(N:Int)*(D:Int) := by
  have hl : 0 < L := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hL
  let W := a*L
  have hw : W ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left W hm) hN
  let f := fun t i => y1 (t+a*i)
  let F := Y1 N y1
  have flo : ∀ i, 0 ≤ F i := by
    intro i; unfold F Y1; split
    next hlt => exact h.lo1 _ hlt
    next => omega
  have fhi : ∀ i, F i ≤ (D:Int) := by
    intro i; unfold F Y1; split
    next hlt => exact h.hi1 _ hlt
    next => omega
  have lower : (L:Int)*(sumY1 N y1-(W:Int)*(D:Int)) ≤
      sumR (N-W) (fun t => sumR L (fun i => f t i)) := by
    rw [sumR_swap (N-W) L f, ← sumR_const_val]
    apply sumR_le_sumR
    intro i hi
    have off : a*i ≤ W := Nat.mul_le_mul_left a (by omega)
    have eq : sumR (N-W) (fun t => f t i) = sumR (N-W) (fun t => F (t+a*i)) := by
      apply sumR_congr
      intro j hj
      exact (Y1_eq (N:=N) (y1:=y1) (i:=j+a*i) (by omega)).symm
    rw [eq, ← sumR_Y1_eq]
    exact (sumR_shift_window_bounds hw off flo fhi).1
  have upper : 13*(m:Int)*sumR (N-W) (fun t => sumR L (fun i => f t i)) ≤
      ((N-W:Nat):Int)*((6*(m:Int)+13)*(L:Int)*(D:Int)) := by
    rw [← sumR_mul_left]
    apply sumR_le_const
    intro t ht
    exact sa2Full_exact_limit_6_over_13.2 m hm L hL D _ _ _
      (restrict_ap h a L t ha hs (by change t < N-a*L at ht; omega))
  have low := Int.mul_le_mul_of_nonneg_left lower (show 0 ≤ 13*(m:Int) by omega)
  have wle : (m:Int)*(W:Int) ≤ (N:Int) := by change m*W ≤ N at hN; omega
  have err := Int.mul_le_mul_of_nonneg_right wle (show 0 ≤ (D:Int) by omega)
  have nle : ((N-W:Nat):Int) ≤ (N:Int) := by omega
  have mul := Int.mul_le_mul_of_nonneg_right nle (show 0 ≤ (6*(m:Int)+13)*(L:Int)*(D:Int)
    from Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
  have htot := Int.le_trans low (Int.le_trans upper mul)
  have key : 13*(m:Int)*(sumY1 N y1-(W:Int)*(D:Int)) ≤
      (6*(m:Int)+13)*(N:Int)*(D:Int) := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < (L:Int) by omega)
    rw [show (L:Int)*(13*(m:Int)*(sumY1 N y1-(W:Int)*(D:Int))) =
          13*(m:Int)*((L:Int)*(sumY1 N y1-(W:Int)*(D:Int))) by grind,
        show (L:Int)*((6*(m:Int)+13)*(N:Int)*(D:Int)) =
          (N:Int)*((6*(m:Int)+13)*(L:Int)*(D:Int)) by grind]
    exact htot
  have e : 13*(m:Int)*(sumY1 N y1-(W:Int)*(D:Int)) =
      13*(m:Int)*sumY1 N y1 - 13*((m:Int)*(W:Int)*(D:Int)) := by grind
  have g : (6*(m:Int)+26)*(N:Int)*(D:Int) =
      (6*(m:Int)+13)*(N:Int)*(D:Int)+13*((N:Int)*(D:Int)) := by grind
  omega

#print axioms block_upper
end BoundedStep
end


/-! ## Threshold -/
section
-- The sharp qualitative budget criterion for 3-term progressions, interval [0,N].
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace BoundedStep
open SA2DualSoundness SA2ExactLimit

def Contains (S : Nat → Prop) (N : Nat) (ds : List Nat) : Prop :=
  ∀ d : Nat, d ∈ ds ↔ (0 < d ∧ d ≤ N ∧ S d)

/-- Upper bound 6/13 + 2/m on the normalized objective for every feasible table. -/
def Upper (S : Nat → Prop) (N m : Nat) : Prop :=
  ∀ D y1 y2 y3, Sparse S (N+1) D y1 y2 y3 →
    13*(m:Int)*sumY1 (N+1) y1 ≤ (6*(m:Int)+26)*((N+1:Nat):Int)*(D:Int)

def Limit (S : Nat → Prop) : Prop :=
  (∀ N : Nat, ∃ D y1 y2 y3, Sparse S (N+1) D y1 y2 y3 ∧
    6*((N+1:Nat):Int)*(D:Int) ≤ 13*sumY1 (N+1) y1) ∧
  ∀ m : Nat, 1 ≤ m → ∃ n, ∀ N : Nat, n ≤ N → Upper S N m

def Fits (S : Nat → Prop) (b : Nat → Nat) : Prop :=
  ∀ N : Nat, ∃ ds : List Nat, ds.Nodup ∧ ds.length ≤ b N ∧ Contains S N ds

def Diverges (b : Nat → Nat) : Prop := ∀ k : Nat, ∃ n, ∀ N, n ≤ N → k ≤ b N

/-- Exact integer statement of the strict excess, denominator 1300000 C². -/
def Excess (S : Nat → Prop) (N C : Nat) : Prop :=
  0 < C ∧ ∃ (D : Nat) (a : Int), ∃ y2 y3, Sparse S (N+1) D (fun _ => a) y2 y3 ∧
    6*(D:Int) < 13*a ∧ 1300000*(C:Int)^2*(13*a-6*(D:Int)) = 13*(D:Int)

theorem excess_of_law {N C : Nat} {P : Law (Fin (N+1))} (S : Nat → Prop)
    (hg : Gap P C) (good : ∀ (x y z : Fin (N+1)) (d : Nat), 0 < d → S d →
        y.val = x.val+d → z.val = y.val+d → P.Good x y z) : Excess S N C := by
  obtain ⟨y2,y3,h⟩ := realize S P good
  have hp := P.pos
  refine ⟨hg.1,P.n.toNat,P.a,y2,y3,h,?_⟩
  rw [show (P.n.toNat:Int)=P.n by omega]
  exact hg.2

theorem adaptive_gap (S : Nat → Prop) (N : Nat) (ds : List Nat) (hc : Contains S N ds) :
    Excess S N (cost ds.length) := by
  obtain ⟨P,hg,ok⟩ := separated N ds (by
    intro d h; obtain ⟨hp,hn,_⟩ := (hc d).mp h; exact ⟨hp,hn⟩)
  apply excess_of_law S hg
  intro x y z d hd hs hy hz
  exact ok x y z d hd ((hc d).mpr ⟨hd,by omega,hs⟩) hy hz

theorem interval_gap (N : Nat) (S : Nat → Prop) : Excess S N (50*N+51) := by
  obtain ⟨P,hg,ok⟩ := full_gap N
  exact excess_of_law S hg (fun x y z d hd _ => ok x y z d hd trivial)

theorem cost_mono {i j : Nat} (h : i ≤ j) : cost i ≤ cost j :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) h)

def accuracy (k : Nat) : Nat := 3900000 * (cost k)^2

theorem accuracy_pos (k : Nat) : 1 ≤ accuracy k :=
  Nat.mul_pos (by decide) (Nat.pow_pos (cost_pos _))

theorem necessary {S : Nat → Prop} {N k : Nat} {ds : List Nat}
    (hc : Contains S N ds) (hu : Upper S N (accuracy k)) : k < ds.length := by
  by_cases hl : k < ds.length
  · exact hl
  obtain ⟨_,D,a,y2,y3,h,hi,he⟩ := adaptive_gap S N ds hc
  have hd := h.D_pos
  have up := hu D _ _ _ h
  rw [sumY1_const] at up
  let m := (accuracy k : Int)
  have v : m*(13*a-6*(D:Int)) ≤ 26*(D:Int) := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < ((N+1:Nat):Int) by omega)
    change 13*m*(((N+1:Nat):Int)*a) ≤ (6*m+26)*((N+1:Nat):Int)*(D:Int) at up
    have w : ((N+1:Nat):Int)*(m*(13*a-6*(D:Int))) - ((N+1:Nat):Int)*(26*(D:Int)) =
        13*m*(((N+1:Nat):Int)*a) - (6*m+26)*((N+1:Nat):Int)*(D:Int) := by grind
    omega
  have bound : 3*(1300000*(cost ds.length:Int)^2) ≤ m := by
    have mono := cost_mono (i:=ds.length) (j:=k) (by omega)
    have sq := sqle (x:=(cost ds.length:Int)) (y:=(cost k:Int)) (by omega)
    unfold m accuracy
    simp only [Int.natCast_mul, Int.natCast_pow]
    omega
  have w := Int.mul_le_mul_of_nonneg_right bound (show 0 ≤ 13*a-6*(D:Int) by omega)
  rw [Int.mul_assoc 3, he] at w
  omega

theorem adaptive_necessity (S : Nat → Nat → Prop) (b : Nat → Nat)
    (hc : ∀ N : Nat, ∃ ds : List Nat, ds.length ≤ b N ∧ Contains (S N) N ds)
    (hu : ∀ m : Nat, 1 ≤ m → ∃ n, ∀ N : Nat, n ≤ N → Upper (S N) N m) : Diverges b := by
  intro k
  obtain ⟨n,hn⟩ := hu (accuracy k) (accuracy_pos k)
  refine ⟨n,?_⟩
  intro N hN
  obtain ⟨ds,hl,h⟩ := hc N
  have := necessary h (hn N hN)
  omega

theorem sufficient (b : Nat → Nat) (hb : Diverges b) :
    ∃ S, Fits S b ∧ Limit S := by
  obtain ⟨S,fit,cover⟩ := blocks b hb
  refine ⟨S,fit,?_,?_⟩
  · intro N
    obtain ⟨_,D,a,y2,y3,h,hi,_⟩ := interval_gap N S
    refine ⟨D,_,_,_,h,?_⟩
    rw [sumY1_const]
    have w := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi)
      (show 0 ≤ ((N+1:Nat):Int) by omega)
    rw [Int.mul_left_comm _ 6,Int.mul_left_comm _ 13] at w
    rw [Int.mul_assoc 6]
    exact w
  · intro m hm
    let L := 1060 * 6 ^ (3*m)
    obtain ⟨a,ha,hs⟩ := cover L
    refine ⟨m*(a*L),?_⟩
    intro N hN D y1 y2 y3 h
    exact block_upper h m a L hm (Nat.le_refl _) ha hs (by omega)

/-- No monotonicity. One set of steps fits the budget at *every* cutoff.
Even a separate choice at each cutoff cannot bypass necessity. -/
theorem budget_iff (b : Nat → Nat) :
    (∃ S, Fits S b ∧ Limit S) ↔ Diverges b := by
  refine ⟨?_,sufficient b⟩
  rintro ⟨S,hfit,hlim⟩
  apply adaptive_necessity (fun _ => S) b _ hlim.2
  intro N
  obtain ⟨ds,_,hl,h⟩ := hfit N
  exact ⟨ds,hl,h⟩

#print axioms adaptive_gap
#print axioms interval_gap
#print axioms adaptive_necessity
#print axioms budget_iff
end BoundedStep
end
