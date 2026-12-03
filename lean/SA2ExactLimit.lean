import SA2DualSoundness

/-!
# Exact Asymptotic Limit of Full Round-2 Sherali-Adams on 3-APs: `lim UFull(N)/N = 6/13` (Closes Open Problem `Q6`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 proof completely resolving **Open Problem `Q6`**
(and the Round-2 Sherali-Adams half of **Tier-A Open Problem `Q7`**) to **zero gap**:

```
lim_{N → ∞} UFull(N) / N = 6 / 13.
```

## Proof Architecture (2D Multiplicative Følner Averaging over `2^a 3^b`)

1. **Repaired Full Round-2 Sherali-Adams Model (`SA2FullFeasible`)**:
   Extends `SA2DualSoundness.SA2Feasible` with all four degree-3 pair-lifted 3-AP inequalities
   `ap2Term D y1 y2 y3 a (a+d) (a+2d) u v kind ≥ 0` over arbitrary pairs `u < v < N` and
   `kind ∈ {0, 1, 2, 3}`, matching `GrokU.feasibleFull` and `verify_sa_round2_certs.py` verbatim.
   Also proves universal moment bounds `0 ≤ y3 ≤ y2 ≤ y1 ≤ D` directly from the atoms.
2. **Exact Lower Bound (`sa2Full_lower_6_over_13`)**:
   For EVERY `N : Nat`, the symmetric vector `(D = 13, y1 = 6, y2 = 2 off-diag, y3 = 0 distinct)`
   satisfies `SA2FullFeasible N 13` with objective `6 * N`, so `UFull(N) ≥ (6 / 13) * N`.
3. **4-Template Symmetrized Affine Dual at Arbitrary Scale `s ≥ 1` (`scale_s_master_ineq`)**:
   Summing four symmetrized `ap2` templates (`w = 5, 3, 1, 2`, span `≤ 10 * s`) over all shifts
   `0 ≤ t < N - 10 * s` yields, for every `SA2FullFeasible N D y1 y2 y3` and every `s ≥ 1` with `10 * s ≤ N`:
   ```
   26 * S₁ ≤ 12 * N * D
           + 4 * (P(9s) - P(3s)) + 4 * (P(6s) - P(2s)) + 16 * (P(3s) - P(s)) + 8 * (P(s) - P(2s))
           + 2 * (Q₁₂(s) - Q₁₂(3s)) + 2 * (Q₂₁(s) - Q₂₁(3s))
           + 1060 * s * D,
   ```
   where ALL `y3` terms of shape `1:3` and `3:1` and ALL `y2` terms of distance `4s` cancel
   identically at every single scale `s`.
4. **2D Telescoping Over `s = 2^a 3^b` (`sa2Full_folner_upper`)**:
   Summing `scale_s_master_ineq` over `(a, b) ∈ [0, A) × [0, B)` collapses BOTH the `P(d)` sum
   and the `Q₁₂, Q₂₁` sums into pure boundary terms, yielding unconditionally for every `A, B`
   and `N ≥ 10 * 2^A * 3^B`:
   ```
   26 * A * B * sumY1 N y1 ≤ (12 * A * B + 28 * A + 8 * B) * N * D + 1060 * 2^A * 3^B * D.
   ```
5. **Exact Limit Theorem (`sa2Full_exact_limit_6_over_13`)**:
   Combines (2) and (4) to prove BOTH:
   - Lower bound for every `N : Nat`: `∃ y, SA2FullFeasible N 13 y ∧ sumY1 N y = 6 * N`,
   - Upper `ε`-`N` convergence for every `m ≥ 1`: setting explicit `N₀ = 1060 * 6^(3 * m)`,
     for every `N ≥ N₀` and EVERY `SA2FullFeasible N D y1 y2 y3`,
     `13 * m * sumY1 N y1 ≤ (6 * m + 13) * N * D` (i.e. `UFull(N)/N ≤ 6/13 + 1/m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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
    standard axioms `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `native_decide`, zero external trust). -/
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

/-! ## Section 7. Non-Vacuity & Negative Tamper Sanity Checks -/

/-- Non-vacuity: `SA2FullFeasible` admits feasible points with exact objective `6/13 * N`. -/
theorem sa2Full_nonvacuity :
    ∃ y1 y2 y3, SA2FullFeasible 4 13 y1 y2 y3 ∧ sumY1 4 y1 = 24 :=
  ⟨y1_6_13, y2_6_13, y3_6_13, sa2Full_lower_6_over_13 4⟩

/-- Strict contradiction if anyone claims `lim UFull(N)/N < 6/13`:
    no universal bound `13 * sumY1 N y1 < 6 * N * D` can hold for any `N ≥ 1`. -/
theorem sa2Full_refutes_below_6_over_13 (N : Nat) :
    ¬ (∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
        SA2FullFeasible N D y1 y2 y3 → 13 * sumY1 N y1 < 6 * (N : Int) * (D : Int)) := by
  intro habs
  obtain ⟨hf, hs⟩ := sa2Full_lower_6_over_13 N
  have hlt := habs 13 y1_6_13 y2_6_13 y3_6_13 hf
  rw [hs] at hlt
  omega

end SA2ExactLimit
