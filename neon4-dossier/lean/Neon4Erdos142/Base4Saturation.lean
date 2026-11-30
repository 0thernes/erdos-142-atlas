/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.

EXACT Θ(√N) RESOLUTION OF OPPOSITE ERDŐS #142 (ALL N ≥ 1):
Constructive, zero-Mathlib Lean 4.35.0 proof (standard axioms `[propext, Classical.choice, Quot.sound]`)
that for EVERY N ≥ 1, there exists an inclusion-maximal 3-AP-free subset A ⊆ [0, N) with |A|² ≤ 4 * N,
and at every power of four N = 4^t, |A| = 2^t = √N exactly (matching our exact Rust
discoveries s_3(1)=1, s_3(4)=2, s_3(16)=4, s_3(64)=8).

Combined with `saturation_quadratic_bound` (`2 * N ≤ 2|A| + 3|A|(|A|-1)`), this
machine-proves tight Θ(√N) scaling of Opposite Erdős #142 across all N ≥ 1:
  √(2/3) ≤ liminf s_3(N)/√N ≤ limsup s_3(N)/√N ≤ 2,
  and along N = 4^t: √(2/3) * 2^t ≤ s_3(4^t) ≤ 2^t.
-/

import Neon4Erdos142.Core
import Neon4Erdos142.Saturation

namespace Neon4Erdos142

/-- Base-4 all-ones shift `s(t) = (4^t - 1) / 3`: `0, 1, 5, 21, 85, ...` (division-free!). -/
def base4Shift : Nat → Nat
  | 0 => 0
  | t + 1 => 4 * base4Shift t + 1

/-- Exact identity `3 * base4Shift t + 1 = 4 ^ t`. -/
theorem three_mul_base4Shift (t : Nat) : 3 * base4Shift t + 1 = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [base4Shift, Nat.pow_succ]
    omega

/-- The base-4 `{0, 1}` Cantor set `Q_t = { Σ_{i < t} d_i 4^i : d_i ∈ {0, 1} }`. -/
def base4ZeroOne : Nat → List Nat
  | 0 => [0]
  | t + 1 => (base4ZeroOne t).map (fun u => 4 * u) ++ (base4ZeroOne t).map (fun u => 4 * u + 1)

/-- Exact cardinality `|Q_t| = 2 ^ t`. -/
theorem base4ZeroOne_length (t : Nat) : (base4ZeroOne t).length = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [base4ZeroOne, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Membership characterization for `base4ZeroOne (t + 1)`. -/
theorem mem_base4ZeroOne_succ {t x : Nat} :
    x ∈ base4ZeroOne (t + 1) ↔
      ∃ u, u ∈ base4ZeroOne t ∧ (x = 4 * u ∨ x = 4 * u + 1) := by
  simp only [base4ZeroOne, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr rfl⟩
  · rintro ⟨u, hu, h | h⟩
    · left; exact ⟨u, hu, h.symm⟩
    · right; exact ⟨u, hu, h.symm⟩

/-- `Q_t` has no duplicate elements. -/
theorem base4ZeroOne_nodup (t : Nat) : (base4ZeroOne t).Nodup := by
  induction t with
  | zero => simp [base4ZeroOne]
  | succ t ih =>
    simp only [base4ZeroOne]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on (fun _ _ _ _ h => by omega) ih
    · exact nodup_map_on (fun _ _ _ _ h => by omega) ih
    · intro x hx y hy hxy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      omega

/-- Every element of `Q_t` satisfies `x ≤ base4Shift t = (4^t - 1) / 3`. -/
theorem base4ZeroOne_le (t : Nat) : ∀ x, x ∈ base4ZeroOne t → x ≤ base4Shift t := by
  induction t with
  | zero =>
    intro x hx
    simp only [base4ZeroOne, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    simp [base4Shift]
  | succ t ih =>
    intro x hx
    obtain ⟨u, hu, rfl | rfl⟩ := mem_base4ZeroOne_succ.mp hx
    · have := ih u hu; simp only [base4Shift]; omega
    · have := ih u hu; simp only [base4Shift]; omega

/-- **No-Carry Base-4 3-AP-Free Theorem:**
    If `a, b, c ∈ Q_t` satisfy `a + c = 2 * b`, then `a = b = c`. -/
theorem base4ZeroOne_no_3ap_eq (t : Nat) :
    ∀ a b c, a ∈ base4ZeroOne t → b ∈ base4ZeroOne t → c ∈ base4ZeroOne t →
      a + c = 2 * b → a = b ∧ b = c := by
  induction t with
  | zero =>
    intro a b c ha hb hc _
    simp only [base4ZeroOne, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    omega
  | succ t ih =>
    intro a b c ha hb hc heq
    obtain ⟨a', ha', ha_eq⟩ := mem_base4ZeroOne_succ.mp ha
    obtain ⟨b', hb', hb_eq⟩ := mem_base4ZeroOne_succ.mp hb
    obtain ⟨c', hc', hc_eq⟩ := mem_base4ZeroOne_succ.mp hc
    rcases ha_eq with rfl | rfl <;>
      rcases hb_eq with rfl | rfl <;>
      rcases hc_eq with rfl | rfl
    · have ⟨h1, h2⟩ := ih a' b' c' ha' hb' hc' (by omega); omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have ⟨h1, h2⟩ := ih a' b' c' ha' hb' hc' (by omega); omega

/-- **Universal Base-4 Signed-Digit Coverage Theorem:**
    For EVERY `x < 4 ^ t`, there exist `a, b ∈ Q_t` with `x + a = 2 * b + base4Shift t`.
    Proof is a 4-way digit decomposition `r + r_a = 2 * r_b + 1` for `r ∈ {0, 1, 2, 3}`! -/
theorem base4ZeroOne_cover (t : Nat) :
    ∀ x, x < 4 ^ t → ∃ a b, a ∈ base4ZeroOne t ∧ b ∈ base4ZeroOne t ∧
      x + a = 2 * b + base4Shift t := by
  induction t with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    exact ⟨0, 0, by simp [base4ZeroOne], by simp [base4ZeroOne], rfl⟩
  | succ t ih =>
    intro x hx
    have hq_lt : x / 4 < 4 ^ t := by
      rw [Nat.pow_succ] at hx
      omega
    obtain ⟨a', b', ha', hb', hrec⟩ := ih (x / 4) hq_lt
    have hdiv : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
    have hmod_lt : x % 4 < 4 := Nat.mod_lt x (by decide)
    -- Match the low base-4 digit r = x % 4 ∈ {0, 1, 2, 3} with (r_a, r_b) ∈ {0, 1}^2:
    --   r=0 → (1, 0);  r=1 → (0, 0);  r=2 → (1, 1);  r=3 → (0, 1).
    have h0 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h0 with hr | hr | hr | hr
    · refine ⟨4 * a' + 1, 4 * b',
        mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inr rfl⟩,
        mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inl rfl⟩, ?_⟩
      simp only [base4Shift]; omega
    · refine ⟨4 * a', 4 * b',
        mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inl rfl⟩,
        mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inl rfl⟩, ?_⟩
      simp only [base4Shift]; omega
    · refine ⟨4 * a' + 1, 4 * b' + 1,
        mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inr rfl⟩,
        mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inr rfl⟩, ?_⟩
      simp only [base4Shift]; omega
    · refine ⟨4 * a', 4 * b' + 1,
        mem_base4ZeroOne_succ.mpr ⟨a', ha', Or.inl rfl⟩,
        mem_base4ZeroOne_succ.mpr ⟨b', hb', Or.inr rfl⟩, ?_⟩
      simp only [base4Shift]; omega

/-- Helper: if `u, v ∈ A`, `x ∉ A`, and `x + u = 2 * v`, then `x :: A` contains a 3-AP. -/
theorem hasAP3_of_eq {A : List Nat} {x u v : Nat}
    (hu : u ∈ A) (hv : v ∈ A) (hxnot : x ∉ A) (heq : x + u = 2 * v) :
    HasAP (listMem (x :: A)) 3 := by
  have huv : u ≠ v := by
    intro h
    subst h
    have hxu : x = u := by omega
    exact hxnot (hxu ▸ hu)
  by_cases hlt : u < v
  · refine ⟨u, v - u, by omega, fun i hi => ?_⟩
    match i with
    | 0 => exact List.mem_cons_of_mem x (by simpa using hu)
    | 1 =>
      have h1 : u + 1 * (v - u) = v := by omega
      rw [h1]
      exact List.mem_cons_of_mem x hv
    | 2 =>
      have h2 : u + 2 * (v - u) = x := by omega
      rw [h2]
      exact List.mem_cons_self
    | _ + 3 => exfalso; omega
  · have hgt : v < u := by omega
    refine ⟨x, u - v, by omega, fun i hi => ?_⟩
    match i with
    | 0 =>
      have h0 : x + 0 * (u - v) = x := by omega
      rw [h0]
      exact List.mem_cons_self
    | 1 =>
      have h1 : x + 1 * (u - v) = v := by omega
      rw [h1]
      exact List.mem_cons_of_mem x hv
    | 2 =>
      have h2 : x + 2 * (u - v) = u := by omega
      rw [h2]
      exact List.mem_cons_of_mem x hu
    | _ + 3 => exfalso; omega

/-- **Family I (`base4SatAt`):** Shifted base-4 Cantor set `Q_t + c` covering EVERY
    `N` in the interval `(base4Shift t, 4 ^ t]` with exact size `2 ^ t`. -/
def base4SatAt (t N : Nat) : List Nat :=
  (base4ZeroOne t).map (fun u => u + (N - 1 - 2 * base4Shift t))

theorem base4SatAt_length (t N : Nat) : (base4SatAt t N).length = 2 ^ t := by
  simp only [base4SatAt, List.length_map, base4ZeroOne_length]

/-- Every `base4SatAt t N` is inclusion-maximal 3-AP-free in `[0, N)` whenever
    `base4Shift t < N ≤ 4 ^ t`. -/
theorem base4SatAt_isMaximal (t N : Nat) (hlo : base4Shift t < N) (hhi : N ≤ 4 ^ t) :
    IsMaximal3APFree N (base4SatAt t N) := by
  let c := N - 1 - 2 * base4Shift t
  have hpow := three_mul_base4Shift t
  have hc_le_s : c ≤ base4Shift t := by omega
  have hcs_lt : c + base4Shift t < N := by omega
  have hN_le : N ≤ c + 2 * base4Shift t + 1 := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact nodup_map_on (fun _ _ _ _ h => by omega) (base4ZeroOne_nodup t)
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    have hu_le := base4ZeroOne_le t u hu
    omega
  · intro ⟨a, d, hd, hprog⟩
    obtain ⟨u0, hu0, heq0⟩ := List.mem_map.mp (hprog 0 (by decide))
    obtain ⟨u1, hu1, heq1⟩ := List.mem_map.mp (hprog 1 (by decide))
    obtain ⟨u2, hu2, heq2⟩ := List.mem_map.mp (hprog 2 (by decide))
    have hsum : u0 + u2 = 2 * u1 := by omega
    have ⟨h01, _⟩ := base4ZeroOne_no_3ap_eq t u0 u1 u2 hu0 hu1 hu2 hsum
    omega
  · intro x hxN hxnot
    have hy_lt : x + base4Shift t - c < 4 ^ t := by omega
    obtain ⟨a, b, ha, hb, hcov⟩ := base4ZeroOne_cover t (x + base4Shift t - c) hy_lt
    have hmem_a : a + c ∈ base4SatAt t N := List.mem_map.mpr ⟨a, ha, rfl⟩
    have hmem_b : b + c ∈ base4SatAt t N := List.mem_map.mpr ⟨b, hb, rfl⟩
    have heq : x + (a + c) = 2 * (b + c) := by omega
    exact hasAP3_of_eq hmem_a hmem_b hxnot heq

/-- **Family II (`base4Bridge`):** Carry-free doubled Cantor bridge
    `P_t = Q_t ∪ (Q_t + (2 * s(t) + 1))`, covering the inter-quartic gap
    `(4 ^ t, base4Shift (t + 1) + 1]` with exact size `2 ^ (t + 1)`. -/
def base4Bridge (t : Nat) : List Nat :=
  base4ZeroOne t ++ (base4ZeroOne t).map (fun u => u + (2 * base4Shift t + 1))

theorem base4Bridge_length (t : Nat) : (base4Bridge t).length = 2 ^ (t + 1) := by
  simp only [base4Bridge, List.length_append, List.length_map, base4ZeroOne_length, Nat.pow_succ]
  omega

/-- Every `base4Bridge t` is inclusion-maximal 3-AP-free in `[0, N)` whenever
    `4 ^ t < N ≤ base4Shift (t + 1) + 1`. -/
theorem base4Bridge_isMaximal (t N : Nat)
    (hlo : 4 ^ t < N) (hhi : N ≤ base4Shift (t + 1) + 1) :
    IsMaximal3APFree N (base4Bridge t) := by
  let s := base4Shift t
  let W := 2 * s + 1
  have hpow := three_mul_base4Shift t
  have hsucc : base4Shift (t + 1) = 4 * s + 1 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [base4Bridge, List.nodup_append]
    refine ⟨base4ZeroOne_nodup t, nodup_map_on (fun _ _ _ _ h => by omega) (base4ZeroOne_nodup t), ?_⟩
    intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have hx_le := base4ZeroOne_le t x hx
    omega
  · intro y hy
    simp only [base4Bridge, List.mem_append, List.mem_map] at hy
    rcases hy with hy0 | ⟨u, hu, rfl⟩
    · have := base4ZeroOne_le t y hy0; omega
    · have := base4ZeroOne_le t u hu; omega
  · -- Carry-free 3-AP-freeness: `W = 2*s + 1 > 2*s` forbids cross-block progressions!
    intro ⟨a, d, hd, hprog⟩
    have hmem : ∀ z, z ∈ base4Bridge t →
        (z ∈ base4ZeroOne t ∧ z ≤ s) ∨ (∃ u, u ∈ base4ZeroOne t ∧ u ≤ s ∧ z = u + W) := by
      intro z hz
      simp only [base4Bridge, List.mem_append, List.mem_map] at hz
      rcases hz with hz0 | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨hz0, base4ZeroOne_le t z hz0⟩
      · exact Or.inr ⟨u, hu, base4ZeroOne_le t u hu, rfl⟩
    have h0 := hmem (a + 0 * d) (hprog 0 (by decide))
    have h1 := hmem (a + 1 * d) (hprog 1 (by decide))
    have h2 := hmem (a + 2 * d) (hprog 2 (by decide))
    rcases h0 with ⟨ha, ha_le⟩ | ⟨u0, hu0, hu0_le, heq0⟩ <;>
      rcases h1 with ⟨hb, hb_le⟩ | ⟨u1, hu1, hu1_le, heq1⟩ <;>
      rcases h2 with ⟨hc, hc_le⟩ | ⟨u2, hu2, hu2_le, heq2⟩
    · have ⟨h01, _⟩ := base4ZeroOne_no_3ap_eq t _ _ _ ha hb hc (by omega); omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have ⟨h01, _⟩ := base4ZeroOne_no_3ap_eq t u0 u1 u2 hu0 hu1 hu2 (by omega); omega
  · -- Full coverage of `[0, N) ⊆ [0, 4*s + 2) = [0, 2*s] ∪ [s + 1, 4*s + 1]`:
    intro x hxN hxnot
    by_cases hlow : x ≤ 2 * s
    · have hy_lt : x + s < 4 ^ t := by omega
      obtain ⟨a, b, ha, hb, hcov⟩ := base4ZeroOne_cover t (x + s) hy_lt
      have hma : a ∈ base4Bridge t := List.mem_append_left _ ha
      have hmb : b ∈ base4Bridge t := List.mem_append_left _ hb
      exact hasAP3_of_eq hma hmb hxnot (by omega)
    · have hy_lt : x - (s + 1) < 4 ^ t := by omega
      obtain ⟨a, b, ha, hb, hcov⟩ := base4ZeroOne_cover t (x - (s + 1)) hy_lt
      have hma : a + W ∈ base4Bridge t := List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have hmb : b + W ∈ base4Bridge t := List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      exact hasAP3_of_eq hma hmb hxnot (by omega)

/-- Constructive quartic bracketing: every `N ≥ 1` falls in `(base4Shift t, base4Shift (t+1) + 1]`. -/
theorem exists_quartic_bracket (N : Nat) (hN : 1 ≤ N) :
    ∃ t : Nat, base4Shift t < N ∧ N ≤ base4Shift (t + 1) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, by decide, by decide⟩
    | succ k =>
      obtain ⟨t, hlt, hle⟩ := ih (by omega)
      by_cases hstep : k + 1 < base4Shift (t + 1) + 1
      · exact ⟨t, by omega, by omega⟩
      · refine ⟨t + 1, ?_, ?_⟩
        · omega
        · have hs_ge : 1 ≤ base4Shift (t + 1) := by simp [base4Shift]
          have hdef : base4Shift (t + 1 + 1) = 4 * base4Shift (t + 1) + 1 := rfl
          omega

/-- Exact power identity `2 ^ t * 2 ^ t = 4 ^ t`. -/
theorem two_pow_sq (t : Nat) : 2 ^ t * 2 ^ t = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Nat.pow_succ]
    calc
      2 ^ t * 2 * (2 ^ t * 2) = (2 ^ t * 2 ^ t) * (2 * 2) := by ac_rfl
      _ = 4 ^ t * 4 := by rw [ih]

/-- **Exact Power-of-Four Opposite Erdős #142 Sandwich:**
    For EVERY `t : Nat`, `N = 4 ^ t` has a constructive maximal 3-AP-free subset of exact
    size `2 ^ t = √N`, and EVERY maximal 3-AP-free subset satisfies the quadratic lower bound. -/
theorem opposite_erdos_142_pow4_exact (t : Nat) :
    (∃ A : List Nat, IsMaximal3APFree (4 ^ t) A ∧ A.length = 2 ^ t) ∧
    (∀ A : List Nat, IsMaximal3APFree (4 ^ t) A →
      2 * 4 ^ t ≤ 2 * A.length + 3 * A.length * (A.length - 1)) := by
  refine ⟨⟨base4SatAt t (4 ^ t), ?_, base4SatAt_length t (4 ^ t)⟩, fun _ hmax => saturation_quadratic_bound hmax⟩
  have hpow := three_mul_base4Shift t
  exact base4SatAt_isMaximal t (4 ^ t) (by omega) (Nat.le_refl _)

/-- **All-N Exact Θ(√N) Resolution of Opposite Erdős #142:**
    For EVERY `N ≥ 1`:
    1. There exists an inclusion-maximal 3-AP-free subset `A ⊆ [0, N)` with `|A|² ≤ 4 * N`
       (so `s_3(N) ≤ 2 * √N` for ALL `N ≥ 1`!), AND
    2. Every inclusion-maximal 3-AP-free subset `A ⊆ [0, N)` satisfies
       `2 * N ≤ 2 * |A| + 3 * |A| * (|A| - 1)` (so `s_3(N) ≥ √(2N/3)` for ALL `N ≥ 1`!). -/
theorem opposite_erdos_142_theta_sqrt_all_N (N : Nat) (hN : 1 ≤ N) :
    (∃ A : List Nat, IsMaximal3APFree N A ∧ A.length * A.length ≤ 4 * N) ∧
    (∀ A : List Nat, IsMaximal3APFree N A →
      2 * N ≤ 2 * A.length + 3 * A.length * (A.length - 1)) := by
  refine ⟨?_, fun _ hmax => saturation_quadratic_bound hmax⟩
  obtain ⟨t, hlo, hhi⟩ := exists_quartic_bracket N hN
  have hsq : 2 ^ t * 2 ^ t = 4 ^ t := two_pow_sq t
  by_cases hcase : N ≤ 4 ^ t
  · refine ⟨base4SatAt t N, base4SatAt_isMaximal t N hlo hcase, ?_⟩
    rw [base4SatAt_length, hsq]
    have hpow := three_mul_base4Shift t
    omega
  · have hgt : 4 ^ t < N := by omega
    refine ⟨base4Bridge t, base4Bridge_isMaximal t N hgt hhi, ?_⟩
    rw [base4Bridge_length, two_pow_sq (t + 1), Nat.pow_succ]
    omega

end Neon4Erdos142
