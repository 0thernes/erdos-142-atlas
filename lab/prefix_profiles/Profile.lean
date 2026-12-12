import Limit
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Peak
open Uniform (r)

/-- The integer tolerance costs at most one extra unit after rounding a real target. -/
private theorem rounding {a R C : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (ha : 0 < a) (hg : a ≤ R)
    (lo : a * ⌊b * R⌋₊ ≤ a * C + R)
    (hi : a * C ≤ a * ⌊b * R⌋₊ + R) :
    |(C : ℝ) / R - b| ≤ 2 / (a : ℝ) := by
  have hA : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hG : (a : ℝ) ≤ R := Nat.cast_le.mpr hg
  have hR : (0 : ℝ) < R := lt_of_lt_of_le hA hG
  have l : (a : ℝ) * ⌊b * R⌋₊ ≤ a * (C : ℝ) + R := by exact_mod_cast lo
  have h : (a : ℝ) * C ≤ a * (⌊b * R⌋₊ : ℝ) + R := by exact_mod_cast hi
  have lower := mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg hb hR.le)) hA.le
  have upper := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (b * R)) hA
  rw [abs_le]
  constructor
  · field_simp
    linarith only [upper, l, hG]
  · field_simp
    linarith only [lower, h, hR]

/-- A prescribed real profile can be tracked at successively chosen lengths in
any sequence of unbounded sets, with any fixed admissible initial pattern. -/
theorem profile (S : List Nat) (M : Nat) (hS : Good S M)
    (E : ℕ → ℕ → Prop) (he : ∀ i, Unbounded (E i))
    (β : ℕ → ℝ) (hb : ∀ i, 0 ≤ β i ∧ β i ≤ 1) :
    ∃ A : Nat → Prop, Avoids A ∧ Unbounded A ∧ (∀ x, x < M → (A x ↔ x ∈ S)) ∧
      ∃ H : ℕ → ℕ, M < H 0 ∧ ∀ i, E i (H i) ∧ H i < H (i+1) ∧
        i+1 ≤ r (H i) ∧ |(card A (H i) : ℝ) / r (H i) - β i| ≤ 2 / ((i : ℝ)+1) := by
  let F := fun i n : ℕ => E i n ∧ 3^(i+1) ≤ n
  have hf : ∀ i, Unbounded (F i) := by
    intro i B
    obtain ⟨n, hn, en⟩ := he i (max B (3^(i+1)))
    exact ⟨n, (max_le_iff.mp hn).1, en, (max_le_iff.mp hn).2⟩
  let m := fun i n : ℕ => ⌊β i * r n⌋₊
  have hm : ∀ i n, m i n ≤ r n := by
    intro i n
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hb i).2
  obtain ⟨A, free, inf, eq, L, H, first, h⟩ :=
    scheduled S M hS E F (fun i => i+1) m hm he hf
  refine ⟨A, free, inf, eq, H, Nat.lt_trans first (h 0).2.2.1, ?_⟩
  intro i
  obtain ⟨_, ⟨en, large⟩, _, next, _, lo, hi⟩ := h i
  have g := grows (i+1) (H i) large
  refine ⟨en, Nat.lt_trans next (h (i+1)).2.2.1, g, ?_⟩
  simpa only [Nat.cast_succ] using
    (rounding (hb i).1 (Nat.succ_pos i) g lo hi)

#print axioms profile
end Peak
