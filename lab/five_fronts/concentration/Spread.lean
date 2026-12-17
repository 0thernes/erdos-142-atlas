import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt

/-!
Integer second moments and a large exact fibre for a digit statistic.
We never normalize by a probability.  The centre c is in units of 1/r.
-/
namespace Spread
open Finset

def Family (r n B : ℕ) (P : ℤ → ℤ → Prop) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (w x : X → ℤ) (c : ℤ),
  Fintype.card X = r^n ∧ Function.Injective x ∧ (∀ i, P (w i) (x i)) ∧
    ∑ i, ((r:ℤ) * w i - c)^2 ≤ (Fintype.card X:ℤ) * n * ((r:ℤ)*B)^2

theorem zero (r B : ℕ) (P : ℤ → ℤ → Prop) (h : P 0 0) : Family r 0 B P := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, 0, by simp,
    fun _ _ _ => Subsingleton.elim _ _, fun _ => h, ?_⟩
  simp

private theorem one_digit {r B : ℕ} (f : Fin r → ℤ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ (B:ℤ)) (a : ℤ) :
    ∑ j, (a + ((r:ℤ)*f j - ∑ k, f k))^2 ≤
      (r:ℤ) * (a^2 + ((r:ℤ)*B)^2) := by
  let c := ∑ j, f j
  have hc0 : 0 ≤ c := sum_nonneg fun i _ => (hf i).1
  have hc : c ≤ (r:ℤ)*B := by
    calc
      _ ≤ ∑ _j : Fin r, (B:ℤ) := sum_le_sum fun j _ => (hf j).2
      _ = _ := by simp
  have hmean : ∑ j, ((r:ℤ)*f j - c) = 0 := by
    rw [sum_sub_distrib, ← mul_sum]
    simp [c]
  have hvar : ∑ j, ((r:ℤ)*f j - c)^2 ≤ (r:ℤ) * ((r:ℤ)*B)^2 := by
    calc
      _ ≤ ∑ _j : Fin r, ((r:ℤ)*B)^2 := by
        apply sum_le_sum
        intro j _
        have h0 := mul_nonneg (Int.natCast_nonneg r) (hf j).1
        have h1 := mul_le_mul_of_nonneg_left (hf j).2 (Int.natCast_nonneg r)
        nlinarith [mul_nonneg (show 0 ≤ (r:ℤ)*B - ((r:ℤ)*f j-c) by omega)
          (show 0 ≤ (r:ℤ)*B + ((r:ℤ)*f j-c) by omega)]
      _ = _ := by simp
  calc
    _ = ∑ j, (a^2 + (2*a)*((r:ℤ)*f j - c) + ((r:ℤ)*f j - c)^2) := by
      apply sum_congr rfl
      intro i _
      unfold c
      ring
    _ = (r:ℤ)*a^2 + ∑ j, ((r:ℤ)*f j - c)^2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hmean]
      simp
    _ ≤ _ := by rw [mul_add]; exact add_le_add_right hvar _

theorem step {r n B : ℕ} {P Q : ℤ → ℤ → Prop} (h : Family r n B P)
    (f : Fin r → ℤ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ (B:ℤ))
    (g : ℤ → Fin r → ℤ)
    (hg : ∀ w x, P w x → ∀ j, Q (w + f j) (g x j))
    (hinj : ∀ w x v y, P w x → P v y → ∀ j k, g x j = g y k → x = y ∧ j = k) :
    Family r (n+1) B Q := by
  obtain ⟨X, F, w, x, c, card, inj, good, var⟩ := h
  refine ⟨X × Fin r, inferInstance, fun i => w i.1 + f i.2, fun i => g (x i.1) i.2,
    c + ∑ j, f j, by rw [Fintype.card_prod, card, Fintype.card_fin, pow_succ],
    ?_, fun i => hg _ _ (good i.1) i.2, ?_⟩
  · intro i j e
    obtain ⟨a,b⟩ := hinj _ _ _ _ (good i.1) (good j.1) i.2 j.2 e
    exact Prod.ext (inj a) b
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
  let M := ((r:ℤ)*B)^2
  calc
    _ ≤ ∑ i, (r:ℤ) * (((r:ℤ)*w i-c)^2 + M) := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (one_digit f hf ((r:ℤ)*w i-c))
      apply le_of_eq
      apply sum_congr rfl
      intro j _
      dsimp only
      ring
    _ = (r:ℤ) * ((∑ i, ((r:ℤ)*w i-c)^2) + (Fintype.card X:ℤ)*M) := by
      rw [← mul_sum, sum_add_distrib]
      simp
    _ ≤ (r:ℤ)*((Fintype.card X:ℤ)*n*M + (Fintype.card X:ℤ)*M) :=
      mul_le_mul_of_nonneg_left (by exact add_le_add_left var _) (Int.natCast_nonneg r)
    _ = _ := by unfold M; push_cast; ring
end Spread
