-- SPDX-License-Identifier: Apache-2.0
import Deletion
import Price
import CycleWitness
import CycleCount
import CycleCover
import Triangle

open Finset E1.Cover
namespace E1.Deletion

def factor (k : ℕ) : ℚ := E1.Price.x k / q k

theorem factor_spec {k : ℕ} (hk : 3 ≤ k) :
    0 < factor k ∧ factor k < 1 ∧ Valid k (factor k) := by
  obtain ⟨hp,hl,hs,hf⟩ := E1.Price.good k hk
  have hq : 0 < q k := q_pos (by omega)
  have he : q k * factor k = E1.Price.x k := mul_div_cancel₀ _ hq.ne'
  have pos : 0 < factor k := div_pos hp hq
  have lt : factor k < 1 := (div_lt_iff₀ hq).mpr (by rw [one_mul]; exact hl)
  refine ⟨pos,lt,pos,lt.le,?_,?_⟩
  · rw [he]
    exact hs
  · rw [he]
    exact hf

theorem factor_three : factor 3 = 239/250 := by
  norm_num [factor, E1.Price.x_three, q]

/-- The two natural numbers are lower bounds for the cover number and
    vertex deletion distance to a matching of the original uniform family. -/
theorem uniform_bound {V : Type*} [DecidableEq V] {k : ℕ} (hk : 3 ≤ k)
    (U : Finset V) (F : Finset (Finset V)) (τ t : ℕ)
    (inside : ∀ e ∈ F, e ⊆ U) (uniform : ∀ e ∈ F, e.card = k)
    (low : ∀ s ∈ covers U F, τ ≤ s.card)
    (far : ∀ S ⊆ U, (∀ f ∈ F, Disjoint f S → ∀ a ∈ F, Disjoint a S →
       f ≠ a → Disjoint f a) → t ≤ S.card) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℚ) ≤
      2^U.card * q k^τ * factor k^t :=
  independent (by omega) (factor_spec hk).2.2 U F τ t inside
    (fun e he => (uniform e he).le) low (fun S hs _ h => far S hs h)

/-- The exact shortfall of the proposed packing factor on the five-cycle
    family, expressed in terms of u = 2^(-k). -/
theorem cycle_gap (u : ℚ) (hu : 0 < u) (hl : u < 1/2) :
    ((1-u)^2 + (1-2*u)^3)/2 - (1-u)^3 * (1-u*(1-2*u)/(2*(1-u)^2))^2 =
      u^2*(1-2*u)/(4*(1-u)) ∧ 0 < u^2*(1-2*u)/(4*(1-u)) := by
  have hp : 0 < 1 - u := by linarith
  have ha : 0 < 1 - 2*u := by linarith
  constructor
  · field_simp
    ring
  · positivity

/-- Strict failure for the five-window block incidence pattern in every rank. -/
theorem strict_cycle (k : ℕ) (hk : 3 ≤ k) :
    (q k)^3 * (1-(1/2 : ℚ)^k * (1-2*(1/2 : ℚ)^k) / (2*(q k)^2))^2 <
      ((E1.CycleCount.independent k).card : ℚ) / Fintype.card (E1.CycleCount.Choice k) := by
  have hl : (1/2 : ℚ)^k < 1/2 := by
    calc
      _ ≤ (1/2 : ℚ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ < _ := by norm_num
  obtain ⟨he,hp⟩ := cycle_gap _ (by positivity) hl
  rw [E1.CycleCount.avoidance k hk]
  unfold q
  exact sub_pos.mp (he.symm ▸ hp : 0 < ((1-(1/2 : ℚ)^k)^2 +
    (1-2*(1/2 : ℚ)^k)^3)/2 - (1-(1/2 : ℚ)^k)^3 *
    (1-(1/2 : ℚ)^k*(1-2*(1/2 : ℚ)^k)/(2*(1-(1/2 : ℚ)^k)^2))^2)

#print axioms strict_cycle
#print axioms factor_spec
#print axioms factor_three
#print axioms uniform_bound
#print axioms cycle_gap
end E1.Deletion
