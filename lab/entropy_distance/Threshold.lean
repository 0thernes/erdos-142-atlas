-- SPDX-License-Identifier: Apache-2.0
import Price
import Deletion

/-! The one-point intersection controls the deletion criterion.
    Optimality below concerns this sufficient criterion for counting. -/

open Finset E1.Cover
namespace E1.Deletion

private theorem half_le_q {s : ℕ} (hs : 0 < s) : 1/2 ≤ q s := by
  have h : (1/2 : ℚ)^s ≤ 1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (show (0 : ℚ) ≤ 1/2 by norm_num) (show (1/2 : ℚ) ≤ 1 by norm_num)
      (show 1 ≤ s from hs)
  unfold q
  linarith only [h]

private theorem prev_q {k : ℕ} (hk : 1 ≤ k) : q (k-1) = 2*q k - 1 := by
  have h : (1/2 : ℚ)^(k-1) = 2 * (1/2 : ℚ)^k := by
    calc
      _ = 2 * ((1/2 : ℚ)^(k-1) * (1/2)) := by ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk]
  unfold q
  rw [h]
  ring

/-- For every x ≤ p the cost polynomial of intersection size s is at
    most that of intersection size one. -/
theorem bottleneck {k s : ℕ} (hs : 0 < s) (hl : s < k)
    {x : ℚ} (hx : x ≤ q k) :
    q s * x + (1/2 : ℚ)^s * q (k-s)^2 ≤ (x + q (k-1)^2)/2 := by
  have htop : q s * q k + (1/2 : ℚ)^s * q (k-s)^2 ≤
      q k ^ 2 - (1/2 : ℚ)^k * q (k-1) / 2 := E1.Price.slack k s hs hl
  have hpow : (1/2 : ℚ)^k = 1 - q k := by unfold q; ring
  have he : q k ^ 2 - (1/2 : ℚ)^k * q (k-1) / 2 = (q k + q (k-1)^2)/2 := by
    rw [hpow, prev_q (show 1 ≤ k by omega)]
    ring
  rw [he] at htop
  have h := mul_nonneg (sub_nonneg.mpr (half_le_q hs)) (sub_nonneg.mpr hx)
  linarith only [htop, h]

/-- The short-edge check and all larger-intersection tests follow from
    this one quadratic. -/
theorem valid_iff_one {k : ℕ} (hk : 3 ≤ k) {g : ℚ} (hg : 0 < g) (hu : g ≤ 1) :
    Valid k g ↔ (q k*g + q (k-1)^2)/2 ≤ (q k*g)^2 := by
  constructor
  · intro h
    have h1 := h.2.2.2 1 (by omega) (by omega)
    rw [show q 1 = (1:ℚ)/2 by norm_num [q], pow_one] at h1
    linarith only [h1]
  · intro h
    have hp : 0 < q k := q_pos (by omega)
    have hq : q k < 1 := by unfold q; exact sub_lt_self _ (by positivity)
    have hx : q k * g ≤ q k := mul_le_of_le_one_right hp.le hu
    have hz : 0 < q k * g := mul_pos hp hg
    refine ⟨hg, hu, ?_, fun s hs hl => (bottleneck hs hl hx).trans h⟩
    by_contra! he
    have hw := mul_lt_mul_of_pos_left (hx.trans_lt hq) hz
    have hf := mul_pos (sub_pos.mpr he) (add_pos (lt_trans hz he) hz)
    linarith only [hw, hf, h]

theorem triple_bracket :
    ¬ Valid 3 (95577/100000) ∧ Valid 3 (47789/50000) ∧
      (47789:ℚ)/50000 < 239/250 := by
  rw [valid_iff_one (by omega) (by norm_num) (by norm_num),
    valid_iff_one (by omega) (by norm_num) (by norm_num)]
  norm_num [q]

/-- An explicit improved rational bound on the number of independent
    sets in a 3-uniform hypergraph. -/
theorem triple_bound {V : Type*} [DecidableEq V]
    (U : Finset V) (F : Finset (Finset V)) (τ t : ℕ)
    (inside : ∀ e ∈ F, e ⊆ U) (uniform : ∀ e ∈ F, e.card = 3)
    (low : ∀ s ∈ covers U F, τ ≤ s.card)
    (far : ∀ S ⊆ U, (∀ f ∈ F, Disjoint f S → ∀ a ∈ F, Disjoint a S →
       f ≠ a → Disjoint f a) → t ≤ S.card) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℚ) ≤
      2^U.card * (7/8)^τ * (47789/50000)^t := by
  have h := independent (by omega) triple_bracket.2.1 U F τ t inside
    (fun e he => (uniform e he).le) low (fun S hs _ h => far S hs h)
  rw [show q 3 = (7:ℚ)/8 by norm_num [q]] at h
  exact h

#print axioms bottleneck
#print axioms valid_iff_one
#print axioms triple_bracket
#print axioms triple_bound

end E1.Deletion
