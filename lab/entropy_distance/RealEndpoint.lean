-- SPDX-License-Identifier: Apache-2.0
import Threshold
import Mathlib.Analysis.Real.Sqrt

/-! The infimum of the rational deletion factors and its real counting bound.
    Optimality is relative to Valid, not to the class of hypergraphs. -/
open Finset E1.Cover
namespace E1.Deletion

noncomputable def endpoint (k : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * (q (k - 1) : ℝ)^2)) / (4 * (q k : ℝ))

private theorem root_iff {p a x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    (p*x + a^2)/2 ≤ (p*x)^2 ↔
    (1 + Real.sqrt (1 + 8*a^2))/(4*p) ≤ x := by
  let d := Real.sqrt (1 + 8*a^2)
  have hd : d^2 = 1 + 8*a^2 := Real.sq_sqrt (by positivity)
  have hd1 : 1 ≤ d := by
    have hn : 0 ≤ d := Real.sqrt_nonneg _
    nlinarith [sq_nonneg a]
  rw [div_le_iff₀ (by positivity : 0 < 4*p)]
  change _ ↔ 1 + d ≤ x * (4 * p)
  have ht : 0 < 4*p*x - 1 + d := by linarith only [hd1, mul_pos hp hx]
  constructor
  · intro h
    by_contra! hlt
    linarith only [hd, h, mul_pos (show 0 < d - (4*p*x - 1) by linarith only [hlt]) ht]
  · intro h
    linarith only [hd, mul_nonneg (show 0 ≤ 4*p*x - 1 - d by linarith only [h]) ht.le]

theorem endpoint_mem {k : ℕ} (hk : 3 ≤ k) :
    0 < endpoint k ∧ endpoint k < 1 := by
  have hp : 0 < (q k : ℝ) := by exact_mod_cast q_pos (k := k) (by omega)
  have ha : 0 < (q (k-1) : ℝ) := by exact_mod_cast q_pos (k := k-1) (by omega)
  have hu : (q k : ℝ) < 1 := by
    exact_mod_cast (show q k < 1 by unfold q; exact sub_lt_self _ (by positivity))
  have he : (q (k-1) : ℝ) = 2 * (q k : ℝ) - 1 := by
    have h : (1/2 : ℚ)^(k-1) = 2 * (1/2 : ℚ)^k := by
      calc
        _ = 2 * ((1/2 : ℚ)^(k-1) * (1/2)) := by ring
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
    have hr : q (k-1) = 2 * q k - 1 := by unfold q; rw [h]; ring
    exact_mod_cast hr
  unfold endpoint
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [he] at ha ⊢
  let d := Real.sqrt (1 + 8 * (2 * (q k : ℝ) - 1)^2)
  have hd : d^2 = 1 + 8 * (2 * (q k : ℝ) - 1)^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ d := Real.sqrt_nonneg _
  change 1 + d < _
  by_contra! h
  have h₁ : 0 ≤ d - (4 * (q k : ℝ) - 1) := by linarith only [h]
  have h₂ : 0 ≤ d + (4 * (q k : ℝ) - 1) := by linarith only [ha, hn]
  linarith only [mul_nonneg h₁ h₂, hd, mul_pos ha (sub_pos.mpr hu)]

theorem endpoint_iff {k : ℕ} (hk : 3 ≤ k) {g : ℚ} (hg : 0 < g) (hu : g ≤ 1) :
    Valid k g ↔ endpoint k ≤ (g : ℝ) := by
  have hp : 0 < (q k : ℝ) := by exact_mod_cast q_pos (k := k) (by omega)
  have hx : 0 < (g : ℝ) := by exact_mod_cast hg
  rw [valid_iff_one hk hg hu, endpoint, ← root_iff hp hx]
  norm_cast

/-- Pass the rational deletion estimate to its limit for a k-uniform family. -/
theorem uniform_endpoint {k : ℕ} (hk : 3 ≤ k) {V : Type*} [DecidableEq V]
    (U : Finset V) (F : Finset (Finset V)) (τ t : ℕ)
    (inside : ∀ e ∈ F, e ⊆ U) (uniform : ∀ e ∈ F, e.card = k)
    (low : ∀ s ∈ covers U F, τ ≤ s.card)
    (far : ∀ S ⊆ U, (∀ f ∈ F, Disjoint f S → ∀ a ∈ F, Disjoint a S →
       f ≠ a → Disjoint f a) → t ≤ S.card) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℝ) ≤
      2^U.card * (q k : ℝ)^τ * endpoint k ^ t := by
  let C : ℝ := (U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card
  let B := fun x : ℝ => 2^U.card * (q k : ℝ)^τ * x^t
  change C ≤ B (endpoint k)
  by_contra! bad
  have hc : Continuous B := continuous_const.mul (continuous_id.pow t)
  have ho : IsOpen {x : ℝ | B x < C} := isOpen_lt hc continuous_const
  obtain ⟨ε, he, ball⟩ := Metric.mem_nhds_iff.mp
    (ho.mem_nhds (show endpoint k ∈ {x : ℝ | B x < C} from bad))
  obtain ⟨hl, hu⟩ := endpoint_mem hk
  obtain ⟨g, hg, hm⟩ := exists_rat_btwn (lt_min hu (lt_add_of_pos_right (endpoint k) he))
  obtain ⟨h1, he'⟩ := lt_min_iff.mp hm
  have hball : (g : ℝ) ∈ Metric.ball (endpoint k) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hg)]
    linarith only [he']
  have hpos : 0 < g := by exact_mod_cast hl.trans hg
  have hle : g ≤ 1 := by exact_mod_cast h1.le
  have h := independent (by omega : 0 < k) ((endpoint_iff hk hpos hle).mpr hg.le)
    U F τ t inside (fun e he => (uniform e he).le) low (fun S hs _ h => far S hs h)
  apply (show B (g : ℝ) < C from ball hball).not_ge
  unfold B C
  exact_mod_cast h

theorem triple_endpoint : endpoint 3 = (2 + Real.sqrt 22) / 7 := by
  have hs : (1 : ℝ) + 8 * ((q (3-1) : ℝ))^2 = (Real.sqrt 22 / 2)^2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]
    norm_num [q]
  rw [endpoint, hs, Real.sqrt_sq (by positivity)]
  norm_num [q]
  ring

#print axioms endpoint_mem
#print axioms endpoint_iff
#print axioms uniform_endpoint
#print axioms triple_endpoint

end E1.Deletion
