import Contraction
import Feedback
import Notch

/-!
# An all-depth ceiling at and above the endpoint

All inside-class, score, notch, and operator obligations are discharged.
The one-sided error comparison handles equality of the trial rate with
the proposed ceiling, where rescaling by a strictly smaller ratio cannot
be used. The sequence of dominating profiles need not converge.
-/

noncomputable section
namespace AffineCap.Tight
open Iteration Filter Topology MeasureTheory
set_option maxHeartbeats 800000

def affine : System tight := concrete shape_bound total_bound

theorem all_dimensions {σ : Type*} [Finite σ] {seed : σ → ℕ × Node}
    (hv : ∀ i, Valid affine (seed i).2) :
    ∃ C : ℝ, 0 < C ∧ ∀ e x, Built affine seed e x →
      0 ≤ Mass affine x ∧ Mass affine x ≤ C * (1151/2000)^e :=
  uniform_mass hv

theorem all_rates {σ : Type*} [Finite σ] {seed : σ → ℕ × Node}
    (hv : ∀ i, Valid affine (seed i).2)
    (d : ℕ → ℕ) (x : ℕ → Node) (hd : Tendsto d atTop atTop)
    (hx : ∀ i, Built affine seed (d i) (x i)) :
    limsup (fun i => Mass affine (x i) ^ ((d i : ℝ)⁻¹)) atTop ≤ 1151/2000 :=
  rate_ceiling hv d x hd hx

private def κ : ℝ := (9/16)/(1151/2000)
private def Near (x : Profile) (δ : ℝ) := ∃ y, Inside y ∧ x ≤ y + scale δ B

private theorem advance_near {ρ δ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : 0 ≤ δ) (ha : Near x δ) (u : Cut) :
    Near (nextCut ρ u x) (κ*δ) := by
  obtain ⟨y,hy,hle⟩ := ha
  refine ⟨_,inside_apply shape_bound total_bound u hy,?_⟩
  apply le_trans _ (contract u hx hy.good hd hle)
  intro w
  have hv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1151/2000) hr
  rw [one_div, one_div] at hv
  exact mul_le_mul_of_nonneg_right hv (apply_nonneg u hx (by norm_num) w)

private theorem near_main {ρ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (u : Cut) (hm : x ≤ nextCut ρ u x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, Near x (κ^n * D) := by
  obtain ⟨D,hD⟩ := hx.bounded
  have hd : 0 ≤ D := (hx.nn 0).trans (hD 0)
  have hk : 0 ≤ κ := by norm_num [κ]
  refine ⟨D,hd,fun n => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    refine ⟨_,inside_start,fun w => ?_⟩
    change x w ≤ 1/2 + D * B w
    linarith only [hD w, mul_le_mul_of_nonneg_left (one_le_B w) hd]
  | succ n ih =>
    obtain ⟨y,hy,hxy⟩ := advance_near hr hx (mul_nonneg (pow_nonneg hk n) hd) ih u
    rw [pow_succ', mul_assoc]
    exact ⟨y,hy,hm.trans hxy⟩

private theorem near_next {ρ δ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : 0 ≤ δ) (ha : Near x δ) (u : Cut) :
    Near (nextCut ρ u x) δ := by
  obtain ⟨y,hy,hxy⟩ := advance_near hr hx hd ha u
  refine ⟨y,hy,fun w => (hxy w).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hd (by norm_num [κ])) (zero_le_one.trans (one_le_B w)))

private theorem near_follow {ρ δ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : 0 ≤ δ) (ha : Near x δ) (l : List Cut) :
    Good (follow ρ x l) ∧ Near (follow ρ x l) δ := by
  induction l generalizing x with
  | nil => exact ⟨hx,ha⟩
  | cons u l ih =>
    exact ih (next_good (lt_of_lt_of_le (by norm_num) hr) hx u) (near_next hr hx hd ha u)

private theorem near_score {ρ δ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : 0 ≤ δ) (ha : Near x δ) (l : List Cut) (u : Cut)
    {z : ℝ} (hz : Allowed (follow ρ x l) z) :
    weight (nextCut ρ u (follow ρ x l)) + z/ρ ≤ terminalCap + δ*3 := by
  obtain ⟨hg,hf⟩ := near_follow hr hx hd ha l
  obtain ⟨y,hy,hxy⟩ := near_next hr hg hd hf u
  have hρ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1151/2000) hr
  have hw := weight_offset (next_good hρ hg u) hy.good hd hxy
  obtain ⟨v,hv,hv'⟩ := hf
  have hz' := hz.2 (1000/1151 + δ) (by positivity) (by
    intro w h0 h1
    have h := hv.bound (4*w) ⟨by linarith, by linarith⟩
    unfold low at h
    rw [show 4*w/4 = w by ring] at h
    apply (hv' w).trans
    change v w + δ * B w ≤ _
    rw [B_low w (by linarith), mul_one]
    exact add_le_add h le_rfl)
  have hz'' := div_le_div_of_nonneg_left hz.1 (by norm_num : (0:ℝ) < 1151/2000) hr
  unfold terminalCap area
  unfold area at hz'
  linarith only [hw,hy.mass,hz',hz'',hd]

/-- Includes the endpoint. This comparison allows a new cut at every stage. -/
theorem feedback_bound {ρ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (main : Cut) (hm : x ≤ nextCut ρ main x)
    (l : List Cut) (u : Cut) {z : ℝ} (hz : Allowed (follow ρ x l) z) :
    weight (nextCut ρ u (follow ρ x l)) + z/ρ ≤ terminalCap := by
  obtain ⟨D,hD,h⟩ := near_main hr hx main hm
  have hk : 0 ≤ κ := by norm_num [κ]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hk (by norm_num [κ])
  have ht' := (((ht.mul_const D).mul_const 3).const_add terminalCap)
  rw [zero_mul,zero_mul,add_zero] at ht'
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht'
    (Eventually.of_forall (fun n => near_score hr hx
      (mul_nonneg (pow_nonneg hk n) hD) (h n) l u hz))

theorem Good.notched {x : Profile} (hx : Good x) {β t : ℝ} (hc : Terminal β t) :
    Allowed x (notch β t x) := by
  apply notch_allowed β t x hc _ (fun w _ _ => hx.nn w)
  have hi := hx.left.comp_mul_left (c := 4)
  have he : (fun w => low x (4*w)) = x := by
    funext w
    unfold low
    rw [show 4*w/4 = w by ring]
  rwa [he,zero_div] at hi

/-- The actual double integral in the active-apex schedule is included. -/
theorem notch_ceiling {ρ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (main : Cut) (hm : x ≤ nextCut ρ main x)
    (l : List Cut) (u : Cut) (hc : Terminal u.β (u.slope/4)) :
    weight (nextCut ρ u (follow ρ x l)) +
      notch u.β (u.slope/4) (follow ρ x l)/ρ ≤ terminalCap ∧ terminalCap < ρ := by
  have hg : Good (follow ρ x l) := by
    clear hm
    induction l generalizing x with
    | nil => exact hx
    | cons v l ih => exact ih (next_good (lt_of_lt_of_le (by norm_num) hr) hx v)
  exact ⟨feedback_bound hr hx main hm l u (hg.notched hc),terminal_gap.trans_le hr⟩

#print axioms all_dimensions
#print axioms all_rates
#print axioms feedback_bound
#print axioms Good.notched
#print axioms notch_ceiling
end AffineCap.Tight
