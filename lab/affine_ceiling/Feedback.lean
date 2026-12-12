import Mass
import Operator

/-!
# A uniform ceiling for positive main subsolutions

The unknown main profile is initially bounded by a possibly large
multiple of an invariant profile. Strict inequality of the trial rate
over the certified ceiling makes this multiplier shrink until one is
enough. A side computation may then choose a new cut at every step.
-/

noncomputable section
namespace AffineCap.Tight
open Iteration Filter Topology

def nextCut (ρ : ℝ) (u : Cut) (x : Profile) := scale ρ⁻¹ (applyCut u x 1)

def follow (ρ : ℝ) (x : Profile) (l : List Cut) :=
  l.foldl (fun y u => nextCut ρ u y) x

private theorem scale_le {x : Profile} (hx : Good x) {a b : ℝ} (hab : a ≤ b) :
    scale a x ≤ scale b x := fun w => mul_le_mul_of_nonneg_right hab (hx.nn w)

theorem next_good {ρ : ℝ} {x : Profile} (hr : 0 < ρ) (hx : Good x) (u : Cut) :
    Good (nextCut ρ u x) :=
  (apply_good u hx (by norm_num : (0:ℝ) ≤ 1)).scaled (by positivity)

private theorem contract {ρ c : ℝ} {x y : Profile} (hr : 0 < ρ)
    (hc : 1 ≤ c) (hx : Good x) (hy : Inside y) (h : x ≤ scale c y) (u : Cut) :
    ∃ y', Inside y' ∧ nextCut ρ u x ≤ scale (c*(1151/2000/ρ)) y' := by
  have hstep := apply_mono u hx (hy.good.scaled (zero_le_one.trans hc)) h hc
  rw [apply_scaled] at hstep
  refine ⟨_,inside_apply shape_bound total_bound u hy,?_⟩
  intro w
  have hw := mul_le_mul_of_nonneg_left (hstep w) (inv_nonneg.mpr hr.le)
  apply hw.trans_eq
  unfold scale
  ring

private theorem main_power {ρ : ℝ} {x : Profile} (hr : 1151/2000 < ρ)
    (hx : Good x) (u : Cut) (h : x ≤ nextCut ρ u x) {c : ℝ}
    (hc : ∀ w, x w ≤ c*(1/2)) (n : ℕ) :
    ∃ y, Inside y ∧ x ≤ scale (max 1 (c*(1151/2000/ρ)^n)) y := by
  have hρ : 0 < ρ := lt_trans (by norm_num) hr
  have ht : 1151/2000/ρ ≤ 1 := (div_le_one hρ).mpr hr.le
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    refine ⟨_,inside_start,fun w => (hc w).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num)
  | succ n ih =>
    obtain ⟨y,hy,hxy⟩ := ih
    obtain ⟨y',hy',hle⟩ := contract hρ (le_max_left _ _) hx hy hxy u
    refine ⟨y',hy',h.trans (hle.trans (scale_le hy'.good ?_))⟩
    rw [pow_succ, ← mul_assoc]
    rcases le_total 1 (c*(1151/2000/ρ)^n) with ha|ha
    · rw [max_eq_right ha]
      exact le_max_right _ _
    · rw [max_eq_left ha, one_mul]
      exact ht.trans (le_max_left _ _)

theorem main_majorant {ρ : ℝ} {x : Profile} (hr : 1151/2000 < ρ)
    (hx : Good x) (main : Cut) (h : x ≤ nextCut ρ main x) :
    ∃ y, Inside y ∧ x ≤ y := by
  obtain ⟨M,hM⟩ := hx.bounded
  have hc : ∀ w, x w ≤ (2*M)*(1/2) := fun w => by linarith only [hM w]
  have hρ : 0 < ρ := lt_trans (by norm_num) hr
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 1151/2000/ρ) ((div_lt_one hρ).mpr hr)
  have hlim := ht.const_mul (2*M)
  rw [mul_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨y,hy,hle⟩ := main_power hr hx main h hc n
  change 2*M*(1151/2000/ρ)^n < 1 at hn
  rw [max_eq_left hn.le] at hle
  exact ⟨y,hy,fun w => by simpa only [scale,one_mul] using hle w⟩

theorem follow_majorant {ρ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : ∃ y, Inside y ∧ x ≤ y) (l : List Cut) :
    Good (follow ρ x l) ∧ ∃ y, Inside y ∧ follow ρ x l ≤ y := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  induction l generalizing x with
  | nil => exact ⟨hx,hd⟩
  | cons u l ih =>
    obtain ⟨y,hy,hxy⟩ := hd
    have hs : x ≤ scale 1 y := fun w => by simpa only [scale,one_mul] using hxy w
    obtain ⟨z,hz,hz'⟩ := contract hρ le_rfl hx hy hs u
    have hr' : 1*(1151/2000/ρ) ≤ 1 := by rw [one_mul]; exact (div_le_one hρ).mpr hr
    refine ih (next_good hρ hx u) ⟨z,hz,?_⟩
    have hle := hz'.trans (scale_le hz.good hr')
    exact fun w => by simpa only [scale,one_mul] using hle w

def terminalCap : ℝ := 557/1000 + ((1000/1151)*area)/(1151/2000)

theorem terminal_gap : terminalCap < 1151/2000 := by norm_num [terminalCap,area]

/-- The common upper bound survives taking suprema over cuts and depths. -/
theorem terminal_uniform {ρ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : ∃ y, Inside y ∧ x ≤ y) (l : List Cut) (u : Cut)
    {z : ℝ} (hz : Allowed (follow ρ x l) z) :
    weight (nextCut ρ u (follow ρ x l)) + z/ρ ≤ terminalCap := by
  obtain ⟨hg,y,hy,hxy⟩ := follow_majorant hr hx hd l
  obtain ⟨hg',y',hy',hxy'⟩ := follow_majorant hr hg ⟨y,hy,hxy⟩ [u]
  have hw : weight (nextCut ρ u (follow ρ x l)) ≤ 557/1000 :=
    (weight_mono hg' hy'.good hxy').trans hy'.mass
  have hz' : z ≤ 1000/1151 * area := by
    apply hz.2 _ (by norm_num)
    intro t h0 h1
    have hb := hy.bound (4*t) ⟨by linarith only [h0], by linarith only [h1]⟩
    unfold low at hb
    rw [show 4*t/4 = t by ring] at hb
    exact (hxy t).trans hb
  exact add_le_add hw (div_le_div₀ (by norm_num [area]) hz' (by norm_num) hr)

theorem terminal_strict {ρ : ℝ} {x : Profile} (hr : 1151/2000 ≤ ρ)
    (hx : Good x) (hd : ∃ y, Inside y ∧ x ≤ y) (l : List Cut) (u : Cut)
    {z : ℝ} (hz : Allowed (follow ρ x l) z) :
    weight (nextCut ρ u (follow ρ x l)) + z/ρ < ρ :=
  lt_of_le_of_lt (terminal_uniform hr hx hd l u hz) (terminal_gap.trans_le hr)

theorem feedback_strict {ρ : ℝ} {x : Profile} (hr : 1151/2000 < ρ)
    (hx : Good x) (main : Cut) (h : x ≤ nextCut ρ main x)
    (l : List Cut) (u : Cut) {z : ℝ} (hz : Allowed (follow ρ x l) z) :
    weight (nextCut ρ u (follow ρ x l)) + z/ρ < ρ :=
  terminal_strict hr.le hx (main_majorant hr hx main h) l u hz

theorem zero_uniform {ρ : ℝ} (hr : 1151/2000 ≤ ρ) (l : List Cut) (u : Cut)
    {z : ℝ} (hz : Allowed (follow ρ (fun _ => 0) l) z) :
    weight (nextCut ρ u (follow ρ (fun _ => 0) l)) + z/ρ ≤ terminalCap := by
  have hg : Good (fun _ => 0) :=
    ⟨fun _ => le_rfl,⟨0,fun _ => le_rfl⟩,intervalIntegrable_const,intervalIntegrable_const⟩
  exact terminal_uniform hr hg ⟨_,inside_start,fun _ => by norm_num⟩ l u hz

#print axioms main_majorant
#print axioms follow_majorant
#print axioms terminal_gap
#print axioms terminal_uniform
#print axioms terminal_strict
#print axioms feedback_strict
#print axioms zero_uniform

end AffineCap.Tight
