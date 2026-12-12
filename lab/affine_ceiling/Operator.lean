import Setup

/-!
# The positive affine operator and its iteration

The two branches have independent endpoint traces. Off their parameter
intervals we set the output to zero. All mass and shape conditions concern
only the two active intervals.
-/

noncomputable section
namespace AffineCap.Tight
open MeasureTheory Iteration

structure Good (x : Profile) : Prop where
  nn : ∀ t, 0 ≤ x t
  bounded : ∃ c : ℝ, ∀ t, x t ≤ c
  left : IntervalIntegrable (low x) volume 0 1
  right : IntervalIntegrable (high x) volume (-1) 1

def weight (x : Profile) := total (low x) (high x)

structure Inside (x : Profile) : Prop where
  good : Good x
  inc : MonotoneOn (low x) (Set.Icc 0 1)
  dec : AntitoneOn (high x) (Set.Icc (-1) 1)
  bound : ∀ t ∈ Set.Icc (0:ℝ) 1, low x t ≤ 1000/1151
  mass : weight x ≤ 557/1000

def leftOut (u : Cut) (x : Profile) (f t : ℝ) : ℝ :=
  lo (low x) f (4*u.β + u.slope*t)

def rightOut (u : Cut) (x : Profile) (t : ℝ) : ℝ :=
  hi (low x) (high x) (4*u.β + u.slope*t)

def applyCut (u : Cut) (x : Profile) (f : ℝ) : Profile := fun w =>
  if w ∈ Set.Icc (0:ℝ) (1/4) then leftOut u x f (4*w)
  else if w ∈ Set.Icc (2:ℝ) 4 then rightOut u x (w-3) else 0

theorem left_eq (u : Cut) (x : Profile) (f : ℝ) :
    Set.EqOn (low (applyCut u x f)) (leftOut u x f) (Set.Icc 0 1) := by
  intro t ht
  have hm : t/4 ∈ Set.Icc (0:ℝ) (1/4) :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  unfold low applyCut
  rw [ite_eq_left hm, show 4*(t/4) = t by ring]

theorem right_eq (u : Cut) (x : Profile) (f : ℝ) :
    Set.EqOn (high (applyCut u x f)) (rightOut u x) (Set.Icc (-1) 1) := by
  intro t ht
  have hl : t+3 ∉ Set.Icc (0:ℝ) (1/4) := fun h => by linarith only [ht.1,h.2]
  have hh : t+3 ∈ Set.Icc (2:ℝ) 4 :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  unfold high applyCut
  rw [ite_eq_right hl, ite_eq_left hh, add_sub_cancel_right]

private theorem arg_hi (u : Cut) {t : ℝ} (ht : t ≤ 1) :
    4*u.β + u.slope*t ≤ 2 := by
  linarith only [mul_le_mul_of_nonneg_left ht u.slope_nonneg, u.end_le]

private def clip (v : ℝ) := min (max v 0) 1

private theorem clip_in (v : ℝ) : clip v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem tail_in {v : ℝ} (hv : v ≤ 2) : -1+max (v-1) 0 ∈ Set.Icc (-1:ℝ) 1 := by
  have hu : max (v-1) 0 ≤ 1 := max_le (by linarith) zero_le_one
  constructor <;> linarith only [hu, le_max_right (v-1) 0]

theorem Good.scaled {x : Profile} (hx : Good x) {c : ℝ} (hc : 0 ≤ c) : Good (scale c x) := by
  obtain ⟨M,hM⟩ := hx.bounded
  exact ⟨fun t => mul_nonneg hc (hx.nn t),
    ⟨c*M, fun t => mul_le_mul_of_nonneg_left (hM t) hc⟩,
    hx.left.const_mul c, hx.right.const_mul c⟩

theorem weight_scaled (x : Profile) (c : ℝ) : weight (scale c x) = c * weight x := by
  unfold weight total low high scale
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem good_const {c : ℝ} (hc : 0 ≤ c) : Good (fun _ => c) :=
  ⟨fun _ => hc, ⟨c,fun _ => le_rfl⟩,
    intervalIntegrable_const, intervalIntegrable_const⟩

theorem inside_start : Inside (fun _ => 1/2) := by
  refine ⟨good_const (by norm_num),fun _ _ _ _ _ => le_rfl,fun _ _ _ _ _ => le_rfl,?_,?_⟩
  · intro t _
    norm_num [low]
  · norm_num [weight, total, low, high, intervalIntegral.integral_const, smul_eq_mul]

theorem weight_nonneg {x : Profile} (hx : Good x) : 0 ≤ weight x :=
  div_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => hx.nn (t/4)))
    (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => hx.nn (t+3))))
    (by norm_num)

theorem weight_mono {x y : Profile} (hx : Good x) (hy : Good y) (hxy : x ≤ y) :
    weight x ≤ weight y := by
  unfold weight total
  exact div_le_div_of_nonneg_right (add_le_add
    (intervalIntegral.integral_mono (by norm_num) hx.left hy.left (fun t => hxy (t/4)))
    (intervalIntegral.integral_mono (by norm_num) hx.right hy.right (fun t => hxy (t+3))))
    (by norm_num)

private theorem part {F : ℝ → ℝ} {a b c d : ℝ}
    (h : IntervalIntegrable F volume a b) (h₁ : a ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ b) :
    IntervalIntegrable F volume c d := by
  apply h.mono_set
  rw [Set.uIcc_of_le h₂, Set.uIcc_of_le (h₁.trans (h₂.trans h₃))]
  exact Set.Icc_subset_Icc h₁ h₃

private theorem sub_mono {F G : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1)
    (hG : IntervalIntegrable G volume 0 1) (h : F ≤ G) {u v : ℝ} (huv : u ≤ v) :
    L F v - L F u ≤ L G v - L G u := by
  have ha := (clip_in u).1
  have hb := (clip_in v).2
  have hv : clip u ≤ clip v := min_le_min (max_le_max huv le_rfl) le_rfl
  have hl (t : ℝ) (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) :
      IntervalIntegrable f volume 0 (clip t) :=
    part hf le_rfl (clip_in t).1 (clip_in t).2
  simp only [clip] at hl
  unfold L
  rw [intervalIntegral.integral_interval_sub_left (hl v F hF) (hl u F hF),
    intervalIntegral.integral_interval_sub_left (hl v G hG) (hl u G hG)]
  exact intervalIntegral.integral_mono hv (part hF ha hv hb) (part hG ha hv hb) h

theorem apply_mono (u : Cut) {x y : Profile} {f g : ℝ}
    (hx : Good x) (hy : Good y) (hxy : x ≤ y) (hfg : f ≤ g) :
    applyCut u x f ≤ applyCut u y g := by
  intro w
  have hl : low x ≤ low y := fun t => hxy (t/4)
  unfold applyCut
  split
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (sub_mono hx.left hy.left hl (sub_le_self _ zero_le_one))
      (mul_le_mul_of_nonneg_right hfg (le_max_right _ _))
  · split
    · rename_i hw
      have hv := arg_hi u (show w-3 ≤ 1 by linarith only [hw.2])
      have ht := tail_in hv
      have hsub : L (low x) 1 - L (low x) (4*u.β+u.slope*(w-3)) ≤
          L (low y) 1 - L (low y) (4*u.β+u.slope*(w-3)) := by
        by_cases h : 4*u.β+u.slope*(w-3) ≤ 1
        · exact sub_mono hx.left hy.left hl h
        · have he : min (max (4*u.β+u.slope*(w-3)) 0) 1 = 1 :=
            min_eq_right ((le_of_not_ge h).trans (le_max_left _ _))
          simp [L,he]
      exact div_le_div_of_nonneg_right (add_le_add hsub
        (intervalIntegral.integral_mono ht.2 (part hx.right ht.1 ht.2 le_rfl)
          (part hy.right ht.1 ht.2 le_rfl) (fun t => hxy (t+3)))) (by norm_num)
    · exact le_rfl

theorem apply_scaled (u : Cut) (x : Profile) (c : ℝ) :
    applyCut u (scale c x) c = scale c (applyCut u x 1) := by
  funext w
  simp only [applyCut, scale]
  split
  · unfold leftOut lo L low scale
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  · split
    · unfold rightOut hi L low high scale
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    · simp

theorem apply_nonneg (u : Cut) {x : Profile} {f : ℝ} (hx : Good x) (hf : 0 ≤ f) :
    ∀ w, 0 ≤ applyCut u x f w := by
  have h := apply_mono u (good_const le_rfl) hx hx.nn hf
  intro w
  simpa [applyCut,leftOut,rightOut,lo,hi,L,low,high] using h w

private theorem continuous_L {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1) :
    Continuous (L F) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hF Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at h
  exact h.comp_continuous (show Continuous clip by unfold clip; fun_prop) clip_in

theorem left_cont (u : Cut) {x : Profile} (hx : Good x) (f : ℝ) :
    Continuous (leftOut u x f) := by
  have h := continuous_L hx.left
  unfold leftOut lo
  fun_prop

theorem right_cont (u : Cut) {x : Profile} (hx : Good x) :
    ContinuousOn (rightOut u x) (Set.Icc (-1) 1) := by
  have hh := intervalIntegral.continuousOn_primitive_interval' hx.right Set.right_mem_uIcc
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hh
  let l := fun t : ℝ => -1 + max (4*u.β + u.slope*t - 1) 0
  have hl : Set.MapsTo l (Set.Icc (-1) 1) (Set.Icc (-1) 1) :=
    fun _ ht => tail_in (arg_hi u ht.2)
  have hs : ContinuousOn (fun t => ∫ v in l t..1, high x v) (Set.Icc (-1) 1) := by
    apply (hh.comp (show Continuous l by unfold l; fun_prop).continuousOn hl).neg.congr
    intro t _
    exact intervalIntegral.integral_symm _ _
  have hc : Continuous (fun t : ℝ => L (low x) (4*u.β + u.slope*t)) :=
    (continuous_L hx.left).comp (by fun_prop : Continuous (fun t : ℝ => 4*u.β + u.slope*t))
  exact ((continuousOn_const.sub hc.continuousOn).add hs).div_const _

theorem apply_good (u : Cut) {x : Profile} {f : ℝ} (hx : Good x) (hf : 0 ≤ f) :
    Good (applyCut u x f) := by
  have hL := (left_cont u hx f).continuousOn (s := Set.Icc 0 1)
  have hR := right_cont u hx
  obtain ⟨a,ha⟩ := isCompact_Icc.bddAbove_image hL
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image hR
  refine ⟨apply_nonneg u hx hf,⟨max a (max b 0),?_⟩,?_,?_⟩
  · intro w
    unfold applyCut
    split
    · rename_i hw
      have hw' : 4*w ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
      exact le_trans (ha ⟨_,hw',rfl⟩) (le_max_left _ _)
    · split
      · rename_i hw
        have hw' : w-3 ∈ Set.Icc (-1:ℝ) 1 :=
          ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
        exact le_trans (hb ⟨_,hw',rfl⟩) ((le_max_left _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans (le_max_right _ _)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hL.congr (left_eq _ _ _)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact hR.congr (right_eq _ _ _)

theorem output_weight (u : Cut) (x : Profile) :
    weight (applyCut u x 1) =
      total (outLow (low x) (4*u.β) u.slope) (outHigh (low x) (high x) (4*u.β) u.slope) := by
  have hL := left_eq u x 1
  have hR := right_eq u x 1
  rw [← Set.uIcc_of_le zero_le_one] at hL
  rw [← Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hR
  unfold weight total
  rw [intervalIntegral.integral_congr hL, intervalIntegral.integral_congr hR]
  rfl

theorem inside_apply (hs : ShapeBound) (ht : TotalBound) (u : Cut)
    {x : Profile} (hx : Inside x) :
    Inside (scale (1151/2000:ℝ)⁻¹ (applyCut u x 1)) := by
  have hu : 4*u.β + u.slope ≤ 2 := by linarith only [u.end_le]
  have hb : 0 ≤ 4*u.β := mul_nonneg (by norm_num) u.β_nonneg
  have hF : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ low x t ∧ low x t ≤ 1000/1151 :=
    fun t h => ⟨hx.good.nn _, hx.bound t h⟩
  have hg : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ high x t := fun _ _ => hx.good.nn _
  obtain ⟨inc,dec,bnd⟩ :=
    hs _ _ _ _ hb u.slope_nonneg hu hx.inc hx.dec hF hg
  have mass := ht _ _ _ _ hb u.slope_nonneg hu hx.inc hx.dec hF hg hx.mass
  rw [← output_weight] at mass
  have hc : 0 ≤ (1151/2000:ℝ)⁻¹ := by norm_num
  refine ⟨(apply_good u hx.good (by norm_num : (0:ℝ) ≤ 1)).scaled hc, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    apply mul_le_mul_of_nonneg_left _ hc
    change low (applyCut u x 1) i ≤ low (applyCut u x 1) j
    rw [left_eq u x 1 hi, left_eq u x 1 hj]
    exact inc hi hj hij
  · intro i hi j hj hij
    apply mul_le_mul_of_nonneg_left _ hc
    change high (applyCut u x 1) j ≤ high (applyCut u x 1) i
    rw [right_eq u x 1 hj, right_eq u x 1 hi]
    exact dec hi hj hij
  · intro t h
    change (1151/2000:ℝ)⁻¹ * low (applyCut u x 1) t ≤ _
    rw [left_eq u x 1 h]
    exact (mul_le_mul_of_nonneg_left (bnd t h) hc).trans (by norm_num)
  · rw [weight_scaled]
    exact (mul_le_mul_of_nonneg_left mass hc).trans (by norm_num)

/-- Concrete realization of the iteration hypotheses for the two affine branches. -/
def concrete (hs : ShapeBound) (ht : TotalBound) : System tight where
  good := Good
  K := Inside
  mass := weight
  step := applyCut
  bounded := fun _ hx => hx.bounded
  start := inside_start
  low := by
    intro b hb w hw hw'
    have h := hb.bound (4*w) ⟨by linarith only [hw],by linarith only [hw']⟩
    unfold low at h
    rw [show 4*w/4 = w by ring] at h
    exact h
  mass_nn := fun _ hx => weight_nonneg hx
  mass_dom := by
    intro x y t hx hy h0 hxy
    apply (weight_mono hx (hy.good.scaled h0.le) hxy).trans
    rw [weight_scaled]
    exact mul_le_mul_of_nonneg_left hy.mass h0.le
  good_step := fun u _ _ hx hf => apply_good u hx hf
  mono := fun u _ _ _ _ hx hy _ ht hxy hf => apply_mono u hx (hy.good.scaled ht.le) hxy hf
  homogeneous := fun u x c _ _ => apply_scaled u x c
  invariant := by
    intro u x hx
    refine ⟨_,inside_apply hs ht u hx,?_⟩
    funext w
    unfold scale
    norm_num [tight, ← mul_assoc]

#print axioms apply_mono
#print axioms apply_scaled
#print axioms apply_good
#print axioms inside_apply
#print axioms concrete

end AffineCap.Tight
