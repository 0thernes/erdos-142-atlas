import Setup
import Suffix
import MixtureTight
import Layers

/-!
# From monotone profiles to a single random threshold

The compensating high mass depends affinely on the low mass. This lets one
average the same threshold law in both copies of the high branch.
-/

open MeasureTheory
noncomputable section
namespace AffineCap.Tight
set_option maxHeartbeats 900000

private def elem (u : ℝ) (a : Threshold) : ℝ :=
  (1000/1151) * (max (u-a.val) 0 - max (u-1) 0)

private theorem law (F : ℝ → ℝ) (hm : MonotoneOn F (Set.Icc 0 1))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151) :
    ∃ ν : Measure Threshold, IsProbabilityMeasure ν ∧ ∀ u, L F u = ∫ a, elem u a ∂ν := by
  let f := fun t => (1151/1000:ℝ) * F t
  have hf : MonotoneOn f (Set.Icc 0 1) :=
    fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hm hx hy hxy) (by norm_num)
  have hf' : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ∈ Set.Icc (0:ℝ) 1 := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := hb t ht
    unfold f
    constructor <;> linarith
  obtain ⟨ν,hν,h⟩ := AffineCap.Layers.representation f hf hf'
  refine ⟨ν,hν,fun u => ?_⟩
  specialize h u
  unfold f at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold elem L
  rw [integral_const_mul, ← h, min_comm, max_comm u 0]
  ring

private theorem high_estimate (F g : ℝ → ℝ)
    (hm : AntitoneOn g (Set.Icc (-1) 1)) (ht : total F g ≤ 557/1000)
    (u : ℝ) (hu : u ≤ 2) :
    hi F g u ≤ 557/1000 - L F u/4 - (557/1000 - L F 1/4) * max (u-1) 0 / 2 := by
  have hu' : max (u-1) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  have hs := AffineCap.suffix g hm (le_max_right _ _) hu'
  have hn : 0 ≤ 1 - max (u-1) 0/2 := by linarith
  have he : L F 1 = ∫ t in (0:ℝ)..1, F t := by norm_num [L]
  unfold hi
  unfold total at ht
  rw [← he] at ht
  linarith only [hs, mul_le_mul_of_nonneg_left ht hn]

private def pay (u v U V W T : ℝ) : ℝ :=
  (2*557/1000 + max (u-1) 0/2 - 557/2000*(max (u-1) 0 + max (v-1) 0)) +
    (1/4)*U - (1/4)*V - (1/2)*W + ((max (u-1) 0 + max (v-1) 0)/8)*T

private theorem single (b s t : ℝ) (a : Threshold) (hu : b+s*t ≤ 2) :
    pay (b+s*t) (b+s*(-t)) (elem (b+s*t) a) (elem (b+s*(-t)) a)
        (elem (b+s*t-1) a) (elem 1 a) = 2*557/1000 + (1000/1151/4)*score b s a t := by
  unfold pay elem score h r
  rw [max_eq_right (show b+s*t-1-1 ≤ 0 by linarith),
    max_eq_left (show 0 ≤ 1-a.val by linarith only [a.property.2]),
    sub_self (1:ℝ), max_self,
    show b+s*t-a.val = b-a.val+s*t by ring,
    show b+s*(-t)-a.val = b-a.val+(-s)*t by ring,
    show b+s*t-1-a.val = b-1-a.val+s*t by ring,
    show b+s*t-1 = b-1+s*t by ring,
    show b+s*(-t)-1 = b-1+(-s)*t by ring]
  ring

private theorem average (ν : Measure Threshold) [IsProbabilityMeasure ν] (u v : ℝ) :
    (∫ a, pay u v (elem u a) (elem v a) (elem (u-1) a) (elem 1 a) ∂ν) =
    pay u v (∫ a, elem u a ∂ν) (∫ a, elem v a ∂ν)
      (∫ a, elem (u-1) a ∂ν) (∫ a, elem 1 a ∂ν) := by
  have hi (x c : ℝ) : Integrable (fun a => c * elem x a) ν := by
    have hc : Continuous (fun a => c * elem x a) := by unfold elem; fun_prop
    simpa using hc.continuousOn.integrableOn_compact (isCompact_univ (X := Threshold)) (μ := ν)
  let C : ℝ := 2*557/1000 + max (u-1) 0/2 - 557/2000*(max (u-1) 0 + max (v-1) 0)
  have hC : Integrable (fun _ : Threshold => C) ν := integrable_const _
  have h₁ : Integrable (fun a => C + 1/4*elem u a) ν := hC.add (hi u (1/4))
  have h₂ : Integrable (fun a => C + 1/4*elem u a - 1/4*elem v a) ν := h₁.sub (hi v (1/4))
  have h₃ : Integrable (fun a => C + 1/4*elem u a - 1/4*elem v a - 1/2*elem (u-1) a) ν := h₂.sub (hi (u-1) (1/2))
  unfold pay
  change (∫ a, C + 1/4*elem u a - 1/4*elem v a - 1/2*elem (u-1) a +
    ((max (u-1) 0 + max (v-1) 0)/8)*elem 1 a ∂ν) = _
  rw [integral_add h₃ (hi 1 ((max (u-1) 0 + max (v-1) 0)/8)), integral_sub h₂ (hi (u-1) _),
    integral_sub h₁ (hi v _), integral_add hC (hi u _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, C]

theorem paired (F g : ℝ → ℝ) (b s : ℝ) (hs : 0 ≤ s) (hu : b+s ≤ 2)
    (hm : MonotoneOn F (Set.Icc 0 1)) (hg : AntitoneOn g (Set.Icc (-1) 1))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151)
    (ht : total F g ≤ 557/1000) :
    ∃ ν : Measure Threshold, IsProbabilityMeasure ν ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      outLow F b s t + outHigh F g b s t + outHigh F g b s (-t) ≤
        2*557/1000 + (1000/1151/4)*(∫ a : Threshold, score b s a t ∂ν) := by
  obtain ⟨ν,hν,h⟩ := law F hm hb
  refine ⟨ν,hν,fun t ht' => ?_⟩
  have hp : b+s*t ≤ 2 := by linarith only [hu,mul_le_mul_of_nonneg_left ht'.2 hs]
  have hn : b+s*(-t) ≤ 2 := by linarith only [hu,hs,mul_nonneg hs ht'.1]
  have hi : Integrable (fun a : Threshold => score b s a t) ν := by
    have hc : Continuous (fun a : Threshold => score b s a t) := by unfold score r AffineCap.Tight.h; fun_prop
    simpa using hc.continuousOn.integrableOn_compact (isCompact_univ (X := Threshold)) (μ := ν)
  calc
    _ ≤ pay (b+s*t) (b+s*(-t)) (L F (b+s*t)) (L F (b+s*(-t)))
          (L F (b+s*t-1)) (L F 1) := by
      unfold outLow outHigh lo pay
      linarith only [high_estimate F g hg ht _ hp, high_estimate F g hg ht _ hn]
    _ = _ := by
      simp only [h, ← average ν (b+s*t) (b+s*(-t)), single b s t _ hp]
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
      simp

#print axioms paired
end AffineCap.Tight
