import Curvature
import Cuts
import Envelopes

/-! Combining one-ray estimates with the finite cut bound. -/
namespace Sampling

open Cuts RampCriterion DyadicCurvature
variable {f : Nat → Nat}

theorem doubling_of_cuts (h : AllCuts f) : FullDoubling f := by
  intro a b hab
  obtain ⟨N, hN⟩ := h (2*b-1) (by omega)
  refine ⟨N, ?_⟩
  intro n hn
  have t := hN n n (by omega)
  rw [show 2*b-1+1 = 2*b by omega, Nat.mul_add, Nat.mul_assoc] at t
  rw [Nat.two_mul n]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show a ≤ 2*b-1 by omega)) (by omega)

theorem growth_of_doubling (hp : ∀ n, 0 < n → 0 < f n)
    (h : FullDoubling f) : Growth f := by
  intro p q _ _ hq
  obtain ⟨N,hN⟩ := h (2*p+1) (2*q) (by omega)
  refine ⟨N, ?_⟩
  intro j hj
  have t := hN (2^j) (Nat.le_trans hj (Nat.le_of_lt Nat.lt_two_pow_self))
  have pos := hp (2^j) (Nat.pow_pos (by decide))
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc] at t
  unfold F
  rw [Nat.pow_succ, Nat.mul_comm (2^j)]
  omega

theorem dyadic_iff_cuts (hz : f 0 = 0) (hp : ∀ n, 0 < n → 0 < f n)
    (hm : Mono f) (hs : Sub f) : Growth f ↔ AllCuts f :=
  ⟨allCuts_of_growth hz hm hs, fun h => growth_of_doubling hp (doubling_of_cuts h)⟩

theorem curvature_iff_cuts (hz : f 0 = 0) (hp : ∀ n, 0 < n → 0 < f n)
    (hm : Mono f) (hs : Sub f) (hb : SampleBlocks f) : Curvature f ↔ AllCuts f :=
  (DyadicCurvature.criterion (f := f) (fun _ => hp _ (Nat.pow_pos (by decide)))
    (step hs) hb).trans (dyadic_iff_cuts hz hp hm hs)

theorem curvature_iff_doubling (hz : f 0 = 0) (hp : ∀ n, 0 < n → 0 < f n)
    (hm : Mono f) (hs : Sub f) (hb : SampleBlocks f) : Curvature f ↔ FullDoubling f :=
  ⟨fun h => doubling_of_cuts ((curvature_iff_cuts hz hp hm hs hb).mp h),
    fun h => curvature_of_fullGrowth (step hs) (growth_of_doubling hp h)⟩

theorem mixed_iff (hz : f 0 = 0) (hp : ∀ n, 0 < n → 0 < f n)
    (hm : Mono f) (hs : Sub f) (hb : SampleBlocks f)
    (w U : Nat → Nat) (hw : ∀ j, 0 < w j) (hlo : ∀ j, w j ≤ F f j)
    (hhi : ∀ j, F f j ≤ U j) :
    Envelopes.Mixed w U ↔ AllCuts f ∧ Envelopes.RatioOne w U := by
  have eqv := dyadic_iff_cuts hz hp hm hs
  have e := Envelopes.mixed_iff_ratio (F f) w U hw hlo hhi (step hs)
  constructor
  · intro h
    have hc : Curvature f := by
      intro p q hq hqp
      obtain ⟨J,hJ⟩ := h p q hq hqp
      exact ⟨J, fun j hj => Nat.le_trans (Nat.mul_le_mul_left q
        (Nat.mul_le_mul (hhi j) (hhi (j+2)))) (Nat.le_trans (hJ j hj)
          (Nat.mul_le_mul_left p (Nat.mul_le_mul (hlo (j+1)) (hlo (j+1)))))⟩
    have cuts := (curvature_iff_cuts hz hp hm hs hb).mp hc
    exact ⟨cuts, (e (eqv.mpr cuts)).mp h⟩
  · rintro ⟨cuts,ratio⟩
    exact (e (eqv.mpr cuts)).mpr ratio

end Sampling

#print axioms Sampling.dyadic_iff_cuts
#print axioms Sampling.curvature_iff_cuts
#print axioms Sampling.curvature_iff_doubling
#print axioms Sampling.mixed_iff
