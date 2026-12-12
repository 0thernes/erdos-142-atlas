import Blocks
import Extremal
import Sampling

/-!
# The single-ray test for the actual interval maxima

All input estimates are proved for the extremal function. The equivalent
assertions themselves remain open.
-/
namespace Interval142
open Extremal RampCriterion DyadicCurvature Cuts

variable {k : ℕ}

theorem uniform (hk : 3 ≤ k) : UniformBlocks (r k) :=
  blocks_of_product (r k) (C := 1) (by decide)
    (fun m n _ _ => by simpa only [one_mul] using product k m n)
    (SphereBlocks.growth _ (roth_le hk))

theorem single_ray (hk : 3 ≤ k) :
    Curvature (r k) ↔ FullDoubling (r k) :=
  Sampling.curvature_iff_doubling (zero k) (positive hk) (mono k) (sub k)
    (sampleBlocks_of_uniform (uniform hk))

theorem all_cuts (hk : 3 ≤ k) :
    Curvature (r k) ↔ AllCuts (r k) :=
  Sampling.curvature_iff_cuts (zero k) (positive hk) (mono k) (sub k)
    (sampleBlocks_of_uniform (uniform hk))

theorem all_starts (hk : 3 ≤ k) :
    Curvature (r k) ↔ OneSided (r k) :=
  (single_ray hk).trans (RampCriterion.criterion (r k) (positive hk)
    (fun n _ => by simpa only [two_mul] using sub k n n) (uniform hk))

theorem integer_scale (hk : 3 ≤ k) (m : ℕ) (hm : 2 ≤ m) :
    Curvature (r k) ↔ FullScaling (r k) m :=
  (single_ray hk).trans (scaling_iff (r k) (fun a b _ _ => sub k a b) m hm).symm

theorem mixed (hk : 3 ≤ k) (w U : ℕ → ℕ) (hw : ∀ j, 0 < w j)
    (hlo : ∀ j, w j ≤ r k (2^j)) (hhi : ∀ j, r k (2^j) ≤ U j) :
    Envelopes.Mixed w U ↔ AllCuts (r k) ∧ Envelopes.RatioOne w U :=
  Sampling.mixed_iff (zero k) (positive hk) (mono k) (sub k)
    (sampleBlocks_of_uniform (uniform hk)) w U hw hlo hhi

end Interval142

#print axioms Interval142.uniform
#print axioms Interval142.single_ray
#print axioms Interval142.all_cuts
#print axioms Interval142.all_starts
#print axioms Interval142.integer_scale
#print axioms Interval142.mixed
