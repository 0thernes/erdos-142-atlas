import Iteration

/-!
# Affine volume operator in scaled coordinates

The two closed parameter intervals have independent endpoint values.
They are stored in a single function on disjoint copies [0,1/4] and [2,4].
The scaled cut has intercept b = 4β and slope s.
-/

noncomputable section
namespace AffineCap.Tight

def low (x : ℝ → ℝ) (t : ℝ) : ℝ := x (t/4)
def high (x : ℝ → ℝ) (t : ℝ) : ℝ := x (t+3)

def L (F : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in (0:ℝ)..min (max u 0) 1, F t

def lo (F : ℝ → ℝ) (f u : ℝ) : ℝ :=
  (L F u - L F (u-1) + f * max (u-1) 0)/2

def hi (F g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (L F 1 - L F u + (∫ t in (-1+max (u-1) 0)..1, g t))/4

def total (F g : ℝ → ℝ) : ℝ :=
  ((∫ t in (0:ℝ)..1, F t) + (∫ t in (-1:ℝ)..1, g t))/4

def outLow (F : ℝ → ℝ) (b s t : ℝ) : ℝ := lo F 1 (b+s*t)
def outHigh (F g : ℝ → ℝ) (b s t : ℝ) : ℝ := hi F g (b+s*t)

def ShapeBound : Prop :=
  ∀ (F g : ℝ → ℝ) (b s : ℝ), 0 ≤ b → 0 ≤ s → b+s ≤ 2 →
    MonotoneOn F (Set.Icc 0 1) → AntitoneOn g (Set.Icc (-1) 1) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151) →
    (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ g t) →
    MonotoneOn (outLow F b s) (Set.Icc 0 1) ∧
    AntitoneOn (outHigh F g b s) (Set.Icc (-1) 1) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, outLow F b s t ≤ 1/2)

def TotalBound : Prop :=
  ∀ (F g : ℝ → ℝ) (b s : ℝ), 0 ≤ b → 0 ≤ s → b+s ≤ 2 →
    MonotoneOn F (Set.Icc 0 1) → AntitoneOn g (Set.Icc (-1) 1) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t ∧ F t ≤ 1000/1151) →
    (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ g t) →
    total F g ≤ 557/1000 →
    total (outLow F b s) (outHigh F g b s) ≤ (1151/2000)*(557/1000)

#print axioms TotalBound
end AffineCap.Tight
