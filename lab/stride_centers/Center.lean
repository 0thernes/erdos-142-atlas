import Down
import Mixture
import Exposed
import Prefix
import Local
import Variance

/-! The complete finite certificate theorem. The positive integers t j are
the coefficients, b j the extension parameters multiplied by the common
denominator P. c and C are specified by binomial recurrences. -/
namespace Center
open StrideMaximal

variable {t b c C : Nat → Nat} {P r R L h M B : Nat}

structure Certificate (t b c C : Nat → Nat) (P r R L h M B : Nat) : Prop where
  scale : 0 < P
  cutoff : 0 < B
  small : 4*B ≤ r
  rank : 1 ≤ h
  pad : r ≤ R
  width : R ≤ r+B
  fixedSites : 2*L ≤ B
  productBound : L*R ≤ B^2
  budget : M*R^B ≤ 2^B*(r-B)^B
  pos : ∀ j, j ≤ r → 0 < t j
  endRow : t (r+1) = 0
  identity : ∀ j, j ≤ r → b j*t j = P*(j*t j+(j+1)*t (j+1))
  low : ∀ j, B ≤ j → j ≤ r → P*r ≤ b j+P*B
  high : ∀ j, B ≤ j → j ≤ r → b j ≤ P*r+P*B
  base : c 0 = 1
  paddedBase : C 0 = 1
  binomial : ∀ j, j < 2*B → (r-j)*c j = (j+1)*c (j+1)
  paddedBinomial : ∀ j, j < B → (R-j)*C j = (j+1)*C (j+1)
  lower : c (2*B) ≤ t (2*B)
  upper : ∀ j, j < B → t j ≤ M*C j
  levels : ∀ j, B < j → j ≤ r → ∃ W, Mixture.Layers j L h (R-j)
    (t (j-1)) (t j) (t (j+1)) W

theorem variation (a : Certificate t b c C P r R L h M B)
    (j : Nat) (hj : B < j) (jr : j ≤ r) :
    j*b (j-1) ≤ j*b j + 16*h*(P*B) := by
  obtain ⟨W, family⟩ := a.levels j hj jr
  obtain ⟨mix, block⟩ := Mixture.bound (Nat.lt_of_le_of_lt a.fixedSites hj) family
  have prev := a.identity (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at prev
  exact AllStrides.downStep (a.pos _ (by omega)) (a.pos _ jr) a.scale a.rank
    hj jr a.pad a.width a.fixedSites a.productBound prev (a.identity _ jr)
    (a.low j (by omega) jr) mix block

/-- A bad center is counted once, regardless of its number of failed chords.
There are no asymptotic or real-number operations in this statement. -/
theorem exposed (a : Certificate t b c C P r R L h M B) :
    count (Exposed.Failure t r) (r+1) ≤ (64*h+12)*B := by
  have cert := Exposed.prefixCover a.small a.pad a.budget a.upper a.lower
    a.base a.paddedBase a.binomial a.paddedBinomial
  exact Exposed.countAllPrefix a.pos a.scale a.cutoff a.small
    (fun j lt => a.identity j (Nat.le_of_lt lt)) a.low a.high (variation a) cert

theorem typical (a : Certificate t b c C P r R L h M B) (T : Nat) :
    count (Heavy (AllStrides.weight b B) T (r+1)) (r+1) * T ≤
      4*r*(16*h*(P*B)+2*(P*B)) := by
  have br := a.small
  exact LocalVariation.countHeavy (by omega) a.low (a.high r (by omega) (by omega))
    (variation a) T

theorem tilt (a : Certificate t b c C P r R L h M B)
    {A D T U Q : Nat} (hu : 0 < U) (hq : 0 < Q) (ab : B ≤ A)
    (scale : 16*h*(P*B) ≤ A*D) (tail : ∀ i, i < A → i ≤ r → b i ≤ T) :
    let w := Tilt.weights t r U Q
    P*Q*Tilt.mass w r*Tilt.first w r ≤
      (P*(U+Q)+U*D)*Tilt.variance w r + U*r*T*Tilt.mass w r*Tilt.tailMass w r A :=
  Tilt.lowerTail hu hq a.scale (a.pos 0 (by omega)) a.endRow a.identity scale
    (fun j hj => variation a j (Nat.lt_of_le_of_lt ab hj)) tail

#print axioms variation
#print axioms exposed
#print axioms typical
#print axioms tilt
end Center
