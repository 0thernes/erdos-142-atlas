import Std

/-!
Exact rational checks for the two logarithm series in the Behrend 4c comparison.

For 0 < p < q the parameter is λ = p/q. Set z = (q-p)/(q+p).
The finite sum S_k = Σ_{0 ≤ i < k} 2 z^(2i+1)/(2i+1) and the majorant
R_k = 2 z^(2k+1)/((2k+1)(1-z²)) are represented by natural fractions.
There are no floating point operations, external solvers or native decisions.

The analytic step S_k ≤ log(q/p) ≤ S_k + R_k is external. It follows
by integrating 2/(1-t²) from 0 to z after a finite geometric expansion
and bounding the remainder integrand by 2 t^(2k)/(1-z²).
No tower construction or asymptotic result is asserted here.
-/

namespace Behrend.LogSeries

structure Fraction where
  num : Nat
  den : Nat

def Fraction.plus (x y : Fraction) : Fraction :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩

/-- The terms for z = a/b, indexed starting at i = 0. -/
def term (a b i : Nat) : Fraction :=
  let j := 2*i+1
  ⟨2 * a^j, j * b^j⟩

def partialSum (a b : Nat) : Nat → Fraction
  | 0 => ⟨0, 1⟩
  | i+1 => (partialSum a b i).plus (term a b i)

/-- First omitted term times 1/(1-z²). -/
def majorant (a b k : Nat) : Fraction :=
  let t := term a b k
  ⟨t.num * b^2, t.den * (b^2-a^2)⟩

structure Window where
  lo : Nat
  hi : Nat
  den : Nat

/-- Numerators of S_k and S_k + R_k over a shared denominator. -/
def window (p q k : Nat) : Window :=
  let s := partialSum (q-p) (q+p) k
  let r := majorant (q-p) (q+p) k
  ⟨s.num * r.den, (s.plus r).num, s.den * r.den⟩

/-- Both windows scaled to the common denominator x.den * y.den. -/
def comparison (x y : Window) (l h scale : Nat) : Prop :=
  0 < x.den ∧ 0 < y.den ∧ 0 < x.lo ∧ 0 < y.lo ∧
  x.lo ≤ x.hi ∧ y.lo ≤ y.hi ∧ 0 < scale ∧ l < h ∧
  l^2 * (y.hi * x.den) < 8 * scale^2 * (x.lo * y.den) ∧
  8 * scale^2 * (x.hi * y.den) < h^2 * (y.lo * x.den)

instance (x y : Window) (l h scale : Nat) : Decidable (comparison x y l h scale) := by
  unfold comparison
  infer_instance

/-- The denominator logarithm uses z = 1/3. -/
def certified (p q k l h scale : Nat) : Prop :=
  0 < p ∧ p < q ∧ comparison (window p q k) (window 1 2 k) l h scale

instance (p q k l h scale : Nat) : Decidable (certified p q k l h scale) := by
  unfold certified
  infer_instance

/-- A rational value a/n lies in the closed window w. -/
def Window.contains (w : Window) (a n : Nat) : Prop :=
  w.lo * n ≤ a * w.den ∧ a * w.den ≤ w.hi * n

-- Elementary forms keep the generic comparison free of even foundational axioms.
private theorem distribute (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    exact (congrArg (fun x => x + a) ih).trans (Nat.add_assoc (a*b) (a*c) a)

private theorem associate (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    exact (congrArg (fun x => x + a*b) ih).trans (distribute a (b*c) b).symm

private theorem exchange (a b c : Nat) : a * b * c = a * c * b :=
  (associate a b c).trans ((congrArg (fun x => a * x) (Nat.mul_comm b c)).trans
    (associate a c b).symm)

private theorem weighted_lt {u v a b m n r s d : Nat}
    (hd : 0 < d)
    (left : a * r ≤ u * d) (right : v * d ≤ b * s)
    (cross : m * (u * s) < n * (v * r)) : m * a < n * b := by
  suffices z : m * a * (r * s) < n * b * (r * s) from
    Nat.lt_of_not_le (fun e => Nat.not_le_of_lt z (Nat.mul_le_mul_right (r * s) e))
  calc
    m * a * (r * s) = m * ((a * r) * s) := by rw [associate m, associate a]
    _ ≤ m * ((u * d) * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ left)
    _ = m * (u * s) * d := by rw [exchange u d s, associate m]
    _ < n * (v * r) * d := Nat.mul_lt_mul_of_pos_right cross hd
    _ = n * ((v * d) * r) := by rw [exchange v d r, associate n]
    _ ≤ n * ((b * s) * r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ right)
    _ = n * b * (r * s) := by rw [associate n b, associate b, Nat.mul_comm s r]

/-- For any rational inputs a/d and b/d in the windows, the strict
cross-products imply (l/scale)² < 8a/b < (h/scale)². Arbitrary rational
inputs can be written over a common positive denominator. -/
theorem sound {p q k l h scale a b d : Nat}
    (cert : certified p q k l h scale) (hd : 0 < d)
    (ha : (window p q k).contains a d) (hb : (window 1 2 k).contains b d) :
    0 < b ∧ 0 < scale ∧
    l^2 * b < 8 * scale^2 * a ∧ 8 * scale^2 * a < h^2 * b := by
  rcases cert with ⟨_, _, _, _, _, _, _, _, hs, _, hlo, hhi⟩
  have upper := weighted_lt hd ha.2 hb.1 hhi
  have hbpos : 0 < b := by
    cases b with
    | zero =>
      rw [Nat.mul_zero] at upper
      exact False.elim (Nat.not_lt_zero _ upper)
    | succ b => exact Nat.succ_pos b
  exact ⟨hbpos, hs, weighted_lt hd hb.2 ha.1 hlo, upper⟩

set_option maxHeartbeats 1500000 in
theorem kawane :
    certified 56030279 100000000 21 2585685856360514 2585685856360515 (10^15) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem laverdi :
    certified 56029258 100000000 21 2585726525245827 2585726525245828 (10^15) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem depthSix :
    certified 560302983 1000000000 21 2585685087596078 2585685087596079 (10^15) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem refinedSix :
    certified 5603029834 10000000000 21 2585685086002783 2585685086002784 (10^15) := by
  decide +kernel

#print axioms refinedSix
#print axioms sound
#print axioms depthSix
#print axioms kawane
#print axioms laverdi

end Behrend.LogSeries
