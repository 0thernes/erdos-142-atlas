import Std

/-!
  Finite consequences of the margin recorded in Atlas issue 6.
  A score is the integer lower bound after the interpolation allowance.
  The witness, its generation, and the geometric transfer are separate.
-/
set_option autoImplicit false
namespace Margin142

def Old (score f : Nat) : Prop :=
  (58050963*f + 99999999)/100000000 + 4 ≤ score

def New (score f : Nat) : Prop :=
  5805096304*f ≤ 10000000000*score

theorem raiseNode {score f : Nat} (h : Old score f) (hf : f ≤ 10000000000) :
    New score f := by
  unfold Old at h
  unfold New
  omega

theorem raiseAll {ι : Type} (score f : ι → Nat)
    (h : ∀ i, Old (score i) (f i)) (hf : ∀ i, f i ≤ 10000000000) :
    ∀ i, New (score i) (f i) :=
  fun i => raiseNode (h i) (hf i)

/-- A larger increment cannot follow from just these two scalar bounds. -/
theorem tight : Old 5805096304 10000000000 ∧
    ¬ (5805096305*10000000000 ≤ 10000000000*5805096304) := by
  unfold Old
  decide +kernel

/-- From the same floored integral total, an allowance of two instead
    of twenty frees eighteen additional units. -/
theorem signedNode {total f : Nat}
    (h : (58050963*f + 99999999)/100000000 + 24 ≤ total)
    (hf : f ≤ 10000000000) :
    5805096322*f + 2*10000000000 ≤ 10000000000*total := by
  omega

/-- Cross multiplication of the worst corrected ratio. -/
theorem fromMinimum {a b n d c f L Q : Nat}
    (hb : 0 < b) (hmin : a * (d*f) ≤ b*n)
    (hcert : L*b ≤ Q*a) :
    L*(d*f) + Q*(c*d) ≤ Q*(n+c*d) := by
  have h1 := Nat.mul_le_mul_right (d*f) hcert
  have h2 := Nat.mul_le_mul_left Q hmin
  have h3 : b * (L*(d*f)) ≤ b * (Q*n) := by
    calc
      _ = L*b*(d*f) := by ac_rfl
      _ ≤ Q*a*(d*f) := h1
      _ = Q*(a*(d*f)) := by ac_rfl
      _ ≤ Q*(b*n) := h2
      _ = _ := by ac_rfl
  rw [Nat.mul_add Q n]
  exact Nat.add_le_add_right (Nat.le_of_mul_le_mul_left h3 hb) _

def minNum : Nat := 21126102518946441709969147735519403
def minDen : Nat := 36392336502610193142178119680000000

/-- The input is the cross-multiplied comparison against the
    computed minimum for the exact integral n/d + 2. -/
theorem exactNode {n d f : Nat} (h : minNum * (d*f) ≤ minDen*n) :
    58050964981133*(d*f) + 100000000000000*(2*d) ≤
      100000000000000*(n+2*d) := by
  exact fromMinimum (b := minDen) (by decide +kernel) h (by decide +kernel)

theorem minimumAt :
    minNum * (30904706452001128448000000*1177566160) =
      minDen * (21126102580755854613971404631519403 - 2*30904706452001128448000000) := by
  decide +kernel

/-- Atanh partial sum for log(x), z=(x-1)/(x+1)=a/b.
    Each pair comprises a numerator and a positive denominator. -/
def sums (a b : Nat) : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 =>
    let (p,q) := sums a b n
    let j := 2*n+1
    let v := j*b^j
    (p*v + 2*a^j*q, q*v)

def upper (a b n : Nat) : Nat × Nat :=
  let (p,q) := sums a b n
  let j := 2*n+1
  let v := j*b^(j-2)*(b*b-a*a)
  (p*v + 2*a^j*q, q*v)

/-- Integer comparison of the explicit rational bounds in the paper.
    The analytic tail estimate itself is a paper argument. -/
theorem decimal :
    let (p,q) := upper (100000000000000-58050964981133) (100000000000000+58050964981133) 14
    let (r,s) := sums 1 3 14
    0 < q ∧ 0 < s ∧ 0 < r ∧
    8*p*s*1000000000000^2 < 2505367111909^2*r*q ∧
    8*p*1000000000000^2 < 2085854941663^2*q := by
  set_option maxRecDepth 2048 in
    set_option maxHeartbeats 3000000 in
      decide +kernel

#print axioms raiseAll
#print axioms tight
#print axioms signedNode
#print axioms fromMinimum
#print axioms exactNode
#print axioms minimumAt
#print axioms decimal
end Margin142
