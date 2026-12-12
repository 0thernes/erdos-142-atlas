-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue and the Erdős 142 project team, 2026.
-- Integer-scaled arithmetic of the explicit rate, independent of the analytic proof.
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SparseRate

def D (k : Int) := k*k-k+1
def C (k : Int) := k*k-3*k+3
def Q (k : Int) := k*k*k-3*k*k+5*k-2
def U (k m p b : Int) :=
  (k-1)*(m-k*p+(2*k-3)*b)-(k-2)*(k*b-p)
def L (k p b : Int) := D k*b-k*p

-- m scales total mass, p the vacancy singleton and b the pair.
theorem elimination (k m p b : Int) :
    C k * L k p b - D k * U k m p b =
    (k-1)*(Q k*p-D k*m) := by
  simp only [C, D, Q, L, U]
  grind

theorem witness (k : Int) :
    Q k-D k=(k-1)*C k ∧ U k (Q k) (D k) k = 0 ∧
    L k (D k) k = 0 ∧
    Q k=1+3*(k-1)+3*(k-1)*(k-2)+(k-1)*(k-2)*(k-3) := by
  unfold Q D U L C D
  grind

-- G row has k-1 entries, H has k, F has k-2. t is the repair per entry.
theorem repair (k u l t f g h : Int) (hk : 3 ≤ k) (ht : 0 ≤ t)
    (hf : f ≤ -u+(k-1)*t) (hg : -((k-1)*t) ≤ g) (hh : h ≤ l+(k-1)*t) :
    f+(k-2)*t ≤ -(u-2*((k-1)*t)) ∧ 0 ≤ g+(k-1)*t ∧
    h+k*t ≤ l+3*((k-1)*t) := by
  have aux := Int.mul_nonneg (show 0 ≤ k-3 by omega) ht
  simp only [Int.sub_mul, Int.one_mul] at aux hf hg hh ⊢
  omega

-- A rectangle cancels the sum Z of all cross triples.
theorem rectangle (k p cross star Z a : Int) (ha : D k*a = k*p) :
    (Z-star)+(cross-k*p-Z) =
    (cross-k*k*a)-(star-(k-1)*a) := by
  unfold D at ha
  grind

private theorem mulBound {x y t : Int} (h : x ≤ y) (ht : 0 ≤ t) :
    x*t ≤ y*t := Int.mul_le_mul_of_nonneg_right h ht

theorem pairControl (k B V w : Int)
    (hk : 3 ≤ k) (hv : 0 ≤ V) (hw : 0 ≤ w)
    (h : D k*B ≤ (6*k*(k-1)+3*k)*V+(k-1)*w) : B ≤ 10*V+w := by
  have hs := Int.mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ k-3 by omega)
  have sq : (k-3)*(k-3)=k*k-6*k+9 := by grind
  unfold D at *
  have h1 := mulBound (show 6*k*(k-1)+3*k ≤ (k*k-k+1)*10 by
    have he : 6*k*(k-1)+3*k = 6*(k*k)-3*k := by grind
    omega) hv
  have h2 := mulBound (show k-1 ≤ k*k-k+1 by omega) hw
  apply Int.le_of_mul_le_mul_left _ (show 0 < k*k-k+1 by omega)
  rw [Int.mul_add, ← Int.mul_assoc]
  omega

private theorem expandMargin (k u l w : Int) :
    4*(C k*(l + 3*(4*k^4*w))-D k*(u-2*(4*k^4*w))) =
      4*(C k*l-D k*u)+80*(k^6*w)-16*((11*k-11)*(k^4*w)) := by
  unfold C D
  grind

private theorem powOne (k : Int) (hk : 3 ≤ k) (n : Nat) : 1 ≤ k^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    have h := Int.mul_pos (show 0 < k^n by omega) (show 0 < k by omega)
    omega

-- Use only the projected margin at the repaired parameters.
theorem finiteMargin (k m p b V w : Int) (hk : 3 ≤ k) (hw : 0 ≤ w)
    (hV : V = L k p b + 2*k^2*w)
    (grid : 4*(C k*(L k p b + 3*(4*k^4*w)) -
      D k*(U k m p b - 2*(4*k^4*w))) ≥ L k p b + 3*(4*k^4*w)) :
    4*((k-1)*(D k*m-Q k*p))+V ≤ 84*(k^6*w) := by
  have he := elimination k m p b
  have h2 : 0 ≤ k^2 := by have := powOne k hk 2; omega
  have h4 : 0 ≤ k^4 := by have := powOne k hk 4; omega
  have e0 := Int.mul_nonneg (show 0 ≤ k^2-1 by have := powOne k hk 2; omega)
    (Int.mul_nonneg h2 hw)
  have e1 := Int.mul_nonneg (show 0 ≤ 11*k-11 by omega) (Int.mul_nonneg h4 hw)
  have e2 := Int.mul_nonneg h4 hw
  have e3 := Int.mul_nonneg h2 hw
  have e4 := Int.mul_nonneg (show 0 ≤ k^6 by have := powOne k hk 6; omega) hw
  let t := 4*(C k*(L k p b+3*(4*k^4*w))-D k*(U k m p b-2*(4*k^4*w)))
  have hid : t = 4*((k-1)*(Q k*p-D k*m))+80*(k^6*w)-16*((11*k-11)*(k^4*w)) := by
    exact (expandMargin k (U k m p b) (L k p b) w).trans (by rw [he])
  have ht : L k p b+3*(4*k^4*w) ≤ t := grid
  have heq : (k-1)*(D k*m-Q k*p) = -((k-1)*(Q k*p-D k*m)) := by grind
  have p4 : (k^2-1)*(k^2*w) = k^4*w-k^2*w := by grind
  rw [Int.mul_assoc 2] at hV
  rw [Int.mul_assoc 4 (k^4)] at ht
  omega

-- T is the lost probability in the boundary strips.  All quantities may
-- first be multiplied by a common denominator, including w and T.
theorem absorb (k B V w T gap : Int) (hk : 3 ≤ k)
    (hw : 0 ≤ w) (hv : 0 ≤ V) (hg : 0 ≤ gap)
    (hp : B ≤ 10*V+w)
    (hm : 4*((k-1)*gap)+V ≤ 84*(k^6*w))
    (ht : (10^6*k^9)*(w-T) = B) :
    gap ≤ 42*(k^6*T) := by
  have hk1 := powOne k hk 6
  have hk2 := powOne k hk 3
  have h9 : k^9 = k^6*k^3 := by grind
  have hk3 := Int.mul_nonneg (show 0 ≤ k^6 by omega) (show 0 ≤ k^3-1 by omega)
  rw [Int.mul_sub, Int.mul_one] at hk3
  have hg' := Int.mul_nonneg (show 0 ≤ k-2 by omega) hg
  have hi : (k-1)*gap = (k-2)*gap+gap := by grind
  have h6 := mulBound hk1 hw
  rw [Int.one_mul] at h6
  have small : w ≤ 2*T := by
    apply Int.le_of_not_gt
    intro hn
    have h9w := mulBound (show k^6 ≤ k^9 by omega) hw
    have gt := Int.mul_pos (show 0 < k^9 by omega) (show 0 < w-2*T by omega)
    have e : k^9*(w-2*T)=2*(k^9*(w-T))-k^9*w := by grind
    have s : 1000000*(k^9*(w-T))=B := by rw [← Int.mul_assoc]; exact ht
    omega
  have fin := Int.mul_le_mul_of_nonneg_left small (show 0 ≤ k^6 by omega)
  have e : k^6*(2*T) = 2*(k^6*T) := by grind
  omega

#print axioms elimination
#print axioms witness
#print axioms repair
#print axioms rectangle
#print axioms pairControl
#print axioms finiteMargin
#print axioms absorb
end SparseRate
