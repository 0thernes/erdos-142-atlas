import Std

/-! Causality of the COMB-042 walk on the integer line, for its specified initial
coin. At time `t` the physical amplitudes are the integer components below divided
by `√(2^(t+1))`. The defect sign is applied at the departing site. -/
namespace Comb042

/-- Incoming components in coin order (left, right). -/
def amplitudes (defect : Int → Bool) : Nat → Int → Int × Int
  | 0, x => if x = 0 then (1, 1) else (0, 0)
  | t + 1, x =>
    let fromRight := amplitudes defect t (x + 1)
    let fromLeft := amplitudes defect t (x - 1)
    ((if defect (x + 1) then -1 else 1) * (fromRight.1 - fromRight.2),
     fromLeft.1 + fromLeft.2)

/-- At time `t`, a site farther than `t` from the origin has zero amplitude. -/
theorem outside_reach (d : Int → Bool) (t : Nat) (x : Int)
    (outside : x < -(t : Int) ∨ (t : Int) < x) : amplitudes d t x = (0, 0) := by
  induction t generalizing x with
  | zero => simp [amplitudes, show x ≠ 0 by omega]
  | succ t ih =>
    have hp := ih (x + 1) (by omega)
    have hm := ih (x - 1) (by omega)
    simp [amplitudes, hp, hm]

/-- During a walk returning at time `2*r`, agreement of the defect maps on
`[-r,r]` determines both amplitudes at every site still able to reach the origin. -/
theorem agree_in_return_cone (r : Nat) (d e : Int → Bool)
    (agree : ∀ y : Int, -(r : Int) ≤ y → y ≤ (r : Int) → d y = e y)
    (t : Nat) (x : Int)
    (lower : (t : Int) - 2 * (r : Int) ≤ x)
    (upper : x ≤ 2 * (r : Int) - (t : Int)) :
    amplitudes d t x = amplitudes e t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have hp := ih (x + 1) (by omega) (by omega)
    have hm := ih (x - 1) (by omega) (by omega)
    by_cases reached : -(t : Int) ≤ x + 1 ∧ x + 1 ≤ (t : Int)
    · have sign := agree (x + 1) (by omega) (by omega)
      simp only [amplitudes, hp, hm, sign]
    · have hz := outside_reach e t (x + 1) (by omega)
      simp [amplitudes, hp, hm, hz]

/-- Return probability is `returnNumerator d t / 2^(t+1)`. -/
def returnNumerator (d : Int → Bool) (t : Nat) : Int :=
  let a := amplitudes d t 0
  a.1 ^ 2 + a.2 ^ 2

theorem return_locality (r : Nat) (d e : Int → Bool)
    (agree : ∀ y : Int, -(r : Int) ≤ y → y ≤ (r : Int) → d y = e y) :
    returnNumerator d (2 * r) = returnNumerator e (2 * r) := by
  have h := agree_in_return_cone r d e agree (2 * r) 0 (by omega) (by omega)
  simp only [returnNumerator, h]

/-- For the experiment with 40 steps, all sites outside [-20,20] may be changed. -/
theorem return_at_40 (d e : Int → Bool)
    (agree : ∀ y : Int, -20 ≤ y → y ≤ 20 → d y = e y) :
    returnNumerator d 40 = returnNumerator e 40 :=
  return_locality 20 d e agree

/-- Removing the edge of the cone can change the probability: at four steps
the defect at site 2 changes the numerator from 4 to 20, with denominator 32. -/
theorem boundary_defect_at_four :
    returnNumerator (fun _ => false) 4 = 4 ∧
    returnNumerator (fun x => decide (x = 2)) 4 = 20 := by decide

#print axioms outside_reach
#print axioms agree_in_return_cone
#print axioms return_locality
#print axioms return_at_40
#print axioms boundary_defect_at_four
end Comb042
