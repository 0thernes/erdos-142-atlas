-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import PrimeBlocks

/-!
A prime lift pays for one missing copy even after any number of strips
are removed.  Its width need only reach half the progression length.
-/
set_option autoImplicit false
namespace HalfPrime
open IntervalGrowth

theorem cuts (k m g : Nat) : r k (m*g) ≤ m*r k g := by
  induction m with
  | zero =>
    obtain ⟨A, _, _, ha⟩ := maximizer k 0
    simp [← ha, count]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.le_trans (sub _ _ _) (Nat.add_le_add_right ih _)

theorem trim {k p t : Nat} (hp : IsPrime p) (pk : p ≤ k)
    (tp : t ≤ p) (g : Nat) :
    t*r k g ≤ r k (t*g) + r k g := by
  have h := primeLift (k:=k) (fullCycle hp) pk g
  let u := p-t
  have e : t+u=p := by unfold u; omega
  have c := sub k (t*g) (u*g)
  rw [← Nat.add_mul, e] at c
  have a := cuts k u g
  have b : t*r k g + u*r k g = (p-1)*r k g + r k g := by
    have := hp.1
    rw [← Nat.add_mul, e, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- One prime between h-1 and k suffices for the ratio 2 - 1/(h-1). -/
theorem localBound {k h p : Nat} (hh : 2 ≤ h) (hk : 2*h ≤ k)
    (hp : IsPrime p) (hlo : h-1 ≤ p) (hi : p ≤ k) (n : Nat) :
    (2*h-3)*r k n ≤ (h-1)*r k (2*n) := by
  let g := n/h
  let b := n-g
  have gl : h*g ≤ n := Nat.mul_div_le n h
  have gu : n < h*(g+1) := by
    have em := Nat.div_add_mod n h
    have hu := Nat.mod_lt n (show 0 < h by omega)
    unfold g
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have gn : g ≤ n := by
    have := Nat.mul_le_mul_right g (show 1 ≤ h by omega)
    rw [Nat.one_mul] at this
    omega
  have back : (h-1)*g + g = h*g := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have bb : b ≤ (h-1)*(g+1) := by
    have e : (h-1)*(g+1)+(g+1) = h*(g+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    unfold b
    omega
  have joint := PrimeBlocks.join (a:=n) (b:=b) (g:=g) (k:=k) (by omega)
     (Or.inr ⟨h,h-1,by omega,by omega,bb⟩)
  rw [show n+g+b = 2*n by unfold b; omega] at joint
  have cost := sub k b g
  rw [show b+g=n by unfold b; omega] at cost
  have lower := trim hp hi hlo g
  have mb : r k ((h-1)*g) ≤ r k b := mono (by unfold b; omega)
  have u := Nat.mul_le_mul_left (h-1) joint
  have v := Nat.mul_le_mul_left (h-2) cost
  rw [Nat.mul_add] at u v
  have eq : (2*h-3)*r k n = (h-1)*r k n + (h-2)*r k n := by
    rw [← Nat.add_mul, show (2*h-3)=h-1+(h-2) by omega]
  have expand (x : Nat) : (h-1)*x = (h-2)*x + x := by
    rw [← Nat.succ_mul, show (h-2).succ = h-1 by omega]
  rw [expand (r k b)] at u
  rw [expand (r k g)] at lower
  omega

#print axioms trim
#print axioms localBound
end HalfPrime
