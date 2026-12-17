-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import HalfPrime

/-!
Amortize a short complementary block over t copies.  The usable
denominator is 2h - 1 - 1/t, for every h with 2h ≤ k.
-/
set_option autoImplicit false
namespace HalfPrime
open IntervalGrowth

theorem remainder {k h p a t m : Nat} (hh : 2 ≤ h) (hk : 2*h ≤ k)
    (hp : IsPrime p) (hs : p+a+1 = 2*h)
    (fit : t*a ≤ p) (mass : m+1=t*(2*h-2)) (n : Nat) :
    2*m*r k n ≤ (m+t)*r k (2*n) := by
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
  have bb : b ≤ (h-1)*(g+1) := by
    have e : (h-1)*(g+1)+(g+1) = h*(g+1) := by
      rw [← Nat.succ_mul, show (h-1).succ = h by omega]
    unfold b
    omega
  have joint := PrimeBlocks.join (a:=n) (b:=b) (g:=g) (k:=k) (by omega)
     (Or.inr ⟨h,h-1,by omega,by omega,bb⟩)
  rw [show n+g+b = 2*n by unfold b; omega] at joint
  have cost := sub k b g
  rw [show b+g=n by unfold b; omega] at cost
  have loss : r k n + r k n ≤ r k (2*n) + r k g := by omega
  have cover := PrimeBlocks.join (a:=p*g) (b:=a*g) (g:=g) (k:=k) (by omega)
    (Or.inr ⟨p,a,by omega,Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩)
  have width : p*g + g + a*g ≤ 2*n := by
    rw [← Nat.succ_mul, ← Nat.add_mul, show p.succ+a=2*h by omega, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ gl
  have both := Nat.le_trans cover (mono width)
  have lift := primeLift (k:=k) (fullCycle hp) (by omega) g
  have first := Nat.mul_le_mul_left t lift
  have second := trim (k:=k) hp (by omega) fit g
  have many := cuts k t (a*g)
  rw [Nat.mul_assoc t a g] at second
  have total := Nat.mul_le_mul_left t both
  rw [Nat.mul_add] at total
  have units : m*r k g + r k g = t*((p-1)*r k g) + t*a*r k g := by
    have := hp.1
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, mass,
        show 2*h-2 = (p-1)+a by omega, Nat.mul_add, Nat.add_mul, Nat.mul_assoc t (p-1)]
  have pack : m*r k g ≤ t*r k (2*n) := by omega
  have final := Nat.mul_le_mul_left m loss
  rw [Nat.mul_add,Nat.mul_add] at final
  rw [Nat.mul_assoc, Nat.two_mul, Nat.add_mul]
  omega
#print axioms remainder
end HalfPrime
