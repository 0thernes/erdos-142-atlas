-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import HalfPrime

set_option autoImplicit false
namespace HalfPrime
open IntervalGrowth

theorem maxCount (k n : Nat) : r k n ≤ n := by
  obtain ⟨S, _, _, e⟩ := maximizer k n
  rw [← e]
  exact count_le S n

theorem short {k n : Nat} (hk : 3 ≤ k) (h : n < k) : r k n = n := by
  have c : count (prefixSet k) n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hy : prefixSet k n := by unfold prefixSet; omega
      rw [count, ite_eq_left hy, ih (by omega)]
  have lo := upper (n:=n) (prefixFree hk)
  rw [c] at lo
  exact Nat.le_antisymm (maxCount k n) lo

/-- Exact values at the first length whose double contains k consecutive sites. -/
theorem endpoint {k n : Nat} (hk : 3 ≤ k) (hn : n = (k+1)/2) :
    r k n = n ∧ r k (2*n) = 2*n-1 := by
  have a := short (n:=n) hk (by omega)
  have b := short (n:=n-1) hk (by omega)
  refine ⟨a, ?_⟩
  have hi := sub k k (2*n-k)
  rw [show k+(2*n-k) = 2*n by omega, diagonalSize hk] at hi
  have countBound := maxCount k (2*n-k)
  have lo := PrimeBlocks.join (k:=k) (a:=n) (b:=n-1) (g:=1) hk
      (Or.inl (by omega))
  rw [show n+1+(n-1)=2*n by omega,a,b] at lo
  omega
#print axioms endpoint
end HalfPrime
