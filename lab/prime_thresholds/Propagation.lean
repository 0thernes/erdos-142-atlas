-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourTwo
/-- Bound an exponential in the length of the initial run. -/
theorem run_growth (t : ℕ) (ht : 24 ≤ t) : 4*(3*t+3)^3 ≤ 2^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [Nat.add_sub_cancel, show (2:ℕ)^t = 2^(t-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    have hh : 5*(3*(t+1)+3) ≤ 6*(3*t+3) := by omega
    have hhh := Nat.pow_le_pow_left hh 3
    rw [mul_pow,mul_pow] at hhh
    omega

theorem jump_growth (j : ℕ) (hj : 1 ≤ j) : j^2 ≤ 4*2^(j-1) := by
  by_cases h : 3 ≤ j
  · induction j, h using Nat.le_induction with
    | base => decide
    | succ j h ih =>
      have e : (j+1)^2 ≤ 2*j^2 := by nlinarith
      rw [Nat.add_sub_cancel, show (2:ℕ)^j = 2^(j-1)*2 by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      omega
  · rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> decide

theorem growth {p L j : ℕ} (hp : 73 ≤ p) (hlen : p ≤ 3*L+3) (hj : 1 ≤ j) :
    j^2 * p^3 ≤ 2^(L+j-1-1) := by
  have t := run_growth L (by omega)
  have u : 4*p^3 ≤ 2^(L-1) := le_trans
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hlen 3)) t
  rw [show L+j-1-1 = L-1+(j-1) by omega,pow_add]
  have hh := Nat.mul_le_mul u (jump_growth j hj)
  nlinarith only [hh]

/-- The finite initial values for the remaining primes. -/
def small : List Nat := [29,31,37,41,43,47,53,59,61,67,71]

def lcmThrough : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (lcmThrough n) (n+1)

def checkRow (p : ℕ) : Bool :=
  let l := (p-1)/3
  (List.range (p-l)).all (fun u =>
    let j := u+1
    let b := l+u
    let e := max b ((p+j)/2-1)
    decide (j*p^2 ≤ lcmThrough b) &&
      (decide (j^2*p^3 ≤ lcmThrough e) ||
        (p == 29 && (j == 4 || j == 6) && decide (15 ≤ e))))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem finite_table : small.all checkRow = true := by decide +kernel

theorem base_cases : ∀ p ∈ small, checkRow p = true := List.all_eq_true.mp finite_table

#print axioms run_growth
#print axioms jump_growth
#print axioms growth
#print axioms finite_table
#print axioms base_cases
end FourTwo
