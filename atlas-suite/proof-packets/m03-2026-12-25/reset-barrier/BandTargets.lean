import Init
import Std
namespace M03.Bands
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

def cutoff (q : Nat) : Nat := 2 ^ (2 ^ (2*(q+1)+1))

theorem exact_threshold (N q : Nat) (hN : 2 ≤ N) :
    Nat.log2 (Nat.log2 N) ≤ 2*(q+1) ↔ N < cutoff q := by
  have hn : N ≠ 0 := by omega
  have hl : 1 ≤ Nat.log2 N := (Nat.le_log2 hn).mpr (by simpa using hN)
  have hln : Nat.log2 N ≠ 0 := by omega
  change Nat.log2 (Nat.log2 N) ≤ 2*(q+1) ↔ N < 2^(2^(2*(q+1)+1))
  rw [show Nat.log2 (Nat.log2 N) ≤ 2*(q+1) ↔ Nat.log2 (Nat.log2 N) < 2*(q+1)+1 by omega]
  rw [Nat.log2_lt hln, Nat.log2_lt hn]

theorem q1_cutoff : cutoff 1 = 2^32 := by decide
theorem q2_cutoff : cutoff 2 = 2^128 := by decide
theorem q3_cutoff : cutoff 3 = 2^512 := by decide
theorem q4_cutoff : cutoff 4 = 2^2048 := by decide

theorem density_band_strict (N a q : Nat) (ha : 0<a) (hq : N/a=q) :
    N < (q+1)*a := by
  exact (Nat.div_lt_iff_lt_mul ha).mp (by omega : N/a < q+1)

-- Bound derived from a finite block cap b on each full m-block and trivial remainder.
-- d is the exact surplus m - (q+1)*b.
theorem block_surplus (N a q m b d : Nat) (hm : 0<m)
    (hspace : (q+1)*b+d=m)
    (hbound : a ≤ (N/m)*b+N%m)
    (hpay : q*(N%m) ≤ (N/m)*d) :
    (q+1)*a ≤ N := by
  have hL : N/m*m = N/m*((q+1)*b)+N/m*d := by rw [← Nat.mul_add, hspace]
  have hd := Nat.div_add_mod N m
  rw [Nat.mul_comm m (N/m)] at hd
  calc
    (q+1)*a ≤ (q+1)*((N/m)*b+N%m) := Nat.mul_le_mul_left (q+1) hbound
    _ = (N/m)*((q+1)*b)+q*(N%m)+N%m := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (q+1) (N/m), Nat.mul_assoc]
      rw [show (q+1)*(N%m) = q*(N%m)+N%m by rw [Nat.add_mul, Nat.one_mul]]
      omega
    _ ≤ N/m*m+N%m := by omega
    _ = N := hd

theorem band_via_block (N a q m b d : Nat) (hN : 2≤N) (ha : 0<a)
    (hq : N/a=q) (hm : 0<m)
    (hspace : (q+1)*b+d=m)
    (hbound : a ≤ (N/m)*b+N%m)
    (hpay : cutoff q ≤ N → q*(N%m) ≤ (N/m)*d) :
    Nat.log2 (Nat.log2 N) ≤ 2*(N/a+1) := by
  rw [hq]
  apply (exact_threshold N q hN).mpr
  by_cases hc : N < cutoff q
  · exact hc
  · have ha1 := density_band_strict N a q ha hq
    have ha2 := block_surplus N a q m b d hm hspace hbound (hpay (by omega))
    omega

#print axioms exact_threshold
#print axioms q1_cutoff
#print axioms q2_cutoff
#print axioms q3_cutoff
#print axioms q4_cutoff
#print axioms density_band_strict
#print axioms block_surplus
#print axioms band_via_block
end M03.Bands
