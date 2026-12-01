import CertificateGap
import IntervalLaws

/-! Transfer an unrestricted finite interval bound to arbitrary larger intervals.
The only structural input is the already checked subadditivity theorem. -/
namespace Erdos142Patched

set_option autoImplicit false

/-- A finite bound at block length `m` amplifies to all exact multiples. -/
theorem interval_r_multiple_le {k : Nat} (hk : 1 ≤ k) (m q : Nat) :
    r k (q * m) ≤ q * r k m := by
  induction q with
  | zero => simp [r]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.le_trans (CertificateGap.r_subadditive hk (q * m) m)
      (Nat.add_le_add_right ih _)

/-- Bound an arbitrary interval by the known value at one block size and its tail. -/
theorem interval_r_blocks_le {k : Nat} (hk : 1 ≤ k) (m N : Nat) :
    r k N ≤ (N / m) * r k m + r k (N % m) := by
  calc
    r k N = r k ((N / m) * m + N % m) := by
      congr 1
      simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div N m).symm
    _ ≤ r k ((N / m) * m) + r k (N % m) := CertificateGap.r_subadditive hk _ _
    _ ≤ (N / m) * r k m + r k (N % m) :=
      Nat.add_le_add_right (interval_r_multiple_le hk m (N / m)) _

/-- A proved cap, not necessarily an exact value, suffices for a block transfer. -/
theorem interval_cap_transfer {k m cap N : Nat} (hk : 1 ≤ k) (hcap : r k m ≤ cap) :
    r k N ≤ (N / m) * cap + r k (N % m) :=
  Nat.le_trans (interval_r_blocks_le hk m N)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcap) _)

/-- When the remainder is shorter than a progression, its extremum is exact. -/
theorem interval_cap_transfer_short_tail {k m cap N : Nat} (hk : 1 ≤ k)
    (hcap : r k m ≤ cap) (htail : N % m < k) :
    r k N ≤ (N / m) * cap + N % m := by
  have h := interval_cap_transfer hk hcap (N := N)
  rwa [interval_r_short htail] at h

/-- Scope example: if an independent upper certificate establishes the stated
length-211 bound, the same number bounds any exact tiling after scaling. -/
example (h : r 3 211 ≤ 43) : r 3 633 ≤ 129 := by
  have t := interval_cap_transfer_short_tail (by decide : 1 ≤ (3 : Nat)) h
    (N := 633) (by decide)
  exact t

#print axioms interval_r_multiple_le
#print axioms interval_r_blocks_le
#print axioms interval_cap_transfer
#print axioms interval_cap_transfer_short_tail

end Erdos142Patched
