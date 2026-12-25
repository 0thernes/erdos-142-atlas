import Lean
namespace ResidueCarry
theorem residue_target_range (q L r B a b d c cp t : Int)
    (hq : 2 ≤ q) (hL : 4 ≤ L) (hr0 : 0 ≤ r) (hr1 : r < q)
    (hB : B = q*L+r)
    (ha0 : 0 ≤ a) (ha1 : a < q)
    (hb0 : 0 ≤ b) (hb1 : b < q)
    (hd0 : 0 ≤ d) (hd1 : d < q)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1)
    (hp0 : -1 ≤ cp) (hp1 : cp ≤ 1)
    (ht : q*t = B*cp-c-a-d+2*b) :
    -2*(L-1) ≤ t ∧ t ≤ 2*(L-1) := by
  have hp : cp = -1 ∨ cp = 0 ∨ cp = 1 := by omega
  have hqL : 0 ≤ q*L := Int.mul_nonneg (by omega) (by omega)
  have hBpos : 0 ≤ B := by omega
  have hprod : -B ≤ B*cp ∧ B*cp ≤ B := by
    rcases hp with he | he | he <;> rw [he] <;> simp <;> omega
  have hh : -(q*L+3*q) < q*t ∧ q*t < q*L+3*q := by omega
  have hlo : -(L+2) ≤ t := by
    by_cases he : -(L+2) ≤ t
    · exact he
    · have hk : t ≤ -(L+3) := by omega
      have hf := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ q)
      have hf' : q*t ≤ -(q*L+3*q) := by
        simpa only [Int.mul_neg, Int.mul_add, Int.mul_comm q 3] using hf
      omega
  have hhi : t ≤ L+2 := by
    by_cases he : t ≤ L+2
    · exact he
    · have hk : L+3 ≤ t := by omega
      have hf := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ q)
      have hf' : q*L+3*q ≤ q*t := by
        simpa only [Int.mul_add, Int.mul_comm q 3] using hf
      omega
  omega
theorem robust_carry_update (c cp a b r q k : Int)
    (h : b-a = r*cp-c+q*k) :
    c+a+b-2*a = r*cp+q*k := by omega
#print axioms residue_target_range
#print axioms robust_carry_update
end ResidueCarry
