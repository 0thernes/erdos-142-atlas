import Lean
namespace CarryMoments
theorem checksum_step (B w wNext p c d : Int) (h : B*w-wNext=p) :
    w*(B*d-c)=wNext*d+p*d-w*c := by
  have hh : B*w=wNext+p := by omega
  calc
    w*(B*d-c) = (B*w)*d-w*c := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm w B]
    _ = (wNext+p)*d-w*c := by rw [hh]
    _ = wNext*d+p*d-w*c := by rw [Int.add_mul]
theorem checksum_mod_step (B w wNext p c d M t : Int)
    (h : B*w-wNext=p+M*t) :
    w*(B*d-c) = wNext*d+p*d-w*c+M*(t*d) := by
  have hh := checksum_step B w wNext (p+M*t) c d h
  rw [Int.add_mul, Int.mul_assoc] at hh
  omega
theorem bounded_mod_zero (M x t : Int) (hM : 0<M) (hx0 : -M<x)
    (hx1 : x<M) (h : x=M*t) : x=0 := by
  by_cases ht : t=0
  · simp [ht] at h
    exact h
  · have hs : t≤-1 ∨ 1≤t := by omega
    rcases hs with hs|hs
    · have hp := Int.mul_le_mul_of_nonneg_left hs (by omega : 0≤M)
      have hp' : M*t≤-M := by simpa using hp
      omega
    · have hp := Int.mul_le_mul_of_nonneg_left hs (by omega : 0≤M)
      have hp' : M≤M*t := by simpa using hp
      omega
#print axioms checksum_step
#print axioms checksum_mod_step
#print axioms bounded_mod_zero
end CarryMoments
