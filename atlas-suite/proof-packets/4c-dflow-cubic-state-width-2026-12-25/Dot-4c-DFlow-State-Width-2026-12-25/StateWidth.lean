import Lean

namespace StateWidth

def embed (P R S a : Nat) : Nat := P + a * R + S

theorem embed_ap (P R S a b c : Nat) (h : a + c = 2 * b) :
    embed P R S a + embed P R S c = 2 * embed P R S b := by
  have hh := congrArg (fun x : Nat => x * R) h
  have hh' : a * R + c * R = 2 * (b * R) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hh
  unfold embed
  omega

theorem embed_lt (P R S a b : Nat) (hr : 0 < R) (hab : a < b) :
    embed P R S a < embed P R S b := by
  have hh := Nat.mul_lt_mul_of_pos_right hab hr
  unfold embed
  omega

theorem bounded_step (d R Q D : Nat) (h : 2 * d + 1 ≤ Q)
    (hr : 0 < R) (hQ : Q * R ≤ 2 * D + 1) : d * R ≤ D := by
  have hh := Nat.mul_le_mul_right R h
  have hh' : 2 * (d * R) + R ≤ Q * R := by
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] using hh
  omega

theorem carry_step (B c x y z cp : Int)
    (h : c + x + z - 2*y = B*cp) (hb : 2 ≤ B)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < B)
    (hy0 : 0 ≤ y) (hy1 : y < B)
    (hz0 : 0 ≤ z) (hz1 : z < B) :
    -1 ≤ cp ∧ cp ≤ 1 := by
  constructor
  · by_cases hh : -1 ≤ cp
    · exact hh
    · have hh2 : cp ≤ -2 := by omega
      have hprod := Int.mul_le_mul_of_nonneg_left hh2 (by omega : 0 ≤ B)
      have hprod' : B * cp ≤ -2 * B := by simpa only [Int.mul_comm B (-2)] using hprod
      omega
  · by_cases hh : cp ≤ 1
    · exact hh
    · have hh2 : 2 ≤ cp := by omega
      have hprod := Int.mul_le_mul_of_nonneg_left hh2 (by omega : 0 ≤ B)
      have hprod' : 2 * B ≤ B * cp := by simpa only [Int.mul_comm B 2] using hprod
      omega

theorem exponent_dichotomy : 2 * (9 - 1) = 16 := by decide

#print axioms embed_ap
#print axioms embed_lt
#print axioms bounded_step
#print axioms carry_step
#print axioms exponent_dichotomy

end StateWidth
