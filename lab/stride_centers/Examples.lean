import Exposed

/-! For the complete multipartite graph with one part of size 11 and
m parts of size two, every nonempty independent set is contained in
exactly one part. The input row below spells out this counting formula.
The formal results concern the formula and its three failure tests. -/

namespace Multipartite
set_option maxHeartbeats 800000

def pascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => pascal n k + pascal n (k+1)

def row (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => pascal 11 (k+1) + m * pascal 2 (k+1)

theorem table (m : Nat) :
    (List.range 13).map (row m) =
      [1, 11 + m*2, 55 + m, 165, 330, 462, 462, 330, 165, 55, 11, 1, 0] := by
  change [1, 11 + m*2, 55 + m*1, 165 + m*0, 330 + m*0, 462 + m*0,
          462 + m*0, 330 + m*0, 165 + m*0, 55 + m*0, 11 + m*0, 1 + m*0, 0 + m*0] = _
  simp

private theorem two (m : Nat) : row m 2 = 55 + m := by
  change 55 + m * 1 = _
  rw [Nat.mul_one]

private theorem tail (m j : Nat) (hj : 3 ≤ j) : row m j = row 0 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  change pascal 11 (d+3) + m*0 = pascal 11 (d+3) + 0*0
  simp

theorem positive (m p : Nat) (hp : p ≤ 11) : 0 < row m p := by
  by_cases h : 3 ≤ p
  · rw [tail m p h]
    exact (show ∀ x : Fin 12, 0 < row 0 x.val by decide +kernel) ⟨p, by omega⟩
  have cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact Nat.zero_lt_one
  · change 0 < 11 + m*2
    omega
  · rw [two]
    omega

private theorem right (m q : Nat) (hq : 3 ≤ q) (h : q < 11) :
    row m (q+1) ≤ 2 * row m q := by
  rw [tail m (q+1) (by omega), tail m q hq]
  exact (show ∀ x : Fin 11, 3 ≤ x.val → row 0 (x.val+1) ≤ 2 * row 0 x.val
    by decide +kernel) ⟨q, h⟩ hq

private theorem left (m i : Nat) (hm : m < 16) (hi : i < 3) :
    row m i * 2^(3-i) < row m 3 := by
  rw [tail m 3 (by decide)]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change 8 < 165
    decide
  · change (11 + m*2)*4 < 165
    omega
  · rw [two]
    change (55+m)*2 < 165
    omega

/-- The first failing chord has endpoints 1 and 4. -/
theorem chordThreshold (m : Nat) : Exposed.Failure (row m) 11 3 ↔ 16 ≤ m := by
  constructor
  · rintro ⟨i,j,hi,hj,hjr,fail⟩
    apply Nat.le_of_not_lt
    intro hm
    apply Nat.not_lt_of_le fail
    apply Exposed.chord (positive m) hi hj hjr
    intro q lo high
    calc
      _ ≤ row m i * (2 * row m q)^(3-i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (right m q lo (by omega)) _)
      _ = (row m i * 2^(3-i)) * row m q^(3-i) := by
        rw [Nat.mul_pow, Nat.mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right (left m i hm hi)
        (Nat.pow_pos (positive m q (by omega)))
  · intro hm
    refine ⟨1,4,by decide,by decide,by decide,?_⟩
    rw [tail m 3 (by decide), tail m 4 (by decide)]
    change row 0 3 ^ 3 ≤ row m 1 ^ 1 * row 0 4 ^ 2
    rw [Nat.pow_one, show row 0 3 ^ 3 = 4492125 by decide +kernel,
      show row 0 4 ^ 2 = 108900 by decide +kernel]
    change 4492125 ≤ (11+m*2)*108900
    omega

theorem strideThreshold (m : Nat) : AllStrides.Failure (row m) 11 3 ↔ 24 ≤ m := by
  constructor
  · rintro ⟨d,hd,hd3,_,fail⟩
    have cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases cases with rfl | rfl | rfl
    · change row m 3 ^ 2 ≤ row m 2 * row m 4 at fail
      rw [two, tail m 3 (by decide), tail m 4 (by decide)] at fail
      change 27225 ≤ (55+m)*330 at fail
      omega
    · change row m 3 ^ 2 ≤ row m 1 * row m 5 at fail
      rw [tail m 3 (by decide), tail m 5 (by decide)] at fail
      change 27225 ≤ (11+m*2)*462 at fail
      omega
    · change row m 3 ^ 2 ≤ row m 0 * row m 6 at fail
      rw [tail m 3 (by decide), tail m 6 (by decide)] at fail
      exact False.elim ((show ¬ row 0 3 ^ 2 ≤ 1 * row 0 6 by decide +kernel) fail)
  · intro hm
    refine ⟨2,by decide,by decide,by decide,?_⟩
    change row m 3 ^ 2 ≤ row m 1 * row m 5
    rw [tail m 3 (by decide), tail m 5 (by decide)]
    change 27225 ≤ (11+m*2)*462
    omega

theorem unitThreshold (m : Nat) : row m 3 ^ 2 ≤ row m 2 * row m 4 ↔ 28 ≤ m := by
  rw [two, tail m 3 (by decide), tail m 4 (by decide)]
  change 27225 ≤ (55+m)*330 ↔ _
  omega

theorem pairs21 :
    ¬ AllStrides.Failure (row 21) 11 3 ∧ Exposed.Failure (row 21) 11 3 ∧
    row 21 3 ^ 3 < row 21 1 * row 21 4 ^ 2 := by
  rw [strideThreshold, chordThreshold]
  decide +kernel

theorem pairs24 :
    row 24 2 * row 24 4 < row 24 3 ^ 2 ∧ row 24 3 ^ 2 < row 24 1 * row 24 5 ∧
    AllStrides.Failure (row 24) 11 3 := by
  rw [strideThreshold]
  decide +kernel

#print axioms table
#print axioms positive
#print axioms chordThreshold
#print axioms strideThreshold
#print axioms unitThreshold
#print axioms pairs21
#print axioms pairs24
end Multipartite
