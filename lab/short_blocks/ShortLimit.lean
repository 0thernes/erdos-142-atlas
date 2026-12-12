import ShortDefect

/-! Tail comparisons using integer multiples. -/
namespace ShortBlocks
open ScaleGrowth
set_option maxHeartbeats 3000000

def Small (a b : Nat → Nat) := ∀ t : Nat, ∃ J, ∀ j ≥ J, t*a j ≤ b j

noncomputable def D (k j : Nat) := 2*F k j - F k (j+1)
noncomputable def Q (k n j : Nat) := r k (2*n*2^j)
noncomputable def H (k n j : Nat) :=
  n*count (pick k n) (2*n*2^j) - 2*Q k n j

theorem accumulate {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n)
    (h : Small (D k) (F k)) : Small (E k n) (F k) := by
  intro t
  obtain ⟨J,hJ⟩ := h (t+2)
  refine ⟨J+t*E k n J, ?_⟩
  intro j hj
  have back (i : Nat) (hi : t*E k n (J+i) > F k (J+i)) :
      t*E k n (J+i)+i ≤ F k (J+i)+t*E k n J := by
    induction i with
    | zero => simp
    | succ i ih =>
      let a := J+i
      have e : E k n (a+1) = E k n a + D k a := increment hk hn a
      have d : F k (a+1) + D k a = 2*F k a :=
        Nat.add_sub_of_le (double_le hk a)
      have g := hJ a (by unfold a; omega)
      rw [Nat.add_mul] at g
      have v : 1 ≤ F k a := positive (by omega) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      have step : t*E k n (a+1) + F k a + 1 ≤ t*E k n a + F k (a+1) := by
        rw [e, Nat.mul_add]
        by_cases z : D k a = 0
        · rw [z, Nat.mul_zero]; omega
        · omega
      change t*E k n (a+1) > F k (a+1) at hi
      change t*E k n (a+1) + (i+1) ≤ F k (a+1)+t*E k n J
      have pr : t*E k n a > F k a := by omega
      have prev : t*E k n a+i ≤ F k a+t*E k n J := ih pr
      omega
  apply Classical.byContradiction
  intro bad
  have z := back (j-J) (by rw [Nat.add_sub_of_le (by omega : J ≤ j)]; omega)
  rw [Nat.add_sub_of_le (by omega : J ≤ j)] at z
  omega

theorem criterion {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6) :
    Small (H k n) (Q k n) ↔ Small (D k) (F k) := by
  have q (j : Nat) : F k j ≤ Q k n j ∧ Q k n j ≤ 3*F k j := by
    have u := Nat.mul_le_mul_right (2^j) (show 4 ≤ 2*n by omega)
    have v := Nat.mul_le_mul_right (2^j) (show 2*n ≤ 12 by omega)
    have z := subadd (k:=k) (by omega) (4*2^j) (8*2^j)
    rw [show 4*2^j+8*2^j = 12*2^j by omega] at z
    have p := subadd (k:=k) (by omega) (4*2^j) (4*2^j)
    rw [show 4*2^j+4*2^j = 8*2^j by omega] at p
    have m := mono (k:=k) (by omega) v
    exact ⟨mono (by omega) u, by unfold Q F; omega⟩
  have cmp (j : Nat) : E k n j ≤ H k n j ∧ H k n j ≤ 8*E k n (j+2) := by
    have e := ends hk hn hu j
    have v := Nat.mul_le_mul_right (E k n j) (show 1 ≤ n-1 by omega)
    dsimp only at e
    unfold H Q
    omega
  constructor
  · intro h t
    obtain ⟨J,a⟩ := h (6*t)
    refine ⟨J, fun j hj => ?_⟩
    have b := a (j+1) (by omega)
    have c := (q (j+1)).2
    have u := double_le hk j
    have m : D k j ≤ H k n (j+1) := by
      have z := (cmp (j+1)).1
      have e := increment hk hn j
      unfold D
      omega
    have v := Nat.mul_le_mul_left t m
    rw [Nat.mul_assoc 6] at b
    omega
  · intro h t
    obtain ⟨J,a⟩ := accumulate hk hn h (32*t)
    refine ⟨J, fun j hj => ?_⟩
    have b := a (j+2) (by omega)
    have c := (q j).1
    have u := double_le hk j
    have p : F k (j+2) ≤ 2*F k (j+1) := double_le hk (j+1)
    have v := Nat.mul_le_mul_left t (cmp j).2
    rw [Nat.mul_assoc 32] at b
    rw [Nat.mul_left_comm t 8] at v
    omega

end ShortBlocks
#print axioms ShortBlocks.accumulate
#print axioms ShortBlocks.criterion
