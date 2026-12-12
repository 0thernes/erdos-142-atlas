import ShortPrefix

/-! The gap-end excess and the accumulated doubling deficit. -/
namespace ShortBlocks
open ScaleGrowth
set_option maxHeartbeats 2000000

noncomputable def F (k j : Nat) := r k (4*2^j)
noncomputable def E (k n j : Nat) := mass k n j - F k j

theorem mass_eq {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (j : Nat) :
    mass k n j = F k j + E k n j :=
  (Nat.add_sub_of_le (full_le (by omega : 0 < k) hn j)).symm

theorem double_le {k : Nat} (hk : 5 ≤ k) (j : Nat) :
    F k (j+1) ≤ 2*F k j := by
  unfold F
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, Nat.two_mul]
  exact subadd (by omega) _ _

theorem increment {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (j : Nat) :
    E k n (j+1) = E k n j + (2*F k j - F k (j+1)) := by
  have a := mass_eq hk hn j
  have b := mass_eq hk hn (j+1)
  have c := double_le hk j
  rw [next (by omega) hn] at b
  change mass k n j + F k j = _ at b
  omega

theorem ends {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6) (j : Nat) :
    let N := 2*n*2^j
    let s := count (pick k n) N
    2*r k N + (n-1)*E k n j ≤ n*s ∧ n*s ≤ 2*r k N + 8*E k n (j+2) := by
  intro N s
  let L := 4*2^j
  have eq : s = mass k n j := read_block hn (x:=0) (by omega)
  have ma := mass_eq hk hn j
  have mb := mass_eq hk hn (j+2)
  have m := next (k:=k) (by omega) hn j
  have p := next (k:=k) (by omega) hn (j+1)
  have pos : 0 < k := by omega
  have halfL := two_parts pos hn j (2*2^j) (2*2^j) (by omega)
  have halfU := subadd pos (2*2^j) (2*2^j)
  rw [show 2*2^j+2*2^j = 4*2^j by omega] at halfU
  have d := double_le hk j
  have d' := double_le hk (j+1)
  change F k (j+2) ≤ 2*F k (j+1) at d'
  have sub (a b c : Nat) (e : a+b = c) : r k c ≤ r k a + r k b := e ▸ subadd pos a b
  have h6 := sub L (2*2^j) (6*2^j) (by unfold L; omega)
  have h10 := sub L (6*2^j) (10*2^j) (by unfold L; omega)
  have h12 := sub L (8*2^j) (12*2^j) (by unfold L; omega)
  have h16 := sub (6*2^j) (10*2^j) (16*2^j) (by omega)
  have l16 := sub L (12*2^j) (16*2^j) (by unfold L; omega)
  have f1 : F k (j+1) = r k (8*2^j) := by unfold F; rw [Nat.pow_succ]; congr 1; omega
  have f2 : F k (j+2) = r k (16*2^j) := by unfold F; rw [Nat.pow_succ,Nat.pow_succ]; congr 1; omega
  change mass k n (j+2) = mass k n (j+1) + F k (j+1) at p
  change mass k n (j+1) = mass k n j + F k j at m
  unfold L at *
  unfold N
  have fl : F k j = r k (4*2^j) := rfl
  have cases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h|h|h|h <;> subst n <;> simp only [Nat.reduceMul, Nat.reduceSub] <;> omega

end ShortBlocks
#print axioms ShortBlocks.increment
#print axioms ShortBlocks.ends
