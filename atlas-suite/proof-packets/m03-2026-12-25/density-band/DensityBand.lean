import FiniteRemainders
namespace M03.DensityBand
open KFreeUpperBounds ISR.M03

def split57 (r : Nat) : Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,12,12,14,12,16,14,18,16,20,18,22,20,24,22,26,24,25,26,27].getD r 0

def cap57 (r : Nat) : Nat :=
  min 28 (remainderCap (split57 r) + remainderCap (r - split57 r))

theorem split_ok : ∀ r : Fin 57, split57 r.val ≤ r.val ∧ split57 r.val ≤ 29 ∧ r.val - split57 r.val ≤ 29 := by decide
theorem cap_le9 : ∀ r : Fin 57, 2 * cap57 r.val ≤ r.val + 9 := by decide
theorem cap_le8 : ∀ r : Fin 57, 48 ≤ r.val → 2 * cap57 r.val ≤ r.val + 8 := by decide

theorem rem29 (r : Nat) (hr : r ≤ 29) (A : Nat → Bool) (hA : IsKFree 4 r A) :
    countIn r A ≤ remainderCap r := by
  by_cases he : r = 29
  · subst r; exact u29 A hA
  · exact remainder_upper r (by omega) A hA

private theorem count_mono {n m : Nat} (h : n ≤ m) (A : Nat → Bool) :
    countIn n A ≤ countIn m A := by
  have h1 := countIn_add n (m-n) A
  rw [show n+(m-n)=m by omega] at h1
  omega

private theorem count_congr (n : Nat) (A B : Nat → Bool)
    (h : ∀ i < n, A i = B i) : countIn n A = countIn n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countIn]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
theorem rem57 (u57 : ∀ A : Nat → Bool, IsKFree 4 57 A → countIn 57 A ≤ 28)
    (r : Nat) (hr : r < 57) (A : Nat → Bool) (hA : IsKFree 4 57 A) :
    countIn r A ≤ cap57 r := by
  have hA' : IsKFree 4 r A := isKFree_mono hA (by omega)
  let j := split57 r
  let k := r-j
  have hsplit : j ≤ r ∧ j ≤ 29 ∧ k ≤ 29 := split_ok ⟨r,hr⟩
  obtain ⟨hj,hj29,hk29⟩ := hsplit
  have hjk : j+k=r := by dsimp only [k]; omega
  have h0 := rem29 j hj29 A (isKFree_mono hA' hj)
  have h1 := rem29 k hk29 (fun i => A (j+i)) (isKFree_shift hA' (by omega))
  have hc := countIn_add j k A
  rw [Nat.add_comm j k] at hjk
  have he : j+k=r := by omega
  rw [he] at hc
  apply Nat.le_min.mpr
  constructor
  · exact Nat.le_trans (count_mono (by omega) A) (u57 A hA)
  · change countIn r A ≤ remainderCap j+remainderCap k
    omega

-- Use only the finite upper certificate as an explicit premise.
-- For a short remainder, extend the same set by zeros before applying u57.
theorem remainder57 (u57 : ∀ A : Nat → Bool, IsKFree 4 57 A → countIn 57 A ≤ 28)
    (r : Nat) (hr : r < 57) (A : Nat → Bool) (hA : IsKFree 4 r A) :
    countIn r A ≤ cap57 r := by
  let B := fun i => if i < r then A i else false
  have hB : IsKFree 4 57 B := by
    intro a d hd hbound
    by_cases hlt : a+(4-1)*d < r
    · obtain ⟨j,hj,hjfalse⟩ := hA a d hd hlt
      refine ⟨j,hj,?_⟩
      have hle := Nat.add_le_add_left (Nat.mul_le_mul_right d (show j ≤ 4-1 by omega)) a
      have hsmall : a+j*d < r := by omega
      simpa [B,hsmall] using hjfalse
    · refine ⟨3,by decide,?_⟩
      simp [B, show ¬ a+3*d < r from hlt]
  have he : countIn r B = countIn r A := by
    apply count_congr
    intro i hi
    simp [B,hi]
  rw [← he]
  exact rem57 u57 r hr B hB

theorem envelope57 (u57 : ∀ A : Nat → Bool, IsKFree 4 57 A → countIn 57 A ≤ 28)
    (N : Nat) (A : Nat → Bool) (hA : IsKFree 4 N A) :
    countIn N A ≤ (N/57)*28 + cap57 (N%57) := by
  let q := N/57
  let r := N%57
  have hN : q*57+r=N := by simpa [q,r,Nat.mul_comm] using Nat.div_add_mod N 57
  have h0 : countIn (q*57) A ≤ q*28 := by
    simpa only [Nat.add_zero] using block_cover_aux u57 q 0 A (isKFree_mono hA (by omega))
  have hr : r < 57 := Nat.mod_lt N (by decide)
  have h1 := remainder57 u57 r hr (fun i => A (q*57+i)) (isKFree_shift hA (by omega))
  have h2 := countIn_add (q*57) r A
  rw [hN] at h2
  change countIn N A ≤ q*28 + cap57 r
  omega

theorem half_density_from504 (u57 : ∀ A : Nat → Bool, IsKFree 4 57 A → countIn 57 A ≤ 28)
    (N : Nat) (hN : 504 ≤ N) (A : Nat → Bool) (hA : IsKFree 4 N A) :
    2*countIn N A ≤ N := by
  have hb := envelope57 u57 N A hA
  have hm := Nat.div_add_mod N 57
  have hr : N%57 < 57 := Nat.mod_lt N (by decide)
  have h9 : 2*cap57 (N%57) ≤ N%57+9 := cap_le9 ⟨N%57,hr⟩
  by_cases hq : 9 ≤ N/57
  · omega
  · have hq8 : N/57 = 8 := by omega
    have h8pre : 48 ≤ N%57 := by omega
    have h8 : 2*cap57 (N%57) ≤ N%57+8 := cap_le8 ⟨N%57,hr⟩ h8pre
    omega

private theorem log_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

theorem q1_band_allN (u57 : ∀ A : Nat → Bool, IsKFree 4 57 A → countIn 57 A ≤ 28)
    (N : Nat) (hN : 2 ≤ N) (A : Nat → Bool) (hA : IsKFree 4 N A)
    (hp : 0 < countIn N A) (hq : N / countIn N A = 1) :
    Nat.log2 (Nat.log2 N) ≤ 2*(N/countIn N A+1) := by
  have hsmall : N < 504 := by
    by_cases hn : N < 504
    · exact hn
    · have h2 := half_density_from504 u57 N (by omega) A hA
      have hlt := (Nat.div_lt_iff_lt_mul hp).mp (show N/countIn N A < 2 by omega)
      omega
  have hh := log_mono (show N ≤ 504 by omega)
  have hh2 := log_mono hh
  have hval : Nat.log2 (Nat.log2 504) = 3 := by decide
  omega

def witness57 : List Nat := [0,1,2,4,5,7,8,9,14,15,16,18,25,26,28,29,31,33,36,39,45,48,49,50,52,53,55,56]
theorem witness57_free : IsKFree 4 57 (listToSet witness57) :=
  isKFree_of_checkKFree (by decide) (by decide)
theorem witness57_card : countIn 57 (listToSet witness57) = 28 := by decide

#print axioms split_ok
#print axioms cap_le9
#print axioms cap_le8
#print axioms envelope57
#print axioms half_density_from504
#print axioms q1_band_allN
#print axioms witness57_free
#print axioms witness57_card
end M03.DensityBand
