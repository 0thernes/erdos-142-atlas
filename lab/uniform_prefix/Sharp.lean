import Tracking

/-! Finite upper bounds for the number of points at the end of a gap. -/
namespace ScaleGrowth
set_option maxHeartbeats 3000000

def EmptyGaps (k : Nat) (f : Nat → Bool) : Prop :=
  ∀ j x : Nat, x < gap k (2^j) → f (2^j+x) = false

private theorem gap_lt {k L : Nat} (hk : 4 ≤ k) (hl : 0 < L) :
    gap k L < L := by
  have h := Nat.mul_div_le (2*L-1) (k-1)
  have t := Nat.mul_le_mul_right (gap k L) (show 2 ≤ k-1 by omega)
  unfold gap at *
  omega

/-- At most ((k−3)m/(k−1)+1) blocks of length B are needed
to cover the usable part of the shell of length mB. -/
private theorem usable {k B m : Nat} (hk : 4 ≤ k) (hb : 0 < B) (hm : 0 < m) :
    (k-1)*r k (m*B-gap k (m*B)) ≤ ((k-3)*m+(k-1))*r k B := by
  let t := (k-3)*m/(k-1)+1
  have lt : (k-3)*m < (k-1)*t := by
    have u := Nat.div_add_mod ((k-3)*m) (k-1)
    have v := Nat.mod_lt ((k-3)*m) (show 0 < k-1 by omega)
    unfold t
    rw [Nat.mul_succ]
    omega
  have le : (k-1)*t ≤ (k-3)*m+(k-1) := by
    have u := Nat.mul_div_le ((k-3)*m) (k-1)
    unfold t
    rw [Nat.mul_succ]
    omega
  have cover : m*B-gap k (m*B) ≤ t*B := by
    have u := Nat.mul_lt_mul_of_pos_right lt hb
    rw [Nat.mul_assoc,Nat.mul_assoc] at u
    have a : (k-1)*(m*B) = (k-3)*(m*B) + 2*(m*B) := by
      rw [show k-1 = k-3+2 by omega,Nat.add_mul]
    have b : (k-1)*(m*B-t*B) ≤ 2*(m*B)-1 := by
      rw [Nat.mul_sub]
      have p := Nat.mul_pos hm hb
      omega
    have c : m*B-t*B ≤ gap k (m*B) := by
      apply (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).mpr
      rwa [Nat.mul_comm]
    omega
  have u := Nat.mul_le_mul_left (k-1) (blocks (k:=k) (by omega) cover)
  rw [← Nat.mul_assoc] at u
  exact Nat.le_trans u (Nat.mul_le_mul_right (r k B) le)

theorem shells_empty {k : Nat} {f : Nat → Bool} (hk : 4 ≤ k)
    (hf : Shells k f) : EmptyGaps k f := by
  intro j x hx
  have g := gap_lt hk (L:=2^j) (Nat.pow_pos (by decide))
  rw [hf j x (by omega),ite_eq_left hx]

theorem gap_empty {k : Nat} {f : Nat → Bool} (_hk : 4 ≤ k)
    (hf : EmptyGaps k f) (j : Nat) :
    count f (2^j + gap k (2^j)) = count f (2^j) := by
  have empty (t : Nat) (ht : t ≤ gap k (2^j)) :
      count f (2^j + t) = count f (2^j) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← Nat.add_assoc,count,ih (by omega),hf j t (by omega)]
      rfl
  exact empty _ (Nat.le_refl _)

private theorem previous {k : Nat} {f : Nat → Bool} (hk : 4 ≤ k)
    (free : Free k f) (hf : EmptyGaps k f) (b d : Nat) :
    (k-1)*count f (2^(b+d)) ≤
      ((k-3)*2^d+(d+1)*(k-1))*r k (2^b) := by
  induction d with
  | zero =>
    have t := Nat.mul_le_mul_left (k-1) (cap (by omega) (2^b) free)
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
    exact Nat.le_trans t (Nat.mul_le_mul_right _ (by omega))
  | succ d ih =>
    let L := 2^(b+d)
    have g : gap k L ≤ L := Nat.le_of_lt (gap_lt hk (Nat.pow_pos (by decide)))
    have e : L+gap k L + (L-gap k L) = 2^(b+d.succ) := by
      rw [← Nat.add_assoc b d 1, Nat.pow_succ]
      change L+gap k L+(L-gap k L) = L*2
      omega
    have c := cut f (L+gap k L) (L-gap k L)
    rw [e, gap_empty hk hf (b+d)] at c
    have a : count (fun i => f (L+gap k L+i)) (L-gap k L) ≤ r k (L-gap k L) := by
      apply cap (by omega)
      intro x t ht hit
      apply free (L+gap k L+x) t ht
      intro i hi
      rw [Nat.add_assoc]
      exact hit i hi
    have u := usable hk (B:=2^b) (m:=2^d) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    rw [Nat.mul_comm (2^d) (2^b),← Nat.pow_add] at u
    have w := Nat.mul_le_mul_left (k-1) a
    rw [c,Nat.mul_add]
    have rle : (k-1)*count (fun i => f (L+gap k L+i)) (L-gap k L) ≤
        ((k-3)*2^d+(k-1))*r k (2^b) := Nat.le_trans w u
    rw [Nat.pow_succ 2 d]
    grind only

/-- The same coefficient bounds both the prefix at a gap end and the
remaining possible gain of the finite optimum up to the next power of two. -/
theorem gap_end_bounds {k : Nat} {f : Nat → Bool} (hk : 4 ≤ k)
    (free : Free k f) (hf : EmptyGaps k f) (b d : Nat) :
    let L := 2^(b+d)
    let N := L + gap k L
    let C := (k-3)*2^d+(d+1)*(k-1)
    (k-1)*count f N ≤ C*r k (2^b) ∧
    (k-1)*r k (2*L) ≤ (k-1)*r k N + C*r k (2^b) := by
  intro L N C
  constructor
  · unfold N L
    rw [gap_empty hk hf]
    exact previous hk free hf b d
  · have g : gap k L ≤ L := Nat.le_of_lt (gap_lt hk (Nat.pow_pos (by decide)))
    have s := subadd (k:=k) (by omega) N (L-gap k L)
    rw [show N+(L-gap k L) = 2*L by unfold N; omega] at s
    have t := Nat.mul_le_mul_left (k-1) s
    rw [Nat.mul_add] at t
    have u := usable hk (B:=2^b) (m:=2^d) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    rw [Nat.mul_comm (2^d) (2^b),← Nat.pow_add] at u
    have le : (k-3)*2^d+(k-1) ≤ C := by
      unfold C
      rw [Nat.succ_mul]
      omega
    exact Nat.le_trans t (Nat.add_le_add_left (Nat.le_trans u (Nat.mul_le_mul_right _ le)) _)

#print axioms shells_empty
#print axioms gap_empty
#print axioms gap_end_bounds
end ScaleGrowth
