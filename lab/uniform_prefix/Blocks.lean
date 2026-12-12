import Growth

/-! Dyadic blocks separated by gaps that a progression cannot cross. -/

namespace ScaleGrowth

noncomputable def T (k L : Nat) : Nat → Bool :=
  if h : 0 < k then Classical.choose (achieve h L) else fun _ => false

theorem T_free {k : Nat} (hk : 0 < k) (L : Nat) : Free k (T k L) := by
  rw [T, dite_eq_left hk]
  exact (Classical.choose_spec (achieve hk L)).1

theorem T_count {k : Nat} (hk : 0 < k) (L : Nat) : count (T k L) L = r k L := by
  rw [T, dite_eq_left hk]
  exact (Classical.choose_spec (achieve hk L)).2

def gap (k L : Nat) := (2*L-1)/(k-1)

/-- On the shell containing its last term, any progression must have step
at most the gap. Thus it cannot enter the occupied part from below. -/
theorem assemble {k : Nat} (hk : 4 ≤ k) :
    ∃ f : Nat → Bool, Free k f ∧ f 0 = true ∧
      ∀ j x : Nat, x < 2^j →
        f (2^j+x) = (if x < gap k (2^j) then false else T k (2^j) x) := by
  let f := fun n : Nat =>
    if n = 0 then true
    else
      let L := 2^n.log2
      if n-L < gap k L then false else T k L (n-L)
  have shell (j x : Nat) (hx : x < 2^j) :
      f (2^j+x) = (if x < gap k (2^j) then false else T k (2^j) x) := by
    have pos : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
    have hn : 2^j+x ≠ 0 := by omega
    have hj : (2^j+x).log2 = j := by
      rw [Nat.log2_eq_iff hn, Nat.pow_succ]
      omega
    simp only [f, ite_eq_right hn, hj, Nat.add_sub_cancel_left]
  refine ⟨f, ?_, rfl, shell⟩
  intro a d hd hit
  let b := a+(k-1)*d
  have hb : b ≠ 0 := by
    have : 0 < (k-1)*d := Nat.mul_pos (by omega) hd
    unfold b
    omega
  let j := b.log2
  let L := 2^j
  have hlo : L ≤ b := Nat.log2_self_le hb
  have hhi : b < 2*L := by
    have h : b < 2^(j+1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self j)
    rw [Nat.pow_succ, Nat.mul_comm] at h
    exact h
  have step : d ≤ gap k L := by
    apply (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).mpr
    rw [Nat.mul_comm]
    unfold b at hhi
    omega
  have occupied (n : Nat) (hn : L ≤ n) (hu : n ≤ b) (ht : f n = true) :
      gap k L ≤ n-L ∧ T k L (n-L) = true := by
    have h : f (L+(n-L)) = (if n-L < gap k L then false else T k L (n-L)) :=
      shell j (n-L) (show n-L < L by omega)
    rw [Nat.add_sub_of_le hn, ht] at h
    split at h
    · contradiction
    · exact ⟨by omega, h.symm⟩
  have start : L ≤ a := by
    apply Classical.byContradiction
    intro before
    have stay (i : Nat) (hi : i < k) : a+i*d < L := by
      induction i with
      | zero => simpa only [Nat.zero_mul, Nat.add_zero] using Nat.lt_of_not_ge before
      | succ i ih =>
        have prev := ih (by omega)
        have hu : a+i.succ*d ≤ b :=
          Nat.add_le_add_left (Nat.mul_le_mul_right d (show i.succ ≤ k-1 by omega)) a
        apply Classical.byContradiction
        intro bad
        have lower := (occupied _ (Nat.le_of_not_lt bad) hu (hit _ hi)).1
        rw [Nat.succ_mul] at lower
        omega
    have bad : b < L := stay (k-1) (by omega)
    omega
  apply T_free (k:=k) (by omega) L (a-L) d hd
  intro i hi
  have hu : a+i*d ≤ b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (show i ≤ k-1 by omega)) a
  have h := (occupied (a+i*d) (by omega) hu (hit i hi)).2
  rwa [show a-L+i*d = a+i*d-L by omega]

end ScaleGrowth

#print axioms ScaleGrowth.T_free
#print axioms ScaleGrowth.T_count
#print axioms ScaleGrowth.assemble
