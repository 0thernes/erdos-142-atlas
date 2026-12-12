import ShortPrefix

/-! The gap-end comparison for every free set omitting the prescribed intervals. -/
namespace ShortBlocks
open ScaleGrowth

def SameGaps (n : Nat) (f : Nat → Bool) : Prop :=
  ∀ j t : Nat, width n (2^j) ≤ t → t < 2*n*2^j → f t = false

theorem same_pick {k n : Nat} (hn : 3 ≤ n) : SameGaps n (pick k n) := by
  intro j t lo hi
  have h := (geom (w:=2^j) hn).2.1
  rw [on_block lo (by omega), ite_eq_left hi]

private theorem gap_count {n : Nat} (hn : 3 ≤ n) {f : Nat → Bool}
    (hg : SameGaps n f) (j : Nat) :
    count f (2*n*2^j) = count f (width n (2^j)) := by
  have flat (s : Nat) (h : width n (2^j) + s ≤ 2*n*2^j) :
      count f (width n (2^j) + s) = count f (width n (2^j)) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [← Nat.add_assoc, count, hg j _ (by omega) (by omega), ih (by omega)]
      rfl
  have e := (geom (w:=2^j) hn).2.2
  exact e ▸ flat ((n-2)*2^j) (Nat.le_of_eq e)

/-- Up to any gap end, a competitor can gain only in the initial interval. -/
theorem competitor {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) {f : Nat → Bool}
    (hf : Free k f) (hg : SameGaps n f) (j : Nat) :
    count f (2*n*2^j) ≤ mass k n j + (n-2) := by
  induction j with
  | zero =>
    rw [gap_count hn hg, base hn, Nat.pow_zero, width, Nat.mul_one]
    have h := count_le f (n+2)
    omega
  | succ j ih =>
    have pos : 0 < k := by omega
    have e : width n (2^(j+1)) = 2*n*2^j + 4*2^j := by
      rw [(geom hn).2.1]
      unfold width
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have local_cap : count (fun x => f (2*n*2^j+x)) (4*2^j) ≤ r k (4*2^j) := by
      apply cap pos
      intro a d hd hit
      apply hf (2*n*2^j+a) d hd
      intro i hi
      rw [Nat.add_assoc]
      exact hit i hi
    rw [gap_count hn hg, e, cut, next pos hn]
    omega

end ShortBlocks

#print axioms ShortBlocks.same_pick
#print axioms ShortBlocks.competitor
