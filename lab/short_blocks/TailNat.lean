import ShortLimit
import GapFamily

/-! The integer form of the sharp lower limit for a common family of gaps. -/
namespace ShortBlocks
open ScaleGrowth
set_option maxHeartbeats 3200000

def AbovePowers (k : Nat) : Prop :=
  ∀ a b : Nat, a < 2*b → ∀ C : Nat, ∃ i : Nat, C*a^i < r k (2^i)*b^i

/-- Large relative excess forever would force subcritical growth. -/
theorem late {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (growth : AbovePowers k)
    (t J : Nat) : ∃ j ≥ J, t*E k n j < F k j := by
  apply Classical.byContradiction
  intro bad
  have step (m : Nat) (hm : J ≤ m) :
      mass k n (m+1)*(t+1) ≤ mass k n m*(2*t+1) := by
    have v : F k m ≤ t*E k n m := Nat.le_of_not_lt (fun h => bad ⟨m,hm,h⟩)
    have s := mass_eq hk hn m
    have b : mass k n (m+1) = mass k n m + F k m := next (by omega) hn m
    rw [b,s, Nat.two_mul t]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ t]
    omega
  have it (i : Nat) :
      mass k n (J+i)*(t+1)^i ≤ mass k n J*(2*t+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, Nat.pow_succ,Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm (mass k n (J+i+1))]
      have a := Nat.mul_le_mul_right ((t+1)^i) (step (J+i) (by omega))
      refine Nat.le_trans a ?_
      rw [Nat.mul_right_comm, ← Nat.mul_assoc (mass k n J)]
      exact Nat.mul_le_mul_right _ ih
  obtain ⟨i,hi⟩ := growth (2*t+1) (t+1) (by omega) (mass k n J)
  have u : 2^i ≤ 4*2^(J+i) := by
    rw [Nat.pow_add]
    have v := Nat.mul_le_mul_right (2^i) (show 1 ≤ (2:Nat)^J from Nat.pow_pos (by decide))
    omega
  have w := Nat.le_trans (mono (k:=k) (by omega) u) (full_le (by omega) hn (J+i))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ w) (it i)) hi

/-- At arbitrarily late common lengths all competitors satisfy the upper
approximation. One threshold works for the entire family of sets. -/
def CommonUpper (k n : Nat) : Prop :=
  ∀ t J : Nat, ∃ j ≥ J, J ≤ 2*n*2^j ∧
    ∀ f : Nat → Bool, Free k f → SameGaps n f →
      t*(n*count f (2*n*2^j)) ≤ (2*t+1)*r k (2*n*2^j)

theorem bottleneck {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (hu : n ≤ 6)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) (growth : AbovePowers k) : CommonUpper k n := by
  intro t J
  obtain ⟨u,huge,small⟩ := late hk hn growth (64*t) (J+2*(t*(n*(n-2)))+2)
  let j := u-2
  have e : u = j+2 := by unfold j; omega
  rw [e] at small huge
  let M := 2*n*2^j
  have c : count (pick k n) M = mass k n j := read_block hn (x:=0) (by omega)
  have l : j+4 ≤ mass k n j := infinite hk hn j
  have a := cap (k:=k) (by omega) M (free hk hn hc)
  have b := count_le (pick k n) M
  refine ⟨j,by omega,show J ≤ M by omega,?_⟩
  intro f hf hg
  have bound : count f M ≤ mass k n j + (n-2) := competitor hk hn hf hg j
  have s : n*count (pick k n) M ≤ 2*r k M + 8*E k n (j+2) := (ends hk hn hu j).2
  have v := Nat.mul_le_mul_right (2^j) (show 4 ≤ 2*n by omega)
  have w : F k j ≤ r k M := mono (by omega) v
  have d := double_le hk j
  have d' : F k (j+2) ≤ 2*F k (j+1) := double_le hk (j+1)
  rw [Nat.mul_assoc 64] at small
  rw [c] at s
  have z := Nat.mul_le_mul_left n bound
  rw [Nat.mul_add] at z
  have h := Nat.mul_le_mul_left t (Nat.le_trans z (Nat.add_le_add_right s _))
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm t 2, Nat.mul_left_comm t 8] at h
  change t*(n*count f M) ≤ (2*t+1)*r k M
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2]
  omega

end ShortBlocks
#print axioms ShortBlocks.late
#print axioms ShortBlocks.bottleneck
