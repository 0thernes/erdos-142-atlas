import ShortSum

/-! All positive prefixes of a single infinite set. -/
namespace ShortBlocks
open ScaleGrowth
set_option maxHeartbeats 2000000

theorem inside {k n : Nat} (hk : 0 < k) (hn : 3 ≤ n) (j x : Nat)
    (hx : x ≤ 4*2^j) :
    2*r k (2*n*2^j+x) ≤ n*mass k n j + 2*count (T k (4*2^j)) x := by
  let L := 4*2^j
  let M := 2*n*2^j
  obtain ⟨e,g,_⟩ : width n (2^j) ≤ M ∧ M+L = 2*width n (2^j) ∧
      width n (2^j)+(n-2)*2^j = M := geom hn
  have c := scaled hk hn j (M+x-L) (L-x) (by change _ = M; change x ≤ L at hx; omega)
  have z := subadd hk (M+x-L) L
  rw [Nat.sub_add_cancel (show L ≤ M+x by omega)] at z
  have a : count (T k L) L ≤ count (T k L) x + r k (L-x) := by
    have s := cut (T k L) x (L-x)
    rw [Nat.add_sub_of_le hx] at s
    rw [s]
    apply Nat.add_le_add_left
    apply cap hk
    intro b d hd hit
    apply T_free hk L (x+b) d hd
    intro i hi
    rw [Nat.add_assoc]
    exact hit i hi
  rw [T_count hk] at a
  change 2*r k (M+x) ≤ n*mass k n j + 2*count (T k L) x
  omega

theorem every {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (t : Nat) :
    2*r k t ≤ n*count (pick k n) t := by
  have pos : 0 < k := by omega
  by_cases early : t < n+2
  · have e : count (pick k n) t = min 4 t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [count, ih (by omega), pick, ite_eq_left (by omega)]
        by_cases lt : t < 4
        · simp only [decide_eq_true lt]; simp [Bool.toNat]; omega
        · simp only [decide_eq_false lt]; simp [Bool.toNat]; omega
    rw [e]
    have v := ceiling pos t
    by_cases h : t ≤ 4
    · rw [Nat.min_eq_right h]
      have u := Nat.mul_le_mul_right t hn
      omega
    · rw [Nat.min_eq_left (by omega)]
      omega
  let j := (t/(n+2)).log2
  obtain ⟨lo,hi⟩ : width n (2^j) ≤ t ∧ t < 2*width n (2^j) :=
    locate (Nat.le_of_not_lt early)
  have g := (geom (w:=2^j) hn).2.1
  by_cases gap : t ≤ 2*n*2^j
  · have p := inside pos hn j 0 (by omega)
    simp only [count,Nat.add_zero,Nat.mul_zero] at p
    have m := mono pos gap
    have l := cut (pick k n) (width n (2^j)) (t-width n (2^j))
    rw [Nat.add_sub_of_le lo] at l
    exact Nat.le_trans (show 2*r k t ≤ n*mass k n j by omega)
      (Nat.mul_le_mul_left n (by unfold mass; omega))
  · let x := t-2*n*2^j
    have h : x ≤ 4*2^j := by unfold x; omega
    have p := inside pos hn j x h
    have v := Nat.mul_le_mul_right (count (T k (4*2^j)) x) hn
    rw [show t = 2*n*2^j+x by unfold x; omega, read_block hn h, Nat.mul_add n (mass k n j)]
    omega

theorem infinite {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n) (j : Nat) :
    j+4 ≤ count (pick k n) (width n (2^j)) := by
  change j+4 ≤ mass k n j
  induction j with
  | zero => rw [base hn]; decide
  | succ j ih =>
    have a : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
    have b := positive (k:=k) (by omega) (show 1 ≤ 4*2^j by omega)
    rw [next (by omega) hn]
    omega

def Tracks (k n : Nat) : Prop :=
  ∃ f : Nat → Bool, Free k f ∧ (∀ m : Nat, ∃ t, m ≤ count f t) ∧
    ∀ t : Nat, 2*r k t ≤ n*count f t

theorem track {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) : Tracks k n :=
  ⟨pick k n, free hk hn hc, fun m => ⟨_, Nat.le_trans (Nat.le_add_right m 4)
    (infinite hk hn m)⟩, every hk hn⟩

theorem thirds {k : Nat} (h : 5 ≤ k) : Tracks k 6 := track h (by decide) (by omega)
theorem two_fifths {k : Nat} (h : 6 ≤ k) : Tracks k 5 := track (by omega) (by decide) (by omega)
theorem half {k : Nat} (h : 7 ≤ k) : Tracks k 4 := track (by omega) (by decide) (by omega)
theorem two_thirds {k : Nat} (h : 11 ≤ k) : Tracks k 3 := track (by omega) (by decide) (by omega)

end ShortBlocks
#print axioms ShortBlocks.inside
#print axioms ShortBlocks.every
#print axioms ShortBlocks.infinite
#print axioms ShortBlocks.track
#print axioms ShortBlocks.thirds
#print axioms ShortBlocks.two_fifths
#print axioms ShortBlocks.half
#print axioms ShortBlocks.two_thirds
