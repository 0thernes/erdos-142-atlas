import Blocks

/-! Leave a gap before a complete optimizer of length 4w. -/
namespace ShortBlocks
open ScaleGrowth
set_option maxHeartbeats 1500000

def width (n w : Nat) := (n+2)*w

theorem locate {n t : Nat} (ht : n+2 ≤ t) :
    width n (2^((t/(n+2)).log2)) ≤ t ∧ t < 2*width n (2^((t/(n+2)).log2)) := by
  have u : 1 ≤ t/(n+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h := Nat.log2_self_le (show t/(n+2) ≠ 0 by omega)
  have l := (Nat.le_div_iff_mul_le (by omega)).mp h
  have v := (Nat.log2_lt (show t/(n+2) ≠ 0 by omega)).mp (Nat.lt_succ_self _)
  have b := (Nat.div_lt_iff_lt_mul (by omega)).mp v
  rw [Nat.pow_succ, Nat.mul_right_comm] at b
  unfold width
  rw [Nat.mul_comm (n+2), Nat.mul_comm 2]
  exact ⟨l,b⟩

noncomputable def pick (k n t : Nat) : Bool :=
  if t < n+2 then decide (t < 4)
  else
    let w := 2^((t/(n+2)).log2)
    if t < 2*n*w then false else T k (4*w) (t-2*n*w)

theorem on_block {k n j t : Nat} (lo : width n (2^j) ≤ t)
    (hi : t < 2*width n (2^j)) :
    pick k n t = (if t < 2*n*2^j then false else T k (4*2^j) (t-2*n*2^j)) := by
  unfold width at lo hi
  have h := Nat.mul_le_mul_left (n+2) (show 1 ≤ (2:Nat)^j from Nat.pow_pos (by decide))
  have e : (t/(n+2)).log2 = j := by
    have p : 1 ≤ t/(n+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [Nat.log2_eq_iff (by omega),Nat.le_div_iff_mul_le (by omega),
      Nat.div_lt_iff_lt_mul (by omega), Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (2^j)]
    omega
  simp only [pick, ite_eq_right (show ¬ t < n+2 by omega), e]

theorem geom {n w : Nat} (hn : 3 ≤ n) :
    width n w ≤ 2*n*w ∧ 2*n*w+4*w = 2*width n w ∧
    width n w+(n-2)*w = 2*n*w := by
  unfold width
  rw [Nat.add_mul, Nat.mul_assoc 2 n, Nat.sub_mul]
  have e := Nat.mul_le_mul_right w hn
  omega

theorem free {k n : Nat} (hk : 5 ≤ k) (hn : 3 ≤ n)
    (hc : 2*(n+2) ≤ (k-1)*(n-2)) : Free k (pick k n) := by
  intro a d hd hit
  let b := a+(k-1)*d
  have hb := hit (k-1) (by omega)
  change pick k n b = true at hb
  have h : n+2 ≤ b := by
    apply Classical.byContradiction
    intro h
    have u := Nat.mul_le_mul_left (k-1) hd
    simp only [pick, ite_eq_left (show b < n+2 by omega), decide_eq_true_eq] at hb
    unfold b at hb
    omega
  let j := (b/(n+2)).log2
  let w := 2^j
  let B := width n w
  let M := 2*n*w
  obtain ⟨h1,h2⟩ : B ≤ b ∧ b < 2*B := locate h
  obtain ⟨g1,g2,g3⟩ : B ≤ M ∧ M+4*w = 2*B ∧ B+(n-2)*w = M := geom hn
  have step : d ≤ (n-2)*w := by
    have e := Nat.mul_le_mul_right w hc
    rw [Nat.mul_assoc, Nat.mul_assoc (k-1)] at e
    change 2*B ≤ (k-1)*((n-2)*w) at e
    exact Nat.le_of_mul_le_mul_left (show (k-1)*d ≤ (k-1)*((n-2)*w) by
      unfold b at h2
      omega) (by omega)
  have occupy (t : Nat) (l : B ≤ t) (u : t ≤ b) (ht : pick k n t = true) :
      M ≤ t ∧ T k (4*w) (t-M) = true := by
    have e : pick k n t = (if t < M then false else T k (4*w) (t-M)) :=
      on_block l (by change t < 2*B; omega)
    rw [ht] at e
    split at e
    · contradiction
    · exact ⟨by omega,e.symm⟩
  have start : M ≤ a := by
    apply Classical.byContradiction
    intro before
    have first : a < B := by
      have v : a ≤ b := Nat.le_add_right _ _
      apply Classical.byContradiction
      intro bad
      exact before (occupy a (Nat.le_of_not_lt bad) v (by simpa using hit 0 (by omega))).1
    have stay (i : Nat) (hi : i < k) : a+i*d < B := by
      induction i with
      | zero => simpa only [Nat.zero_mul,Nat.add_zero] using first
      | succ i ih =>
        have prev := ih (by omega)
        have le : a+i.succ*d ≤ b :=
          Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i.succ ≤ k-1)) a
        apply Classical.byContradiction
        intro bad
        have lower := (occupy _ (Nat.le_of_not_lt bad) le (hit _ hi)).1
        rw [Nat.succ_mul] at lower
        omega
    exact Nat.not_lt_of_ge h1 (stay (k-1) (by omega))
  apply T_free (k:=k) (by omega) (4*w) (a-M) d hd
  intro i hi
  have le : a+i*d ≤ b := Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i ≤ k-1)) a
  have v := (occupy _ (by omega) le (hit i hi)).2
  rwa [show a-M+i*d = a+i*d-M by omega]

end ShortBlocks
#print axioms ShortBlocks.free
