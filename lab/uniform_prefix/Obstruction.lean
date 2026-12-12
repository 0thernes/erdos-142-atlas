import Growth

/-!
# A two-prefix obstruction for lengths congruent to three modulo six

All counts use [0,n). A single free set cannot realize both finite
optima at 2k−1 and 3k−1. The loss is witnessed at one of those two sizes.
-/

namespace ScaleGrowth

set_option maxHeartbeats 2000000

private theorem missed {k : Nat} {f : Nat → Bool} (hf : Free k f)
    (a d : Nat) (hd : 0 < d) :
    ∃ i, i < k ∧ f (a+i*d) = false := by
  apply Classical.byContradiction
  intro bad
  apply hf a d hd
  intro i hi
  cases h : f (a+i*d) with
  | true => rfl
  | false => exact False.elim (bad ⟨i,hi,h⟩)

private theorem step_bound {k a d n : Nat}
    (fin : a+(k-1)*d < n) (b : Nat) (hb : n ≤ (k-1)*b) : d < b := by
  by_cases h : b ≤ d
  · have u := Nat.mul_le_mul_left (k-1) h
    omega
  · omega

private theorem tick (i n : Nat) :
    (if i < n+1 then 1 else 0) = (if i < n then 1 else 0) + (if i = n then 1 else 0) := by
  split <;> split <;> split <;> omega

private theorem three_missing (n : Nat) (f : Nat → Bool) (x y z : Nat)
    (fx : f x = false) (fy : f y = false) (fz : f z = false)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    count f n + (if x < n then 1 else 0) + (if y < n then 1 else 0) +
      (if z < n then 1 else 0) ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,tick x n,tick y n,tick z n]
    by_cases h : f n = true
    · have nx : x ≠ n := by intro e; rw [e,h] at fx; contradiction
      have ny : y ≠ n := by intro e; rw [e,h] at fy; contradiction
      have nz : z ≠ n := by intro e; rw [e,h] at fz; contradiction
      simp only [h, Bool.toNat_true, ite_eq_right nx, ite_eq_right ny, ite_eq_right nz]
      omega
    · have hh : f n = false := by cases h' : f n <;> simp_all
      simp only [hh, Bool.toNat_false]
      have q : (if x = n then 1 else 0) + (if y = n then 1 else 0) +
          (if z = n then 1 else 0) ≤ 1 := by
        split <;> split <;> split <;> omega
      omega

private theorem three_omissions (n : Nat) (f : Nat → Bool) (x y z : Nat)
    (survive : ∀ i, i < n → i ≠ x → i ≠ y → i ≠ z → f i = true) :
    n ≤ count f n + (if x < n then 1 else 0) + (if y < n then 1 else 0) +
      (if z < n then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := ih (by intro i hi; exact survive i (by omega))
    rw [count,tick x n,tick y n,tick z n]
    by_cases e : n = x ∨ n = y ∨ n = z
    · have q : 1 ≤ (if x = n then 1 else 0) + (if y = n then 1 else 0) +
          (if z = n then 1 else 0) := by
        split <;> split <;> split <;> omega
      omega
    · have a := survive n (by omega) (by omega) (by omega) (by omega)
      simp only [a,Bool.toNat_true]
      omega

private theorem single_hole {k t : Nat} (_ht : 1 ≤ t) (eq : k = 6*t+3) :
    2*k-2 ≤ r k (2*k-1) := by
  let f := fun x : Nat => decide (x < 2*k-1 ∧ x ≠ k-1)
  have hf : Free k f := by
    intro a d hd allIn
    have ok (i : Nat) (hi : i < k) :
        a+i*d < 2*k-1 ∧ a+i*d ≠ k-1 := of_decide_eq_true (allIn i hi)
    have fin := (ok (k-1) (by omega)).1
    have bd := step_bound (k:=k) fin 3 (by omega)
    by_cases h : d = 1
    · subst d
      have no := (ok (k-1-a) (by omega)).2
      omega
    · have h' : d = 2 := by omega
      subst d
      have no := (ok (3*t+1) (by omega)).2
      omega
  have lb := three_omissions (2*k-1) f (k-1) (2*k) (2*k)
    (by intro i hi ne _ _; exact decide_eq_true ⟨hi,ne⟩)
  have u := cap (by omega) (2*k-1) hf
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at lb
  omega

private theorem alternative {k t : Nat} (ht : 1 ≤ t) (eq : k = 6*t+3) :
    3*k-4 ≤ r k (3*k-1) := by
  let f := fun x : Nat => decide (x < 3*k-1 ∧ x ≠ k-1 ∧ x ≠ 2*k-3 ∧ x ≠ 3*k-5)
  have hf : Free k f := by
    intro a d hd allIn
    have ok (i : Nat) (hi : i < k) :
        a+i*d < 3*k-1 ∧ a+i*d ≠ k-1 ∧ a+i*d ≠ 2*k-3 ∧ a+i*d ≠ 3*k-5 :=
      of_decide_eq_true (allIn i hi)
    have fin := (ok (k-1) (by omega)).1
    have bd := step_bound (k:=k) fin 4 (by omega)
    by_cases h : d = 1
    · subst d
      by_cases e : a ≤ k-1
      · have no := ok (k-1-a) (by omega)
        omega
      by_cases e' : a ≤ 2*k-3
      · have no := ok (2*k-3-a) (by omega)
        omega
      have no := ok (3*k-5-a) (by omega)
      omega
    by_cases h' : d = 2
    · subst d
      by_cases e : a%2 = 0
      · have no := ok ((k-1-a)/2) (by omega)
        omega
      have no := ok ((2*k-3-a)/2) (by omega)
      omega
    have h'' : d = 3 := by omega
    subst d
    by_cases e : a = 0
    · have no := ok (4*t+1) (by omega)
      omega
    have no := ok (6*t+1) (by omega)
    omega
  have lb := three_omissions (3*k-1) f (k-1) (2*k-3) (3*k-5)
    (by intro i hi x y z; exact decide_eq_true ⟨hi,x,y,z⟩)
  have u := cap (by omega) (3*k-1) hf
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)] at lb
  omega

private theorem cut_at {k n : Nat} {f : Nat → Bool} (hf : Free k f)
    (hk : 2 ≤ k) : count (fun x => f (n+x)) k ≤ k-1 := by
  rw [← first_loss hk]
  apply cap (by omega)
  intro a d hd present
  apply hf (n+a) d hd
  intro i hi
  rw [Nat.add_assoc]
  exact present i hi

private theorem long_suffix {k t : Nat} {f : Nat → Bool}
    (_ht : 1 ≤ t) (eq : k = 6*t+3) (hf : Free k f)
    (opt : 2*k-2 ≤ count f (2*k-1)) : count f (3*k-1) ≤ 3*k-5 := by
  have h₁ := cut f (k-1) k
  have h₂ := cut f k (k-1)
  rw [show k-1+k = 2*k-1 by omega] at h₁
  rw [show k+(k-1) = 2*k-1 by omega] at h₂
  have b₁ := cut_at (n:=k-1) hf (by omega)
  have b₂ := cap (by omega) k hf
  rw [first_loss (by omega)] at b₂
  have b₃ := count_le f (k-1)
  have b₄ := count_le (fun x => f (k+x)) (k-1)
  have left : count f (k-1) = k-1 := by omega
  have right : count (fun x => f (k+x)) (k-1) = k-1 := by omega
  have force (x : Nat) (miss : f x = false) (hx : x ≠ k-1) : 2*k-1 ≤ x := by
    by_cases e : x < k-1
    · have a := count_all left x e
      rw [miss] at a
      contradiction
    by_cases g : x < 2*k-1
    · have a := count_all right (x-k) (by omega)
      change f (k+(x-k)) = true at a
      rw [show k+(x-k) = x by omega, miss] at a
      contradiction
    · omega
  obtain ⟨i,hi,fi⟩ := missed hf k 1 (by omega)
  obtain ⟨j,hj,fj⟩ := missed hf 0 3 (by omega)
  obtain ⟨l,hl,fl⟩ := missed hf 1 3 (by omega)
  have gi := force _ fi (by omega)
  have gj := force _ fj (by omega)
  have gl := force _ fl (by omega)
  have a := three_missing k (fun x => f (2*k-1+x))
    (k+i*1-(2*k-1)) (0+j*3-(2*k-1)) (1+l*3-(2*k-1))
    (by rw [Nat.add_sub_of_le gi]; exact fi)
    (by rw [Nat.add_sub_of_le gj]; exact fj)
    (by rw [Nat.add_sub_of_le gl]; exact fl)
    (by omega) (by omega) (by omega)
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)] at a
  have c := cut f (2*k-1) k
  rw [show 2*k-1+k = 3*k-1 by omega] at c
  omega

/-- The two exact finite optima. -/
theorem obstruction_values {k t : Nat} (ht : 1 ≤ t) (eq : k = 6*t+3) :
    r k (2*k-1) = 2*k-2 ∧ r k (3*k-1) = 3*k-4 := by
  have a := single_hole ht eq
  have b := alternative ht eq
  have u := subadd (k:=k) (by omega) (k-1) k
  rw [show k-1+k = 2*k-1 by omega,full (k:=k) (n:=k-1) (by omega),first_loss (by omega)] at u
  obtain ⟨f,hf,ef⟩ := achieve (k:=k) (by omega) (3*k-1)
  have c := cut f (2*k-1) k
  rw [show 2*k-1+k = 3*k-1 by omega] at c
  have tail := cut_at (n:=2*k-1) hf (by omega)
  by_cases good : 2*k-2 ≤ count f (2*k-1)
  · have g := long_suffix ht eq hf good
    omega
  · omega

/-- One of the two prefixes loses at least one point. -/
theorem obstruction {k t : Nat} {f : Nat → Bool} (ht : 1 ≤ t)
    (eq : k = 6*t+3) (hf : Free k f) :
    count f (2*k-1) < r k (2*k-1) ∨ count f (3*k-1) < r k (3*k-1) := by
  obtain ⟨a,b⟩ := obstruction_values ht eq
  by_cases good : 2*k-2 ≤ count f (2*k-1)
  · have g := long_suffix ht eq hf good
    omega
  · omega

/-- Relative form with positive denominators, including both candidate lengths. -/
theorem obstruction_relative {k t : Nat} {f : Nat → Bool} (ht : 1 ≤ t)
    (eq : k = 6*t+3) (hf : Free k f) :
    ∃ n, (n = 2*k-1 ∨ n = 3*k-1) ∧ 0 < r k n ∧
      r k n ≤ (3*k-4) * (r k n - count f n) := by
  obtain ⟨a,b⟩ := obstruction_values ht eq
  have ratio (n : Nat) (u : r k n ≤ 3*k-4) (d : count f n < r k n) :
      r k n ≤ (3*k-4) * (r k n - count f n) :=
    Nat.le_trans u (Nat.le_mul_of_pos_right _ (by omega))
  rcases obstruction ht eq hf with d | d
  · exact ⟨2*k-1,Or.inl rfl,by omega,ratio _ (by omega) d⟩
  · exact ⟨3*k-1,Or.inr rfl,by omega,ratio _ (by omega) d⟩

#print axioms obstruction_values
#print axioms obstruction
#print axioms obstruction_relative
end ScaleGrowth
