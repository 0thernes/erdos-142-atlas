import State
set_option autoImplicit false

namespace Strict
open Uniform Burst

open Classical in
/-- Prefer a paired extension whenever one exists. -/
noncomputable def w : Nat → Nat × List Nat
  | 0 => (1,[0])
  | i+1 =>
    let p := w i
    if h : Can p.1 p.2 then (11*p.1, Classical.choose h)
    else (3*p.1, single p.1 p.2)

noncomputable def M (i : Nat) := (w i).1
noncomputable def S (i : Nat) := (w i).2
noncomputable def G (i : Nat) := gamma (M i) (S i).length

theorem walk_start : M 0 = 1 := rfl

private theorem walk_step (i : Nat) :
    (M (i+1) = 11*M i ∧ Pair (M i) (S i) (S (i+1))) ∨
    (M (i+1) = 3*M i ∧ S (i+1) = single (M i) (S i) ∧ ¬ Can (M i) (S i)) := by
  classical
  unfold M S
  rw [w]
  by_cases h : Can (w i).1 (w i).2
  · rw [dite_eq_left h]
    exact .inl ⟨rfl, Classical.choose_spec h⟩
  · rw [dite_eq_right h]
    exact .inr ⟨rfl,rfl,h⟩

theorem walk_valid (i : Nat) : Valid (M i) (S i) := by
  induction i with
  | zero =>
    change Valid 1 [0]
    refine ⟨by decide, by simp [Good, Free], ?_, ?_⟩
    · intro x hx
      have := r_le x
      have := r_le (1-x)
      simp only [List.length_singleton]
      omega
    · have := r_le 1
      simp only [gamma, List.length_singleton]
      omega
  | succ i ih =>
    rcases walk_step i with ⟨e,h⟩ | ⟨e,f,_⟩
    · rw [e]
      exact h.1
    · rw [e,f]
      exact singleValid ih

theorem walk_ini : r (M 0) ≤ 10*G 0 := by
  have hp : 0 < G 0 := (walk_valid 0).plus
  have := r_le (M 0)
  have := walk_start
  omega

theorem walk_rate (i : Nat) : r (M (i+1)) ≤ 11*r (M i) := by
  apply Nat.le_trans _ (mul_le 11 (M i))
  apply mono
  rcases walk_step i with ⟨e,_⟩ | ⟨e,_⟩ <;> omega

theorem walk_small (i : Nat) (h : 10*G (i+1) < r (M (i+1))) :
    M (i+1) = 3*M i ∧ G (i+1) = G i + 2*d (M i) ∧ ¬ Can (M i) (S i) := by
  rcases walk_step i with ⟨e,hp⟩ | ⟨e,f,hc⟩
  · unfold G at h
    rw [e] at h
    exact False.elim (Nat.not_lt_of_le hp.2.2.1 h)
  · refine ⟨e,?_,hc⟩
    unfold G
    rw [e,f]
    exact singleEq (walk_valid i)

private theorem walk_transition (i : Nat) :
    3*M i ≤ M (i+1) ∧ S i ⊆ S (i+1) ∧
    Covers (M i) (M (i+1)) (S i).length (S (i+1)) := by
  rcases walk_step i with ⟨e,p⟩ | ⟨e,f,_⟩
  · rw [e]
    exact ⟨by omega,p.2.1,p.2.2.2⟩
  · rw [e,f]
    exact ⟨Nat.le_refl _,fun _ hx => List.mem_append.mpr (.inl hx),singleCovers (walk_valid i)⟩

private theorem walk_nested {i j : Nat} (h : i ≤ j) : S i ⊆ S j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact fun _ hx => hx
  | succ k ih => exact fun _ hx => (walk_transition (i+k)).2.1 (ih hx)

private theorem walk_window (n : Nat) (hn : 0 < n) :
    ∃ i, M i ≤ n ∧ n ≤ M (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨0,Nat.le_refl _,(walk_valid 1).pos⟩
    obtain ⟨i,lo,hi⟩ := ih (by omega)
    by_cases h : n+1 ≤ M (i+1)
    · exact ⟨i,by omega,h⟩
    · have := (walk_transition (i+1)).1
      exact ⟨i+1,by omega,by omega⟩

private theorem walk_size (i : Nat) : i < r (M i) := by
  induction i with
  | zero => exact r_pos _ (walk_valid _).pos
  | succ i ih =>
    have := Nat.le_trans (double (M i)) (mono (walk_transition i).1)
    omega

private def unionWalk (x : Nat) : Prop := ∃ i, x ∈ S i

private theorem walk_unbounded (K : Nat) : ∃ x, K ≤ x ∧ unionWalk x := by
  have large : K < (S (2*K)).length := by
    have := walk_size (2*K)
    have h := (walk_valid (2*K)).plus
    unfold gamma at h
    omega
  apply Classical.byContradiction
  intro h
  have sub : S (2*K) ⊆ List.range K := by
    intro x hx
    exact List.mem_range.mpr (Nat.lt_of_not_le (fun le => h ⟨x,le,2*K,hx⟩))
  have le := (walk_valid (2*K)).good.1.length_le_of_subset sub
  rw [List.length_range] at le
  omega

private theorem walk_density {K : Nat} (h : ∀ i, r (M i) ≤ K*G i) (n : Nat) :
    (1100*K+1)*r n ≤ 4*(1100*K)*count unionWalk n := by
  by_cases z : n = 0
  · have e : r n = 0 := by have := r_le n; omega
    simp [e]
  obtain ⟨i,lo,hi⟩ := walk_window n (by omega)
  have c : 100*r n + G i ≤ 400*count unionWalk n :=
    (walk_transition i).2.2 unionWalk (fun _ hx => ⟨i+1,hx⟩) n lo hi
  have b : r n ≤ 11*(K*G i) :=
    Nat.le_trans (mono hi) (Nat.le_trans (walk_rate i) (Nat.mul_le_mul_left 11 (h i)))
  have t := Nat.mul_le_mul_left K c
  rw [Nat.mul_add,Nat.mul_left_comm K 100,Nat.mul_left_comm K 400] at t
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- A uniform bound on the ratio of the finite optimum to the gap along this
walk yields one infinite progression-free set with a strict gain at every positive cutoff. -/
theorem walk_result (bound : ∃ K : Nat, ∀ i, r (M i) ≤ K*G i) :
    ∃ (A : Nat → Prop) (q : Nat), 0 < q ∧
      (∀ K, ∃ x, K ≤ x ∧ A x) ∧
      (∀ x y z, A x → A y → A z → x < y → y < z → x+z ≠ 2*y) ∧
      (∀ n, (q+1)*r n ≤ 4*q*count A n) := by
  obtain ⟨K,h⟩ := bound
  have kp : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro z
    have t := h 0
    rw [z,Nat.zero_mul] at t
    exact Nat.not_lt_of_le t (walk_size 0)
  refine ⟨unionWalk,1100*K,Nat.mul_pos (by decide) kp,walk_unbounded,?_,walk_density h⟩
  rintro x y z ⟨i,hx⟩ ⟨j,hy⟩ ⟨k,hz⟩
  exact (walk_valid (i+j+k)).good.2.2 x (walk_nested (by omega : i ≤ i+j+k) hx)
    y (walk_nested (by omega : j ≤ i+j+k) hy) z (walk_nested (by omega : k ≤ i+j+k) hz)

#print axioms walk_valid
#print axioms walk_small
#print axioms walk_result

end Strict
