import Std
set_option autoImplicit false

namespace Uniform

def Free (S : List Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → x + z ≠ 2*y

def Good (S : List Nat) (n : Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < n) ∧ Free S

private theorem best (P : Nat → Prop) (hz : P 0) (n : Nat) :
    ∃ k, P k ∧ ∀ j, j ≤ n → P j → j ≤ k := by
  induction n with
  | zero => exact ⟨0,hz,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,fun _ le _ => le⟩
    obtain ⟨k,hk,hh⟩ := ih
    refine ⟨k,hk,?_⟩
    intro j le hj
    have ne : j ≠ n+1 := fun he => h (he ▸ hj)
    exact hh j (by omega) hj

private theorem optimum (n : Nat) :
    ∃ k, (∃ T : List Nat, Good T n ∧ T.length = k) ∧
      ∀ j, j ≤ n → (∃ T : List Nat, Good T n ∧ T.length = j) → j ≤ k :=
  best _ ⟨[], by simp [Good, Free], rfl⟩ n

noncomputable def r (n : Nat) : Nat :=
  Classical.choose (optimum n)

theorem attained (n : Nat) : ∃ T : List Nat, Good T n ∧ T.length = r n :=
  (Classical.choose_spec (optimum n)).1

theorem upper (n : Nat) (T : List Nat) (h : Good T n) : T.length ≤ r n := by
  have ss : T ⊆ List.range n := fun x hx => List.mem_range.mpr (h.2.1 x hx)
  have le := h.1.length_le_of_subset ss
  rw [List.length_range] at le
  exact (Classical.choose_spec (optimum n)).2 _ le ⟨T, h, rfl⟩

theorem mono {m n : Nat} (hmn : m ≤ n) : r m ≤ r n := by
  obtain ⟨T, hT, e⟩ := attained m
  rw [← e]
  exact upper n T ⟨hT.1, fun x hx => Nat.lt_of_lt_of_le (hT.2.1 x hx) hmn, hT.2.2⟩

theorem r_pos (n : Nat) (hn : 0 < n) : 0 < r n :=
  upper n [0] (by simp [Good, Free, hn])

theorem r_le (n : Nat) : r n ≤ n := by
  obtain ⟨T,h,e⟩ := attained n
  have ss : T ⊆ List.range n := fun x hx => List.mem_range.mpr (h.2.1 x hx)
  simpa [e] using h.1.length_le_of_subset ss

private theorem splitting (T : List Nat) (P : Nat → Bool) :
    (T.filter P).length + (T.filter (fun x => !P x)).length = T.length := by
  induction T with
  | nil => rfl
  | cons x T ih => cases e : P x <;> simp [e] <;> omega

theorem cut (m n : Nat) (T : List Nat) (hT : Good T (m+n)) :
    (T.filter (fun x => decide (x < m))).length ≤ r m ∧
      T.length ≤ (T.filter (fun x => decide (x < m))).length + r n := by
  let P := fun x : Nat => decide (x < m)
  let A := T.filter P
  let B := T.filter (fun x => !P x)
  have ha : ∀ x ∈ A, x ∈ T ∧ x < m := by simp [A, P]
  have hb : ∀ x ∈ B, x ∈ T ∧ m ≤ x := by simp [B, P]
  have a : A.length ≤ r m := by
    refine upper m A ⟨hT.1.sublist (List.filter_sublist ..), fun x hx => (ha x hx).2, ?_⟩
    intro x hx y hy z hz
    exact hT.2.2 x (ha x hx).1 y (ha y hy).1 z (ha z hz).1
  have b : (B.map (fun x => x - m)).length ≤ r n := by
    apply upper n
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      have bd : B.Nodup := hT.1.sublist (List.filter_sublist ..)
      exact bd.imp_of_mem (by
        intro x y hx hy ne
        have h₁ := (hb x hx).2
        have h₂ := (hb y hy).2
        omega)
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have := hT.2.1 u (hb u hu).1
      have hm := (hb u hu).2
      omega
    · intro x hx y hy z hz xy yz eq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have h₁ := (hb u hu).2
      have h₂ := (hb v hv).2
      have h₃ := (hb w hw).2
      exact hT.2.2 u (hb u hu).1 v (hb v hv).1 w (hb w hw).1 (by omega) (by omega) (by omega)
  rw [List.length_map] at b
  have c : A.length + B.length = T.length := splitting T P
  exact ⟨a, by change T.length ≤ A.length + r n; omega⟩

theorem subadd (m n : Nat) : r (m+n) ≤ r m + r n := by
  obtain ⟨T, hT, e⟩ := attained (m+n)
  obtain ⟨ha,hb⟩ := cut m n T hT
  omega

def joinBlock (S T : List Nat) (n : Nat) : List Nat :=
  S ++ T.map (fun y => 2*n+y)

theorem glue {S T : List Nat} {n : Nat} (hs : Good S n) (ht : Good T n) :
    Good (joinBlock S T n) (3*n) := by
  have hmem : ∀ x ∈ joinBlock S T n,
      (x ∈ S ∧ x < n) ∨ (∃ a ∈ T, x = 2*n+a ∧ a < n) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl ⟨hx, hs.2.1 x hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨a,ha,rfl,ht.2.1 a ha⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [joinBlock, List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨hs.1, ht.1.imp ?_, ?_⟩
    · intro x y h
      omega
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have := hs.2.1 x hx
      omega
  · intro x hx
    rcases hmem x hx with ⟨_,_⟩ | ⟨a,_,_,_⟩ <;> omega
  · intro x hx y hy z hz xy yz eq
    rcases hmem x hx with ⟨sx,xn⟩ | ⟨u,tu,eu,un⟩ <;>
      rcases hmem y hy with ⟨sy,yn⟩ | ⟨v,tv,ev,vn⟩ <;>
      rcases hmem z hz with ⟨sz,zn⟩ | ⟨w,tw,ew,wn⟩ <;> try omega
    · exact hs.2.2 x sx y sy z sz xy yz eq
    · exact ht.2.2 u tu v tv w tw (by omega) (by omega) (by omega)

theorem double (n : Nat) : 2 * r n ≤ r (3*n) := by
  obtain ⟨T,h,e⟩ := attained n
  have := upper _ _ (glue h h)
  simp only [joinBlock, List.length_append, List.length_map, e] at this
  omega

noncomputable def extremal (n : Nat) : List Nat := Classical.choose (attained n)

theorem extremal_spec (n : Nat) : Good (extremal n) n ∧ (extremal n).length = r n :=
  Classical.choose_spec (attained n)

noncomputable def stage : Nat → List Nat
  | 0 => [0]
  | j+1 => joinBlock (stage j) (extremal (3^j)) (3^j)

theorem scale (n : Nat) : r (3*n) ≤ 3 * r n := by
  have h := subadd (n+n) n
  rw [show n+n+n=3*n by omega] at h
  have := subadd n n
  omega

theorem valid (j : Nat) : Good (stage j) (3^j) ∧ r (3^j) ≤ 2*(stage j).length := by
  induction j with
  | zero =>
    have := r_le 1
    simp [stage, Good, Free]
    omega
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (3^j), stage]
    refine ⟨glue ih.1 (extremal_spec (3^j)).1, ?_⟩
    simp only [joinBlock, List.length_append, List.length_map, (extremal_spec (3^j)).2]
    have h := ih.2
    have := scale (3^j)
    omega

theorem nested {i j : Nat} (h : i ≤ j) : stage i ⊆ stage j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro x hx
    rw [Nat.add_succ,stage,joinBlock]
    exact List.mem_append.mpr (.inl (ih hx))

def allStages (x : Nat) : Prop := ∃ j, x ∈ stage j

open Classical in
noncomputable def count (A : Nat → Prop) (n : Nat) : Nat :=
  ((List.range n).filter (fun x => decide (A x))).length

theorem prefix_le {j n : Nat} (h : 3^j ≤ n) : (stage j).length ≤ count allStages n := by
  classical
  unfold count
  apply (valid j).1.1.length_le_of_subset
  intro x hx
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le ((valid j).1.2.1 x hx) h),
    decide_eq_true (show allStages x from ⟨j,hx⟩)⟩

theorem large (j : Nat) : j < 3^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

theorem window (n : Nat) (hn : 0 < n) : ∃ j : Nat, 3^j ≤ n ∧ n ≤ 3*(3^j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨0,by simp,by simp [h]⟩
    obtain ⟨j,lo,hi⟩ := ih (by omega)
    by_cases h' : n+1 ≤ 3*(3^j)
    · exact ⟨j,by omega,h'⟩
    exact ⟨j+1,by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩

theorem twice (n : Nat) : r (2*n) ≤ 2*r n := by
  have h := subadd n n
  rw [show n+n=2*n by omega] at h
  omega

/-- A weighted estimate for a split at an arbitrary point of a ternary block. -/
theorem split_cost (j x : Nat) (hx : x ≤ 3^j) :
    r x + 2*r (3^j-x) ≤ 4*(stage j).length := by
  induction j generalizing x with
  | zero =>
    simp only [stage, Nat.pow_zero, List.length_singleton] at *
    have h := r_le x
    have := r_le (1-x)
    omega
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (3^j)] at hx ⊢
    simp only [stage, joinBlock, List.length_append, List.length_map, (extremal_spec (3^j)).2]
    have h := twice (3^j)
    have v := (valid j).2
    by_cases h₁ : x ≤ 3^j
    · have e := ih x h₁
      have s := subadd (2*3^j) (3^j-x)
      rw [show 2*3^j+(3^j-x) = 3*3^j-x by omega] at s
      omega
    by_cases h₂ : x ≤ 2*3^j
    · have a := mono h₂
      have b := mono (by omega : 3*3^j-x ≤ 2*3^j)
      omega
    have a := mono hx
    have b := mono (by omega : 3*3^j-x ≤ 3^j)
    have c := scale (3^j)
    omega

/-- The last block need not have uniform internal density. The missing tail
    has at most the finite optimum for its own length. -/
theorem four (n : Nat) : r n ≤ 4 * count allStages n := by
  classical
  by_cases hn : n = 0
  · have := r_le n
    omega
  obtain ⟨j,lo,hi⟩ := window n (by omega)
  have old := prefix_le lo
  have start := (valid j).2
  have d := twice (3^j)
  by_cases small : n ≤ 2*3^j
  · have := mono small
    omega
  let x := n - 2*3^j
  have hx : x ≤ 3^j := by unfold x; omega
  have e : 2*3^j+x = n := by unfold x; omega
  have cost := split_cost j x hx
  have bound := subadd (2*3^j) x
  rw [e] at bound
  have g := (valid (j+1)).1
  rw [show 3^(j+1) = n + (3^j-x) by rw [Nat.pow_succ]; omega] at g
  have tail := (cut n (3^j-x) _ g).2
  have pre : ((stage (j+1)).filter (fun u => decide (u < n))).length ≤ count allStages n := by
    unfold count
    apply (g.1.sublist (List.filter_sublist ..)).length_le_of_subset
    intro u hu
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true hb),
      decide_eq_true (show allStages u from ⟨j+1,ha⟩)⟩
  have len : (stage (j+1)).length = (stage j).length + r (3^j) := by
    simp only [stage, joinBlock, List.length_append, List.length_map, (extremal_spec (3^j)).2]
  omega

theorem uniform_four : ∃ A : Nat → Prop,
    (∀ K, ∃ x, K ≤ x ∧ A x) ∧
    (∀ x y z, A x → A y → A z → x < y → y < z → x + z ≠ 2*y) ∧
    (∀ n, r n ≤ 4 * count A n) := by
  refine ⟨allStages, ?_, ?_, four⟩
  · intro K
    have hk := large K
    have ep := (extremal_spec (3^K)).2
    have hp := r_pos (3^K) (by omega)
    have ex : ∃ x, x ∈ extremal (3^K) := by
      cases h : extremal (3^K) with
      | nil => rw [h] at ep; simp at ep; omega
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨a,ha⟩ := ex
    refine ⟨2*3^K+a, by omega, K+1, ?_⟩
    rw [stage, joinBlock]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))
  · rintro x y z ⟨i,hx⟩ ⟨j,hy⟩ ⟨k,hz⟩
    exact (valid (i+j+k)).1.2.2 x (nested (by omega : i ≤ i+j+k) hx)
      y (nested (by omega : j ≤ i+j+k) hy) z (nested (by omega : k ≤ i+j+k) hz)

theorem uniform : ∃ A : Nat → Prop,
    (∀ K, ∃ x, K ≤ x ∧ A x) ∧
    (∀ x y z, A x → A y → A z → x < y → y < z → x + z ≠ 2*y) ∧
    (∀ n, r n ≤ 6 * count A n) := by
  obtain ⟨A,h₁,h₂,h₃⟩ := uniform_four
  exact ⟨A,h₁,h₂,fun n => by have := h₃ n; omega⟩

#print axioms double
#print axioms uniform_four
#print axioms uniform

end Uniform
