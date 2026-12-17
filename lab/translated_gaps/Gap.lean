import Std

/-!
The adjacent interval transfer. All sets are finite lists with distinct
natural entries. The progression difference must be strictly positive.
-/

set_option autoImplicit false

namespace Adjacent

def Free (k : Nat) (S : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i*d ∈ S) → False

def Good (k : Nat) (S : List Nat) (n : Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < n) ∧ Free k S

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

private theorem optimum (k n : Nat) (hk : 0 < k) :
    ∃ b, (∃ T : List Nat, Good k T n ∧ T.length = b) ∧
      ∀ j, j ≤ n → (∃ T : List Nat, Good k T n ∧ T.length = j) → j ≤ b := by
  refine best _ ⟨[], ⟨by simp, by simp, ?_⟩, rfl⟩ n
  intro a d _ terms
  exact List.not_mem_nil (terms 0 hk)

/-- For k positive this is the maximal size in [0,n). We set r 0 n to 0. -/
noncomputable def r (k n : Nat) : Nat :=
  if hk : 0 < k then Classical.choose (optimum k n hk) else 0

theorem attained (k n : Nat) (hk : 0 < k) :
    ∃ T : List Nat, Good k T n ∧ T.length = r k n := by
  rw [r, dite_eq_left hk]
  exact (Classical.choose_spec (optimum k n hk)).1

theorem upper (k n : Nat) (T : List Nat) (h : Good k T n) : T.length ≤ r k n := by
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact h.2.2 0 1 (by decide) (fun _ hlt => by omega)
  have ss : T ⊆ List.range n := fun x hx => List.mem_range.mpr (h.2.1 x hx)
  have le := h.1.length_le_of_subset ss
  rw [List.length_range] at le
  rw [r, dite_eq_left hk]
  exact (Classical.choose_spec (optimum k n hk)).2 _ le ⟨T, h, rfl⟩

theorem mono (k : Nat) {m n : Nat} (hmn : m ≤ n) : r k m ≤ r k n := by
  by_cases hk : 0 < k
  · obtain ⟨T, hT, e⟩ := attained k m hk
    rw [← e]
    exact upper k n T ⟨hT.1, fun x hx => Nat.lt_of_lt_of_le (hT.2.1 x hx) hmn, hT.2.2⟩
  simp [r, hk]

theorem length_mono (k n : Nat) (hk : 0 < k) : r k n ≤ r (k+1) n := by
  obtain ⟨T, hT, e⟩ := attained k n hk
  rw [← e]
  refine upper (k+1) n T ⟨hT.1, hT.2.1, ?_⟩
  intro a d hd terms
  exact hT.2.2 a d hd (fun i hi => terms i (by omega))

private theorem splitting (T : List Nat) (P : Nat → Bool) :
    (T.filter P).length + (T.filter (fun x => !P x)).length = T.length := by
  induction T with
  | nil => rfl
  | cons x T ih => cases e : P x <;> simp [e] <;> omega

theorem subadd (k m n : Nat) : r k (m+n) ≤ r k m + r k n := by
  by_cases hk : 0 < k
  case neg => simp [r, hk]
  obtain ⟨T, hT, e⟩ := attained k (m+n) hk
  let P := fun x : Nat => decide (x < m)
  let A := T.filter P
  let B := T.filter (fun x => !P x)
  have ha : ∀ x ∈ A, x ∈ T ∧ x < m := by simp [A, P]
  have hb : ∀ x ∈ B, x ∈ T ∧ m ≤ x := by simp [B, P]
  have a : A.length ≤ r k m := by
    refine upper k m A ⟨hT.1.sublist (List.filter_sublist ..), fun x hx => (ha x hx).2, ?_⟩
    intro x d hd terms
    exact hT.2.2 x d hd (fun i hi => (ha _ (terms i hi)).1)
  have b : (B.map (fun x => x - m)).length ≤ r k n := by
    refine upper k n _ ⟨?_, ?_, ?_⟩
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
    · intro x d hd terms
      apply hT.2.2 (m+x) d hd
      intro i hi
      obtain ⟨u, hu, he⟩ := List.mem_map.mp (terms i hi)
      have hm := (hb u hu).2
      rw [show m+x+i*d = u by omega]
      exact (hb u hu).1
  rw [List.length_map] at b
  have c : A.length + B.length = T.length := splitting T P
  omega

/-- Leave L−1 empty sites between the two intervals. -/
def joinBlock (S T : List Nat) (m L : Nat) : List Nat :=
  S ++ T.map (fun x => m+(L-1)+x)

theorem glue {k m L : Nat} {S T : List Nat} (hs : Good k S m) (ht : Good (k+1) T L) :
    Good (k+1) (joinBlock S T m L) (m+(L-1)+L) := by
  let b := m+(L-1)
  have mem : ∀ x ∈ joinBlock S T m L,
      (x ∈ S ∧ x < m) ∨ (∃ u ∈ T, x = b+u ∧ u < L) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl ⟨hx, hs.2.1 x hx⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨u,hu,rfl,ht.2.1 u hu⟩
  have mb : m ≤ b := Nat.le_add_right _ _
  have range : ∀ x ∈ joinBlock S T m L, x < b + L := by
    intro x hx
    rcases mem x hx with ⟨_,_⟩ | ⟨u,_,_,_⟩ <;> omega
  refine ⟨?_, range, ?_⟩
  · rw [joinBlock, List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨hs.1, ht.1.imp ?_, ?_⟩
    · intro x y h
      omega
    · intro x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      have := hs.2.1 x hx
      omega
  intro a d hd terms
  by_cases tail : b ≤ a
  · apply ht.2.2 (a-b) d hd
    intro i hi
    rcases mem _ (terms i hi) with ⟨_,_⟩ | ⟨u,hu,he,_⟩
    · omega
    rw [show a-b+i*d = u by omega]
    exact hu
  -- Every term with a successor in the list must stay in the first interval.
  apply hs.2.2 a d hd
  intro i
  induction i with
  | zero =>
    intro hi
    rcases mem _ (terms 0 (by omega)) with ⟨h,_⟩ | ⟨_,_,_,_⟩
    · exact h
    simp only [Nat.zero_mul] at *
    omega
  | succ i ih =>
    intro hi
    have prev := hs.2.1 _ (ih (by omega))
    rcases mem _ (terms (i+1) (by omega)) with ⟨h,_⟩ | ⟨u,_,he,_⟩
    · exact h
    have next := range _ (terms ((i+1)+1) (by omega))
    rw [Nat.succ_mul, Nat.succ_mul] at next
    rw [Nat.succ_mul] at he
    dsimp only [b] at he next
    omega

theorem buffered (k m L : Nat) (hk : 0 < k) :
    r k m + r (k+1) L ≤ r (k+1) (m+(L-1)+L) := by
  obtain ⟨S,hs,es⟩ := attained k m hk
  obtain ⟨T,ht,et⟩ := attained (k+1) L (by omega)
  have h := upper _ _ _ (glue hs ht)
  simpa only [joinBlock, List.length_append, List.length_map, es, et] using h

/-- The exact cost is a single shorter interval of length 2L−1. -/
theorem transfer_short (k L N : Nat) (hk : 0 < k) (hn : 2*L-1 ≤ N) :
    r k N + r (k+1) L ≤ r (k+1) N + r k (2*L-1) := by
  let m := N - (2*L-1)
  have h := buffered k m L hk
  have s := subadd k m (2*L-1)
  rw [show m+(L-1)+L = N by unfold m; omega] at h
  rw [show m+(2*L-1) = N by unfold m; omega] at s
  omega

theorem transfer (k L N : Nat) (hk : 3 ≤ k) (hn : 2*L ≤ N) :
    r k N + r (k+1) L ≤ r (k+1) N + 2*r k L := by
  have h := transfer_short k L N (by omega) (by omega)
  have a := mono k (show 2*L-1 ≤ L+L by omega)
  have b := subadd k L L
  omega

#print axioms transfer_short
#print axioms transfer

end Adjacent
