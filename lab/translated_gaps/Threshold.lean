import Window

/-! A two-block construction lets the permitted threshold grow with window length. -/

set_option autoImplicit false

namespace Adjacent.Window

/-- Two copies of a k-free set at distance 2m remain k-free for k ≥ 3. -/
theorem double_rank (k m : Nat) (hk : 3 ≤ k) : 2 * r k m ≤ r k (3*m) := by
  obtain ⟨T, h, he⟩ := attained k m (by omega)
  let S := T ++ T.map (fun x => 2*m+x)
  have mem : ∀ x ∈ S, (x ∈ T ∧ x < m) ∨
      (∃ u ∈ T, x = 2*m+u ∧ u < m) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact .inl ⟨hx,h.2.1 x hx⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨u,hu,rfl,h.2.1 u hu⟩
  have range : ∀ x ∈ S, x < 3*m := by
    intro x hx
    rcases mem _ hx with ⟨_,_⟩ | ⟨_,_,_,_⟩ <;> omega
  rw [show 2*r k m = S.length by simp [S,he]; omega]
  refine upper _ _ S ⟨?_,range,?_⟩
  · unfold S
    rw [List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨h.1, h.1.imp ?_, ?_⟩
    · intro x y ne
      omega
    · intro x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      have := h.2.1 x hx
      omega
  intro a d hd ht
  have step : d ≤ m := by
    have r₂ := range _ (ht 2 (by omega))
    have h₁ := mem _ (ht 1 (by omega))
    rw [Nat.one_mul] at h₁
    rcases h₁ with ⟨_,_⟩ | ⟨_,_,_,_⟩ <;> omega
  by_cases ha : 2*m ≤ a
  · apply h.2.2 (a-2*m) d hd
    intro i hi
    rcases mem _ (ht i hi) with ⟨_,_⟩ | ⟨u,hu,he',_⟩
    · omega
    rw [show a-2*m+i*d = u by omega]
    exact hu
  apply h.2.2 a d hd
  intro i
  induction i with
  | zero =>
    intro hi
    have hh := mem _ (ht 0 hi)
    rw [Nat.zero_mul,Nat.add_zero] at hh ⊢
    rcases hh with ⟨h',_⟩ | ⟨_,_,_,_⟩
    · exact h'
    · omega
  | succ i ih =>
    intro hi
    have hp := h.2.1 _ (ih (by omega))
    rcases mem _ (ht _ hi) with ⟨h',_⟩ | ⟨_,_,e,_⟩
    · exact h'
    rw [Nat.succ_mul] at e
    omega

theorem cantor (k d : Nat) (hk : 3 ≤ k) : 2^d ≤ r k (3^d) := by
  induction d with
  | zero => exact singleton k (by omega)
  | succ d ih =>
    rw [Nat.pow_succ', Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (double_rank k _ hk)

/-- Each bad endpoint beyond the buffer consumes at least 2^d rank changes. -/
theorem power_bound (k x h d : Nat) (hk : 2 ≤ k) :
    bad k (2^d) x h * 2^d ≤ (2*3^(d+1)-1) * (2^d + r k h) := by
  have hc := cantor (k+1) (d+1) (by omega)
  rw [Nat.pow_succ] at hc
  let w := 2*3^(d+1)-1
  have ht := translated k (2^d) x (3^(d+1)) h (by omega)
  have hshift := Nat.mul_le_mul_right (2^d) (bad_shift k (2^d) x w h)
  rw [Nat.add_mul] at hshift
  have aux := Nat.mul_le_mul_left (bad k (2^d) (x+w) h)
    (show 2^d ≤ r (k+1) (3^(d+1)) - 2^d by omega)
  rw [Nat.mul_add]
  unfold w at *
  omega

#print axioms double_rank
#print axioms cantor
#print axioms power_bound

end Adjacent.Window
