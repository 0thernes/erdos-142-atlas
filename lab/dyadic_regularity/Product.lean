import Budget

/-!
A product of two progression-free indicators, with half of each block
left empty to prevent a carry in the sum of two low digits.
-/
namespace Shell
noncomputable section
open Real

private def digits (m : ℕ) (f g : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x % (2*m) < m then f (x / (2*m)) * g (x % (2*m)) else 0

private theorem add_digits {m x y : ℕ}
    (hx : x % (2*m) < m) (hy : y % (2*m) < m) :
    (x+y) / (2*m) = x / (2*m) + y / (2*m) := by
  have he : x+y = (x % (2*m) + y % (2*m)) + (2*m)*(x / (2*m) + y / (2*m)) := by
    rw [Nat.mul_add]
    have hx' := Nat.mod_add_div x (2*m)
    have hy' := Nat.mod_add_div y (2*m)
    omega
  rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

private theorem free_digits {k : ℕ} (hk : 3 ≤ k) {f g : ℕ → ℕ}
    (hf : Free k f) (hg : Free k g) (m : ℕ) : Free k (digits m f g) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold digits
    split
    · simpa using Nat.mul_le_mul (hf.1 (i / (2*m))) (hg.1 (i % (2*m)))
    · decide
  intro a d hd
  by_contra h
  let z := fun j : ℕ => a + j*d
  let q := fun j : ℕ => z j / (2*m)
  have occupied : ∀ j < k, z j % (2*m) < m ∧ f (q j) ≠ 0 ∧ g (z j % (2*m)) ≠ 0 := by
    intro j hj
    have hn : digits m f g (z j) ≠ 0 := fun hz => h ⟨j, hj, hz⟩
    unfold digits at hn
    split at hn
    next hr => exact ⟨hr, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩
    next => exact (hn rfl).elim
  have hq : q 0 ≤ q 1 := Nat.div_le_div_right (show z 0 ≤ z 1 by simp [z])
  have affine : ∀ j < k, q j = q 0 + j * (q 1 - q 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have eq : z (j+1) + z 0 = z j + z 1 := by unfold z; ring
      have step : q (j+1) + q 0 = q j + q 1 := by
        unfold q
        rw [← add_digits (occupied _ hj).1 (occupied 0 (by omega)).1,
          ← add_digits (occupied _ hj').1 (occupied 1 (by omega)).1, eq]
      rw [Nat.succ_mul]
      have hi := ih hj'
      omega
  by_cases ht : q 0 < q 1
  · obtain ⟨j,hj,hf0⟩ := hf.2 (q 0) (q 1 - q 0) (by omega)
    exact (occupied j hj).2.1 ((affine j hj).symm ▸ hf0)
  obtain ⟨j,hj,hg0⟩ := hg.2 (z 0 % (2*m)) d hd
  have same : q j = q 0 := by rw [affine j hj, Nat.sub_eq_zero_of_le (by omega), mul_zero, add_zero]
  have eq : z j % (2*m) = z 0 % (2*m) + j*d := by
    have h0 : z 0 % (2*m) + (2*m)*q 0 = z 0 := Nat.mod_add_div _ _
    have h1 : z j % (2*m) + (2*m)*q j = z j := Nat.mod_add_div _ _
    rw [same] at h1
    have hz : z j = z 0 + j*d := by simp [z]
    omega
  exact (occupied j hj).2.2 (eq.symm ▸ hg0)

private theorem count_partial (f g : ℕ → ℕ) (m n l : ℕ) (hl : l ≤ 2*m) :
    count (fun i => digits m f g (2*m*n+i)) l = f n * count g (min m l) := by
  induction l with
  | zero => simp [count]
  | succ l ih =>
    rw [count, ih (by omega)]
    dsimp only [digits]
    rw [Nat.add_comm (2*m*n), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    by_cases h : l < m
    · simp only [h, ↓reduceIte, min_eq_right h.le, min_eq_right (show l+1 ≤ m by omega),
        count, Nat.mul_add]
    · simp only [h, ↓reduceIte, min_eq_left (show m ≤ l by omega),
        min_eq_left (show m ≤ l+1 by omega), add_zero]

private theorem count_digits (f g : ℕ → ℕ) (m n : ℕ) :
    count (digits m f g) (2*m*n) = count f n * count g m := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.mul_succ, count_add, ih, count_partial f g m n (2*m) le_rfl,
      min_eq_left (by omega), count, Nat.add_mul]

variable {k : ℕ} (hk : 3 ≤ k)

theorem r_blocks (n m : ℕ) : r hk n * r hk m ≤ r hk (2*m*n) := by
  obtain ⟨f,hf,hfn⟩ := attains hk n
  obtain ⟨g,hg,hgm⟩ := attains hk m
  have h := maximal hk (2*m*n) (free_digits hk hf hg m)
  rwa [count_digits, hfn, hgm] at h

theorem r_product (J H : ℕ) (hH : 0 < H) :
    r hk (2^J) * r hk (2^(H-1)) ≤ r hk (2^(J+H)) := by
  have h := r_blocks hk (2^J) (2^(H-1))
  rwa [← pow_succ', Nat.sub_add_cancel hH, mul_comm ((2:ℕ)^H), ← pow_add] at h

theorem F_product (J H : ℕ) (hH : 0 < H) :
    F hk (J+H) - F hk J ≤ log 2 + F hk (H-1) := by
  have hp : A hk J * A hk (H-1) ≤ A hk (J+H) := by
    unfold A R
    exact_mod_cast r_product hk J H hH
  have h := Real.log_le_log (mul_pos (A_pos hk J) (A_pos hk (H-1))) hp
  rw [Real.log_mul (A_pos hk J).ne' (A_pos hk (H-1)).ne'] at h
  unfold F
  rw [Nat.cast_add, Nat.cast_sub hH, Nat.cast_one]
  linarith

theorem budget_uniform (J H : ℕ) (hH : 0 < H) :
    (∑ i ∈ Finset.range H, E hk (J+i)) ≤ 4 + 6*(log 2 + F hk (H-1)) := by
  linarith [budget hk J H, F_product hk J H hH]

#print axioms r_blocks
#print axioms r_product
#print axioms F_product
#print axioms budget_uniform

end
end Shell
