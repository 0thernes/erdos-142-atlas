import EverySplit

/-!
# Actual maximum split loss in a dyadic shell

The total of the attained maxima dominates the change in log density and is
bounded by fourteen times that change plus an endpoint correction. No scale
outside the chosen block occurs in the logarithmic term.
-/

namespace Energy

open Extremal Finset Real
noncomputable section

/-- Both endpoints of the shell, and splits with a zero part, are included. -/
def splits (j : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2^(j+1)+1)) ×ˢ (range (2^(j+1)+1))).filter
    (fun p => 2^j ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2^(j+1))

theorem mem_splits (j x y : ℕ) :
    (x,y) ∈ splits j ↔ 2^j ≤ x+y ∧ x+y ≤ 2^(j+1) := by
  simp only [splits, mem_filter, mem_product, mem_range]
  omega

theorem middle (j : ℕ) : (2^j,2^j) ∈ splits j := by
  rw [mem_splits, pow_succ, Nat.mul_two]
  exact ⟨Nat.le_add_right _ _, le_rfl⟩

def gap (k : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((r k p.1 : ℝ) + r k p.2) / r k (p.1+p.2) - 1

def L (k j : ℕ) : ℝ := (splits j).sup' ⟨_, middle j⟩ (gap k)

def delta (k a h : ℕ) : ℝ :=
  h * log 2 + log (r k (2^a)) - log (r k (2^(a+h)))

theorem le_L (k j x y : ℕ) (lo : 2^j ≤ x+y) (hi : x+y ≤ 2^(j+1)) :
    ((r k x : ℝ) + r k y) / r k (x+y) - 1 ≤ L k j :=
  Finset.le_sup' (gap k) ((mem_splits j x y).mpr ⟨lo,hi⟩)

theorem attains (k j : ℕ) :
    ∃ x y : ℕ, 2^j ≤ x+y ∧ x+y ≤ 2^(j+1) ∧
      L k j = ((r k x : ℝ) + r k y) / r k (x+y) - 1 := by
  obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.exists_mem_eq_sup' (s := splits j) ⟨_, middle j⟩ (gap k)
  obtain ⟨lo,hi⟩ := (mem_splits j x y).mp hxy
  exact ⟨x,y,lo,hi,he⟩

variable {k : ℕ}

private theorem denom (hk : 3 ≤ k) {j n : ℕ} (lo : 2^j ≤ n) : 0 < (r k n : ℝ) :=
  Nat.cast_pos.mpr (Extremal.positive hk n (lt_of_lt_of_le (by positivity) lo))

theorem bad_iff (hk : 3 ≤ k) (j : ℕ) (ε : ℝ) :
    EverySplit.Bad k j ε ↔ ε ≤ L k j := by
  constructor
  · rintro ⟨x,y,lo,hi,hb⟩
    apply le_trans _ (le_L k j x y lo hi)
    rw [le_sub_iff_add_le, le_div_iff₀ (denom hk lo), add_comm ε]
    exact hb
  · intro hb
    obtain ⟨x,y,lo,hi,he⟩ := attains k j
    rw [he, le_sub_iff_add_le, le_div_iff₀ (denom hk lo), add_comm ε] at hb
    exact ⟨x,y,lo,hi,hb⟩

theorem le_cost (hk : 3 ≤ k) (j : ℕ) : L k j ≤ Moment.cost k j := by
  obtain ⟨x,y,lo,hi,he⟩ := attains k j
  rw [he, sub_le_iff_le_add, div_le_iff₀ (denom hk lo), add_comm (Moment.cost k j)]
  exact EverySplit.envelope hk j x y lo hi

theorem log_step (hk : 3 ≤ k) (j : ℕ) :
    log 2 + log (r k (2^j)) - log (r k (2^(j+1))) ≤ L k j := by
  have ha := Moment.pos hk j
  have hb := Moment.pos hk (j+1)
  have ht := mul_pos (by norm_num : (0:ℝ) < 2) ha
  have h := log_le_sub_one_of_pos (div_pos ht hb)
  rw [log_div ht.ne' hb.ne', log_mul (by norm_num) ha.ne'] at h
  apply h.trans
  have hm : gap k (2^j,2^j) ≤ L k j := Finset.le_sup' (gap k) (middle j)
  unfold gap at hm
  dsimp only at hm
  rw [← two_mul, ← Nat.mul_two, ← pow_succ] at hm
  exact hm

theorem lower (hk : 3 ≤ k) (a h : ℕ) :
    delta k a h ≤ ∑ i ∈ range h, L k (a+i) := by
  unfold delta
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, log_step hk (a+h)]

theorem upper (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ range h, L k (a+i) ≤
      4 * (Moment.e k a - Moment.e k (a+h)) + 14 * delta k a h := by
  have hd : ∑ i ∈ range h, Moment.d k (a+i) ≤ 2 * delta k a h :=
    LogBudget.telescope hk a h
  have hcost : ∑ i ∈ range h, L k (a+i) ≤ ∑ i ∈ range h, Moment.cost k (a+i) :=
    sum_le_sum (fun i _ => le_cost hk (a+i))
  linarith only [hcost, Moment.telescope hk a h, hd]

theorem bound (hk : 3 ≤ k) (a h : ℕ) :
    delta k a h ≤ ∑ i ∈ range h, L k (a+i) ∧
      ∑ i ∈ range h, L k (a+i) ≤ 8 + 14 * delta k a h := by
  refine ⟨lower hk a h, ?_⟩
  linarith only [upper hk a h, Moment.e_le hk a, Moment.e_nonneg k (a+h)]

#print axioms attains
#print axioms bad_iff
#print axioms upper
#print axioms bound

end
end Energy
