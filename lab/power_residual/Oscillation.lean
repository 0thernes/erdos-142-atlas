import Criterion

open Filter Topology
noncomputable section
namespace Defect142

/-- Two translated copies are separated by an empty block of the same length. -/
theorem rk_triple (k : ℕ) (hk : 3 ≤ k) (h : ℕ) : 2 * rk k h ≤ rk k (3*h) := by
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply Finset.sup_le
  intro s hs
  obtain ⟨sub,free⟩ := mem_admissible.mp hs
  have low {x : ℕ} (hx : x ∈ s) : x < h := Finset.mem_range.mp (sub hx)
  let t := s.image (fun x => x + 2*h)
  have high {x : ℕ} (hx : x ∈ t) : 2*h ≤ x ∧ x < 3*h := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have := low hy
    omega
  have disj : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    have := low hx
    have := high ht
    omega
  have ct : t.card = s.card :=
    Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  have subs : s ∪ t ⊆ Finset.range (3*h) := by
    intro x hx
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hx with hs' | ht
    · have := low hs'
      omega
    · exact (high ht).2
  have hf : APFree k (s ∪ t) := by
    intro a d hd ap
    have first : a ∈ s ∪ t := by simpa using ap 0 (by omega)
    have small : d < h := by
      have v : a + d ∈ s ∪ t := by simpa using ap 1 (by omega)
      have w := Finset.mem_range.mp (subs (ap 2 (by omega)))
      rcases Finset.mem_union.mp v with hv | hv
      · have := low hv
        omega
      · have := high hv
        omega
    rcases Finset.mem_union.mp first with ha | ha
    · apply free a d hd
      intro i hi
      induction i with
      | zero => simpa using ha
      | succ i ih =>
        have l := low (ih (by omega))
        rcases Finset.mem_union.mp (ap (i+1) hi) with hv | hv
        · exact hv
        · have e := high hv
          rw [Nat.succ_mul i d] at e
          omega
    · have ahi := high ha
      apply free (a - 2*h) d hd
      intro i hi
      rcases Finset.mem_union.mp (ap i hi) with hv | hv
      · have := low hv
        omega
      · obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hv
        change y + 2*h = a + i*d at e
        rw [show a - 2*h + i*d = y by omega]
        exact hy
  have b := card_le_rk subs hf
  rw [Finset.card_union_of_disjoint disj, ct] at b
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)

theorem rk_triple_iter (k : ℕ) (hk : 3 ≤ k) (j h : ℕ) :
    2^j * rk k h ≤ rk k (3^j*h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (rk_triple k hk _)

#print axioms rk_triple
#print axioms rk_triple_iter

private theorem log_gap {x y δ : ℝ} (hx : 0 < x) (h : x ≤ y) (hδ : y ≤ (1+δ)*x) :
    0 ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ δ := by
  refine ⟨sub_nonneg.mpr (Real.log_le_log hx h), ?_⟩
  rw [← Real.log_div (hx.trans_le h).ne' hx.ne']
  linarith [Real.log_le_sub_one_of_pos (div_pos (hx.trans_le h) hx),
    (div_le_iff₀ hx).mpr hδ]

/-- A uniform modulus on multiplicative intervals for the actual interval extrema. -/
theorem slow_shift (k : ℕ) (hk : 3 ≤ k) (d : ℝ) (hd : 0 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |shifted k d n - shifted k d m| ≤ ε := by
  intro ε hε
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1 : ℝ) < 2)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := min (1 / (3 : ℝ)^j) (ε / (1 + d / Real.log 2))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,dp,?_⟩
  intro m n hm hmn hnear
  have rm : 0 < (rk k m : ℝ) := by exact_mod_cast rk_pos k hk m (by omega)
  have rn : 0 < (rk k n : ℝ) := by exact_mod_cast rk_pos k hk n (by omega)
  have mm : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have mp : 0 < (m : ℝ) := by linarith
  have np := mp.trans_le mn
  have ne : (3 : ℝ)^j * ((n : ℝ) - m) ≤ m := by
    have hsmall : δ * (3 : ℝ)^j ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < (3 : ℝ)^j)).mp (min_le_left _ _)
    calc
      _ ≤ (3 : ℝ)^j * (δ * m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ * (3 : ℝ)^j * m := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsmall mp.le
  have near : 3^j * (n-m) ≤ m := by
    rw [← Nat.cast_sub hmn] at ne
    exact_mod_cast ne
  have extra : (2 : ℝ)^j * rk k (n-m) ≤ rk k m := by
    exact_mod_cast (rk_triple_iter k hk j (n-m)).trans (rk_mono k near)
  have e : (rk k (n-m) : ℝ) ≤ ε * rk k m := by
    have hj' := (div_lt_iff₀ hε).mp hj
    calc
      _ ≤ ((2 : ℝ)^j * ε) * rk k (n-m) := by
        simpa using mul_le_mul_of_nonneg_right hj'.le (Nat.cast_nonneg (α := ℝ) (rk k (n-m)))
      _ = ε * ((2 : ℝ)^j * rk k (n-m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left extra hε.le
  have get : (rk k n : ℝ) ≤ (1+ε) * rk k m := by
    have h := rk_subadd k m (n-m)
    rw [Nat.add_sub_of_le hmn] at h
    have g : (rk k n : ℝ) ≤ rk k m + (rk k (n-m) : ℝ) := by exact_mod_cast h
    linarith
  have rg := log_gap rm (by exact_mod_cast rk_mono k hmn) get
  have ng := log_gap mp mn hnear
  have ml : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) mm
  have lg := log_gap (l2.trans_le ml) (Real.log_le_log mp mn)
    (show Real.log n ≤ (1 + δ / Real.log 2) * Real.log m by
      have p : δ ≤ δ / Real.log 2 * Real.log m := by
        calc
          _ = δ / Real.log 2 * Real.log 2 := (div_mul_cancel₀ δ l2.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left ml (by positivity)
      linarith [ng.2])
  have tolerance : δ * (1 + d / Real.log 2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 1 + d / Real.log 2)).mp (min_le_right _ _)
  have upper := mul_le_mul_of_nonneg_left lg.2 hd
  have lower := mul_nonneg hd lg.1
  rw [show δ * (1 + d / Real.log 2) = δ + d * (δ / Real.log 2) by ring] at tolerance
  unfold shifted G
  rw [Real.log_div np.ne' rn.ne', Real.log_div mp.ne' rm.ne']
  exact abs_le.mpr ⟨by linarith [ng.1,rg.2],by linarith [ng.2,rg.1]⟩

#print axioms slow_shift

end Defect142
