import Bridge

open Finset Scale142.Curvature
noncomputable section
namespace PrimeScale

/-- Logarithmic density deficit at length 2^j. -/
def loss (k j : ℕ) : ℝ := Real.log ((2^j : ℕ) : ℝ) - Real.log (rk k (2^j) : ℝ)

def slope (k j : ℕ) : ℝ := loss k (j+1) - loss k j

variable {k n j m q b g : ℕ} {A P : Finset ℕ}

theorem rk_pos (hk : 2 ≤ k) (hn : 0 < n) : 0 < rk k n := by
  have sub : ({0} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have no : aps k n {0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,d⟩ h
    obtain ⟨hd,all⟩ := (mem_aps_iff hk sub).mp h
    have h1 := mem_singleton.mp (all 1 (mem_range.mpr (by omega)))
    simp only [one_mul] at h1
    omega
  exact Nat.succ_le_iff.mp (by simpa using card_le_rk sub no)

theorem telescopes (k j m : ℕ) : window (slope k) j m = loss k (j+m) - loss k j := by
  unfold window
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, slope, ← Nat.add_assoc]
    ring

theorem log_gap {s t : ℕ} (hk : 2 ≤ k) (hs : 0 < s) (ht : 0 < t) {ε : ℝ}
    (h : Real.exp ε * (s * (rk k t : ℝ)) ≤ (t : ℝ) * (rk k s : ℝ)) :
    ε ≤ Real.log (t : ℝ) - Real.log (rk k t : ℝ) -
      (Real.log (s : ℝ) - Real.log (rk k s : ℝ)) := by
  have a : 0 < (rk k t : ℝ) := by exact_mod_cast rk_pos hk ht
  have z : 0 < (rk k s : ℝ) := by exact_mod_cast rk_pos hk hs
  have sp : 0 < (s : ℝ) := by exact_mod_cast hs
  have tp : 0 < (t : ℝ) := by exact_mod_cast ht
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul sp.ne' a.ne', Real.log_mul tp.ne' z.ne'] at hh
  linarith

theorem slope_nonneg (hk : 2 ≤ k) (j : ℕ) : 0 ≤ slope k j := by
  have hn : 2^j ≤ (2:ℕ)^(j+1) := by rw [pow_succ]; omega
  have sub := split_interval hk hn
  rw [show (2:ℕ)^(j+1) - 2^j = 2^j by rw [pow_succ]; omega] at sub
  apply log_gap hk (show (0:ℕ) < 2^j by positivity)
    (show (0:ℕ) < 2^(j+1) by positivity)
  rw [Real.exp_zero, one_mul]
  have le := Nat.mul_le_mul_left (2^j) sub
  rw [← two_mul, ← Nat.mul_assoc, ← pow_succ] at le
  exact_mod_cast le

/-- The slack g is integral, as is the progression test. -/
def scarce (k n s q b g : ℕ) (A P : Finset ℕ) : Prop :=
  P.card * (s*rk k n + (2*q+1)*s*rk k s + g) + s*(b*(aps k n A).card)
    ≤ P.card * (s*A.card)

theorem scarcity_window (hk : 2 ≤ k) (hn : n ≤ 2^(j+m)) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, p ≤ q) (hp : 0 < P.card)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p)
    (few : scarce k n (2^j) q b g A P) {ε : ℝ}
    (rate : (Real.exp ε - 1) * (((2^j : ℕ) : ℝ) * (rk k (2^(j+m)) : ℝ)) ≤ g) :
    ε ≤ window (slope k) j m := by
  have h := deficit hk (show 0 < (2:ℕ)^j by positivity) hn hA hP hq hp hprod few
  rw [telescopes]
  apply log_gap hk (show 0 < (2:ℕ)^j by positivity)
    (show 0 < (2:ℕ)^(j+m) by positivity)
  have cast : ((2^j : ℕ) : ℝ) * (rk k (2^(j+m)) : ℝ) + g ≤
      ((2^(j+m) : ℕ) : ℝ) * (rk k (2^j) : ℝ) := by exact_mod_cast h
  linarith

/-- No asymptotic hypothesis. At least one long block exceeds L, or a
single downward step is larger than η, for any admissible L and η. -/
theorem finite_inverse (hk : 2 ≤ k) (hn : n ≤ 2^(j+m)) (hA : A ⊆ range n)
    (hP : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, p ≤ q) (hp : 0 < P.card)
    (hprod : ∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p)
    (few : scarce k n (2^j) q b g A P) {ε L η : ℝ}
    (rate : (Real.exp ε - 1) * (((2^j : ℕ) : ℝ) * (rk k (2^(j+m)) : ℝ)) ≤ g)
    (h : ℕ) (hh : 0 < h)
    (strict : (m:ℝ) * (L + (h:ℝ)*(h-1:ℝ)*η/2) < (h:ℝ)*ε) :
    (∃ i < m, L < window (slope k) (j+i) h) ∨
    (∃ t : ℕ, j ≤ t ∧ t+1 < j+m+h ∧ η < slope k t - slope k (t+1)) := by
  by_contra! fail
  have total := scarcity_window hk hn hA hP hq hp hprod few rate
  have bound : (h:ℝ) * window (slope k) j m ≤
      (m:ℝ) * (L+(h:ℝ)*(h-1:ℝ)*η/2) := by
    unfold window
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ range m, (L+(h:ℝ)*(h-1:ℝ)*η/2) := by
        apply sum_le_sum
        intro i hi
        have ih := mem_range.mp hi
        have step : ∀ t, t+1 < h →
            slope k (j+i+t) - slope k (j+i+t+1) ≤ η :=
          fun t ht => fail.2 (j+i+t) (by omega) (by omega)
        exact (triangular (slope k) (j+i) h step).trans
          (add_le_add_left (fail.1 i ih) _)
      _ = _ := by simp [mul_add]
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left total hpos.le).trans bound) strict

/-- Uniform quantitative localization under the stated block budget. -/
theorem inverse (hk : 2 ≤ k) {α C B ε : ℝ} (ha : α < 1) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hε : 0 < ε) (budget : Budget (slope k) α C) :
    ∃ a ξ : ℝ, 1 ≤ a ∧ 0 < ξ ∧
    ∀ (j m n q b g : ℕ) (A P : Finset ℕ) (X : ℝ), 1 ≤ X → (m:ℝ) ≤ B*X →
      n ≤ 2^(j+m) → A ⊆ range n →
      (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, p ≤ q) → 0 < P.card →
      (∀ Q ⊆ P, Q.card = b+1 → n ≤ (k-1) * ∏ p ∈ Q, p) →
      scarce k n (2^j) q b g A P →
      (Real.exp ε - 1) * (((2^j : ℕ) : ℝ) * (rk k (2^(j+m)) : ℝ)) ≤ g →
      ∃ t : ℕ, j ≤ t ∧ t+1 < j+m+length α a X ∧
        ξ / X^(exponent α) < slope k t - slope k (t+1) := by
  obtain ⟨a,ξ,ha',hx,rule⟩ := locate_bend (slope k) ha hC hB hε budget
  refine ⟨a,ξ,ha',hx,?_⟩
  intro j m n q b g A P X hX hm hn hA hP hq hp hprod few rate
  exact rule j m X hX hm (scarcity_window hk hn hA hP hq hp hprod few rate)

end PrimeScale
#print axioms PrimeScale.rk_pos
#print axioms PrimeScale.telescopes
#print axioms PrimeScale.log_gap
#print axioms PrimeScale.slope_nonneg
#print axioms PrimeScale.scarcity_window
#print axioms PrimeScale.finite_inverse
#print axioms PrimeScale.inverse
