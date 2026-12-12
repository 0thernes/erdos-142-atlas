import Mesh
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp density variation, real suprema and limits
The number-theoretic input is the integer predicate `Supply` from Mesh.
In particular the limits do not assume any uniformity in the prime number
theorem as the two fixed parameters vary.
-/

open Filter Topology
noncomputable section
namespace ScaleGrowth

def density (k n : ℕ) : ℝ := (r k n : ℝ) / n

def windows (k : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ N X : ℕ, 0 < N ∧ 0 < X ∧ (X : ℝ) ≤ C * N ∧ x = density k N / density k X - 1}

def W (k : ℕ) (C : ℝ) : ℝ := sSup (windows k C)

def losses (k : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = 1 - (r k (2*n) : ℝ) / (2 * (r k n : ℝ))}

def D (k : ℕ) : ℝ := sSup (losses k)

def ratios (k : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = (r k (2*n) : ℝ) / (r k n : ℝ)}

def infRatio (k : ℕ) : ℝ := sInf (ratios k)

theorem r_cast_pos {k n : ℕ} (hk : 3 ≤ k) (hn : 0 < n) : (0 : ℝ) < r k n :=
  Nat.cast_pos.mpr (positive hk hn)

theorem density_ratio (k N X : ℕ) :
    density k N / density k X = (X : ℝ) * r k N / ((N : ℝ) * r k X) := by
  simp only [density, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem windows_nonempty (k : ℕ) {C : ℝ} (hC : 1 < C) : (windows k C).Nonempty :=
  ⟨_, 1, 1, by decide, by decide, by simpa using hC.le, rfl⟩

/-- No use of the prime hypothesis is needed to justify the supremum.
The coarse estimate costs one full extra block. -/
theorem windows_bounded {k : ℕ} (hk : 3 ≤ k) (C : ℝ) : BddAbove (windows k C) := by
  refine ⟨C, ?_⟩
  rintro x ⟨N, X, hn, hx, h, rfl⟩
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have rx := r_cast_pos hk hx
  have le : N ≤ (N/X+1)*X := by
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add hx).le
  have paid : (r k N : ℝ) ≤ ((N/X : ℕ) + 1 : ℝ) * r k X := by
    exact_mod_cast blocks (k := k) (by omega) le
  have cov : ((N/X : ℕ) : ℝ) * X ≤ N := by exact_mod_cast Nat.div_mul_le_self N X
  rw [density_ratio, sub_le_iff_le_add, div_le_iff₀ (mul_pos hn' rx)]
  calc
    _ ≤ (X : ℝ) * (((N/X : ℕ) + 1 : ℝ) * r k X) :=
      mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg X)
    _ = (((N/X : ℕ) : ℝ) * X + X) * r k X := by ring
    _ ≤ ((N : ℝ) + C * N) * r k X := mul_le_mul_of_nonneg_right (add_le_add cov h) rx.le
    _ = _ := by ring

theorem losses_nonempty (k : ℕ) : (losses k).Nonempty := ⟨_, 1, by decide, rfl⟩

theorem losses_bounded (k : ℕ) : BddAbove (losses k) := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, _, rfl⟩
  exact sub_le_self _ (by positivity)

theorem ratios_nonempty (k : ℕ) : (ratios k).Nonempty := ⟨_, 1, by decide, rfl⟩

theorem ratios_bounded (k : ℕ) : BddBelow (ratios k) := by
  refine ⟨0, ?_⟩
  rintro x ⟨n, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem infRatio_eq (k : ℕ) : infRatio k = 2 - 2 * D k := by
  apply le_antisymm
  · have h : D k ≤ 1 - infRatio k / 2 := by
      apply csSup_le (losses_nonempty k)
      rintro x ⟨n, hn, rfl⟩
      have l : infRatio k ≤ (r k (2*n) : ℝ) / (r k n : ℝ) :=
        csInf_le (ratios_bounded k) ⟨n, hn, rfl⟩
      rw [mul_comm (2 : ℝ), ← div_div]
      linarith
    linarith
  · apply le_csInf (ratios_nonempty k)
    rintro x ⟨n, hn, rfl⟩
    have u : 1 - (r k (2*n) : ℝ) / (2 * (r k n : ℝ)) ≤ D k :=
      le_csSup (losses_bounded k) ⟨n, hn, rfl⟩
    rw [mul_comm (2 : ℝ), ← div_div] at u
    linarith

theorem D_le_W {k : ℕ} (hk : 3 ≤ k) : D k ≤ W k 2 := by
  apply csSup_le (losses_nonempty k)
  rintro x ⟨n, hn, rfl⟩
  have h2 : 0 < 2*n := by omega
  have l : density k n / density k (2*n) - 1 ≤ W k 2 :=
    le_csSup (windows_bounded hk 2) ⟨n, 2*n, hn, h2, by simp, rfl⟩
  apply le_trans _ l
  rw [density_ratio, Nat.cast_mul, Nat.cast_ofNat]
  have a := r_cast_pos hk hn
  have b := r_cast_pos hk h2
  have c : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mul_right_comm (2 : ℝ), mul_comm (n : ℝ) (r k (2*n) : ℝ),
      mul_div_mul_right _ _ c.ne']
  field_simp
  nlinarith [sq_nonneg (2 * (r k n : ℝ) - r k (2*n))]

theorem D_lower {k : ℕ} (hk : 3 ≤ k) : 1 / ((k : ℝ) + 1) ≤ D k := by
  obtain ⟨n, hn, hi, eq, lt⟩ := unavoidable_loss hk
  have l : 1 - (r k (2*n) : ℝ) / (2 * (r k n : ℝ)) ≤ D k :=
    le_csSup (losses_bounded k) ⟨n, hn, rfl⟩
  rw [eq] at l
  have h : (r k (2*n) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show r k (2*n) + 1 ≤ 2 * n by omega)
  have h' : 2 * (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hi
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans (one_div_le_one_div_of_le (by positivity) h') (le_trans ?_ l)
  field_simp
  linarith

/-- The pair of consecutive lengths k−1,k lies in every fixed admissible
window once k is large enough. -/
theorem W_lower {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * W k C := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (C - 1))
  refine eventually_atTop.mpr ⟨m+3, ?_⟩
  intro k hk
  have hk3 : 3 ≤ k := by omega
  have hp : 0 < k-1 := by omega
  have hk' : 0 < k := by omega
  have hm' : (m : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ k-1 by omega)
  have h : (k : ℝ) ≤ C * ((k-1 : ℕ) : ℝ) := by
    have u := (div_lt_iff₀ (sub_pos.mpr hC)).mp (hm.trans_le hm')
    have v : (k : ℝ) = ((k-1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show k = k-1+1 by omega)
    linarith
  have l : density k (k-1) / density k k - 1 ≤ W k C :=
    le_csSup (windows_bounded hk3 C) ⟨k-1, k, hp, hk', h, rfl⟩
  have p : (0 : ℝ) < ((k-1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨a,b⟩ := witness_window hk3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k))
  rw [density_ratio, a, b, mul_div_mul_right _ _ p.ne']
  have v : (k : ℝ) = ((k-1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k = k-1+1 by omega)
  rw [v]
  field_simp
  linarith

theorem W_upper (h : ∀ C t : ℕ, Supply C t) {C : ℝ} (hC : 1 < C)
    {B : ℝ} (hB : 1 < B) : ∀ᶠ k : ℕ in atTop, (k : ℝ) * W k C < B := by
  obtain ⟨M, hM⟩ := exists_nat_gt C
  obtain ⟨u, hu⟩ := exists_nat_one_div_lt (sub_pos.mpr hB)
  let t := u+1
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (by unfold t; omega)
  have tB : 1 + 1 / (t : ℝ) < B := by unfold t; push_cast; linarith
  obtain ⟨K, hK⟩ := uniform_windows (h M t)
  refine eventually_atTop.mpr ⟨K+3, ?_⟩
  intro k hk
  have hk3 : 3 ≤ k := by omega
  have pk : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  apply lt_of_le_of_lt _ tB
  rw [mul_comm, ← le_div_iff₀ pk]
  apply csSup_le (windows_nonempty k hC)
  rintro x ⟨N, X, hn, hx, hxN, rfl⟩
  have span : X ≤ M * N := by
    exact_mod_cast hxN.trans (mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg N))
  have pay : (t : ℝ) * k * X * r k N ≤ ((t : ℝ) * k + t + 1) * N * r k X := by
    exact_mod_cast hK k (by omega) N X hx span
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have rx := r_cast_pos hk3 hx
  rw [density_ratio]
  field_simp
  linarith

theorem tendsto_W (h : ∀ C t : ℕ, Supply C t) {C : ℝ} (hC : 1 < C) :
    Tendsto (fun k : ℕ => (k : ℝ) * W k C) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, fun _ hb => W_upper h hC hb⟩
  intro a ha
  exact (W_lower hC).mono (fun _ h₁ => ha.trans_le h₁)

theorem tendsto_D (h : ∀ C t : ℕ, Supply C t) :
    Tendsto (fun k : ℕ => (k : ℝ) * D k) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    refine eventually_atTop.mpr ⟨m+3, ?_⟩
    intro k hk
    have le : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      exact_mod_cast (show m+1 ≤ k+1 by omega)
    have small := (one_div_le_one_div_of_le (by positivity) le).trans_lt hm
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (D_lower (k := k) (by omega))
      (Nat.cast_nonneg k))
    have eq : (k : ℝ) * (1 / ((k : ℝ) + 1)) = 1 - 1 / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [eq]
    linarith
  · intro b hb
    have h₂ : (1 : ℝ) < 2 := by norm_num
    exact ((W_upper h h₂ hb).and (eventually_ge_atTop (3 : ℕ))).mono
      (fun k ⟨u,hk⟩ => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (D_le_W hk) (Nat.cast_nonneg k)) u)

theorem tendsto_infRatio (h : ∀ C t : ℕ, Supply C t) :
    Tendsto (fun k : ℕ => (k : ℝ) * (2 - infRatio k) / 2) atTop (𝓝 1) := by
  refine (tendsto_D h).congr ?_
  intro k
  rw [infRatio_eq]
  ring

#print axioms tendsto_W
#print axioms tendsto_D
#print axioms tendsto_infRatio
end ScaleGrowth
