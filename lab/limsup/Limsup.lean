-- SPDX-License-Identifier: Apache-2.0
import Finite
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The actual finite maxima for bounded differences, their real limit,
and the analytic meaning of `PeriodTransfer.Approaches`. -/
set_option autoImplicit false
open Filter
open scoped Classical Topology
namespace PeriodTransfer

variable {k D E n t r s : ℕ} {B : Word}

/-- Restricted differences in a window of length n. The tail is irrelevant. -/
def Admissible (k D n : ℕ) (B : Word) : Prop :=
  ∀ a d : ℕ, 0 < d → d ≤ D → a + (k-1)*d < n →
    (∀ i < k, B (a + i*d) = 1) → False

/-- Every finite admissible word extends by zeros to the infinite half-line. -/
theorem extend_prefix (hk : 0 < k) (hb : Binary B) (ha : Admissible k D n B) :
    ∃ P, Binary P ∧ Avoid k D P ∧ total P n = total B n := by
  let P : Word := fun i => if i < n then B i else 0
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < n
    · simpa only [P, ite_eq_left hi] using hb i
    · simp [P, hi]
  · intro a d hd hu h
    have step (i : ℕ) (hi : i < k) : a+i*d < n ∧ B (a+i*d) = 1 := by
      have e := h i hi
      by_cases hx : a+i*d < n
      · exact ⟨hx, by simpa [P, hx] using e⟩
      · simp [P, hx] at e
    exact ha a d hd hu (step (k-1) (by omega)).1 (fun i hi => (step i hi).2)
  · suffices ∀ m ≤ n, total P m = total B m from this n le_rfl
    intro m
    induction m with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [total, total, ih (by omega), show P j = B j from ite_eq_left (by omega)]

def Realizable (k D n a : ℕ) : Prop :=
  ∃ B, Binary B ∧ Avoid k D B ∧ total B n = a

noncomputable def maxCount (k D n : ℕ) : ℕ :=
  Nat.findGreatest (Realizable k D n) n

theorem total_le_length (hb : Binary B) (n : ℕ) : total B n ≤ n := by
  have h := sum_le (B := fun _ => 1) hb n
  simpa only [sum_const, Nat.mul_one] using h

theorem count_le_max (hb : Binary B) (ha : Avoid k D B) (n : ℕ) :
    total B n ≤ maxCount k D n :=
  Nat.le_findGreatest (total_le_length hb n) ⟨B, hb, ha, rfl⟩

theorem max_attained (hk : 0 < k) (D n : ℕ) :
    Realizable k D n (maxCount k D n) := by
  let B : Word := fun _ => 0
  have hB : Binary B := fun _ => Nat.zero_le _
  have ha : Avoid k D B := by
    intro a d _ _ hz
    exact Nat.zero_ne_one (hz 0 hk)
  exact Nat.findGreatest_spec (total_le_length hB n) ⟨B, hB, ha, rfl⟩

/-- The maximum defined through infinite words is exactly the finite extremum. -/
theorem maxCount_spec (hk : 0 < k) (D n : ℕ) :
    (∃ P, Binary P ∧ Admissible k D n P ∧ total P n = maxCount k D n) ∧
    (∀ P, Binary P → Admissible k D n P → total P n ≤ maxCount k D n) := by
  obtain ⟨P,hb,ha,hm⟩ := max_attained hk D n
  refine ⟨⟨P,hb,fun a d hd hu _ => ha a d hd hu,hm⟩, ?_⟩
  intro B hbin hav
  obtain ⟨Q,hq,haq,h⟩ := extend_prefix hk hbin hav
  rw [← h]
  exact count_le_max hq haq n

noncomputable def density (k D n : ℕ) : ℝ := (maxCount k D n : ℝ) / n

noncomputable def beta (k D : ℕ) : ℝ := limsup (density k D) atTop

theorem count_bound (hk : 0 < k) (D t n : ℕ) :
    t * maxCount k D n ≤ n * maxCount k D t + t*t := by
  obtain ⟨P,hb,ha,hm⟩ := max_attained hk D n
  have bound (i : ℕ) : win P t i ≤ maxCount k D t := by
    have hav : Avoid k D (shift P i) := by
      intro a d hd hu h
      apply ha (i+a) d hd hu
      intro j hj
      rw [Nat.add_assoc]
      exact h j hj
    exact count_le_max (B := shift P i) (fun j => hb (i+j)) hav t
  have upper := sum_le (B := fun _ => maxCount k D t) bound n
  rw [sum_const] at upper
  have lower := finite_average hb n t
  rw [Nat.mul_one, hm] at lower
  exact Nat.le_trans lower (Nat.add_le_add_right upper _)

theorem count_window_upper (hk : 3 ≤ k) (ht : t ≤ 2*D+1) (hr : Upper k t r) :
    maxCount k D t ≤ r := by
  obtain ⟨B,hb,ha,hm⟩ := max_attained (by omega : 0 < k) D t
  have h := win_bound hk ht ha hb hr 0
  have h0 : shift B 0 = B := by funext i; simp [shift]
  simpa only [win, h0, hm] using h

theorem boundary_error (hk : 3 ≤ k) (ht : t ≤ 2*D+1) (hr : Upper k t r) (n : ℕ) :
    t * maxCount k D n ≤ n * r + t*t :=
  (count_bound (by omega : 0 < k) D t n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (count_window_upper hk ht hr)) _)

theorem density_upper_bdd (k D : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (density k D) := by
  refine ⟨1, ?_⟩
  change ∀ᶠ n : ℕ in atTop, density k D n ≤ 1
  refine (eventually_ge_atTop 1).mono ?_
  intro n hn
  have nh : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold density
  rw [div_le_iff₀ nh, one_mul]
  exact_mod_cast (show maxCount k D n ≤ n from Nat.findGreatest_le n)

theorem density_lower_bdd (k D : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (density k D) := by
  refine ⟨0, ?_⟩
  change ∀ᶠ n : ℕ in atTop, 0 ≤ density k D n
  exact Eventually.of_forall (fun n => by unfold density; positivity)

/-- All positive-length optimal densities dominate the limsup. -/
theorem beta_le_density (hk : 0 < k) (D : ℕ) (ht : 0 < t) :
    beta k D ≤ density k D t := by
  by_contra! h
  obtain ⟨c,hc,hb⟩ := exists_between h
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have gap : 0 < c * t - (maxCount k D t : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ ht').mp hc)
  obtain ⟨N,hN⟩ := exists_nat_gt ((t:ℝ) * t / (c*t - maxCount k D t))
  have below := frequently_lt_of_lt_limsup (density_lower_bdd k D).isCoboundedUnder_le hb
  obtain ⟨n,hn,hnc⟩ := frequently_atTop.mp below (N+1)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hn').mp hnc) ht'
  have h2 := (div_lt_iff₀ gap).mp
    (hN.trans (show (N : ℝ) < n by exact_mod_cast (show N < n by omega)))
  have h3 : (t : ℝ) * maxCount k D n ≤ n * (maxCount k D t : ℝ) + (t:ℝ)*t := by
    exact_mod_cast count_bound hk D t n
  linarith only [h1,h2,h3]

/-- The real limsup is a limit, with no periodic input or convergence rate assumed. -/
theorem density_tendsto (hk : 0 < k) (D : ℕ) :
    Tendsto (density k D) atTop (𝓝 (beta k D)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c hc
    exact (eventually_ge_atTop 1).mono fun n hn =>
      hc.trans_le (beta_le_density hk D (by omega : 0 < n))
  · intro c hc
    exact eventually_lt_of_limsup_lt hc (density_upper_bdd k D)

theorem beta_upper (hk : 3 ≤ k) (ht : 0 < t) (hD : t ≤ 2*D+1)
    (hr : Upper k t r) : beta k D ≤ (r:ℝ) / t := by
  apply (beta_le_density (by omega : 0 < k) D ht).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
  exact_mod_cast count_window_upper hk hD hr

/-- Without a local upper bound, the integer predicate characterizes a weak inequality. -/
theorem approaches_iff_le_beta (hk : 0 < k) (ht : 0 < t) :
    Approaches k D t r ↔ (r:ℝ) / t ≤ beta k D := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨c,hc,hi⟩ := exists_between hlt
    have gap : 0 < (r:ℝ) - c*t := sub_pos.mpr ((lt_div_iff₀ ht').mp hi)
    obtain ⟨L,hL⟩ := exists_nat_gt (1 / ((r:ℝ) - c*t))
    have Lpos : 0 < (L:ℝ) := lt_trans (one_div_pos.mpr gap) hL
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc (density_upper_bdd k D))
    obtain ⟨B,n,hb,ha,hs⟩ := h L (L*(t*N)+N+1) (by exact_mod_cast Lpos) (Nat.succ_pos _)
    have hlen : N < n := by
      by_contra! hshort
      have hh := Nat.add_le_add
        (Nat.mul_le_mul_left L (Nat.mul_le_mul_left t ((total_le_length hb n).trans hshort))) hshort
      omega
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have mass : (total B n : ℝ) < c*n :=
      lt_of_le_of_lt (by exact_mod_cast count_le_max hb ha n)
        ((div_lt_iff₀ hn).mp (hN n hlen.le))
    have h1 := mul_lt_mul_of_pos_left mass (mul_pos Lpos ht')
    have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ gap).mp hL) hn
    have h3 : (L:ℝ) * (n * (r:ℝ)) < L * (t * (total B n : ℝ)) + n := by
      exact_mod_cast (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hs)
    linarith only [h1,h2,h3]
  · intro h L K _ _
    obtain ⟨B,hb,ha,hm⟩ := max_attained hk D (K+1)
    refine ⟨B,K+1,hb,ha,?_⟩
    have hl := h.trans (beta_le_density hk D (Nat.succ_pos K))
    have hd := (div_le_div_iff₀ ht' (by positivity : 0 < ((K+1:ℕ):ℝ))).mp hl
    have hmass : r * (K+1) ≤ maxCount k D (K+1) * t := by exact_mod_cast hd
    rw [hm, Nat.mul_comm (K+1) r, Nat.mul_comm t (maxCount k D (K+1))]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left L hmass) K)
      (Nat.lt_succ_self _)

/-- Equality at a window upper bound is precisely the finite prefix test. -/
theorem approaches_iff_limsup (hk : 3 ≤ k) (ht : 0 < t) (hD : t ≤ 2*D+1)
    (hr : Upper k t r) :
    Approaches k D t r ↔ limsup (density k D) atTop = (r:ℝ) / t := by
  rw [approaches_iff_le_beta (by omega : 0 < k) ht]
  exact ⟨fun h => le_antisymm (beta_upper hk ht hD hr) h, fun h => h.ge⟩

theorem limsup_plateau (hk : 3 ≤ k) (hr : Upper k (2*D+1) r)
    (h : beta k D = (r:ℝ) / (↑(2*D+1 : ℕ))) (lo : D ≤ E) (hi : E ≤ 2*D) :
    beta k E = beta k D := by
  have hd := (approaches_iff_limsup hk (by omega) le_rfl hr).mpr h
  have he := (limit_plateau hk hr hd lo hi).1
  rw [h]
  exact (approaches_iff_limsup hk (by omega) (by omega : 2*D+1 ≤ 2*E+1) hr).mp he

theorem limsup_spacing (hk : 3 ≤ k) (lt : D < E)
    (hr : Upper k (2*D+1) r) (hs : Upper k (2*E+1) s)
    (hD : beta k D = (r:ℝ) / (↑(2*D+1 : ℕ)))
    (hE : beta k E = (s:ℝ) / (↑(2*E+1 : ℕ))) :
    2*D < E :=
  limit_spacing hk lt hr hs ((approaches_iff_limsup hk (by omega) le_rfl hr).mpr hD)
    ((approaches_iff_limsup hk (by omega) le_rfl hs).mpr hE)

/-- At the critical length t = 2D+1, a positive density deficit is at least
1/(L*t), with L = floor(k/2)*t+1. -/
theorem deficit_gap (hk : 3 ≤ k) (hr : Upper k (2*D+1) r)
    (hlt : beta k D < (r:ℝ) / (↑(2*D+1 : ℕ))) :
    let t := 2*D+1
    let L := k/2*t+1
    1 ≤ (L:ℝ) * ((r:ℝ) - (t:ℝ)*beta k D) := by
  let t := 2*D+1
  let L := k/2*t+1
  let C := L*(t*t)+L*(L*r)
  change 1 ≤ (L:ℝ) * ((r:ℝ) - (t:ℝ)*beta k D)
  have ht : 0 < t := Nat.succ_pos _
  have hL : 0 < L := Nat.succ_pos _
  by_contra! hbad
  have hgap : 0 < 1 - (L:ℝ) * ((r:ℝ) - (t:ℝ)*beta k D) := sub_pos.mpr hbad
  obtain ⟨n,hn⟩ := exists_nat_gt ((C:ℝ) / (1 - (L:ℝ)*((r:ℝ) - (t:ℝ)*beta k D)))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg C) hgap.le) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hmass := (le_div_iff₀ hn').mp (beta_le_density (by omega : 0 < k) D hn0)
  have h1 := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (L:ℝ) * (t:ℝ) by positivity)
  have h2 := (div_lt_iff₀ hgap).mp hn
  have h3 : (L:ℝ) * (n * (r:ℝ)) + C < L * (t * (maxCount k D n : ℝ)) + n := by
    linarith only [h1,h2]
  obtain ⟨B,hb,ha,hm⟩ := max_attained (by omega : 0 < k) D n
  have hc : L*(n*r) + C < L*(t*total B n)+n := by
    rw [hm]
    exact_mod_cast h3
  obtain ⟨P,hp,htp,hav,hmass'⟩ := prefix_witness (n := n) hk hb ha hr hc
  have he : Avoid k D P := fun a d hd hu => hav a d hd (by omega)
  have ha' := periodic_approaches ht hp htp he hmass'
  exact (not_le_of_gt hlt) ((approaches_iff_le_beta (by omega : 0 < k) ht).mp ha')

#print axioms deficit_gap
#print axioms maxCount_spec
#print axioms boundary_error
#print axioms beta_le_density
#print axioms density_tendsto
#print axioms approaches_iff_le_beta
#print axioms approaches_iff_limsup
#print axioms limsup_plateau
#print axioms limsup_spacing
end PeriodTransfer
