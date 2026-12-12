import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Exact extremal problem for nonnegative losses under a bound on every
block sum and a possibly different bound on each downward step.
The caps are indexed from the initial loss under investigation.
-/

namespace Curvature
noncomputable section

def initialSum (f : ℕ → ℝ) (h : ℕ) : ℝ := ∑ i ∈ Finset.range h, f i

theorem initialSum_add (f : ℕ → ℝ) (h : ℕ) :
    initialSum f (h+1) = initialSum f h + f h := Finset.sum_range_succ _ _

@[simp] theorem initialSum_zero (f : ℕ → ℝ) : initialSum f 0 = 0 := by simp [initialSum]

theorem initialSum_mono {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : Monotone (initialSum f) := by
  intro m n h
  unfold initialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hf i)

theorem initialSum_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ℕ) : 0 ≤ initialSum f h :=
  Finset.sum_nonneg (fun i _ => hf i)

structure Admissible (U e d : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  drop : ∀ i, d i - d (i+1) ≤ e i
  budget : ∀ j h, initialSum (fun i => d (j+i)) h ≤ U h

def ramp (e : ℕ → ℝ) (x : ℝ) (i : ℕ) := max 0 (x - initialSum e i)

def cap (U e : ℕ → ℝ) (h : ℕ) := (U h + initialSum (initialSum e) h) / h

/-- We take the infimum over positive lengths only. -/
def envelope (U e : ℕ → ℝ) := sInf (Set.range (fun i : ℕ => cap U e (i+1)))

variable {U e d : ℕ → ℝ} {x : ℝ}

theorem ramp_le (hd : Admissible U e d) (i : ℕ) : ramp e (d 0) i ≤ d i := by
  apply max_le (hd.nonneg i)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [initialSum_add]
    linarith [hd.drop i]

theorem signed_initialSum (e : ℕ → ℝ) (x : ℝ) (h : ℕ) :
    initialSum (fun i => x - initialSum e i) h = h * x - initialSum (initialSum e) h := by
  simp [initialSum, Finset.sum_sub_distrib]

/-- Each positive length uses only its own prefix budget and
the first h−1 downward-step bounds. -/
theorem finite_bound {h : ℕ} (hh : 0 < h) (hb : initialSum d h ≤ U h)
    (hc : ∀ i, i+1 < h → d i - d (i+1) ≤ e i) :
    d 0 ≤ cap U e h := by
  have hlow (i : ℕ) (hi : i < h) : d 0 - initialSum e i ≤ d i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [initialSum_add]
      linarith [ih (by omega), hc i hi]
  have ht : initialSum (fun i => d 0 - initialSum e i) h ≤ initialSum d h :=
    Finset.sum_le_sum (fun i hi => hlow i (Finset.mem_range.mp hi))
  rw [signed_initialSum] at ht
  apply (le_div_iff₀ (Nat.cast_pos.mpr hh : (0:ℝ) < h)).mpr
  linarith

theorem upper (hd : Admissible U e d) : d 0 ≤ envelope U e := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact finite_bound (Nat.succ_pos n) (by simpa using hd.budget 0 (n+1))
    (fun i _ => hd.drop i)

theorem caps_nonneg (hU : ∀ h, 0 ≤ U h) (he : ∀ i, 0 ≤ e i) (h : ℕ) :
    0 ≤ cap U e h :=
  div_nonneg (add_nonneg (hU h) (initialSum_nonneg (initialSum_nonneg he) h)) (Nat.cast_nonneg h)

theorem envelope_nonneg (hU : ∀ h, 0 ≤ U h) (he : ∀ i, 0 ≤ e i) :
    0 ≤ envelope U e := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact caps_nonneg hU he _

theorem envelope_le (hU : ∀ h, 0 ≤ U h) (he : ∀ i, 0 ≤ e i) {h : ℕ} (hh : 0 < h) :
    envelope U e ≤ cap U e h := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact caps_nonneg hU he _
  · exact ⟨h-1, by simp [Nat.sub_add_cancel hh]⟩

theorem ramp_initialSum (he : ∀ i, 0 ≤ e i) (x : ℝ) (h : ℕ) :
    ∃ t ≤ h, initialSum (ramp e x) h = t * x - initialSum (initialSum e) t := by
  induction h with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ h ih =>
    by_cases hi : initialSum e h ≤ x
    · refine ⟨h+1, le_rfl, ?_⟩
      rw [← signed_initialSum e x (h+1)]
      refine Finset.sum_congr rfl ?_
      intro i hm
      have hle : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      exact max_eq_right (sub_nonneg.mpr ((initialSum_mono he hle).trans hi))
    obtain ⟨t,ht,hv⟩ := ih
    refine ⟨t, by omega, ?_⟩
    rw [initialSum_add, hv, ramp, max_eq_left (sub_nonpos.mpr (le_of_not_ge hi)), add_zero]

theorem ramp_admissible (hU : ∀ h, 0 ≤ U h) (hm : Monotone U) (he : ∀ i, 0 ≤ e i)
    (hx : x ≤ envelope U e) : Admissible U e (ramp e x) := by
  refine ⟨fun _ => le_max_left _ _, ?_, ?_⟩
  · intro i
    unfold ramp
    rw [initialSum_add, sub_le_iff_le_add]
    apply max_le
    · exact add_nonneg (he i) (le_max_left _ _)
    linarith [le_max_right (0:ℝ) (x - (initialSum e i + e i))]
  intro j h
  have hs : initialSum (fun i => ramp e x (j+i)) h ≤ initialSum (ramp e x) h := by
    apply Finset.sum_le_sum
    intro i _
    exact max_le_max le_rfl (sub_le_sub_left (initialSum_mono he (Nat.le_add_left i j)) x)
  obtain ⟨t,ht,htot⟩ := ramp_initialSum he x h
  rw [htot] at hs
  apply hs.trans
  apply le_trans _ (hm ht)
  by_cases hz : t = 0
  · simpa [hz] using hU 0
  have hu := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : (0:ℝ) < t)).mp
    (hx.trans (envelope_le hU he (Nat.pos_of_ne_zero hz)))
  linarith

theorem feasible_iff (hU : ∀ h, 0 ≤ U h) (hm : Monotone U) (he : ∀ i, 0 ≤ e i) :
    (∃ d, Admissible U e d ∧ d 0 = x) ↔ 0 ≤ x ∧ x ≤ envelope U e := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨hd.nonneg _, upper hd⟩
  rintro ⟨hx,hle⟩
  exact ⟨ramp e x, ramp_admissible hU hm he hle, by simp [ramp, max_eq_right hx]⟩

theorem sharp (hU : ∀ h, 0 ≤ U h) (hm : Monotone U) (he : ∀ i, 0 ≤ e i) :
    IsGreatest {x | ∃ d, Admissible U e d ∧ d 0 = x} (envelope U e) := by
  refine ⟨(feasible_iff hU hm he).mpr ⟨envelope_nonneg hU he, le_rfl⟩, ?_⟩
  intro x hx
  exact ((feasible_iff hU hm he).mp hx).2

theorem constant_initialSum (ε : ℝ) (h : ℕ) :
    initialSum (initialSum (fun _ => ε)) h = h * ((h:ℝ)-1) * ε / 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [initialSum_add, ih, Nat.cast_succ]
    have he : initialSum (fun _ => ε) h = h * ε := by simp [initialSum]
    rw [he]
    ring

theorem constant_cap (U : ℕ → ℝ) (ε : ℝ) {h : ℕ} (hh : 0 < h) :
    cap U (fun _ => ε) h = U h / h + ((h:ℝ)-1) * ε / 2 := by
  have hn : (0:ℝ) < h := Nat.cast_pos.mpr hh
  rw [cap, constant_initialSum]
  field_simp

theorem sharp_constant (hU : ∀ h, 0 ≤ U h) (hm : Monotone U) {ε : ℝ} (he : 0 ≤ ε) :
    IsGreatest {x | ∃ d, Admissible U (fun _ => ε) d ∧ d 0 = x}
      (sInf (Set.range (fun i : ℕ => U (i+1) / (i+1:ℝ) + i * ε / 2))) := by
  have hh := sharp hU hm (fun _ => he)
  have eq : (fun i : ℕ => cap U (fun _ => ε) (i+1)) =
      (fun i : ℕ => U (i+1) / (i+1:ℝ) + i * ε / 2) := by
    funext i
    rw [constant_cap U ε (Nat.succ_pos i), Nat.cast_succ, add_sub_cancel_right]
  unfold envelope at hh
  rwa [eq] at hh
/-- Apply the finite bound to the increments of a log-deficit F. -/
theorem defect {h : ℕ} (hh : 0 < h) (F : ℕ → ℝ) (hb : F h - F 0 ≤ U h)
    (hc : ∀ i, i+1 < h → 2 * F (i+1) - F i - F (i+2) ≤ e i) :
    F 1 - F 0 ≤ cap U e h := by
  let g := fun i => F (i+1) - F i
  have telescopes (m : ℕ) : initialSum g m = F m - F 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [initialSum_add, ih]
      unfold g
      ring
  apply finite_bound (d := g) hh (by rw [telescopes]; exact hb)
  intro i hi
  unfold g
  linarith [hc i hi]

end
end Curvature
#print axioms Curvature.finite_bound
#print axioms Curvature.ramp_le
#print axioms Curvature.feasible_iff
#print axioms Curvature.sharp
#print axioms Curvature.sharp_constant
#print axioms Curvature.defect
