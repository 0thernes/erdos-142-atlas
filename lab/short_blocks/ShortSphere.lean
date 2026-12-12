import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecificLimits.Normed
import Growth

/-! Obtain every subcritical dyadic rate from the finite sphere bound. -/
-- The sphere estimate and its rate proof are adapted from the companion
-- dyadic_splits/Blocks.lean. We use the Boolean characteristic-function maximum.
namespace ShortSphere
open Filter Topology

def DyadicGrowth (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < 2*b → ∀ D : Nat, ∃ k : Nat, D * a^k < f (2^k) * b^k

theorem beat_linear {a b : ℕ} (hab : a < b) (C : ℕ) :
    ∃ n : ℕ, 0 < n ∧ C * n * a^n < b^n := by
  have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have h : (a : ℝ) / b < 1 := (div_lt_one hb).mpr (by exact_mod_cast hab)
  have t := (tendsto_self_mul_const_pow_of_lt_one (by positivity) h).const_mul (C : ℝ)
  rw [mul_zero] at t
  obtain ⟨n,hpos,small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (t.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨n,hpos,?_⟩
  change (C : ℝ) * (n * ((a : ℝ) / b)^n) < 1 at small
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, div_lt_one (by positivity)] at small
  exact_mod_cast small

theorem digit_base {a b : ℕ} (hab : a < 2*b) :
    ∃ t d : ℕ, 0 < d ∧ 2*d = 2^t ∧ a^t < d * b^t := by
  obtain ⟨t,ht,h⟩ := beat_linear hab 2
  refine ⟨t, 2^(t-1), by positivity, ?_, ?_⟩
  · rw [← pow_succ', Nat.sub_add_cancel ht]
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  calc
    _ ≤ 2 * t * a^t := Nat.mul_le_mul_right _ (by omega)
    _ < (2*b)^t := h
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht]

theorem sphere (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    d^n ≤ rothNumberNat ((2*d-1)^n) * (n * d^2) := by
  have h := (div_le_iff₀ (by positivity : 0 < ((n * d^2 : ℕ) : ℝ))).mp
    (Behrend.bound_aux' n d)
  exact_mod_cast h

theorem growth (f : ℕ → ℕ) (h : ∀ n, rothNumberNat n ≤ f n) : DyadicGrowth f := by
  intro a b hab D
  obtain ⟨t,d,hd,ht,hbase⟩ := digit_base hab
  obtain ⟨n,hn,large⟩ := beat_linear hbase (D*d^2)
  have height : (2*d-1)^n ≤ 2^(t*n) := by
    rw [pow_mul, ← ht]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have lift := (rothNumberNat.monotone height).trans (h _)
  refine ⟨t*n, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := n*d^2)
  calc
    _ = D*d^2*n*(a^t)^n := by rw [pow_mul]; ac_rfl
    _ < (d*b^t)^n := large
    _ = d^n * b^(t*n) := by rw [mul_pow, pow_mul]
    _ ≤ (rothNumberNat ((2*d-1)^n) * (n*d^2)) * b^(t*n) :=
      Nat.mul_le_mul_right _ (sphere n d hn hd)
    _ ≤ (f (2^(t*n)) * (n*d^2)) * b^(t*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lift)
    _ = _ := by rw [Nat.mul_comm (f _) (n*d^2), Nat.mul_assoc (n*d^2)]

private theorem card_indicator (s : Finset ℕ) (m : ℕ) :
    ScaleGrowth.count (fun i => decide (i ∈ s)) m =
      ((Finset.range m).filter (fun i => i ∈ s)).card := by
  induction m with
  | zero => simp [ScaleGrowth.count]
  | succ m ih =>
    rw [ScaleGrowth.count, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hm : m ∈ s <;> simp [hm, Bool.toNat]

theorem lower {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : rothNumberNat m ≤ ScaleGrowth.r k m := by
  obtain ⟨s,hs,card,fr⟩ := rothNumberNat_spec m
  have good : ScaleGrowth.Free k (fun i => decide (i ∈ s)) := by
    intro a d hd hit
    have h (i : ℕ) (hi : i < k) : a+i*d ∈ s := of_decide_eq_true (hit i hi)
    have e := fr (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (by omega)
    omega
  have u := ScaleGrowth.cap (by omega : 0 < k) m good
  have hs' : (Finset.range m).filter (fun i => i ∈ s) = s := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩
  rwa [card_indicator,hs',card] at u

theorem dyadic {k : ℕ} (hk : 3 ≤ k) : DyadicGrowth (ScaleGrowth.r k) :=
  growth _ (lower hk)

end ShortSphere
#print axioms ShortSphere.dyadic
