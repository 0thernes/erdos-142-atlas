import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Persistent additive gaps between adjacent progression lengths

Alexander Stephen Donahue, Independent Researcher, Spokane, Washington.
ORCID 0009-0006-8168-9648.

Splice.persistent_exact and Splice.telescope are finite theorems.
Rankin.sp35 proves the application from the triple upper bound alone.
Splice.gap_or_half has no analytic hypotheses.
-/

/-! ## Splice -/
section
/-! The interval extremal function and the persistent adjacent gap. -/
namespace Splice
noncomputable section

def Free (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i*d ∈ s) → False

private theorem has_optimum {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧ Free k s ∧
      ∀ t : Finset ℕ, t ⊆ Finset.range N → Free k t → t.card ≤ s.card := by
  classical
  let family := (Finset.range N).powerset.filter (Free k)
  have h : family.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro a d _ h
    exact Finset.notMem_empty _ (h 0 hk)
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image family Finset.card h
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  refine ⟨s, Finset.mem_powerset.mp hs₁, hs₂, ?_⟩
  intro t ht ft
  exact hmax t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,ft⟩)

/-- The maximum cardinality in the interval from 0 through N−1. -/
def r (k N : ℕ) : ℕ :=
  if hk : 0 < k then (Classical.choose (has_optimum hk N)).card else 0

theorem extremizer {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧ Free k s ∧ s.card = r k N := by
  have h := Classical.choose_spec (has_optimum hk N)
  exact ⟨_, h.1, h.2.1, by rw [r, dite_eq_left hk]⟩

theorem card_le {k N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range N) (hf : Free k s) :
    s.card ≤ r k N := by
  have hk : 0 < k := by
    by_contra! h
    exact hf 0 1 (by decide) (fun i hi => False.elim (by omega))
  rw [r, dite_eq_left hk]
  exact (Classical.choose_spec (has_optimum hk N)).2.2 s hs hf

theorem mono {k : ℕ} (hk : 0 < k) : Monotone (r k) := by
  intro m n h
  obtain ⟨s, hs, fs, hc⟩ := extremizer hk m
  rw [← hc]
  refine card_le ?_ fs
  intro x hx
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hs hx)) h)

theorem r_le {k : ℕ} (hk : 0 < k) (N : ℕ) : r k N ≤ N := by
  obtain ⟨s, hs, _, hc⟩ := extremizer hk N
  rw [← hc]
  simpa only [Finset.card_range] using Finset.card_le_card hs

theorem r_pos {k N : ℕ} (hk : 2 ≤ k) (hN : 0 < N) : 0 < r k N := by
  have hs : ({0} : Finset ℕ) ⊆ Finset.range N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hN)
  have hf : Free k {0} := by
    intro a d hd h
    have he := Finset.mem_singleton.mp (h 1 (by omega))
    rw [one_mul] at he
    omega
  exact lt_of_lt_of_le (by simp) (card_le hs hf)

theorem length_mono {k l : ℕ} (hk : 0 < k) (h : k ≤ l) (N : ℕ) : r k N ≤ r l N := by
  obtain ⟨s, hs, fs, hc⟩ := extremizer hk N
  rw [← hc]
  exact card_le hs (fun a d hd hp => fs a d hd (fun i hi => hp i (hi.trans_le h)))

theorem interval_add {k : ℕ} (hk : 0 < k) (M N : ℕ) :
    r k (M+N) ≤ r k M + r k N := by
  obtain ⟨s, hs, hf, hc⟩ := extremizer hk (M+N)
  let l := s.filter (fun x => x < M)
  let u := s.filter (fun x => ¬x < M)
  have left : l.card ≤ r k M := by
    apply card_le
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro a d hd h
      exact hf a d hd (fun i hi => (Finset.mem_filter.mp (h i hi)).1)
  have inj : Set.InjOn (fun x => x-M) (u : Set ℕ) := by
    intro x hx y hy h
    have := (Finset.mem_filter.mp (show x ∈ u from hx)).2
    have := (Finset.mem_filter.mp (show y ∈ u from hy)).2
    change x-M = y-M at h
    omega
  have right : u.card ≤ r k N := by
    rw [← Finset.card_image_of_injOn inj]
    apply card_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      have h := Finset.mem_range.mp (hs hx₁)
      apply Finset.mem_range.mpr
      omega
    · intro a d hd h
      apply hf (M+a) d hd
      intro i hi
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (h i hi)
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      change x-M = a+i*d at he
      rwa [show M+a+i*d = x by omega]
  have sizes : l.card + u.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => x < M)
  omega

#print axioms extremizer
#print axioms card_le
#print axioms interval_add

/-- Put a (k+1)-free block on the left and a k-free block on the right.
If the second term of a progression lies in the left block, its step
is too small to jump the gap. Otherwise the last k terms lie on the right. -/
theorem splice {k : ℕ} (hk : 3 ≤ k) (M L : ℕ) :
    r k M + r (k+1) L ≤ r (k+1) (M+2*L) := by
  obtain ⟨s, hs, fs, cs⟩ := extremizer (show 0 < k by omega) M
  obtain ⟨t, ht, ft, ct⟩ := extremizer (Nat.succ_pos k) L
  let u := s.image (fun x => 2*L+x)
  have high {x} (h : x ∈ u) : 2*L ≤ x ∧ x < M+2*L ∧ x-2*L ∈ s := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp (hs hy)
    exact ⟨by omega, by omega, by simpa using hy⟩
  have low {x} (h : x ∈ t) : x < L := Finset.mem_range.mp (ht h)
  have disj : Disjoint u t := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have := (high hx).1
    have := low hx'
    omega
  have size : u.card = s.card := Finset.card_image_of_injective _ (by
    intro x y h
    exact Nat.add_left_cancel h)
  rw [← cs, ← ct, ← size, ← Finset.card_union_of_disjoint disj]
  apply card_le
  · intro x hx
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hx with h | h
    · exact (high h).2.1
    · have := low h
      omega
  · intro a d hd h
    have h₁ := Finset.mem_union.mp (h 1 (by omega))
    rw [one_mul] at h₁
    rcases h₁ with hu | ht'
    · have := (high hu).1
      apply fs (a+d-2*L) d hd
      intro i hi
      have h' := Finset.mem_union.mp (h (i+1) (by omega))
      rw [Nat.add_mul, one_mul] at h'
      rcases h' with h' | h'
      · have hx := (high h').2.2
        rwa [show a+d-2*L+i*d = a+(i*d+d)-2*L by omega]
      · have := low h'
        omega
    · have hd' := low ht'
      apply ft a d hd
      intro i hi
      induction i with
      | zero =>
        rcases Finset.mem_union.mp (h 0 hi) with h' | h'
        · have hlow := (high h').1
          rw [Nat.zero_mul] at hlow
          omega
        · exact h'
      | succ i ih =>
        have hp := low (ih (by omega))
        rcases Finset.mem_union.mp (h (i+1) hi) with h' | h'
        · have hlow := (high h').1
          rw [Nat.add_mul, one_mul] at hlow
          omega
        · exact h'

/-- One finite lead over twice the shorter extremal number gives an
additive gap at every subsequent length. -/
theorem persistent {k L N : ℕ} (hk : 3 ≤ k) (h : L ≤ N) :
    r k N + r (k+1) L ≤ r (k+1) N + 2*r k L := by
  have hk' : 0 < k := by omega
  have h₂ : r k (2*L) ≤ r k L + r k L := by
    rw [Nat.two_mul]
    exact interval_add hk' L L
  by_cases hN : 2*L ≤ N
  · have hs := splice hk (N-2*L) L
    have hu := interval_add hk' (N-2*L) (2*L)
    rw [Nat.sub_add_cancel hN] at hs hu
    omega
  · have h₁ := mono hk' (show N ≤ 2*L by omega)
    have h₃ : r (k+1) L ≤ r (k+1) N := mono (Nat.succ_pos k) h
    omega

#print axioms mono
#print axioms length_mono
#print axioms r_pos
#print axioms splice
#print axioms persistent
end
end Splice
end

/-! ## Adjacent -/
section
/-!
# Uniform additive gaps from a single interval

All comparisons preceding the last analytic application are on natural numbers.
The quantifiers in TailLead put the interval L before the universal N.
-/
namespace Splice
open Filter

def UnboundedRatio (a b : ℕ) : Prop :=
  ∀ D : ℕ, ∃ n : ℕ, D * r a n < r b n

def GapDiverges (k : ℕ) : Prop :=
  ∀ t : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N → r k N + t ≤ r (k+1) N

def TailLead (k : ℕ) : Prop :=
  ∀ t M : ℕ, ∃ L : ℕ, M < L ∧
    ∀ N : ℕ, L ≤ N →
      t * r (k+1) L ≤ (t+1) * (r (k+1) N - r k N)

/-- Multiplicative domination is transitive. A strict unbounded
endpoint ratio forces one fixed, unbounded adjacent ratio. -/
theorem select_adjacent {a K : ℕ} (ha : a ≤ K) (h : UnboundedRatio a K) :
    ∃ k : ℕ, a ≤ k ∧ k < K ∧ UnboundedRatio k (k+1) := by
  by_contra! no
  have step : ∀ k : ℕ, a ≤ k → k < K → ∃ D : ℕ, ∀ n : ℕ, r (k+1) n ≤ D * r k n := by
    intro k hk hK
    have t := no k hk hK
    unfold UnboundedRatio at t
    push Not at t
    exact t
  have chain : ∀ i : ℕ, a ≤ i → i ≤ K → ∃ D : ℕ, ∀ n : ℕ, r i n ≤ D * r a n := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => ⟨1,fun n => by simp⟩
    | succ i hi ih =>
      intro h'
      obtain ⟨A,hA⟩ := ih (by omega)
      obtain ⟨B,hB⟩ := step i hi h'
      refine ⟨B*A, fun n => ?_⟩
      rw [Nat.mul_assoc]
      exact (hB n).trans (Nat.mul_le_mul_left B (hA n))
  obtain ⟨D,hD⟩ := chain K ha le_rfl
  obtain ⟨n,hn⟩ := h D
  exact hn.not_ge (hD n)

theorem ratio_late {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (h : UnboundedRatio a b)
    (D M : ℕ) : ∃ n : ℕ, M < n ∧ D * r a n < r b n := by
  obtain ⟨n,hn⟩ := h (M+D)
  have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hn.trans_le (r_le hb n))
  have hm : M+D ≤ (M+D)*r a n := Nat.le_mul_of_pos_right _ (r_pos ha hn')
  rw [Nat.add_mul] at hn hm
  exact ⟨n,by have := r_le hb n; omega,by omega⟩

/-- A record at L forces a persistent additive gain at every later N. -/
theorem tail_of_ratio {k : ℕ} (hk : 3 ≤ k) (h : UnboundedRatio k (k+1)) : TailLead k := by
  intro t M
  obtain ⟨L,hL,he⟩ := ratio_late (b := k+1) (by omega) (by omega) h (2*(t+1)) M
  refine ⟨L,hL,fun N hN => ?_⟩
  have hp := persistent hk hN
  have hgap : r (k+1) L ≤ (r (k+1) N - r k N) + 2 * r k L := by omega
  have u := Nat.mul_le_mul_left (t+1) hgap
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (t+1) 2] at u
  rw [Nat.add_mul t 1 (r (k+1) L), Nat.one_mul] at u
  omega

theorem ratio_of_tail {k : ℕ} (hk : 3 ≤ k) (h : TailLead k) : UnboundedRatio k (k+1) := by
  intro t
  obtain ⟨L,hL,hp⟩ := h t 0
  have h₀ := hp L le_rfl
  have h₁ := length_mono (show 0 < k by omega) (show k ≤ k+1 by omega) L
  have h₂ := r_pos (show 2 ≤ k by omega) hL
  refine ⟨L, ?_⟩
  rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul] at h₀
  simp only [Nat.one_mul] at h₀
  have h₃ := Nat.mul_le_mul_left t h₁
  omega

theorem tail_iff {k : ℕ} (hk : 3 ≤ k) :
    TailLead k ↔ UnboundedRatio k (k+1) :=
  ⟨ratio_of_tail hk, tail_of_ratio hk⟩

theorem diverges_of_ratio {k : ℕ} (hk : 3 ≤ k) (h : UnboundedRatio k (k+1)) :
    GapDiverges k := by
  intro t
  obtain ⟨L,hL,he⟩ := ratio_late (b := k+1) (by omega) (by omega) h (2+t) 0
  have h₀ := Nat.le_mul_of_pos_right t (r_pos (show 2 ≤ k by omega) hL)
  rw [Nat.add_mul] at he
  exact ⟨L, fun N hN => by have := persistent hk hN; omega⟩

theorem gap_limit {k : ℕ} (h : GapDiverges k) :
    Tendsto (fun n : ℕ => r (k+1) n - r k n) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  obtain ⟨L,hL⟩ := h t
  exact eventually_atTop.mpr ⟨L, fun n hn => by have := hL n hn; omega⟩

theorem endpoint_to_tail {a K : ℕ} (ha : 3 ≤ a) (hak : a ≤ K)
    (h : UnboundedRatio a K) :
    ∃ k : ℕ, a ≤ k ∧ k < K ∧ TailLead k ∧
      Tendsto (fun n : ℕ => r (k+1) n - r k n) atTop atTop := by
  obtain ⟨k,hk,hK,hr⟩ := select_adjacent hak h
  exact ⟨k,hk,hK,tail_of_ratio (ha.trans hk) hr,
    gap_limit (diverges_of_ratio (ha.trans hk) hr)⟩

#print axioms select_adjacent
#print axioms ratio_late
#print axioms tail_iff
#print axioms gap_limit
#print axioms endpoint_to_tail
end Splice
end

/-! ## Telescope -/
section
/-! A finite telescope with a single adjacent length valid across its entire tail. -/
namespace Splice

theorem persistent_exact {k L N : ℕ} (hk : 3 ≤ k) (h : L ≤ N) :
    r k N + r (k+1) L ≤ r (k+1) N + r k (2*L) := by
  have hk' : 0 < k := by omega
  by_cases hN : 2*L ≤ N
  · have hs := splice hk (N-2*L) L
    have hu := interval_add hk' (N-2*L) (2*L)
    rw [Nat.sub_add_cancel hN] at hs hu
    omega
  · have h₁ := mono hk' (show N ≤ 2*L by omega)
    have h₂ : r (k+1) L ≤ r (k+1) N := mono (Nat.succ_pos k) h
    omega

theorem gap_exact {k L N : ℕ} (hk : 3 ≤ k) (h : L ≤ N) :
    r (k+1) L - r k (2*L) ≤ r (k+1) N - r k N := by
  have := persistent_exact hk h
  omega

/-- Starting at the longest progression length, double the interval at every
step down. The chosen adjacent pair works simultaneously at all lengths above
its own threshold, without rounding the right hand side. -/
theorem telescope {a d : ℕ} (ha : 3 ≤ a) (hd : 0 < d) (L : ℕ) :
    ∃ k : ℕ, a ≤ k ∧ k < a+d ∧ ∀ N : ℕ, 2^(a+d-1-k)*L ≤ N →
      r (a+d) L ≤ r a (2^d*L) + d*(r (k+1) N - r k N) := by
  induction d generalizing L with
  | zero => omega
  | succ d ih =>
    rw [show a + (d+1) = a + d + 1 by omega]
    let δ := r (a+d+1) L - r (a+d) (2*L)
    have last : r (a+d+1) L ≤ r (a+d) (2*L) + δ := by unfold δ; omega
    have e : 2^d*(2*L) = 2^(d+1)*L := by rw [Nat.pow_succ, Nat.mul_assoc]
    by_cases h : r (a+d) (2*L) ≤ r a (2^(d+1)*L) + d*δ
    · refine ⟨a+d, by omega, by omega, ?_⟩
      intro N hN
      rw [show a+d+1-1-(a+d) = 0 by omega, Nat.pow_zero, Nat.one_mul] at hN
      have hδ : δ ≤ r (a+d+1) N - r (a+d) N :=
        gap_exact (show 3 ≤ a+d by omega) hN
      have hi := Nat.mul_le_mul_left (d+1) hδ
      rw [Nat.succ_mul d δ] at hi
      omega
    · have hd' : 0 < d := by
        by_contra! h0
        have : d = 0 := by omega
        subst d
        simp at h
      obtain ⟨k, hk, hk', ht⟩ := ih hd' (2*L)
      refine ⟨k, hk, by omega, ?_⟩
      intro N hN
      have he : 2^(a+d-1-k)*(2*L) = 2^(a+d+1-1-k)*L := by
        rw [show a+d+1-1-k = (a+d-1-k)+1 by omega, Nat.pow_succ, Nat.mul_assoc]
      have hp := ht N (he.trans_le hN)
      rw [e] at hp
      have hδ : δ ≤ r (k+1) N - r k N := by
        by_contra! h'
        have := Nat.mul_le_mul_left d h'.le
        omega
      rw [Nat.succ_mul]
      omega

#print axioms persistent_exact
#print axioms gap_exact
#print axioms telescope
end Splice
end

/-! ## Analytic -/
section
/-! Reduction from two explicit bounds on interval maxima.
The analytic estimates are hypotheses. No estimate is postulated in the environment. -/
namespace Splice
open Filter

/-- A strict difference between the logarithmic exponents absorbs
every fixed multiplier, even if the leading constants are unknown. -/
theorem endpoint_eventually {K : ℕ} {a b c C : ℝ}
    (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hC : 0 < C)
    (upper : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ a))
    (lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ b) ≤
      (r K n : ℝ)) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, M * r 3 n < r K n := by
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let D := (C + M) / c
  have hD : 0 < D := by unfold D; positivity
  have hd := sub_pos.mpr hab
  filter_upwards [upper, lower, eventually_ge_atTop 1, logs.eventually_gt_atTop 1,
      logs.eventually_gt_atTop (D ^ (a-b)⁻¹)] with n hu hl hn hlog hlarge
  let x := Real.log (n : ℝ)
  have hx : 0 < x := zero_lt_one.trans hlog
  have hpow : D < x ^ (a-b) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hD.le _) hlarge hd
    rwa [Real.rpow_inv_rpow hD.le hd.ne'] at h
  have hcoef : C + (M:ℝ) < c * x ^ (a-b) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hpow
  have hterm := mul_lt_mul_of_pos_right hcoef (Real.rpow_pos_of_pos hx b)
  rw [mul_assoc c, ← Real.rpow_add hx, sub_add_cancel] at hterm
  have hM : (M:ℝ) ≤ M * x ^ b :=
    le_mul_of_one_le_right (Nat.cast_nonneg M) (Real.one_le_rpow hlog.le hb.le)
  have he : (M:ℝ) + -c * x ^ a < -C * x ^ b := by linarith
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hmul : (M:ℝ) * (r 3 n : ℝ) < (r K n : ℝ) := by
    calc
      _ ≤ (M:ℝ) * ((n:ℝ) * Real.exp (-c * x ^ a)) :=
        mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg M)
      _ ≤ Real.exp M * ((n:ℝ) * Real.exp (-c * x ^ a)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (M:ℝ)]) (by positivity)
      _ = (n:ℝ) * Real.exp ((M:ℝ) + -c * x ^ a) := by rw [Real.exp_add]; ring
      _ < (n:ℝ) * Real.exp (-C * x ^ b) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) hn'
      _ ≤ _ := hl
  exact_mod_cast hmul

theorem endpoint_unbounded {K : ℕ} {a b c C : ℝ}
    (hb : 0 < b) (hab : b < a) (hc : 0 < c) (hC : 0 < C)
    (upper : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ a))
    (lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ b) ≤
      (r K n : ℝ)) :
    ∀ M : ℕ, ∃ n : ℕ, M * r 3 n < r K n :=
  fun M => (endpoint_eventually hb hab hc hC upper lower M).exists

theorem endpoint_4097 {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (upper : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ)))
    (lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤
      (r 4097 n : ℝ)) :
    ∀ M : ℕ, ∃ n : ℕ, M * r 3 n < r 4097 n :=
  endpoint_unbounded (by norm_num : (0:ℝ) < 1/13) (by norm_num : (1:ℝ)/13 < 1/12)
    hc hC upper lower

#print axioms endpoint_eventually
#print axioms endpoint_unbounded
#print axioms endpoint_4097
end Splice
end

/-! ## SP35 -/
section
/-! Two independent forms of the additive conclusion. -/
namespace Splice
open Filter

/-- The two analytic estimates are the only external inputs. The selected
index is independent of the start of the tail and of all tolerances. -/
theorem sp35 {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (upper : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ)))
    (lower : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤
      (r 4097 n : ℝ)) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 4096 ∧ TailLead k ∧
      Tendsto (fun n : ℕ => r (k+1) n - r k n) atTop atTop := by
  obtain ⟨k,hk,hl,ht,hd⟩ := endpoint_to_tail (a:=3) (K:=4097) le_rfl
    (by decide) (endpoint_4097 hc hC upper lower)
  exact ⟨k,hk,by omega,ht,hd⟩

theorem multiple {a : ℕ} (ha : 3 ≤ a) (m L : ℕ) :
    r a (m*L) ≤ m * r a L := by
  induction m with
  | zero => simpa only [Nat.zero_mul] using r_le (k:=a) (by omega) 0
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (interval_add (by omega) _ _).trans (Nat.add_le_add_right ih _)

/-- At every sufficiently large starting length, a single adjacent pair
works on the whole specified tail. The chosen pair may depend on L. -/
theorem scale_bound {a d : ℕ} (ha : 3 ≤ a) (hd : 0 < d)
    (h : ∀ D : ℕ, ∀ᶠ n : ℕ in atTop, D * r a n < r (a+d) n)
    (t : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ k : ℕ, a ≤ k ∧ k < a+d ∧
      ∀ N : ℕ, 2^(a+d-1-k)*L ≤ N →
      t * r (a+d) L ≤ (t+1) * (d*(r (k+1) N - r k N)) := by
  filter_upwards [h ((t+1)*2^d)] with L hL
  obtain ⟨k,hk,hk',ht⟩ := telescope ha hd L
  refine ⟨k,hk,hk',fun N hN => ?_⟩
  rw [Nat.mul_assoc] at hL
  have e := (ht N hN).trans (Nat.add_le_add_right (multiple ha (2^d) L) _)
  have w := Nat.mul_le_mul_left (t+1) e
  rw [Nat.mul_add,Nat.succ_mul t (r (a+d) L)] at w
  omega

private theorem repeat_label {p : ℕ → ℕ → Prop} {a d : ℕ}
    (h : ∀ n : ℕ, ∃ k : ℕ, a ≤ k ∧ k < a+d ∧ p k n) :
    ∃ k : ℕ, a ≤ k ∧ k < a+d ∧ ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ p k n := by
  by_contra! hno
  have cap : ∀ i : ℕ, i ≤ d → ∃ B : ℕ, ∀ k : ℕ, a ≤ k → k < a+i →
      ∀ n : ℕ, B ≤ n → ¬p k n := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, fun _ _ _ => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨B,hB⟩ := ih (by omega)
      obtain ⟨C,hC⟩ := hno (a+i) (by omega) (by omega)
      refine ⟨max B C, fun k hk hu n hn => ?_⟩
      by_cases he : k = a+i
      · subst k
        exact hC n (by omega)
      · exact hB k hk (by omega) n (by omega)
  obtain ⟨B,hB⟩ := cap d le_rfl
  obtain ⟨k,hk,hu,hp⟩ := h B
  exact hB k hk hu B le_rfl hp

/-- One pair gives almost a 1/d fraction of the long-progression maximum
at arbitrarily large starting scales, and the same absolute gap persists
at every later length. -/
theorem fixed_scale_bound {a d : ℕ} (ha : 3 ≤ a) (hd : 0 < d)
    (h : ∀ D : ℕ, ∀ᶠ n : ℕ in atTop, D * r a n < r (a+d) n) :
    ∃ k : ℕ, a ≤ k ∧ k < a+d ∧ ∀ M : ℕ, ∃ L : ℕ, M ≤ L ∧
      ∀ N : ℕ, 2^(a+d-1-k)*L ≤ N →
      M * r (a+d) L ≤ (M+1) * (d*(r (k+1) N - r k N)) := by
  let p := fun (k t : ℕ) => ∃ L : ℕ, t ≤ L ∧ ∀ N : ℕ, 2^(a+d-1-k)*L ≤ N →
      t * r (a+d) L ≤ (t+1) * (d*(r (k+1) N - r k N))
  have cover : ∀ t : ℕ, ∃ k : ℕ, a ≤ k ∧ k < a+d ∧ p k t := by
    intro t
    obtain ⟨L,hL,k,hk,hk',he⟩ := ((eventually_ge_atTop t).and (scale_bound ha hd h t)).exists
    exact ⟨k,hk,hk',L,hL,he⟩
  obtain ⟨k,hk,hk',recurs⟩ := repeat_label cover
  refine ⟨k,hk,hk',fun M => ?_⟩
  obtain ⟨t,ht,L,hL,hN⟩ := recurs M
  refine ⟨L,ht.trans hL,fun N hn => ?_⟩
  have aux (x y : ℕ) (hu : t*x ≤ (t+1)*y) : M*x ≤ (M+1)*y := by
    rcases le_total x y with e|e
    · exact Nat.mul_le_mul (by omega) e
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le e
    rw [hz,Nat.mul_add,Nat.succ_mul] at hu ⊢
    have := Nat.mul_le_mul_right z ht
    omega
  exact aux _ _ (hN N hn)

#print axioms sp35
#print axioms scale_bound
#print axioms fixed_scale_bound
end Splice
end

/-! ## Infinite -/
section
/-! From bounded adjacent gaps to a simultaneous initial bound on an infinite set. -/

namespace Splice
open Filter
noncomputable section
open scoped Classical

def initial (A : Set ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun x => x ∈ A)

theorem mem_initial {A : Set ℕ} {m x : ℕ} (h : x ∈ initial A m) : x ∈ A := (Finset.mem_filter.mp h).2

def FreeSet (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i*d ∈ A) → False

theorem tail_block {k m N : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range N) (hf : Free k s) :
    s.card ≤ (initial (s : Set ℕ) m).card + r k (N-m) := by
  let u := s.filter (fun x => ¬ x < m)
  have he : initial (s : Set ℕ) m = s.filter (fun x => x < m) := by
    ext x
    simp [initial, and_comm]
  have inj : Set.InjOn (fun x => x-m) (u : Set ℕ) := by
    intro x hx y hy h
    have := (Finset.mem_filter.mp (show x ∈ u from hx)).2
    have := (Finset.mem_filter.mp (show y ∈ u from hy)).2
    change x-m = y-m at h
    omega
  have right : u.card ≤ r k (N-m) := by
    rw [← Finset.card_image_of_injOn inj]
    apply card_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      have h := Finset.mem_range.mp (hs hx₁)
      apply Finset.mem_range.mpr
      omega
    · intro a d hd h
      apply hf (m+a) d hd
      intro i hi
      obtain ⟨x,hx,he'⟩ := Finset.mem_image.mp (h i hi)
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      change x-m = a+i*d at he'
      rwa [show m+a+i*d = x by omega]
  have sizes : (s.filter (fun x => x < m)).card + u.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => x < m)
  rw [he]
  omega

theorem finite_prefix {k N L C : ℕ} (hk : 3 ≤ k) (hN : 2*L ≤ N)
    (hg : r (k+1) N ≤ r k N + C)
    {s : Finset ℕ} (hs : s ⊆ Finset.range N) (hf : Free k s) (hc : s.card = r k N) :
    r (k+1) L ≤ (initial (s : Set ℕ) (2*L)).card + C := by
  have hs' := splice hk (N-2*L) L
  rw [Nat.sub_add_cancel hN] at hs'
  have := tail_block (m := 2*L) hs hf
  omega

theorem longer_unbounded {k : ℕ} (hk : 3 ≤ k) (t : ℕ) :
    ∃ m : ℕ, t ≤ r (k+1) m := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨1+2*m, by
      have := splice hk 1 m
      have := r_pos (k:=k) (N:=1) (by omega) (by decide)
      omega⟩

/-- The ultrafilter selects one binary sequence realizing each of its finite
prefixes at arbitrarily late indices of the given sequence. -/
theorem common_prefixes (s : ℕ → Finset ℕ) :
    ∃ A : Set ℕ, ∀ m : ℕ, ∃ i : ℕ, m ≤ i ∧ initial A m = initial (s i : Set ℕ) m := by
  let A : Set ℕ := {x | ∀ᶠ i in hyperfilter ℕ, x ∈ s i}
  have bits : ∀ x : ℕ, ∀ᶠ i in hyperfilter ℕ, (x ∈ A ↔ x ∈ s i) := by
    intro x
    by_cases h : x ∈ A
    · exact (show ∀ᶠ i in hyperfilter ℕ, x ∈ s i from h).mono (fun i hi => iff_of_true h hi)
    · have hc : ∀ᶠ i in hyperfilter ℕ, x ∉ s i :=
        (Ultrafilter.compl_mem_iff_notMem (s := {i : ℕ | x ∈ s i}) (f := hyperfilter ℕ)).mpr h
      exact hc.mono (fun i hi => iff_of_false h hi)
  refine ⟨A, fun m => ?_⟩
  have allbits : ∀ᶠ i in hyperfilter ℕ, ∀ x ∈ Finset.range m, (x ∈ A ↔ x ∈ s i) :=
    (eventually_all_finset _).mpr (fun x _ => bits x)
  have large : ∀ᶠ i in hyperfilter ℕ, m ≤ i :=
    (eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,hi,he⟩ := (large.and allbits).exists
  refine ⟨i,hi,?_⟩
  ext x
  by_cases hx : x ∈ Finset.range m
  · simpa only [initial, Finset.mem_filter, hx, true_and, Finset.mem_coe] using he x hx
  · simp only [initial, Finset.mem_filter, hx, false_and]

theorem infinite_of_bounded_gaps {k C : ℕ} (hk : 3 ≤ k)
    (h : ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧ r (k+1) N ≤ r k N + C) :
    ∃ A : Set ℕ, A.Infinite ∧ FreeSet k A ∧
      ∀ L : ℕ, r (k+1) L ≤ (initial A (2*L)).card + C := by
  choose N hN hgap using h
  choose s hs hf hc using (fun i => extremizer (show 0 < k by omega) (N i))
  obtain ⟨A,ha⟩ := common_prefixes s
  have hp : ∀ L : ℕ, r (k+1) L ≤ (initial A (2*L)).card + C := by
    intro L
    obtain ⟨i,hi,hi'⟩ := ha (2*L)
    rw [hi']
    exact finite_prefix hk (hi.trans (hN i)) (hgap i) (hs i) (hf i) (hc i)
  refine ⟨A, ?_, ?_, hp⟩
  · intro hfin
    obtain ⟨L,hL⟩ := longer_unbounded hk (hfin.toFinset.card+C+1)
    have hl : initial A (2*L) ⊆ hfin.toFinset := by
      intro x hx
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    have := Finset.card_le_card hl
    have := hp L
    omega
  · intro a d hd hprog
    obtain ⟨i,_,he⟩ := ha (a+k*d+1)
    apply hf i a d hd
    intro j hj
    have hj' := Nat.mul_le_mul_right d hj.le
    have hx : a+j*d ∈ initial A (a+k*d+1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprog j hj⟩
    rw [he] at hx
    exact mem_initial hx

theorem gap_or_infinite {k : ℕ} (hk : 3 ≤ k) :
    GapDiverges k ∨ ∃ (C : ℕ) (A : Set ℕ), A.Infinite ∧ FreeSet k A ∧
      ∀ L : ℕ, r (k+1) L ≤ (initial A (2*L)).card + C := by
  by_cases h : GapDiverges k
  · exact Or.inl h
  unfold GapDiverges at h
  push Not at h
  obtain ⟨t,ht⟩ := h
  right
  refine ⟨t, infinite_of_bounded_gaps hk (fun n => ?_)⟩
  obtain ⟨N,hN,hu⟩ := ht n
  exact ⟨N,hN,hu.le⟩

/-- Between adjacent even lengths a prefix can gain at most one point.
The fixed loss is absorbed into a new constant. -/
theorem gap_or_half {k : ℕ} (hk : 3 ≤ k) :
    GapDiverges k ∨ ∃ (C : ℕ) (A : Set ℕ), A.Infinite ∧ FreeSet k A ∧
      ∀ m : ℕ, r (k+1) ((m+1)/2) ≤ (initial A m).card + C ∧
        r (k+1) m ≤ 2 * ((initial A m).card + C) := by
  rcases gap_or_infinite hk with h | ⟨C,A,hi,hf,hp⟩
  · exact Or.inl h
  right
  refine ⟨C+1,A,hi,hf,fun m => ?_⟩
  have hincl : initial A (2*(m/2)) ⊆ initial A m := by
    intro x hx
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), mem_initial hx⟩
  have hcount := Finset.card_le_card hincl
  have hb := mono (show 0 < k+1 by omega) (show (m+1)/2 ≤ m/2+1 by omega)
  have hu := interval_add (show 0 < k+1 by omega) (m/2) 1
  have h1 := r_le (show 0 < k+1 by omega) 1
  have hlow := hp (m/2)
  have ht := mono (show 0 < k+1 by omega) (show m ≤ (m+1)/2 + (m+1)/2 by omega)
  have hs := interval_add (show 0 < k+1 by omega) ((m+1)/2) ((m+1)/2)
  constructor <;> omega

#print axioms gap_or_half
#print axioms finite_prefix
#print axioms common_prefixes
#print axioms infinite_of_bounded_gaps
#print axioms gap_or_infinite
end
end Splice
end

/-! ## LongGap -/
section
namespace Splice
open Filter

/-- The analytic premise in the all-length extension can be supplied
one starting index at a time. -/
theorem arbitrarily_late_pairs
    (h : ∀ a : ℕ, 3 ≤ a → ∃ K : ℕ, a < K ∧ UnboundedRatio a K) (m : ℕ) :
    ∃ k : ℕ, 3 ≤ k ∧ m ≤ k ∧ TailLead k ∧
      Tendsto (fun n : ℕ => r (k+1) n - r k n) atTop atTop := by
  obtain ⟨K,hk,hK⟩ := h (max 3 m) (le_max_left _ _)
  obtain ⟨k,hu,_,ht,hd⟩ := endpoint_to_tail (le_max_left _ _) hk.le hK
  exact ⟨k,by omega,by omega,ht,hd⟩

/-- A scale-independent test with an additive error. The large endpoint
must exceed the short endpoint at the dilated scale by arbitrarily
large amounts. -/
theorem endpoint_additive {a d : ℕ} (ha : 3 ≤ a) (hd : 0 < d)
    (h : ∀ B : ℕ, ∃ L : ℕ, r a (2^d*L) + B < r (a+d) L) :
    ∃ k : ℕ, a ≤ k ∧ k < a+d ∧ GapDiverges k := by
  by_contra! neg
  have cap : ∀ i : ℕ, i ≤ d → ∃ B : ℕ, ∀ k : ℕ, a ≤ k → k < a+i →
      ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ r (k+1) N - r k N ≤ B := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0,fun _ _ _ => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨B,hB⟩ := ih (by omega)
      have hn := neg (a+i) (by omega) (by omega)
      unfold GapDiverges at hn
      push Not at hn
      obtain ⟨C,hC⟩ := hn
      refine ⟨max B C, fun k hk hu M => ?_⟩
      by_cases he : k = a+i
      · subst k
        obtain ⟨N,hN,he⟩ := hC M
        exact ⟨N,hN,by omega⟩
      · obtain ⟨N,hN,he⟩ := hB k hk (by omega) M
        exact ⟨N,hN,by omega⟩
  obtain ⟨B,hB⟩ := cap d le_rfl
  obtain ⟨L,hL⟩ := h (d*B)
  obtain ⟨k,hk,hu,hk'⟩ := telescope ha hd L
  obtain ⟨N,hN,he⟩ := hB k hk hu (2^(a+d-1-k)*L)
  exact hL.not_ge ((hk' N hN).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d he) _))

#print axioms arbitrarily_late_pairs
#print axioms endpoint_additive
end Splice
end

/-! ## LongSplice -/
section
/-! Exact buffer for progression lengths separated by an arbitrary positive step. -/

namespace Splice
open scoped Classical

/-- The term with index s either begins a forbidden right block or forces
the difference small enough that no term can cross the empty buffer. -/
theorem long_splice {k s : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (M L : ℕ) :
    r k M + r (k+s) L ≤ r (k+s) (M+(L+(L-1)/s)) := by
  let p := L+(L-1)/s
  have hLp : L ≤ p := Nat.le_add_right _ _
  obtain ⟨S, hS, fS, cS⟩ := extremizer (show 0 < k by omega) M
  obtain ⟨T, hT, fT, cT⟩ := extremizer (show 0 < k+s by omega) L
  let U := S.image (fun x => p+x)
  have high {x} (h : x ∈ U) : p ≤ x ∧ x < M+p ∧ x-p ∈ S := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp (hS hy)
    exact ⟨by omega, by omega, by simpa using hy⟩
  have low {x} (h : x ∈ T) : x < L := Finset.mem_range.mp (hT h)
  have disj : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have := (high hx).1
    have := low hx'
    omega
  have size : U.card = S.card := Finset.card_image_of_injective _ (by
    intro x y h
    exact Nat.add_left_cancel h)
  rw [← cS, ← cT, ← size, ← Finset.card_union_of_disjoint disj]
  apply card_le
  · intro x hx
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hx with h | h
    · exact (high h).2.1
    · have := low h
      omega
  · intro a d hd h
    rcases Finset.mem_union.mp (h s (by omega)) with hu | ht
    · have := (high hu).1
      apply fS (a+s*d-p) d hd
      intro i hi
      have h' := Finset.mem_union.mp (h (i+s) (by omega))
      rw [Nat.add_mul] at h'
      rcases h' with h' | h'
      · have hx := (high h').2.2
        rwa [show a+s*d-p+i*d = a+(i*d+s*d)-p by omega]
      · have := low h'
        omega
    · have hd' := low ht
      have hstep : d ≤ (L-1)/s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [Nat.mul_comm d s]
        omega)
      apply fT a d hd
      intro i hi
      induction i with
      | zero =>
        rcases Finset.mem_union.mp (h 0 hi) with h' | h'
        · have hlow := (high h').1
          rw [Nat.zero_mul] at hlow
          omega
        · exact h'
      | succ i ih =>
        have hp := low (ih (by omega))
        rcases Finset.mem_union.mp (h (i+1) hi) with h' | h'
        · have hlow := (high h').1
          rw [Nat.add_mul, one_mul] at hlow
          unfold p at hlow
          omega
        · exact h'

theorem long_persistent {k s L N : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (h : L ≤ N) :
    r k N + r (k+s) L ≤ r (k+s) N + r k (L+(L-1)/s) := by
  by_cases hN : L+(L-1)/s ≤ N
  · have hp := long_splice hk hs (N-(L+(L-1)/s)) L
    have hu := interval_add (show 0 < k by omega) (N-(L+(L-1)/s)) (L+(L-1)/s)
    rw [Nat.sub_add_cancel hN] at hp hu
    omega
  · have h₁ := mono (show 0 < k by omega) (show N ≤ L+(L-1)/s by omega)
    have h₂ := mono (show 0 < k+s by omega) h
    omega

/-- This is the exact inverse cut, with no odd-length rounding error. -/
theorem long_cut_iff {s L t : ℕ} (hs : 0 < s) :
    L+(L-1)/s ≤ t ↔ L ≤ (s*t+s)/(s+1) := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos s), Nat.mul_succ, Nat.mul_comm s t]
  by_cases hLt : L ≤ t
  · have he : (t-L+1)*s+L*s = t*s+s := by
      rw [Nat.add_mul, one_mul, Nat.add_right_comm, ← Nat.add_mul, Nat.sub_add_cancel hLt]
    have hp : 0 < (t-L+1)*s := Nat.mul_pos (by omega) hs
    have hd : (L-1)/s < t-L+1 ↔ L-1 < (t-L+1)*s := Nat.div_lt_iff_lt_mul hs
    omega
  · have he := Nat.mul_le_mul_right s (show t+1 ≤ L by omega)
    have ge : t*s+s ≤ L*s := by simpa only [Nat.add_mul, one_mul] using he
    constructor
    · intro h
      exact (hLt (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    · intro h
      have hh : L*s + L ≤ L*s := h.trans ge
      omega

theorem long_finite_prefix {k s N L C : ℕ} (hk : 3 ≤ k) (hs : 0 < s)
    (hN : L+(L-1)/s ≤ N) (hg : r (k+s) N ≤ r k N + C)
    {S : Finset ℕ} (hS : S ⊆ Finset.range N) (hf : Free k S) (hc : S.card = r k N) :
    r (k+s) L ≤ (initial (S : Set ℕ) (L+(L-1)/s)).card + C := by
  have hp := long_splice hk hs (N-(L+(L-1)/s)) L
  rw [Nat.sub_add_cancel hN] at hp
  have := tail_block (m := L+(L-1)/s) hS hf
  omega

#print axioms long_splice
#print axioms long_persistent
#print axioms long_cut_iff
#print axioms long_finite_prefix

/-- A single infinite set realizes all the prefix inequalities at once,
at the same additive cost as the bounded subsequence of gaps. -/
theorem long_infinite {k s C : ℕ} (hk : 3 ≤ k) (hs : 0 < s)
    (h : ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧ r (k+s) N ≤ r k N + C) :
    ∃ A : Set ℕ, A.Infinite ∧ FreeSet k A ∧
      ∀ t : ℕ, r (k+s) ((s*t+s)/(s+1)) ≤ (initial A t).card + C := by
  choose N hN hgap using h
  choose S hS hf hc using (fun i => extremizer (show 0 < k by omega) (N i))
  obtain ⟨A,ha⟩ := common_prefixes S
  have hp : ∀ L : ℕ, r (k+s) L ≤ (initial A (L+(L-1)/s)).card + C := by
    intro L
    obtain ⟨i,hi,hi'⟩ := ha (L+(L-1)/s)
    rw [hi']
    exact long_finite_prefix hk hs (hi.trans (hN i)) (hgap i) (hS i) (hf i) (hc i)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro hfin
    obtain ⟨L,hL⟩ := longer_unbounded hk (hfin.toFinset.card+C+1)
    have he := length_mono (show 0 < k+1 by omega) (show k+1 ≤ k+s by omega) L
    have hl : initial A (L+(L-1)/s) ⊆ hfin.toFinset := by
      intro x hx
      exact hfin.mem_toFinset.mpr (mem_initial hx)
    have := Finset.card_le_card hl
    have := hp L
    omega
  · intro a d hd hprog
    obtain ⟨i,_,he⟩ := ha (a+k*d+1)
    apply hf i a d hd
    intro j hj
    have hj' := Nat.mul_le_mul_right d hj.le
    have hx : a+j*d ∈ initial A (a+k*d+1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprog j hj⟩
    rw [he] at hx
    exact mem_initial hx
  · intro t
    let L := (s*t+s)/(s+1)
    have hLt : L+(L-1)/s ≤ t := (long_cut_iff hs).mpr le_rfl
    have inc : initial A (L+(L-1)/s) ⊆ initial A t := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx₁).trans_le hLt),hx₂⟩
    exact (hp L).trans (Nat.add_le_add_right (Finset.card_le_card inc) C)

theorem long_gap_or_profile {k s : ℕ} (hk : 3 ≤ k) (hs : 0 < s) :
    (∀ b : ℕ, ∃ n : ℕ, ∀ N : ℕ, n ≤ N → r k N + b ≤ r (k+s) N) ∨
    ∃ (C : ℕ) (A : Set ℕ), A.Infinite ∧ FreeSet k A ∧
      ∀ t : ℕ, r (k+s) ((s*t+s)/(s+1)) ≤ (initial A t).card + C := by
  by_cases h : ∀ b : ℕ, ∃ n : ℕ, ∀ N : ℕ, n ≤ N → r k N + b ≤ r (k+s) N
  · exact Or.inl h
  push Not at h
  obtain ⟨b,h⟩ := h
  right
  refine ⟨b,long_infinite hk hs (fun n => ?_)⟩
  obtain ⟨N,hN,he⟩ := h n
  exact ⟨N,hN,he.le⟩

#print axioms long_infinite
#print axioms long_gap_or_profile
end Splice
end

/-! ## SharpBuffer -/
section
/-! Optimal buffer length when arbitrary admissible blocks must concatenate safely. -/

namespace Splice

private theorem free_by_size {j : ℕ} {T : Finset ℕ} (h : T.card < j) : Free j T := by
  intro a d hd hp
  let f := fun i : ℕ => a+i*d
  have hinj : Function.Injective f := by
    intro i u he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hsub : (Finset.range j).image f ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hp i (Finset.mem_range.mp hi)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
  exact h.not_ge hle

/-- With any shorter buffer b the left and right blocks can form a
progression with step b+1 across the cut. This is an obstruction for
arbitrary free blocks, without an extremality requirement. -/
theorem sharp_buffer {k s L b : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (hL : 0 < L)
    (hb : b < (L-1)/s) :
    ∃ T S : Finset ℕ, T ⊆ Finset.range L ∧ S ⊆ Finset.range ((k-2)*(b+1)+1) ∧
      Free (k+s) T ∧ Free k S ∧
      ¬ Free (k+s) (T ∪ S.image (fun x => L+b+x)) := by
  let d := b+1
  let a := L-1-s*d
  have fit : s*d ≤ L-1 := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hs).mp hb
  have last : a+s*d = L-1 := Nat.sub_add_cancel fit
  have first : a+(s+1)*d = L+b := by
    rw [Nat.succ_mul]
    unfold d at *
    omega
  let T := (Finset.range (s+1)).image (fun i => a+i*d)
  let S := (Finset.range (k-1)).image (fun i => i*d)
  refine ⟨T,S,?_,?_,free_by_size ?_,free_by_size ?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have bound := Nat.mul_le_mul_right d (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    apply Finset.mem_range.mpr
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mul_le_mul_right d (show i ≤ k-2 by omega)))
  · apply lt_of_le_of_lt Finset.card_image_le
    rw [Finset.card_range]
    omega
  · apply lt_of_le_of_lt Finset.card_image_le
    rw [Finset.card_range]
    omega
  · intro hf
    apply hf a d (Nat.succ_pos b)
    intro i hi
    by_cases h : i < s+1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨i,Finset.mem_range.mpr h,rfl⟩))
    · let j := i-(s+1)
      have hj : j < k-1 := by unfold j; omega
      have he : s+1+j = i := Nat.add_sub_of_le (by omega)
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨j*d,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,?_⟩
      rw [← first, Nat.add_assoc, ← Nat.add_mul, he]

#print axioms sharp_buffer

end Splice
end

/-! ## RankinAverage -/
section
/-! Averaging translates of a set of admissible squared norms on a digit box. -/

namespace Rankin

def sqNorm {m M : ℕ} (v : Fin m → Fin M) : ℕ :=
  ∑ j, (v j).val ^ 2

variable {m M Q : ℕ}

theorem sqNorm_lt (hm : 0 < m) (hQ : m * M^2 ≤ Q) (v : Fin m → Fin M) :
    sqNorm v < Q := by
  calc
    sqNorm v < ∑ _j : Fin m, M^2 := by
      apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      intro j _
      exact Nat.pow_lt_pow_left (v j).isLt (by decide : 2 ≠ 0)
    _ = m * M^2 := by simp
    _ ≤ Q := hQ

/-- Count pairs of vectors and admissible norms by the shift they determine.
Within a single fiber, projection to the vector is injective. -/
theorem average (hm : 0 < m) (hM : 0 < M) (hQ : m * M^2 ≤ Q)
    (A : Finset ℕ) (hA : A ⊆ Finset.range Q) :
    ∃ b : ℕ, b < 2*Q ∧ ∃ S : Finset (Fin m → Fin M),
      (∀ v ∈ S, ∃ a ∈ A, sqNorm v + Q = a + b) ∧
      M^m * A.card ≤ 2*Q*S.card := by
  classical
  let V := (Finset.univ : Finset (Fin m → Fin M))
  let pairs := V ×ˢ A
  let shift (p : (Fin m → Fin M) × ℕ) := sqNorm p.1 + Q - p.2
  let fiber (b : ℕ) := pairs.filter (fun p => shift p = b)
  let B := Finset.range (2*Q)
  have hpos : 0 < Q := (Nat.mul_pos hm (Nat.pow_pos hM)).trans_le hQ
  have maps : (pairs : Set ((Fin m → Fin M) × ℕ)).MapsTo shift B := by
    intro p _
    apply Finset.mem_range.mpr
    have := sqNorm_lt hm hQ p.1
    unfold shift
    omega
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image B (fun i => (fiber i).card)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsize : M^m * A.card ≤ 2*Q*(fiber b).card := by
    calc
      M^m * A.card = pairs.card := by simp [pairs, V]
      _ = ∑ i ∈ B, (fiber i).card := Finset.card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _i ∈ B, (fiber b).card := Finset.sum_le_sum hmax
      _ = 2*Q*(fiber b).card := by simp [B]
  have spec : ∀ p ∈ fiber b, p.2 ∈ A ∧ sqNorm p.1 + Q = p.2 + b := by
    intro p hp
    obtain ⟨hpair, hshift⟩ := Finset.mem_filter.mp hp
    have ha := (Finset.mem_product.mp hpair).2
    have haQ := Finset.mem_range.mp (hA ha)
    refine ⟨ha, ?_⟩
    unfold shift at hshift
    omega
  refine ⟨b, Finset.mem_range.mp hb, (fiber b).image Prod.fst, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨p.2, spec p hp⟩
  · have hinj : Set.InjOn Prod.fst (fiber b : Set ((Fin m → Fin M) × ℕ)) := by
      intro p hp q hq he
      refine Prod.ext he (Nat.add_right_cancel (m := b) ?_)
      rw [← (spec p hp).2, ← (spec q hq).2, he]
    rw [Finset.card_image_of_injOn hinj]
    exact hsize

#print axioms average

end Rankin
end

/-! ## RankinPoly -/
section
/-! Integer finite differences on an initial interval and the rigidity of a
constant sum of squares. Values outside the first k entries are arbitrary. -/

namespace Rankin

def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, i => f i
  | d+1, f, i => diff d f (i+1) - diff d f i

def Deg (k d : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, i+d+1 < k → diff (d+1) f i = 0

def normSq {m : ℕ} (x : Fin m → ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin m, (x j i)^2

variable {k d m : ℕ} {f g : ℕ → ℤ}

theorem diff_add (d : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    diff d (fun t => f t + g t) i = diff d f i + diff d g i := by
  induction d generalizing i with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, diff, diff]; ring

theorem diff_sub (d : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    diff d (fun t => f t - g t) i = diff d f i - diff d g i := by
  induction d generalizing i with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, diff, diff]; ring

theorem diff_sum (d : ℕ) (x : Fin m → ℕ → ℤ) (i : ℕ) :
    diff d (fun t => ∑ j, x j t) i = ∑ j, diff d (x j) i := by
  induction d generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [diff, ih, ih, ← Finset.sum_sub_distrib]
    rfl

theorem diff_smul (d : ℕ) (c : ℤ) (f : ℕ → ℤ) (i : ℕ) :
    diff d (fun t => c * f t) i = c * diff d f i := by
  induction d generalizing i with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, diff, mul_sub]

theorem diff_shift (d : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    diff d (fun t => f (t+1)) i = diff d f (i+1) := by
  induction d generalizing i with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, diff]

theorem diff_step (d : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    diff d (fun t => f (t+1) - f t) i = diff (d+1) f i := by
  rw [diff_sub d (fun t => f (t+1)) f, diff_shift, diff]

theorem diff_congr (d : ℕ) (i : ℕ) (h : ∀ t : ℕ, i ≤ t → t ≤ i+d → f t = g t) :
    diff d f i = diff d g i := by
  induction d generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ n ih =>
    rw [diff, diff, ih (i+1) (fun t hl hu => h t (by omega) (by omega)),
      ih i (fun t hl hu => h t hl (by omega))]

theorem Deg.top (h : Deg k d f) (i : ℕ) (hi : i+d < k) :
    diff d f i = diff d f 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := h i (by omega)
    rw [diff] at he
    exact (sub_eq_zero.mp he).trans (ih (by omega))

theorem Deg.constant (h : Deg k 0 f) (i : ℕ) (hi : i < k) : f i = f 0 :=
  h.top i hi

theorem Deg.lower (h : Deg k (d+1) f) (hz : diff (d+1) f 0 = 0) : Deg k d f := by
  intro i hi
  exact (h.top i (by omega)).trans hz

theorem Deg.restrict (h : Deg k d f) : Deg (k-1) d f :=
  fun i hi => h i (by omega)

theorem Deg.shift (h : Deg k d f) : Deg (k-1) d (fun t => f (t+1)) := by
  intro i hi
  rw [diff_shift]
  exact h _ (by omega)

theorem Deg.step (h : Deg k (d+1) f) : Deg (k-1) d (fun t => f (t+1) - f t) := by
  intro i hi
  rw [diff_step]
  exact h _ (by omega)

theorem diff_mul_step (d : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    diff (d+1) (fun t => f t * g t) i =
      diff d (fun t => (f (t+1)-f t) * g (t+1)) i +
      diff d (fun t => f t * (g (t+1)-g t)) i := by
  rw [← diff_step, ← diff_add]
  congr 2
  funext t
  ring

/-- The top difference of a product is the product of the top differences
times the binomial coefficient. Only the finite windows used by these
differences need to satisfy the degree bounds. -/
theorem diff_mul_top {k p q : ℕ} {f g : ℕ → ℤ} (hf : Deg k p f) (hg : Deg k q g)
    (i : ℕ) (hi : i + (p+q) < k) :
    diff (p+q) (fun t => f t * g t) i =
      ((p+q).choose p : ℤ) * diff p f 0 * diff q g 0 := by
  cases p with
  | zero =>
    rw [Nat.zero_add, Nat.choose_zero_right, Int.natCast_one, one_mul]
    refine (diff_congr (f := fun t => f t * g t) (g := fun t => f 0 * g t)
      q i (fun t _ hu => by rw [hf.constant t (by omega)])).trans ?_
    rw [diff_smul, hg.top i (by omega)]
    rfl
  | succ p =>
    cases q with
    | zero =>
      rw [Nat.add_zero, Nat.choose_self, Int.natCast_one, one_mul]
      refine (diff_congr (f := fun t => f t * g t) (g := fun t => g 0 * f t)
        (p+1) i (fun t _ hu => by rw [hg.constant t (by omega), mul_comm])).trans ?_
      rw [diff_smul, hf.top i (by omega), mul_comm]
      rfl
    | succ q =>
      have h₁ := diff_mul_top hf.step hg.shift i (by omega)
      have h₂ := diff_mul_top hf.restrict hg.step i (by omega)
      rw [show p + (q+1) = p+1 + q by omega, diff_step, diff_shift,
        hg.top 1 (by omega)] at h₁
      rw [diff_step] at h₂
      rw [show p+1+(q+1) = (p+1+q)+1 by omega, diff_mul_step, h₁, h₂, Nat.choose_succ_succ', Nat.cast_add]
      ring
termination_by p+q
decreasing_by all_goals omega

#print axioms diff_mul_top
end Rankin

namespace Rankin

variable {k d m : ℕ} {f g : ℕ → ℤ}

theorem Deg.mul {p q : ℕ} (hf : Deg k p f) (hg : Deg k q g) :
    Deg k (p+q) (fun t => f t * g t) := by
  intro i hi
  rw [diff, diff_mul_top hf hg (i+1) (by omega), diff_mul_top hf hg i (by omega), sub_self]

theorem Deg.sq (hf : Deg k d f) : Deg k (2*d) (fun t => (f t)^2) := by
  simpa only [two_mul, pow_two] using hf.mul hf

theorem normSq_deg {x : Fin m → ℕ → ℤ} (h : ∀ j, Deg k d (x j)) :
    Deg k (2*d) (normSq x) := by
  intro i hi
  unfold normSq
  rw [diff_sum _ (fun j t => (x j t)^2)]
  exact Finset.sum_eq_zero (fun j _ => (h j).sq i hi)

theorem Deg.ascend (h : Deg k d f) : Deg k (d+1) f := by
  intro i hi
  rw [diff, h (i+1) (by omega), h i (by omega), sub_self]

theorem Deg.of_constant (h : ∀ i : ℕ, i < k → f i = f 0) (d : ℕ) : Deg k d f := by
  induction d with
  | zero =>
    intro i hi
    change f (i+1) - f i = 0
    rw [h (i+1) (by omega), h i (by omega), sub_self]
  | succ n ih => exact ih.ascend

theorem normSq_top {x : Fin m → ℕ → ℤ} (h : ∀ j, Deg k d (x j)) (hk : 2*d < k) :
    diff (2*d) (normSq x) 0 =
      ∑ j : Fin m, ((2*d).choose d : ℤ) * (diff d (x j) 0)^2 := by
  unfold normSq
  rw [diff_sum _ (fun j t => (x j t)^2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [two_mul, pow_two, mul_assoc] using
    diff_mul_top (h j) (h j) 0 (by omega)

theorem normSq_lower {x : Fin m → ℕ → ℤ} (h : ∀ j, Deg k (d+1) (x j))
    (hk : 2*(d+1) < k) (hz : ∀ i : ℕ, i < k → normSq x i = normSq x 0) :
    ∀ j, Deg k d (x j) := by
  have he := Deg.of_constant hz (2*d+1) 0 (by omega)
  rw [show 2*d+1+1 = 2*(d+1) by omega, normSq_top h hk] at he
  have hc : 0 < ((2*(d+1)).choose (d+1) : ℤ) :=
    by
      have ht : 0 < (2*(d+1)).choose (d+1) := Nat.choose_pos (by omega)
      omega
  intro j
  apply (h j).lower
  have ht : ((2*(d+1)).choose (d+1) : ℤ) * (diff (d+1) (x j) 0)^2 ≤ 0 := by
    refine le_trans ?_ he.le
    exact Finset.single_le_sum (f := fun l => ((2*(d+1)).choose (d+1) : ℤ) *
      (diff (d+1) (x l) 0)^2) (fun _ _ => mul_nonneg hc.le (sq_nonneg _)) (Finset.mem_univ j)
  by_contra hn
  exact (not_lt.mpr ht) (mul_pos hc (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero _ hn))))

/-- A constant sum of squares forces all coordinates to be constant when the
number of values is strictly larger than twice the degree. -/
theorem normSq_rigid {x : Fin m → ℕ → ℤ} (h : ∀ j, Deg k d (x j))
    (hk : 2*d < k) (hz : ∀ i : ℕ, i < k → normSq x i = normSq x 0) :
    ∀ j i, i < k → x j i = x j 0 := by
  induction d with
  | zero => exact fun j => (h j).constant
  | succ d ih => exact ih (normSq_lower h hk hz) (by omega)

#print axioms Deg.mul
#print axioms normSq_deg
#print axioms normSq_top
#print axioms normSq_lower
#print axioms normSq_rigid
end Rankin
end

/-! ## RankinDigits -/
section
/-! A finite radix code with a no-carry lemma for signed finite differences. -/

namespace Rankin

/-- The first coordinate is the least significant digit. -/
def encode (B : ℕ) {m M : ℕ} (v : Fin m → Fin M) : ℕ :=
  match m with
  | 0 => 0
  | n+1 => (v 0).val + B * encode B (fun j : Fin n => v j.succ)

variable {B M m k d : ℕ}

theorem encode_succ (B : ℕ) (v : Fin (m+1) → Fin M) :
    encode B v = (v 0).val + B * encode B (fun j : Fin m => v j.succ) := by
  rw [encode]

theorem encode_lt (h : M ≤ B) (_hb : 0 < B) (v : Fin m → Fin M) :
    encode B v < B^m := by
  induction m with
  | zero => simp [encode]
  | succ n ih =>
    have he := ih (fun j : Fin n => v j.succ)
    have hu := Nat.mul_le_mul_left B he
    rw [Nat.mul_succ] at hu
    have := (v 0).isLt
    rw [encode_succ, Nat.pow_succ', Nat.add_comm]
    omega

private theorem split_radix {a b c e : ℕ} (ha : a < B) (hc : c < B)
    (he : a + B*b = c + B*e) : a = c ∧ b = e := by
  rcases lt_trichotomy b e with h|h|h
  · have hu := Nat.mul_le_mul_left B h
    rw [Nat.mul_succ] at hu
    omega
  · subst e
    exact ⟨Nat.add_right_cancel he, rfl⟩
  · have hu := Nat.mul_le_mul_left B h
    rw [Nat.mul_succ] at hu
    omega

theorem encode_injective (h : M ≤ B) (_hb : 0 < B) :
    Function.Injective (encode B (m := m) (M := M)) := by
  induction m with
  | zero =>
    intro v w _
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro v w he
    rw [encode_succ, encode_succ] at he
    obtain ⟨hz,ht⟩ := split_radix ((v 0).isLt.trans_le h) ((w 0).isLt.trans_le h) he
    have he' := ih ht
    funext j
    exact Fin.cases (Fin.ext hz) (fun i => congrFun he' i) j

/-- Differences of digits of width M stay strictly inside the signed
interval of radius 2^n M, including at the ends of the tested window. -/
theorem digit_bounds (n : ℕ) (f : ℕ → Fin M) (i : ℕ) :
    -((2^n*M : ℕ) : ℤ) < diff n (fun t => ((f t).val : ℤ)) i ∧
    diff n (fun t => ((f t).val : ℤ)) i < ((2^n*M : ℕ) : ℤ) := by
  induction n generalizing i with
  | zero =>
    have := (f i).isLt
    rw [pow_zero, one_mul, diff]
    omega
  | succ n ih =>
    have ht := ih i
    have hs := ih (i+1)
    have e : (2:ℕ)^(n+1)*M = 2^n*M + 2^n*M := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.two_mul]
    rw [e, diff]
    omega

/-- A multiple of the radix cannot cancel a strictly smaller signed integer
unless both vanish. -/
private theorem radix_zero {a b : ℤ} (hB : 0 < B)
    (hl : -(B:ℤ) < a) (hu : a < (B:ℤ)) (h : a + (B:ℤ) * b = 0) :
    a = 0 ∧ b = 0 := by
  have hz : 0 ≤ (B:ℤ) := by omega
  rcases lt_trichotomy b 0 with hb|hb|hb
  · have ht := mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) hz
    rw [mul_neg_one] at ht
    omega
  · subst b
    rw [mul_zero, add_zero] at h
    exact ⟨h, rfl⟩
  · have ht := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) hz
    rw [mul_one] at ht
    omega

theorem diff_encode_succ (B n : ℕ) (y : ℕ → Fin (m+1) → Fin M) (i : ℕ) :
    diff n (fun t => (encode B (y t) : ℤ)) i =
    diff n (fun t => ((y t 0).val : ℤ)) i +
      (B:ℤ) * diff n (fun t => (encode B (fun j : Fin m => y t j.succ) : ℤ)) i := by
  simp only [encode_succ, Nat.cast_add, Nat.cast_mul]
  rw [diff_add, diff_smul]

/-- A polynomial sequence of codes with sufficient digit padding has
polynomial digit sequences of the same degree bound. -/
theorem decode_deg {y : ℕ → Fin m → Fin M} (hB : 2^(d+1)*M ≤ B)
    (h : Deg k d (fun i => (encode B (y i) : ℤ))) :
    ∀ j, Deg k d (fun i => ((y i j).val : ℤ)) := by
  induction m with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    have hp : 0 < B := by
      have hM : 0 < M := (y 0 0).val.zero_le.trans_lt (y 0 0).isLt
      exact lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hM) hB
    let z := fun t (j : Fin n) => y t j.succ
    have both : ∀ i, i+d+1 < k →
        diff (d+1) (fun t => ((y t 0).val : ℤ)) i = 0 ∧
        diff (d+1) (fun t => (encode B (z t) : ℤ)) i = 0 := by
      intro i hi
      have he := h i hi
      rw [diff_encode_succ] at he
      have ht := digit_bounds (d+1) (fun t => y t 0) i
      exact radix_zero hp (by omega) (by omega) he
    have hz : Deg k d (fun t => (encode B (z t) : ℤ)) :=
      fun i hi => (both i hi).2
    intro j
    exact Fin.cases (fun i hi => (both i hi).1) (fun l => ih hz l) j

#print axioms encode_lt
#print axioms encode_injective
#print axioms digit_bounds
#print axioms decode_deg
end Rankin
end

/-! ## RankinLift -/
section
/-! One degree-halving step in the Rankin construction. -/

namespace Rankin

def PFree (k d : ℕ) (A : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℤ, Deg k d f → (∀ i, i < k → ∃ a ∈ A, f i = (a : ℤ)) →
    ∀ i, i < k → f i = f 0

end Rankin

namespace Rankin

variable {k d m M Q B : ℕ}

theorem Deg.congr {f g : ℕ → ℤ} (h : Deg k d f) (he : ∀ i, i < k → f i = g i) :
    Deg k d g := by
  intro i hi
  rw [← diff_congr (f := f) (g := g) (d+1) i (fun j _ hu => he j (by omega))]
  exact h i hi

theorem Deg.add_const {f : ℕ → ℤ} (h : Deg k d f) (c : ℤ) :
    Deg k d (fun i => f i + c) := by
  intro i hi
  have hc : Deg k d (fun _ => c) := Deg.of_constant (fun _ _ => rfl) _
  rw [diff_add _ f (fun _ => c), h i hi, hc i hi, add_zero]

theorem normSq_eq_cast (y : ℕ → Fin m → Fin M) (i : ℕ) :
    normSq (fun j t => ((y t j).val : ℤ)) i = (sqNorm (y i) : ℤ) := by
  have h (s : Finset (Fin m)) :
      (∑ j ∈ s, ((y i j).val : ℤ)^2) = ((∑ j ∈ s, (y i j).val^2 : ℕ) : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_pow, ih]
  exact h Finset.univ

/-- If the squared norms all lie in one translate of a polynomial-free set,
the padded codes cannot contain a nonconstant polynomial sequence. -/
theorem pfree_codes (hM : 0 < M) (hk : 2*d < k) (hB : 2^(d+1)*M ≤ B)
    {A : Finset ℕ} (hp : PFree k (2*d) A) {b : ℕ} {V : Finset (Fin m → Fin M)}
    (hV : ∀ v ∈ V, ∃ a ∈ A, sqNorm v + Q = a + b) :
    PFree k d (V.image (encode B)) := by
  intro f hf hF
  have hy : ∀ i, ∃ v : Fin m → Fin M, i < k → v ∈ V ∧ f i = (encode B v : ℤ) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨a,ha,e⟩ := hF i hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨v, fun _ => ⟨hv,e⟩⟩
    · exact ⟨fun _ => ⟨0,hM⟩, fun h => (hi h).elim⟩
  let y := fun i => Classical.choose (hy i)
  have hs (i : ℕ) (hi : i < k) : y i ∈ V ∧ f i = (encode B (y i) : ℤ) :=
    Classical.choose_spec (hy i) hi
  have hE : Deg k d (fun i => (encode B (y i) : ℤ)) := hf.congr (fun i hi => (hs i hi).2)
  let x := fun j t => ((y t j).val : ℤ)
  have hx : ∀ j, Deg k d (x j) := decode_deg hB hE
  have hZ := (normSq_deg hx).add_const ((Q:ℤ) - b)
  have hz : ∀ i, i < k → ∃ a ∈ A, normSq x i + ((Q:ℤ)-b) = (a : ℤ) := by
    intro i hi
    obtain ⟨a,ha,e⟩ := hV _ (hs i hi).1
    refine ⟨a,ha,?_⟩
    unfold x
    rw [normSq_eq_cast]
    omega
  have hconst : ∀ i, i < k → normSq x i = normSq x 0 :=
    fun i hi => add_right_cancel (hp _ hZ hz i hi)
  have hr := normSq_rigid hx hk hconst
  intro i hi
  have he : y i = y 0 := by
    funext j
    exact Fin.ext (Int.ofNat_inj.mp (hr j i hi))
  rw [(hs i hi).2, he, (hs 0 (by omega)).2]

theorem lift {m M Q k d : ℕ} (hm : 0 < m) (hM : 0 < M) (hQ : m * M^2 ≤ Q)
    (hk : 2*d < k) (A : Finset ℕ) (hA : A ⊆ Finset.range Q) (hp : PFree k (2*d) A) :
    ∃ S : Finset ℕ, S ⊆ Finset.range ((2^(d+1)*M)^m) ∧ PFree k d S ∧
      M^m * A.card ≤ 2*Q*S.card := by
  obtain ⟨b,_,V,hV,hsize⟩ := average hm hM hQ A hA
  let B := 2^(d+1)*M
  have hB : M ≤ B := Nat.le_mul_of_pos_left M (Nat.pow_pos (by decide))
  have hb : 0 < B := hM.trans_le hB
  refine ⟨V.image (encode B), ?_, pfree_codes hM hk le_rfl hp hV, ?_⟩
  · intro a ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (encode_lt hB hb v)
  · rw [Finset.card_image_of_injective _ (encode_injective hB hb)]
    exact hsize

#print axioms pfree_codes
#print axioms lift
end Rankin
end

/-! ## RankinGrowth -/
section
/-! Twelve iterations of the degree-halving construction. -/

namespace Rankin

private theorem growth_box {m q : ℕ} (hq : 3*m ≤ q) :
    m * (2^(q/3))^2 ≤ 2^q := by
  calc
    m * (2^(q/3))^2 ≤ 2^m * (2^(q/3))^2 :=
      Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(m + q/3 * 2) := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ 2^q := Nat.pow_le_pow_right (by decide) (by omega)

/-- The density loss in one step is at most a factor of 2^(4100*m). -/
private theorem growth_loss {m q d t a s : ℕ} (hm : 0 < m) (hd : d ≤ 4096)
    (ha : 2^q ≤ 2^t*a) (hs : (2^(q/3))^m * a ≤ 2*2^q*s) :
    (2^(d+1)*2^(q/3))^m ≤ 2^(t+4100*m)*s := by
  have hcost : (d+1)*m + t + 1 ≤ t + 4100*m := by
    have : (d+1)*m ≤ 4097*m := Nat.mul_le_mul_right m (Nat.succ_le_succ hd)
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^q from Nat.pow_pos (by decide))
  calc
    (2^(d+1)*2^(q/3))^m * 2^q = 2^((d+1)*m) * ((2^(q/3))^m * 2^q) := by
      rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]
    _ ≤ 2^((d+1)*m) * ((2^(q/3))^m * (2^t*a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
    _ = 2^((d+1)*m) * 2^t * ((2^(q/3))^m * a) := by ac_rfl
    _ ≤ 2^((d+1)*m) * 2^t * (2*2^q*s) := Nat.mul_le_mul_left _ hs
    _ = 2^((d+1)*m+t+1) * s * 2^q := by
      rw [Nat.pow_succ, Nat.pow_add _ ((d+1)*m) t]
      ac_rfl
    _ ≤ 2^(t+4100*m) * s * 2^q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcost))

private theorem growth_stage {m k : ℕ} (hm : 6 ≤ m) (hk : 4096 < k) (i : ℕ) (hi : i ≤ 12) :
    ∃ q : ℕ, 3*m ≤ q ∧ m^(i+1) ≤ 3^i*q ∧
      ∃ A : Finset ℕ, A ⊆ Finset.range (2^q) ∧ PFree k (2^(12-i)) A ∧
        2^q ≤ 2^((3+4100*i)*m)*A.card := by
  induction i with
  | zero =>
    refine ⟨3*m, le_rfl, ?_, {0}, ?_, ?_, ?_⟩
    · simp
      omega
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.pow_pos (by decide)))
    · intro f _ hf i hi
      obtain ⟨x, hx, ex⟩ := hf i hi
      obtain ⟨y, hy, ey⟩ := hf 0 (by omega)
      rw [ex, ey, Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    · simp
  | succ i ih =>
    obtain ⟨q, hq, hpow, A, hA, hfree, hsize⟩ := ih (by omega)
    let d := 2^(12-(i+1))
    have he : 2*d = 2^(12-i) := by
      unfold d
      rw [← Nat.pow_succ', show (12-(i+1)).succ = 12-i by omega]
    have hd : 2*d ≤ 4096 := by
      rw [he]
      exact Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le 12 i)
    rw [← he] at hfree
    obtain ⟨S, hS, hsf, hss⟩ :=
      lift (by omega) (Nat.pow_pos (by decide)) (growth_box hq) (hd.trans_lt hk) A hA hfree
    let r := m * (d+1+q/3)
    have hr : 3*m ≤ r := by
      rw [Nat.mul_comm 3 m]
      exact Nat.mul_le_mul_left _ (by omega)
    have hmq : m*q ≤ 3*r := by
      calc
        m*q ≤ m*(3*(d+1+q/3)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3*r := by unfold r; ac_rfl
    have hradix : (2^(d+1)*2^(q/3))^m = 2^r := by
      unfold r
      rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm]
    refine ⟨r, hr, ?_, S, ?_, hsf, ?_⟩
    · calc
        m^(i+1+1) = m^(i+1)*m := Nat.pow_succ _ _
        _ ≤ 3^i*q*m := Nat.mul_le_mul_right _ hpow
        _ = 3^i*(m*q) := by ac_rfl
        _ ≤ 3^i*(3*r) := Nat.mul_le_mul_left _ hmq
        _ = 3^(i+1)*r := by rw [Nat.pow_succ]; ac_rfl
    · rw [← hradix]
      exact hS
    · rw [← hradix, show (3+4100*(i+1))*m = (3+4100*i)*m + 4100*m by ring]
      exact growth_loss (by omega) (by omega) hsize hss

/-- A finite lower bound on a sequence of dyadic scales, with one scale for each m. -/
theorem growth {m k : ℕ} (hm : 6 ≤ m) (hk : 4096 < k) :
    ∃ q : ℕ, m^13 ≤ 3^12*q ∧ ∃ S : Finset ℕ, S ⊆ Finset.range (2^q) ∧
      PFree k 1 S ∧ 2^q ≤ 2^(50000*m)*S.card := by
  obtain ⟨q, _, hpow, S, hS, hfree, hsize⟩ := growth_stage hm hk 12 le_rfl
  refine ⟨q, hpow, S, hS, hfree, hsize.trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by decide)))

#print axioms growth

end Rankin
end

/-! ## RankinEndpoint -/
section
/-! Degree-one avoidance implies ordinary progression avoidance. -/

namespace Rankin

theorem free_of_pfree {k : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hf : PFree k 1 S) :
    Splice.Free k S := by
  intro a d hd hap
  let f (i : ℕ) : ℤ := ↑(a + i*d)
  have hdeg : Deg k 1 f := by
    intro i _
    simp only [diff, f, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  have h := hf f hdeg (fun i hi => ⟨a + i*d, hap i hi, rfl⟩) 1 (by omega)
  simp only [f, one_mul, zero_mul, Nat.add_zero] at h
  omega

theorem growth_r {m k : ℕ} (hm : 6 ≤ m) (hk : 4096 < k) :
    ∃ q : ℕ, m^13 ≤ 3^12*q ∧ 2^q ≤ 2^(50000*m)*Splice.r k (2^q) := by
  obtain ⟨q, hq, S, hs, hf, hsize⟩ := growth hm hk
  refine ⟨q, hq, hsize.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Splice.card_le hs (free_of_pfree (by omega) hf))

#print axioms free_of_pfree
#print axioms growth_r

end Rankin
end

/-! ## AllRankin -/
section
/-! Pass from the constructed boxes to arbitrary interval lengths. -/
namespace Rankin
open Splice Filter

theorem transfer {k n N t : ℕ} (hk : 3 ≤ k) (hn : 0 < n) (h : n ≤ N)
    (hN : N ≤ 2^t * r k N) : n ≤ r k n * 2^(t+1) := by
  let b := N/n + 1
  have hb : N ≤ b * n := by
    unfold b
    rw [Nat.succ_mul, Nat.mul_comm (N/n)]
    have := Nat.div_add_mod N n
    have := Nat.mod_lt N hn
    omega
  have ub : b*n ≤ 2*N := by
    unfold b
    rw [Nat.succ_mul, Nat.mul_comm (N/n)]
    have := Nat.mul_div_le N n
    omega
  have hr := (mono (show 0 < k by omega) hb).trans (multiple hk b n)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
  calc
    n*N ≤ n * (2^t*(b*r k n)) := Nat.mul_le_mul_left _ (hN.trans (Nat.mul_le_mul_left _ hr))
    _ = r k n * 2^t * (b*n) := by ac_rfl
    _ ≤ r k n * 2^t * (2*N) := Nat.mul_le_mul_left _ ub
    _ = r k n * 2^(t+1) * N := by rw [Nat.pow_succ]; ac_rfl

/-- An explicit finite bound for every n with log n ≤ (log 2) m^13 / 3^12. -/
theorem at_length {k n m : ℕ} (hk : 4096 < k) (hn : 0 < n) (hm : 6 ≤ m)
    (h : 3^12 * Real.log n ≤ (m:ℝ)^13 * Real.log 2) :
    n ≤ r k n * 2^(50000*m+1) := by
  obtain ⟨q,hq,hr⟩ := growth_r hm hk
  have ht : (m:ℝ)^13 ≤ 3^12 * (q:ℝ) := by exact_mod_cast hq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log n ≤ (q:ℝ) * Real.log 2 := by
    linarith [mul_le_mul_of_nonneg_right ht hl.le]
  have hnq : n ≤ 2^q := by
    have hreal : (n:ℝ) ≤ (2:ℝ)^q := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rwa [Real.log_pow]
    exact_mod_cast hreal
  exact transfer (by omega) hn hnq hr

private theorem power13 {x : ℝ} (hx : 0 ≤ x) :
    (x^(1/13 : ℝ))^(13:ℕ) = x := by
  simpa only [one_div, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow hx (show (13:ℕ) ≠ 0 by decide)

theorem lower {k : ℕ} (hk : 4096 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) *
      Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤ (r k n : ℝ) := by
  let A : ℝ := (3^12 / Real.log 2)^(1/13 : ℝ)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < A := by unfold A; positivity
  let C := (50000*(A+7)+1)*Real.log 2
  refine ⟨C,by unfold C; positivity,?_⟩
  have logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, logs.eventually_ge_atTop 1] with n hn hlog
  let x := (Real.log n) ^ (1/13 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hlog (by norm_num)
  have hx' : 0 < x := by linarith
  let m := ⌈A*x⌉₊ + 6
  have hm : 6 ≤ m := by unfold m; omega
  have hlow : A*x ≤ (m:ℝ) := by
    unfold m
    push_cast
    linarith [Nat.le_ceil (A*x)]
  have hhigh : (m:ℝ) ≤ (A+7)*x := by
    unfold m
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ A*x by positivity)]
  have cond : 3^12 * Real.log n ≤ (m:ℝ)^13 * Real.log 2 := by
    have e : A^13 = 3^12 / Real.log 2 := power13 (by positivity)
    have f : x^13 = Real.log n := power13 (by linarith)
    calc
      _ = (A*x)^13 * Real.log 2 := by rw [mul_pow, e, f]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow _) hl.le
  have size := at_length hk hn hm cond
  have e : ((50000*m+1 : ℕ) : ℝ) * Real.log 2 ≤ C * x := by
    unfold C
    push_cast
    rw [mul_right_comm (50000*(A+7)+1)]
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  change (n:ℝ) * Real.exp (-C*x) ≤ _
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (Nat.cast_nonneg _))
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast size

/-- The triple estimate alone suffices. The long progression estimate is internal. -/
theorem sp35 {c : ℝ} (hc : 0 < c)
    (upper : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤
      (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ))) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 4096 ∧ TailLead k ∧
      Tendsto (fun n : ℕ => r (k+1) n - r k n) atTop atTop := by
  obtain ⟨_,hC,hl⟩ := lower (show 4096 < 4097 by decide)
  exact Splice.sp35 hc hC upper hl

#print axioms transfer
#print axioms at_length
#print axioms lower
#print axioms sp35
end Rankin
end

/-! ## Bridge -/
section
namespace Splice

theorem free_three_iff (s : Finset ℕ) : Free 3 s ↔ ThreeAPFree (s : Set ℕ) := by
  constructor
  · intro h x hx y hy z hz he
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exfalso
      refine h x (y - x) (by omega) ?_
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl|rfl|rfl
      · simpa using hx
      · rwa [one_mul, show x + (y - x) = y by omega]
      · rwa [show x + 2 * (y - x) = z by omega]
    · exact hxy
    · exfalso
      refine h z (y - z) (by omega) ?_
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl|rfl|rfl
      · simpa using hz
      · rwa [one_mul, show z + (y - z) = y by omega]
      · rwa [show z + 2 * (y - z) = x by omega]
  · intro h a d hd hap
    have h0 := hap 0 (by decide)
    have h1 := hap 1 (by decide)
    have h2 := hap 2 (by decide)
    have he := h h0 h1 h2 (by omega)
    omega

theorem r_three_eq_rothNumberNat (N : ℕ) : r 3 N = rothNumberNat N := by
  apply le_antisymm
  · obtain ⟨s, hs, hf, hc⟩ := extremizer (k := 3) (by decide) N
    exact ThreeAPFree.le_rothNumberNat s ((free_three_iff s).mp hf)
      (fun _ hx => Finset.mem_range.mp (hs hx)) hc
  · obtain ⟨s, hs, hc, hf⟩ := rothNumberNat_spec N
    rw [← hc]
    exact card_le hs ((free_three_iff s).mpr hf)

#print axioms r_three_eq_rothNumberNat
end Splice
end
