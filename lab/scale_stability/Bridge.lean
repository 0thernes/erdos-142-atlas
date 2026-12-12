import Extremal
import Dyadic

/-! Finite discrepancy tests on the actual interval extremum. -/
namespace Stability
open Interval Dyadic

private theorem commute (x y z : Rat) : x*y*z = x*z*y := by grind

theorem profile {k : Nat} (hk : 3 ≤ k) : Profile (r k) :=
  ⟨Interval.zero k, Interval.pos hk, Interval.mono, Interval.sub k⟩

def mass (w : Word) (s : List Cell) : Nat := (s.map (fun c => c.occupancy w)).sum
def volume (s : List Cell) : Nat := (s.map Cell.len).sum

theorem capacity {k N : Nat} {w : Word} (hw : Free k N w)
    {s : List Cell} (hs : ∀ c ∈ s, c.Inside N) :
    mass w s ≤ ((s.map Cell.len).map (r k)).sum := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    apply Nat.add_le_add (cell_bound hw (hs a (by simp)))
    exact ih (fun c hc => hs c (by simp [hc]))

/-- E is a common error for every tested size, word and list in this octave.
Disjoint cells automatically satisfy the last population inequality. -/
def Controls (k B j h : Nat) (E : Rat) : Prop :=
  0 ≤ E ∧ ∀ (N : Nat) (w : Word) (s : List Cell),
    2^j ≤ N → N ≤ 2^(j+1) → Free k N w → 0 < count w N →
    B * r k N ≤ (B+1) * count w N →
    (∀ c ∈ s, c.Inside N) → s.length ≤ 2^h → mass w s ≤ count w N →
    (mass w s : Rat) / count w N - (volume s : Rat) / N ≤
      (1 - (count w N : Rat) / r k N) + E

theorem upper {k : Nat} (hk : 3 ≤ k) (B ℓ h : Nat) :
    Controls k B (ℓ+h) h (error (r k) ℓ h 0) := by
  have hr := profile hk
  constructor
  · have := win_nn (theta_nn hr) ℓ (h+1)
    have := (u_bound hr ℓ).1
    unfold error
    grind
  intro N w s hl hu hw hm _ hs hc hx
  let z : Rat := 1 - (count w N : Rat) / r k N
  have hp : 0 < (r k N : Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hm (bound hw))
  have he : (count w N : Rat) / r k N * r k N = count w N :=
    Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hz : 0 ≤ z := by
    apply Rat.le_of_mul_le_mul_right _ hp
    have := Rat.natCast_le_natCast.mpr (bound hw)
    unfold z
    grind
  have hnear : (1-z) * (r k N : Rat) ≤ count w N := by unfold z; grind
  have est := discrepancy hr (cells := s.map Cell.len) hl hu
    (by simpa only [List.length_map] using hc) hm hx (capacity hw hs) hnear hz
  unfold error at est ⊢
  unfold volume
  unfold z at est
  grind

/-- A single budget simultaneously covers the entire class of tests at each index. -/
theorem budget {k : Nat} (hk : 3 ≤ k) (B J H h : Nat) :
    ∃ E : Nat → Rat, (∀ ℓ, Controls k B (ℓ+h) h (E ℓ)) ∧
      win E J H ≤ 4 + (2*(h:Rat)+10)*win (theta (r k)) J (H+h) := by
  refine ⟨fun ℓ => error (r k) ℓ h 0, fun ℓ => upper hk B ℓ h, ?_⟩
  simpa only [Rat.mul_zero, Rat.zero_add] using master (profile hk) J H h 0

/-- Only the test on a supported prefix is used for the reverse bound. -/
theorem prefix_bound {k B j h m n : Nat} {E : Rat} (hk : 3 ≤ k)
    (hc : Controls k B j h E) (hl : 2^j ≤ m) (hm : m ≤ n) (hu : n ≤ 2^(j+1))
    (ht : B*n ≤ (B+1)*m) :
    (r k m : Rat) / r k n ≤ (m : Rat) / n + E := by
  have hm' : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  have hn' : 0 < n := Nat.lt_of_lt_of_le hm' hm
  have pr : 0 < (r k m : Rat) := Rat.natCast_pos.mpr (Interval.pos hk _ hm')
  by_cases hq : B*r k n ≤ (B+1)*r k m
  · obtain ⟨w, hw, he, hf⟩ := padded hk hm
    have hi : (Cell.mk 0 1 m).Inside n := by
      refine ⟨Nat.zero_lt_one, ?_⟩
      intro i h'
      simp [Cell.atIndex] at h' ⊢
      omega
    have hmss : mass w [Cell.mk 0 1 m] = r k m := by simp [mass, hf]
    have hv : volume [Cell.mk 0 1 m] = m := by simp [volume]
    have hp := hc.2 n w [Cell.mk 0 1 m] (Nat.le_trans hl hm) hu hw
      (by rw [he]; exact Interval.pos hk _ hm') (by rwa [he])
      (by simpa using hi) (Nat.pow_pos (by decide)) (by rw [hmss, he]; exact Nat.le_refl _)
    rw [hmss, he, hv] at hp
    have hone : (r k m : Rat) / r k m = 1 := by
      apply Rat.le_antisymm
      · apply Rat.le_of_mul_le_mul_right _ pr
        rw [Rat.div_mul_cancel (Rat.ne_of_gt pr), Rat.one_mul]
        exact Rat.le_refl
      · apply Rat.le_of_mul_le_mul_right _ pr
        rw [Rat.div_mul_cancel (Rat.ne_of_gt pr), Rat.one_mul]
        exact Rat.le_refl
    rw [hone] at hp
    grind
  · have v := Rat.natCast_le_natCast.mpr (Nat.le_of_not_ge hq)
    have u := Rat.natCast_le_natCast.mpr ht
    rw [Rat.natCast_mul, Rat.natCast_mul] at v u
    have hn := Rat.natCast_pos.mpr hn'
    have hpn := Rat.natCast_pos.mpr (Interval.pos hk n hn')
    have ha : (r k m : Rat) / r k n * ((B+1 : Nat) : Rat) ≤ B := by
      apply Rat.le_of_mul_le_mul_right _ hpn
      rw [commute, Rat.div_mul_cancel (Rat.ne_of_gt hpn), Rat.mul_comm]
      exact v
    have hb : (B : Rat) ≤ (m : Rat) / n * ((B+1 : Nat) : Rat) := by
      apply Rat.le_of_mul_le_mul_right _ hn
      rw [commute _ _ (n : Rat), Rat.div_mul_cancel (Rat.ne_of_gt hn)]
      rw [Rat.mul_comm _ ((B+1 : Nat) : Rat)]
      exact u
    have hh := Rat.le_of_mul_le_mul_right (Rat.le_trans ha hb)
      (Rat.natCast_pos.mpr (Nat.succ_pos B))
    have := hc.1
    grind

noncomputable def density (k n : Nat) : Rat := (r k n : Rat) / n

private theorem slope {k j m n : Nat} {E : Rat} (hk : 3 ≤ k) (he : 0 ≤ E)
    (hl : 2^j ≤ m) (hm : m ≤ n) (hu : n ≤ 2^(j+1))
    (ht : (r k m : Rat) / r k n ≤ (m : Rat) / n + E) :
    density k m ≤ density k n + 2 * E * d (r k) j := by
  have hm' : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  have hn' : 0 < n := Nat.lt_of_lt_of_le hm' hm
  have pm := Rat.natCast_pos.mpr hm'
  have pn := Rat.natCast_pos.mpr hn'
  have pr := Rat.natCast_pos.mpr (Interval.pos hk n hn')
  have h₁ := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt pr)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pr)] at h₁
  have h₂ : (r k n : Rat) ≤ (r k (2^j) : Rat) + r k (2^j) := by
    rw [← Rat.natCast_add, Rat.natCast_le_natCast]
    rw [Nat.pow_succ] at hu
    exact Nat.le_trans (Interval.mono (by omega : n ≤ 2^j + 2^j)) (Interval.sub k _ _)
  have h₃ := Rat.mul_le_mul_of_nonneg_left h₂ he
  have h₄ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hl)
    (Rat.mul_nonneg he (Rat.le_of_lt (d_pos (profile hk) j)))
  rw [Rat.mul_assoc, d_mul] at h₄
  have h₅ : (m : Rat)/n * r k n = density k n * m := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ pn <;>
      unfold density <;>
      rw [commute _ _ (n:Rat), Rat.div_mul_cancel (Rat.ne_of_gt pn),
          commute _ _ (n:Rat), Rat.div_mul_cancel (Rat.ne_of_gt pn)] <;> grind
  apply Rat.le_of_mul_le_mul_right _ pm
  rw [density, Rat.div_mul_cancel (Rat.ne_of_gt pm)]
  grind

/-- A mesh of B comparisons in one octave detects its entire dyadic loss.
The tested population fraction is B/(B+1). -/
theorem converse {k B j h q : Nat} {E : Rat} (hk : 3 ≤ k)
    (hc : Controls k B j h E) (hg : B*q = 2^j) :
    theta (r k) j ≤ 2 * (B : Rat) * E := by
  let T := 2^j
  have ht : T + T = 2^(j+1) := by rw [Nat.pow_succ]; unfold T; omega
  have chain : ∀ i : Nat, i ≤ B →
      d (r k) j ≤ density k (T+i*q) + (i : Rat) * (2 * E * d (r k) j) := by
    intro i hi
    induction i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, show ((0 : Nat) : Rat) = 0 from rfl,
        Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
    | succ i ih =>
      have h₁ : T ≤ T+i*q := Nat.le_add_right _ _
      have h₂ : T+i*q ≤ T+(i+1)*q := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      have h₃ : T+(i+1)*q ≤ 2^(j+1) := by
        rw [← ht]
        exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.le_of_eq hg)) _
      have h₄ : B*(T+(i+1)*q) ≤ (B+1)*(T+i*q) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul,
            ← Nat.add_assoc, Nat.mul_add B (T+i*q), hg]
        omega
      have hw := slope hk hc.1 h₁ h₂ h₃ (prefix_bound hk hc h₁ h₂ h₃ h₄)
      have hprev := ih (by omega)
      rw [Rat.natCast_add]
      grind
  have hf := chain B (Nat.le_refl _)
  rw [hg, show (2:Nat)^j = T from rfl, ht] at hf
  change d (r k) j ≤ d (r k) (j+1) + _ at hf
  apply Rat.le_of_mul_le_mul_right _ (d_pos (profile hk) j)
  rw [theta_mul (profile hk)]
  grind

#print axioms budget
#print axioms prefix_bound
#print axioms converse
end Stability
