import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The extremal problem on an interval of natural numbers. We use [0,n)
and progressions with positive integer step. Translation by one gives the
usual interval [1,n]. No imported results on progression-free sets are used.
-/

namespace Defect142

def APFree (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ i : ℕ, i < k → a + i * d ∈ s

noncomputable def admissible (k n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range n).powerset.filter (APFree k)

/-- The largest cardinality of a k-term progression-free subset of [0,n). -/
noncomputable def rk (k n : ℕ) : ℕ :=
  (admissible k n).sup Finset.card

noncomputable def G (k n : ℕ) : ℝ :=
  Real.log ((n : ℝ) / (rk k n : ℝ))

theorem mem_admissible {k n : ℕ} {s : Finset ℕ} :
    s ∈ admissible k n ↔ s ⊆ Finset.range n ∧ APFree k s := by
  classical
  simp [admissible]

theorem card_le_rk {k n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range n) (hf : APFree k s) : s.card ≤ rk k n := by
  exact Finset.le_sup (f := Finset.card) (mem_admissible.mpr ⟨hs, hf⟩)

theorem rk_pos (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : 0 < n) : 0 < rk k n := by
  have hs : ({0} : Finset ℕ) ⊆ Finset.range n := by simpa using hn
  have hf : APFree k {0} := by
    intro a d hd h
    have hi := h 1 (by omega)
    simp only [one_mul, Finset.mem_singleton] at hi
    omega
  have h1 : 1 ≤ rk k n := by simpa using card_le_rk hs hf
  omega

theorem rk_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) : rk k m ≤ rk k n := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨sub, free⟩ := mem_admissible.mp hs
  exact card_le_rk (sub.trans (Finset.range_mono h)) free

/-- Split at m and translate the right block back to zero. -/
theorem rk_subadd (k m n : ℕ) : rk k (m + n) ≤ rk k m + rk k n := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨sub, free⟩ := mem_admissible.mp hs
  let l := s.filter (fun x => x < m)
  let r := s.filter (fun x => ¬ x < m)
  let t := r.image (fun x => x - m)
  have left : l.card ≤ rk k m := by
    apply card_le_rk
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a d hd h
      exact free a d hd (fun i hi => (Finset.mem_filter.mp (h i hi)).1)
  have right : t.card ≤ rk k n := by
    apply card_le_rk
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      have lo := (Finset.mem_filter.mp hx).2
      have bound := Finset.mem_range.mp (sub (Finset.mem_filter.mp hx).1)
      exact Finset.mem_range.mpr (by omega)
    · intro a d hd h
      apply free (m+a) d hd
      intro i hi
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (h i hi)
      obtain ⟨hx',lo⟩ := Finset.mem_filter.mp hx
      change x - m = a + i * d at he
      have eq : m + a + i * d = x := by omega
      rw [eq]
      exact hx'
  have inj : Set.InjOn (fun x : ℕ => x - m) (↑r : Set ℕ) := by
    intro x hx y hy hxy
    have lx := (Finset.mem_filter.mp hx).2
    have ly := (Finset.mem_filter.mp hy).2
    change x - m = y - m at hxy
    omega
  have ct : t.card = r.card := Finset.card_image_iff.mpr inj
  have split : l.card + r.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => x < m)
  omega

theorem rk_blocks (k m q : ℕ) : rk k (q * m) ≤ q * rk k m := by
  induction q with
  | zero =>
    simp only [zero_mul]
    apply Finset.sup_le
    intro s hs
    have sub := (mem_admissible.mp hs).1
    simpa using Finset.card_le_card sub
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rk_subadd k _ _).trans (Nat.add_le_add_right ih _)

theorem block_bound (k m n : ℕ) (hm : 0 < m) :
    m * rk k n ≤ (n + m) * rk k m := by
  let q := n / m + 1
  have h : n ≤ q * m := by
    have hd := Nat.mod_add_div n m
    have hr := Nat.mod_lt n hm
    unfold q
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n / m)]
    omega
  have hq : m * q ≤ n + m := by
    unfold q
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le n m) m
  calc
    m * rk k n ≤ m * (q * rk k m) :=
      Nat.mul_le_mul_left _ ((rk_mono k h).trans (rk_blocks k m q))
    _ = m * q * rk k m := (mul_assoc _ _ _).symm
    _ ≤ (n + m) * rk k m := Nat.mul_le_mul_right _ hq

theorem almost (k : ℕ) (hk : 3 ≤ k) :
    ∃ B : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → G k m ≤ G k n + B := by
  refine ⟨Real.log 2, ?_⟩
  intro m n hm hmn
  have pm : 0 < (rk k m : ℝ) := by exact_mod_cast rk_pos k hk m (by omega)
  have pn : 0 < (rk k n : ℝ) := by exact_mod_cast rk_pos k hk n (by omega)
  have mm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from by omega)
  have nn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from by omega)
  have bound : m * rk k n ≤ (n * 2) * rk k m :=
    (block_bound k m n (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  unfold G
  rw [← Real.log_mul (div_pos nn pn).ne' (by norm_num : (2 : ℝ) ≠ 0)]
  apply Real.log_le_log (div_pos mm pm)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ pm pn]
  exact_mod_cast bound

#print axioms almost
#print axioms rk_pos
end Defect142
