import Collision
import Threshold
import Mathlib.Data.Finset.Lattice.Fold

/-! A finite comparison between the degree threshold and the true AP-free maximum. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section
open Finset
open scoped Classical

def size (k n : ℕ) : ℕ :=
  ((range n).powerset.filter (Free k)).sup Finset.card

def Fails (k n t : ℕ) : Prop :=
  ∃ a : ℕ, a+k ≤ n ∧ ¬ Transfer (Allowed k n) (block k a) t (t+(k+1)/2-1)

/-- The cut at n is redundant, as shown by failure_bound. -/
def cutoff (k n : ℕ) : ℕ :=
  ((range (n+1)).filter (Fails k n)).sup id

theorem size_le {k n : ℕ} {B : Site} (h : Allowed k n B) : B.card ≤ size k n :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨mem_powerset.mpr h.1, h.2⟩)

theorem size_attained (k n : ℕ) (hk : 3 ≤ k) :
    ∃ B : Site, Allowed k n B ∧ B.card = size k n := by
  have hf : Free k ∅ := by
    intro _ _ _ h
    simpa using h 0 (by omega)
  have ne : ((range n).powerset.filter (Free k)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), hf⟩⟩
  obtain ⟨B, hb, eq⟩ := Finset.exists_mem_eq_sup _ ne Finset.card
  have j := mem_filter.mp hb
  exact ⟨B, ⟨mem_powerset.mp j.1, j.2⟩, eq.symm⟩

theorem avoids_block (k n a : ℕ) (S : Site) (hs : Allowed k n S) :
    ¬ block k a ⊆ S := by
  intro bad
  apply hs.2 a 1 (by decide)
  intro i hi
  rw [Nat.mul_one]
  exact bad (mem_block.mpr (by omega))

theorem sharp_window {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    ∃ a m : ℕ, a+k ≤ n ∧
      size k n ≤ m + 2*((size k n * size k n)*k)/(n-k+1) + 3*k ∧
      ∀ t r : ℕ, t ≤ m →
        (Transfer (Allowed k n) (block k a) t r ↔ t + (k+1)/2 ≤ r) := by
  obtain ⟨B, hB, eq⟩ := size_attained k n hk
  obtain ⟨a, Y, ha, _, dis, inside, cost, iso⟩ := collision hk hn B hB.1 hB.2
  rw [eq] at cost
  refine ⟨a, Y.card, ha, cost, ?_⟩
  intro t r ht
  have he : 3 ≤ (block k a).card := by rwa [card_block]
  simpa only [card_block] using isolated_iff he (avoids_block k n a) dis
    (restricted inside dis iso) t r ht

theorem failure_bound {k n t : ℕ} (h : Fails k n t) :
    t + (k+1)/2 ≤ size k n := by
  obtain ⟨a, _, bad⟩ := h
  have up := transfer_rank (V := range n) (b := size k n) t
    (fun S hs => ⟨hs.1, size_le hs⟩) (avoids_block k n a)
  by_contra! lt
  exact bad (up.mono (by omega))

theorem cutoff_is_max {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    Fails k n (cutoff k n) ∧ ∀ t, Fails k n t → t ≤ cutoff k n := by
  have mem (t : ℕ) (h : Fails k n t) :
      t ∈ (range (n+1)).filter (Fails k n) := by
    have cap := failure_bound h
    obtain ⟨B, hB, eq⟩ := size_attained k n hk
    have bound := card_le_card hB.1
    rw [card_range, eq] at bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  obtain ⟨a, m, ha, _, law⟩ := sharp_window hk hn
  have bad : Fails k n m := ⟨a, ha, fun h => by
    have := (law m _ le_rfl).mp h
    omega⟩
  obtain ⟨w, hw, eq⟩ := Finset.exists_mem_eq_sup _
    (show ((range (n+1)).filter (Fails k n)).Nonempty from ⟨m, mem m bad⟩) id
  refine ⟨?_, fun t h => Finset.le_sup (f := id) (mem t h)⟩
  unfold cutoff
  rw [eq]
  exact (mem_filter.mp hw).2

theorem sandwich {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    cutoff k n + (k+1)/2 ≤ size k n ∧
    size k n ≤ cutoff k n + 2*((size k n * size k n)*k)/(n-k+1) + 3*k := by
  obtain ⟨a, m, ha, cost, law⟩ := sharp_window hk hn
  have fail : Fails k n m := ⟨a, ha, fun h => by
    have := (law m _ le_rfl).mp h
    omega⟩
  have spec := cutoff_is_max hk hn
  have := spec.2 _ fail
  exact ⟨failure_bound spec.1, by omega⟩

end
end EdgeTransfer

#print axioms EdgeTransfer.sharp_window
#print axioms EdgeTransfer.cutoff_is_max
#print axioms EdgeTransfer.sandwich
