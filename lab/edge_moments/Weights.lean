import Obstruction
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit unnormalized functional for the isolated-edge construction. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

def proper (E : Site) : Finset Site := E.powerset.erase E

theorem mem_proper {S E : Site} : S ∈ proper E ↔ S ⊂ E := by
  simp only [proper, Finset.mem_erase, Finset.mem_powerset]
  exact ⟨fun h => ⟨h.2, fun b => h.1 (Finset.Subset.antisymm h.2 b)⟩,
    fun h => ⟨fun e => h.2 (by rw [e]), h.1⟩⟩

def signAt (E S : Site) : ℝ := -((-1 : ℝ)^(E.card - S.card))

def amplitude (E : Site) : ℝ := 2 + ((E.card : ℝ) - 2) * 2^(E.card - 1)

def background (E Y : Site) : ℝ :=
  amplitude E * (amplitude E + 1) * ((proper Y).card : ℝ)

def witness (E Y : Site) (f : Fn) : ℝ :=
  ∑ S ∈ proper E, ((1 + amplitude E * signAt E S) * f (S ∪ Y)
    + background E Y * ∑ U ∈ proper Y, f (S ∪ U))

theorem amplitude_pos {E : Site} (hk : 3 ≤ E.card) : 0 < amplitude E := by
  have h : (2 : ℝ) ≤ E.card := by exact_mod_cast (show 2 ≤ E.card by omega)
  unfold amplitude
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr h) (by positivity))

end
end EdgeTransfer
