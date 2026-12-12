-- SPDX-License-Identifier: Apache-2.0
-- Lean 4.35.0. Abstract projection rule only, with no imported search data.
import Std

namespace ThreeFibre

abbrev Label := Fin 3
variable {H : Type} [Add H]

/-- At each occupied center, later or simultaneous endpoints with that
midpoint must coincide. An ordinary sequential peeling order has this property. -/
def Valid (S : Label → H → Prop) (r : Label → H → Nat) : Prop :=
  ∀ (i j k : Label) (x y z : H), S i x → S j y → S k z →
    r i x ≤ r j y → r i x ≤ r k z → j + k = i + i →
    y + z = x + x → j = k ∧ y = z

def Initial (S : Label → H → Prop) : H → Prop :=
  fun a => ¬ (S 1 a ∧ S 2 a)

def Gap (b c : H → Prop) (a : H) : Prop :=
  ∀ y z, b y → c z → y + z ≠ a + a

def Update (u b c : H → Prop) (x : H) : H → Prop :=
  fun a => u a ∧ (Gap b c a ∨ ∀ z, c z → a + z ≠ x + x)

def Remaining (S : Label → H → Prop) (r : Label → H → Nat)
    (i : Label) (t : Nat) (b : H → Prop) : Prop :=
  ∀ y, b y → S i y ∧ t ≤ r i y

def Opposite (i j : Label) : Prop :=
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

variable {S : Label → H → Prop} {r : Label → H → Nat}

theorem initial_preserves (h : Valid S r) (a : H) (ha : S 0 a) : Initial S a := by
  rintro ⟨hb, hc⟩
  by_cases h₀ : r 0 a ≤ r 1 a ∧ r 0 a ≤ r 2 a
  · exact (by decide : (1 : Label) ≠ 2)
      (h 0 1 2 a a a ha hb hc h₀.1 h₀.2 (by decide) rfl).1
  by_cases h₁ : r 1 a ≤ r 0 a ∧ r 1 a ≤ r 2 a
  · exact (by decide : (0 : Label) ≠ 2)
      (h 1 0 2 a a a hb ha hc h₁.1 h₁.2 (by decide) rfl).1
  exact (by decide : (0 : Label) ≠ 1)
    (h 2 0 1 a a a hc ha hb (by omega) (by omega) (by decide) rfl).1

theorem internally_free (h : Valid S r) {i : Label} {x : H} {b : H → Prop}
    (hx : S i x) (hb : Remaining S r i (r i x) b) :
    ∀ y z, b y → b z → y + z = x + x → y = z := by
  intro y z hy hz he
  exact (h i i i x y z hx (hb y hy).1 (hb z hz).1 (hb y hy).2 (hb z hz).2 rfl he).2

/-- The two cases say that the site was peeled earlier, or is still present.
In either case the update retains it in the pool for the original layer. -/
theorem update_preserves (h : Valid S r) {i j : Label} {x a : H} {u b c : H → Prop}
    (hij : Opposite i j) (hx : S i x) (hb : Remaining S r i (r i x) b)
    (hc : Remaining S r j (r i x) c) (ha : S 0 a) (hu : u a) : Update u b c x a := by
  have labels : i ≠ j ∧ 0 ≠ j ∧ i + j = (0 : Label) + 0 ∧ 0 + j = i + i := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨hu, ?_⟩
  by_cases he : r 0 a < r i x
  · left
    intro y z hy hz eq
    exact labels.1 (h 0 i j a y z ha (hb y hy).1 (hc z hz).1
      (Nat.le_trans (Nat.le_of_lt he) (hb y hy).2)
      (Nat.le_trans (Nat.le_of_lt he) (hc z hz).2) labels.2.2.1 eq).1
  · right
    intro z hz eq
    exact labels.2.1 (h i 0 j x a z hx ha (hc z hz).1
      (Nat.le_of_not_gt he) (hc z hz).2 labels.2.2.2 eq).1

/-- Allows arbitrary sequences of updates compatible with the deletion ranks.
Actual projected prefixes use exactly the occupied sites still present. -/
inductive Pool (S : Label → H → Prop) (r : Label → H → Nat) : (H → Prop) → Prop
  | start : Pool S r (Initial S)
  | step {u b c : H → Prop} {i j : Label} {x : H} :
      Pool S r u → Opposite i j → S i x →
      Remaining S r i (r i x) b → Remaining S r j (r i x) c → Pool S r (Update u b c x)

theorem pool_preserves (h : Valid S r) {u : H → Prop} (hp : Pool S r u) :
    ∀ a, S 0 a → u a := by
  induction hp with
  | start => exact initial_preserves h
  | step _ hij hx hb hc ih =>
    exact fun a ha => update_preserves h hij hx hb hc ha (ih a ha)

end ThreeFibre

#print axioms ThreeFibre.initial_preserves
#print axioms ThreeFibre.internally_free
#print axioms ThreeFibre.update_preserves
#print axioms ThreeFibre.pool_preserves
