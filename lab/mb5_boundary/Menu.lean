-- SPDX-License-Identifier: Apache-2.0
import BreakerFirst

/-!
A set of possible second moves for Breaker after the center opening on 31.
As in BreakerFirst, the coordinates in the definitions are zero-based.
-/
namespace BreakerFirst

def Refutes (x y : Nat) : Prop :=
  Free 31 (single x) (single 15) y ∧
  ¬Win 31 (single x) (add (single 15) y) allMoves

def Menu (S : Cells) : Prop :=
  ∀ x, x < 31 → x ≠ 15 → ∃ y, S y ∧ Refutes x y

/-- A precommitted legal response set requires at least two distinct cells. -/
theorem twoNecessary {S : Cells} (h : Menu S) :
    ∃ i j, S i ∧ S j ∧ i ≠ j := by
  obtain ⟨i,si,fi,_⟩ := h 0 (by decide) (by decide)
  obtain ⟨j,sj,fj,_⟩ := h i fi.1 fi.2.2
  exact ⟨i,j,si,sj,Ne.symm fj.2.1⟩

theorem reflectRefutes {x y : Nat} (hx : x < 31) (w : Refutes x y) :
    Refutes (flip 31 x) (flip 31 y) := by
  rcases w with ⟨⟨hy,ne,nc⟩,loss⟩
  change y ≠ x at ne
  change y ≠ 15 at nc
  refine ⟨?_,?_⟩
  · unfold Free single flip
    omega
  · intro hw
    apply loss
    refine transfer (flipEmb 31) hw ?_ ?_ (fun _ _ h => h)
    · intro i hi
      unfold single flip
      omega
    · intro i hi
      unfold add single flip
      omega

def adjacentCells : Cells := fun i => i = 14 ∨ i = 16

/-- One-based {13,15,17}. Only 7 and 25 need the nonadjacent reply 13. -/
def three (y : Nat) : Prop := y = 12 ∨ y = 14 ∨ y = 16

def replyLeft (x : Nat) : Nat := if x = 6 then 12 else if x < 13 then 14 else 16

theorem threeMenu (h : ∀ x, x < 15 → Refutes x (replyLeft x))
    (extra : Refutes 6 18) : Menu three := by
  intro x hx ne
  by_cases lt : x < 15
  · refine ⟨_,?_,h x lt⟩
    unfold three replyLeft
    split <;> first | omega | (split <;> omega)
  by_cases except : x = 24
  · subst x
    exact ⟨12,Or.inl rfl,reflectRefutes (by decide) extra⟩
  have r := reflectRefutes (by unfold flip; omega)
    (h (flip 31 x) (by unfold flip; omega))
  rw [show flip 31 (flip 31 x) = x by unfold flip; omega] at r
  refine ⟨_,?_,r⟩
  unfold three replyLeft flip
  split <;> first | omega | (split <;> omega)

/-- Two Maker continuation strategies rule out the adjacent-only defense. -/
theorem failsAdjacent
    (left : Win 31 (single 6) (add (single 15) 14) allMoves)
    (right : Win 31 (single 6) (add (single 15) 16) allMoves) :
    ¬ Menu adjacentCells := by
  intro h
  obtain ⟨y,hy,_,loss⟩ := h 6 (by decide) (by decide)
  rcases hy with rfl | rfl
  · exact loss left
  · exact loss right

private theorem noSingleHit (x : Nat) : ¬Hit 31 (add empty x) := by
  rintro ⟨a,d,hd,_,ha,hb,_⟩
  simp only [add, empty, false_or] at ha hb
  omega

theorem menuRefutes {S : Cells} (menu : Menu S) (x : Nat) (hx : x < 15) :
    ¬Reply 31 15 x := by
  obtain ⟨y,_,free,loss⟩ := menu x (by omega) (by omega)
  have eq : add empty x = single x := by
    funext i
    simp [add,empty,single]
  intro w
  cases w with
  | won hit =>
    obtain ⟨_,_,_,_,impossible,_⟩ := hit
    exact impossible
  | @finish _ _ _ i _ _ hit => exact noSingleHit i hit
  | @step _ _ _ i ok _ _ responses =>
    change i = x at ok
    subst i
    rw [eq] at responses
    exact loss (responses y free)

theorem menuBoundary {S : Cells} (menu : Menu S)
    (upper : ∀ b, b < 16 → Opening 32 b) : Threshold 32 :=
  boundary32 (menuRefutes menu) upper

/-- The obstruction uses only 31 Maker continuation strategies.
The hypotheses use one representative from each required mirror pair. -/
def Counter (x y : Nat) := Win 31 (single x) (add (single 15) y) allMoves

theorem threeNecessary {S : Cells} (h : Menu S)
    (nine : ∀ y, y < 31 → y ≠ 8 → y ≠ 15 → y ≠ 10 → y ≠ 14 → Counter 8 y)
    (seven : ∀ y, y = 14 ∨ y = 16 ∨ y = 20 → Counter 6 y)
    (eleven : Counter 10 20) :
    ∃ a b c, S a ∧ S b ∧ S c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have restrict9 : ∀ y, Refutes 8 y → y = 10 ∨ y = 14 := by
    rintro y ⟨⟨hy,hm,hb⟩,loss⟩
    by_cases a : y = 10
    · exact Or.inl a
    by_cases b : y = 14
    · exact Or.inr b
    exact False.elim (loss (nine y hy hm hb a b))
  have restrict7 : ∀ y, Refutes 6 y → ¬(y = 14 ∨ y = 16 ∨ y = 20) := by
    intro y ref forbidden
    exact ref.2 (seven y forbidden)
  obtain ⟨a,sa,ra⟩ := h 8 (by decide) (by decide)
  obtain ⟨b,sb,rb⟩ := h 22 (by decide) (by decide)
  have ha := restrict9 a ra
  have hb : b = 20 ∨ b = 16 := by
    have k := restrict9 _ (reflectRefutes (by decide) rb)
    unfold flip at k
    omega
  have ne : a ≠ b := by omega
  by_cases other : ∃ c, S c ∧ c ≠ a ∧ c ≠ b
  · obtain ⟨c,sc,ca,cb⟩ := other
    exact ⟨a,b,c,sa,sb,sc,ne,Ne.symm ca,Ne.symm cb⟩
  have only : ∀ i, S i → i = a ∨ i = b := by
    intro i si
    by_cases ei : i = a
    · exact Or.inl ei
    by_cases ej : i = b
    · exact Or.inr ej
    exact False.elim (other ⟨i,si,ei,ej⟩)
  obtain ⟨u,su,ru⟩ := h 6 (by decide) (by decide)
  have ua := only u su
  have hu := restrict7 u ru
  have ea : a = 10 := by omega
  obtain ⟨v,sv,rv⟩ := h 24 (by decide) (by decide)
  have va := only v sv
  have hv := restrict7 _ (reflectRefutes (by decide) rv)
  unfold flip at hv
  have eb : b = 20 := by omega
  obtain ⟨w,sw,fw,lw⟩ := h 10 (by decide) (by decide)
  have wa := only w sw
  have nw : w ≠ 10 := fw.2.1
  have ew : w = 20 := by omega
  subst w
  exact False.elim (lw eleven)

#print axioms threeNecessary

#print axioms twoNecessary
#print axioms threeMenu
#print axioms failsAdjacent
#print axioms menuBoundary
end BreakerFirst
