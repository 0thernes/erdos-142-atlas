import FiveTerm

/-! A cap on the *number* occupied in each cyclic coset can miss a progression.
We use distinct terms and the same right products as HeisenbergFive.Free. -/
namespace CosetCounterexample
open HeisenbergFive

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Sites of an additive cyclic progression. A mask's bit i denotes residue i. -/
def cyclicWord (k n a d : Nat) := (List.range k).map (fun j => (a+j*d)%n)

def cyclicEdges (k n : Nat) : List (List Nat) :=
  ((List.range n).flatMap (fun a => (List.range n).map (cyclicWord k n a))).filter
    (fun w => decide w.Nodup)

def cyclicFree (k n mask : Nat) : Bool :=
  (cyclicEdges k n).all (fun w => !(w.all mask.testBit))

def weight (n mask : Nat) := (List.range n).countP mask.testBit

/-- Enumeration of the 2^n masks of n residues, using all distinct-term steps. -/
def capacity (k n : Nat) : Nat :=
  (((List.range (2^n)).filter (cyclicFree k n)).map (weight n)).foldl max 0

theorem cyclic_capacities :
    capacity 3 7 = 3 ∧ capacity 3 1 = 1 ∧ capacity 5 1 = 1 ∧
    capacity 5 2 = 2 ∧ capacity 5 4 = 4 ∧ capacity 5 8 = 6 := by decide

/-- In ℤ/7 all nonzero directions traverse the whole group. Zero gives a singleton. -/
def orbit7 (a d : Fin 7) : List Nat :=
  (cyclicWord 7 7 a.val d.val).eraseDups

theorem all_seven_cosets (a d : Fin 7) :
    (orbit7 a d).countP (7 : Nat).testBit ≤ capacity 3 (orbit7 a d).length ∧
    (orbit7 a d).countP (11 : Nat).testBit ≤ capacity 3 (orbit7 a d).length := by
  have cert : ∀ x y : Fin 7, (orbit7 x y).length = (if y = 0 then 1 else 7) ∧
      (orbit7 x y).countP (7 : Nat).testBit ≤ (if y = 0 then 1 else 3) ∧
      (orbit7 x y).countP (11 : Nat).testBit ≤ (if y = 0 then 1 else 3) := by decide
  obtain ⟨len, ha, hb⟩ := cert a d
  rw [len]
  by_cases h : d = 0
  · simpa [h, cyclic_capacities.2.1] using And.intro ha hb
  · simpa [h, cyclic_capacities.1] using And.intro ha hb

theorem seven_bad_and_good :
    weight 7 7 = 3 ∧ weight 7 11 = 3 ∧
    cyclicFree 3 7 7 = false ∧ cyclicFree 3 7 11 = true := by decide

/-- Least positive period of g. In this 64-site group all orders divide eight. -/
def order (g : Site) : Nat :=
  if g = site 0 0 0 then 1 else
  if iter 1 (site 0 0 0) g 2 = site 0 0 0 then 2 else
  if iter 1 (site 0 0 0) g 4 = site 0 0 0 then 4 else 8

theorem exact_order : ∀ g : Site,
    0 < order g ∧ iter 1 (site 0 0 0) g (order g) = site 0 0 0 ∧
    ∀ t : Fin 8, 0 < t.val → t.val < order g → iter 1 (site 0 0 0) g t.val ≠ site 0 0 0 := by
  decide

def coset (a g : Site) : List Site := (List.range (order g)).map (iter 1 a g)

def bad : List Site := word 1 (site 0 0 0) inc

def overlap (a g : Site) := bad.filter (coset a g).contains

theorem bad_has_five : bad.Nodup ∧ bad.length = 5 := by decide

theorem bad_contains_progression : ¬ Free 1 bad.contains := by
  intro free
  have no := free (site 0 0 0) inc bad_has_five.1
  have yes : (word 1 (site 0 0 0) inc).all bad.contains = true := by decide
  simp [yes] at no

theorem passes_every_coset (a g : Site) :
    (overlap a g).length ≤ capacity 5 (order g) := by
  have five := List.length_filter_le (coset a g).contains bad
  have distinct : (overlap a g).Nodup :=
    List.Nodup.sublist List.filter_sublist bad_has_five.1
  have sub : overlap a g ⊆ coset a g := by
    intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have bound := distinct.length_le_of_subset sub
  have small : (overlap a g).length ≤ order g := by simpa [coset] using bound
  change (overlap a g).length ≤ bad.length at five
  rw [bad_has_five.2] at five
  have orders : ∀ h : Site, order h = 1 ∨ order h = 2 ∨ order h = 4 ∨ order h = 8 := by decide
  obtain ⟨_, _, c1, c2, c4, c8⟩ := cyclic_capacities
  rcases orders g with h | h | h | h
  · simpa [h,c1] using small
  · simpa [h,c2] using small
  · simpa [h,c4] using small
  · rw [h,c8]; omega

theorem heisenberg_counterexample :
    (∀ a g : Site, (overlap a g).length ≤ capacity 5 (order g)) ∧
      ¬ Free 1 bad.contains := ⟨passes_every_coset, bad_contains_progression⟩

def badFour : List Site := bad.take 4

def freeFour (A : Site → Bool) :=
  ∀ a g : Site, ((word 1 a g).take 4).Nodup → ((word 1 a g).take 4).all A = false

theorem four_capacities :
    capacity 4 1 = 1 ∧ capacity 4 2 = 2 ∧ capacity 4 4 = 3 ∧ capacity 4 8 = 5 := by decide

theorem order_four_cosets : ∀ a g : Site, order g = 4 →
    (badFour.filter (coset a g).contains).length ≤ 3 := by decide

theorem heisenberg_four_counterexample :
    (∀ a g : Site, (badFour.filter (coset a g).contains).length ≤ capacity 4 (order g)) ∧
      ¬ freeFour badFour.contains := by
  constructor
  · intro a g
    have hb : badFour.Nodup ∧ badFour.length = 4 := by decide
    have four := List.length_filter_le (coset a g).contains badFour
    rw [hb.2] at four
    have distinct : (badFour.filter (coset a g).contains).Nodup :=
      List.Nodup.sublist List.filter_sublist hb.1
    have sub : badFour.filter (coset a g).contains ⊆ coset a g := by
      intro x hx
      exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
    have small := distinct.length_le_of_subset sub
    simp [coset] at small
    have orders : ∀ h : Site, order h = 1 ∨ order h = 2 ∨ order h = 4 ∨ order h = 8 := by decide
    obtain ⟨c1,c2,c4,c8⟩ := four_capacities
    rcases orders g with h | h | h | h
    · simpa [h,c1,coset] using small
    · simpa [h,c2,coset] using small
    · rw [h,c4]
      exact order_four_cosets a g h
    · rw [h,c8]; omega
  · intro free
    have hd : ((word 1 (site 0 0 0) inc).take 4).Nodup := by decide
    have no := free (site 0 0 0) inc hd
    have yes : ((word 1 (site 0 0 0) inc).take 4).all badFour.contains = true := by decide
    simp [yes] at no

#print axioms cyclic_capacities
#print axioms all_seven_cosets
#print axioms seven_bad_and_good
#print axioms exact_order
#print axioms heisenberg_counterexample
#print axioms four_capacities
#print axioms order_four_cosets
#print axioms heisenberg_four_counterexample

end CosetCounterexample
