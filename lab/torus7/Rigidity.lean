-- SPDX-License-Identifier: Apache-2.0
import Quotient

/-!
Equality in the nine-fibre counting inequality. All assumptions concern
the nine sizes. No hypothesis about geometric feasibility is implicit.
-/

namespace R7

private def reflectAt (a x : Label) : Label := -a - x

private theorem through : ∀ a x, x ≠ a → OnLine a x (reflectAt a x) := by
  unfold OnLine
  decide

/-- Equality forces the sum of every opposite pair at a full label to be
exactly 36. The bound is summed over all eight off-centre labels twice by
counting both orientations of each pair. -/
private theorem reflected_sum (n : Label → ℕ) (cap : ∀ x, n x ≤ 19)
    (exclusion : ∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≤ 17)
    (total : (∑ x, n x) = 163) (a : Label) (ha : n a = 19) (x : Label) (hx : x ≠ a) :
    n x + n (reflectAt a x) = 36 := by
  have inv : ∀ i j, reflectAt i (reflectAt i j) = j := by decide
  have fixed : ∀ i, reflectAt i i = i := by decide
  have rev : ∀ i j, j ≠ i → OnLine i (reflectAt i j) j := by
    unfold OnLine
    decide
  let e : Label ≃ Label := ⟨reflectAt a, reflectAt a, inv a, inv a⟩
  have bound (y : Label) : n y + n (e y) ≤ 36 + (if y = a then 2 else 0) := by
    change n y + n (reflectAt a y) ≤ _
    by_cases h : y = a
    · subst y
      rw [fixed, ha, ite_eq_left rfl]
    · rw [ite_eq_right h]
      have hy := cap y
      have hz := cap (reflectAt a y)
      have hi := exclusion a y (reflectAt a y) (through a y h) ha
      have hj := exclusion a (reflectAt a y) y (rev a y h) ha
      omega
  have tight : (∑ y, (n y + n (e y))) = ∑ y : Label, (36 + if y = a then 2 else 0 : ℕ) := by
    rw [Finset.sum_add_distrib, e.sum_comp, total, Finset.sum_add_distrib]
    simp [Label]
  have eq := (Finset.sum_eq_sum_iff_of_le (fun y _ => bound y)).mp tight x (Finset.mem_univ x)
  rw [ite_eq_right hx, Nat.add_zero] at eq
  exact eq

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
/-- Off the line joining two full centres, the two opposite compositions
of their reflections move x to the other two points on a parallel line. -/
private theorem geometry : ∀ a b x : Label, b ≠ a → x ≠ a → x ≠ b → x ≠ reflectAt a b →
    reflectAt a x ≠ b ∧ reflectAt b x ≠ a ∧
    OnLine x (reflectAt b (reflectAt a x)) (reflectAt a (reflectAt b x)) := by
  unfold OnLine
  decide +kernel

private theorem outside_pair : ∀ a b : Label, ∃ x : Label,
    x ≠ a ∧ x ≠ b ∧ x ≠ reflectAt a b ∧
    reflectAt a x ≠ a ∧ reflectAt a x ≠ b ∧ reflectAt a x ≠ reflectAt a b := by
  decide +kernel

/-- There is one full point and eight eighteens, or two full points,
a seventeen completing their line, and six eighteens. -/
theorem profile163 (n : Label → ℕ) (cap : ∀ x, n x ≤ 19)
    (exclusion : ∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≤ 17)
    (total : (∑ x, n x) = 163) :
    ∃ a, n a = 19 ∧
      ((∀ x, x ≠ a → n x = 18) ∨
       ∃ b d, OnLine a b d ∧ n b = 19 ∧ n d = 17 ∧
         ∀ x, x ≠ a → x ≠ b → x ≠ d → n x = 18) := by
  have full : ∃ a, n a = 19 := by
    by_contra h
    have small (x : Label) : n x ≤ 18 := by
      have h1 := cap x
      have h2 : n x ≠ 19 := fun he => h ⟨x,he⟩
      omega
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun x _ => small x)
    have low : (∑ x, n x) ≤ 162 := by simpa [Label] using hi
    omega
  obtain ⟨a, ha⟩ := full
  refine ⟨a, ha, ?_⟩
  have pair := reflected_sum n cap exclusion total
  by_cases another : ∃ b, b ≠ a ∧ n b = 19
  · obtain ⟨b, hb, hb'⟩ := another
    have hd : n (reflectAt a b) = 17 := by
      have h := pair a ha b hb
      omega
    refine Or.inr ⟨b, reflectAt a b, through a b hb, hb', hd, ?_⟩
    have small (x : Label) (xa : x ≠ a) (xb : x ≠ b) : n x ≤ 18 := by
      by_cases xd : x = reflectAt a b
      · rw [xd, hd]
        decide
      obtain ⟨ra, rb, line⟩ := geometry a b x hb xa xb xd
      have h1 := pair a ha x xa
      have h2 := pair b hb' x xb
      have h3 := pair b hb' (reflectAt a x) ra
      have h4 := pair a ha (reflectAt b x) rb
      have high := cap x
      have step := exclusion _ _ _ line
      omega
    intro x xa xb xd
    have h1 := small x xa xb
    have h2 := small (reflectAt a x) (through a x xa).2.2.1.symm
      (geometry a b x hb xa xb xd).1
    have h3 := pair a ha x xa
    omega
  · left
    have small (x : Label) (xa : x ≠ a) : n x ≤ 18 := by
      have h := cap x
      have hn : n x ≠ 19 := fun hx => another ⟨x, xa, hx⟩
      omega
    intro x xa
    have h1 := small x xa
    have h2 := small (reflectAt a x) (through a x xa).2.2.1.symm
    have h3 := pair a ha x xa
    omega

/-- In either equality profile there is a line with the ordered weights
nineteen, eighteen and eighteen. -/
theorem line163 (n : Label → ℕ) (cap : ∀ x, n x ≤ 19)
    (exclusion : ∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≤ 17)
    (total : (∑ x, n x) = 163) :
    ∃ a x y, OnLine a x y ∧ n a = 19 ∧ n x = 18 ∧ n y = 18 := by
  obtain ⟨a, ha, h⟩ := profile163 n cap exclusion total
  rcases h with singles | ⟨b,d,line,_,_,rest⟩
  · obtain ⟨x, xa, _, _, ya, _⟩ := outside_pair a a
    exact ⟨a, x, reflectAt a x, through a x xa, ha, singles x xa, singles _ ya⟩
  · have third : ∀ i j k : Label, OnLine i j k → k = reflectAt i j := by
      unfold OnLine
      decide +kernel
    have hd := third a b d line
    subst d
    obtain ⟨x, xa, xb, xd, ya, yb, yd⟩ := outside_pair a b
    exact ⟨a, x, reflectAt a x, through a x xa, ha, rest x xa xb xd, rest _ ya yb yd⟩

/-- A further geometric obstruction of the displayed type would suffice
for a strict improvement of the counting bound. -/
theorem fibre162 (n : Label → ℕ) (cap : ∀ x, n x ≤ 19)
    (exclusion : ∀ x y z, OnLine x y z → n x = 19 → n y = 19 → n z ≤ 17)
    (extra : ∀ x y z, OnLine x y z → n x = 19 → n y = 18 → n z ≠ 18) :
    (∑ x, n x) ≤ 162 := by
  have h := fibre163 n cap exclusion
  by_contra hn
  obtain ⟨a, x, y, line, ha, hx, hy⟩ := line163 n cap exclusion (by omega)
  exact extra a x y line ha hx hy

end R7

#print axioms R7.profile163
#print axioms R7.line163
#print axioms R7.fibre162
