-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
Affine normal forms for the five section sizes in AG(3,5).

The inputs are the three numerical conclusions of the parallel class
argument. No sorting permutation is assumed to be affine. The map in
five_modes sends a new section label to its original label. The output
rows follow the mode order in lrat_certify_70.py.

This lemma concerns the section counts. Lifting the change of labels
to points, CNF generation and checking UNSAT proofs are separate steps.
-/

namespace AG35Placement

abbrev F := Fin 5

def row (a b c d e : Nat) (z : F) : Nat :=
  match z.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def target (mode : F) : F → Nat :=
  match mode.val with
  | 0 => row 9 9 9 9 18     -- p9_18
  | 1 => row 9 9 10 9 17    -- p10_17
  | 2 => row 9 9 11 9 16    -- p11_16
  | 3 => row 9 9 10 10 16   -- two9_a
  | _ => row 9 9 10 16 10   -- two9_b

def aff (a b z : F) : F := a + b * z

def total (n : F → Nat) := n 0 + n 1 + n 2 + n 3 + n 4

private theorem labels : ∀ z : F, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
  decide +kernel

theorem bijective : ∀ a b : F, b ≠ 0 →
    (∀ x y, aff a b x = aff a b y → x = y) ∧ (∀ y, ∃ x, aff a b x = y) := by
  decide +kernel

private theorem translate_sum (n : F → Nat) (m : F) :
    total (fun z => (n (m + 1 + z))) = total n := by
  rcases labels m with rfl | rfl | rfl | rfl | rfl
  · change n 1 + n 2 + n 3 + n 4 + n 0 = total n
    unfold total
    omega
  · change n 2 + n 3 + n 4 + n 0 + n 1 = total n
    unfold total
    omega
  · change n 3 + n 4 + n 0 + n 1 + n 2 = total n
    unfold total
    omega
  · change n 4 + n 0 + n 1 + n 2 + n 3 = total n
    unfold total
    omega
  · rfl

-- Put the largest section at label 4. The four excesses total at most two.
-- Of the 81 bounded tuples, only 15 satisfy the guard.
set_option maxHeartbeats 4000000 in
private theorem small_table : ∀ w x y z : Fin 3,
    w.val + x.val + y.val + z.val ≤ 2 →
    ∃ a b mode : F, b ≠ 0 ∧ ∀ i : F,
      row (9 + w.val) (9 + x.val) (9 + y.val) (9 + z.val)
          (18 - (w.val + x.val + y.val + z.val)) (aff a b i) = target mode i := by
  decide +kernel

private theorem fixed_large (n : F → Nat) (lo : ∀ z, 9 ≤ n z)
    (sum : total n = 54) (hi : 16 ≤ n 4) :
    ∃ a b mode : F, b ≠ 0 ∧ ∀ i, n (aff a b i) = target mode i := by
  unfold total at sum
  have h0 := lo 0
  have h1 := lo 1
  have h2 := lo 2
  have h3 := lo 3
  let w : Fin 3 := ⟨n 0 - 9, by omega⟩
  let x : Fin 3 := ⟨n 1 - 9, by omega⟩
  let y : Fin 3 := ⟨n 2 - 9, by omega⟩
  let z : Fin 3 := ⟨n 3 - 9, by omega⟩
  have eqn : ∀ i : F, n i = row (9 + w.val) (9 + x.val) (9 + y.val) (9 + z.val)
      (18 - (w.val + x.val + y.val + z.val)) i := by
    intro i
    rcases labels i with rfl | rfl | rfl | rfl | rfl
    · change n 0 = 9 + (n 0 - 9)
      omega
    · change n 1 = 9 + (n 1 - 9)
      omega
    · change n 2 = 9 + (n 2 - 9)
      omega
    · change n 3 = 9 + (n 3 - 9)
      omega
    · change n 4 = 18 - (n 0 - 9 + (n 1 - 9) + (n 2 - 9) + (n 3 - 9))
      omega
  obtain ⟨a,b,mode,hb,h⟩ := small_table w x y z (by dsimp [w,x,y,z]; omega)
  exact ⟨a,b,mode,hb,fun i => (eqn _).trans (h i)⟩

theorem five_modes (n : F → Nat) (lo : ∀ z, 9 ≤ n z)
    (sum : total n = 54) (large : ∃ m, 16 ≤ n m) :
    ∃ a b mode : F, b ≠ 0 ∧ ∀ i, n (aff a b i) = target mode i := by
  obtain ⟨m,hm⟩ := large
  have cyclic : ∀ t : F, t + 1 + 4 = t := by decide +kernel
  have assoc : ∀ t a b i : F, t + aff a b i = aff (t + a) b i := by decide +kernel
  obtain ⟨a,b,mode,hb,h⟩ := fixed_large (fun z => n (m + 1 + z)) (fun _ => lo _)
    ((translate_sum n m).trans sum) (by rw [cyclic]; exact hm)
  refine ⟨m + 1 + a,b,mode,hb,?_⟩
  intro i
  rw [← assoc]
  exact h i

/- Distinct rows remain distinct up to affine relabeling. -/
set_option maxHeartbeats 4000000 in
theorem inequivalent : ∀ a b u v : F, b ≠ 0 →
    (∀ i, target u (aff a b i) = target v i) → u = v := by
  decide +kernel

#print axioms bijective
#print axioms five_modes
#print axioms inequivalent

end AG35Placement
