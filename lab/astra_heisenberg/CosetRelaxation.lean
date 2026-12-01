import Std

/-! On a cyclic line of five sites, a cap of three occupied sites is equivalent to
avoiding every consecutive four, and a cap of four is equivalent to avoiding all five.
The result applies to any family of such lines. -/
namespace CosetRelaxation

abbrev Residue := Fin 5

/-- Occupancy of a complete turn, counted by distinct cyclic indices. -/
def size (B : Residue → Bool) := (List.finRange 5).countP B

/-- A cyclic window of length k. Its start can be any residue, including near the wrap. -/
def hasWindow (B : Residue → Bool) (k : Nat) : Prop :=
  ∃ s : Residue, ∀ j : Fin k, B (s + Fin.ofNat 5 j.val) = true

private def bits (a b c d e : Bool) (i : Residue) :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private theorem allFiveBits : ∀ a b c d e : Bool,
    let B := bits a b c d e
    (size B ≤ 3 ↔ ¬hasWindow B 4) ∧ (size B ≤ 4 ↔ ¬hasWindow B 5) := by
  unfold hasWindow
  decide

theorem five_cycle (B : Residue → Bool) :
    (size B ≤ 3 ↔ ¬hasWindow B 4) ∧ (size B ≤ 4 ↔ ¬hasWindow B 5) := by
  have eta : bits (B 0) (B 1) (B 2) (B 3) (B 4) = B := by
    funext i
    obtain ⟨i,hi⟩ := i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | i+5 => omega
  simpa only [eta] using allFiveBits (B 0) (B 1) (B 2) (B 3) (B 4)

/-- Every row in any family of parametrized cycles. For a geometric line its five
    parameters label distinct sites. Repetitions of *rows* do not affect the theorem. -/
theorem family_of_five_cycles {I X : Type} (line : I → Residue → X) (A : X → Bool) :
    ((∀ i, size (A ∘ line i) ≤ 3) ↔ (∀ i, ¬hasWindow (A ∘ line i) 4)) ∧
    ((∀ i, size (A ∘ line i) ≤ 4) ↔ (∀ i, ¬hasWindow (A ∘ line i) 5)) :=
  ⟨⟨fun h i => (five_cycle _).1.mp (h i), fun h i => (five_cycle _).1.mpr (h i)⟩,
   ⟨fun h i => (five_cycle _).2.mp (h i), fun h i => (five_cycle _).2.mpr (h i)⟩⟩

abbrev Point := Residue × Residue × Residue

def affine (a d : Point) (t : Residue) : Point :=
  (a.1+t*d.1, a.2.1+t*d.2.1, a.2.2+t*d.2.2)

private theorem coordinate_shift : ∀ a d t j : Residue, (a+t*d)+j*d = a+(t+j)*d := by decide

private theorem affine_shift (a d : Point) (t j : Residue) :
    affine (affine a d t) d j = affine a d (t+j) := by
  simp only [affine, coordinate_shift]

/-- Nonzero directions parameterize five distinct points on an affine line. -/
theorem affine_injective (a d : Point) (hd : d ≠ (0,0,0)) {i j : Residue}
    (h : affine a d i = affine a d j) : i = j := by
  have cancel : ∀ x v r s : Residue, v ≠ 0 → x+r*v = x+s*v → r = s := by decide
  by_cases x0 : d.1 = 0
  · by_cases y0 : d.2.1 = 0
    · have z0 : d.2.2 ≠ 0 := by
        intro hz
        exact hd (by obtain ⟨x,y,z⟩ := d; simp_all)
      exact cancel _ _ _ _ z0 (congrArg (fun p : Point => p.2.2) h)
    · exact cancel _ _ _ _ y0 (congrArg (fun p : Point => p.2.1) h)
  · exact cancel _ _ _ _ x0 (congrArg (fun p : Point => p.1) h)

def affineRows (A : Point → Bool) (bound : Nat) :=
  ∀ a d : Point, d ≠ (0,0,0) → size (A ∘ affine a d) ≤ bound

/-- Quantifies over a start and one nonzero common increment in the additive group. -/
def affineFree (A : Point → Bool) (k : Nat) :=
  ∀ a d : Point, d ≠ (0,0,0) → ¬ (∀ j : Fin k, A (affine a d (Fin.ofNat 5 j.val)) = true)

private theorem affine_iff (A : Point → Bool) (k bound : Nat)
    (localLaw : ∀ B, size B ≤ bound ↔ ¬hasWindow B k) :
    affineRows A bound ↔ affineFree A k := by
  constructor
  · intro rows a d hd all
    apply (localLaw _).mp (rows a d hd)
    exact ⟨0,fun j => by simpa using all j⟩
  · intro free a d hd
    apply (localLaw _).mpr
    rintro ⟨s,all⟩
    apply free (affine a d s) d hd
    intro j
    simpa only [affine_shift, Function.comp_apply] using all j

theorem affine_four_and_five (A : Point → Bool) :
    (affineRows A 3 ↔ affineFree A 4) ∧ (affineRows A 4 ↔ affineFree A 5) :=
  ⟨affine_iff A 4 3 (fun B => (five_cycle B).1), affine_iff A 5 4 (fun B => (five_cycle B).2)⟩

#print axioms five_cycle
#print axioms family_of_five_cycles
#print axioms affine_injective
#print axioms affine_four_and_five
end CosetRelaxation
