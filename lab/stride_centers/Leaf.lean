import Init

/-! Finite counting in a single leaf of a membership decision tree.

Let m = k - s be the number of freely deletable sites of a k-set when
s positives have already been fixed. Let u be the padded number of
unused sites, typically R - k. Each row consists of a count d of legal
additions and a list of extension counts at its m immediate predecessors.
The input hypotheses describe incidences and a local blocking bound.
-/

namespace Leaf

abbrev Row := Nat × List Nat

def squares (g : List Nat) := (g.map (fun x => x*x)).sum

def additions (rows : List Row) := (rows.map Prod.fst).sum

def blocks (u : Nat) (rows : List Row) :=
  (rows.map (fun r => u - r.1)).sum

private theorem twiceProduct (x y : Nat) : 2*x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ 2*x*(x+d) + d*d := Nat.le_add_right _ _
      _ = _ := by grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ 2*(y+d)*y + d*d := Nat.le_add_right _ _
      _ = _ := by grind

private theorem sumPairs (x : Nat) (g : List Nat) :
    2*x*g.sum ≤ g.length*(x*x) + squares g := by
  induction g with
  | nil => simp [squares]
  | cons y g ih =>
    calc
      _ = 2*x*y + 2*x*g.sum := by rw [List.sum_cons, Nat.mul_add]
      _ ≤ (x*x+y*y) + (g.length*(x*x) + squares g) :=
        Nat.add_le_add (twiceProduct x y) ih
      _ = _ := by
        simp only [List.length_cons, Nat.succ_mul, squares, List.map_cons, List.sum_cons]
        omega

private theorem cross (f g : List Nat) :
    2*f.sum*g.sum ≤ g.length*squares f + f.length*squares g := by
  induction f with
  | nil => simp [squares]
  | cons x f ih =>
    calc
      _ = 2*x*g.sum + 2*f.sum*g.sum := by
        rw [List.sum_cons, Nat.mul_add, Nat.add_mul]
      _ ≤ (g.length*(x*x) + squares g) +
          (g.length*squares f + f.length*squares g) :=
        Nat.add_le_add (sumPairs x g) ih
      _ = _ := by
        simp only [List.length_cons, Nat.succ_mul, squares, List.map_cons, List.sum_cons,
          Nat.mul_add]
        omega

/-- Integer Cauchy inequality, including the empty list. -/
theorem cauchy (g : List Nat) : g.sum*g.sum ≤ g.length*squares g := by
  have h := cross g g
  rw [Nat.mul_assoc] at h
  omega

private theorem permSum {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem copies (a n : Nat) :
    (List.replicate n a).sum = n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem repeated (g : List Nat) :
    (g.flatMap (fun a => List.replicate a a)).length = g.sum ∧
    (g.flatMap (fun a => List.replicate a a)).sum = squares g := by
  induction g with
  | nil => simp [squares]
  | cons a g ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, List.sum_append,
      copies, ih.1, ih.2, List.sum_cons]
    exact ⟨rfl, by simp [squares]⟩

/-- Every k-set has m predecessors. Each already blocked site can reappear
after at most h-1 of these deletions. -/
def Local (m h u : Nat) (r : Row) : Prop :=
  r.1 ≤ u ∧ r.2.length = m ∧
  r.2.sum ≤ m*(r.1+1) + (h-1)*(u-r.1)

private theorem sumRows (m h u : Nat) (rows : List Row)
    (step : ∀ r ∈ rows, Local m h u r) :
    (rows.flatMap Prod.snd).length = m*rows.length ∧
    (rows.flatMap Prod.snd).sum ≤
      m*(additions rows+rows.length) + (h-1)*blocks u rows := by
  induction rows with
  | nil => simp [additions, blocks]
  | cons r rows ih =>
    have head := step r (by simp)
    obtain ⟨len, total⟩ := ih (fun x hx => step x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.length_append, head.2.1, len, List.length_cons,
      Nat.mul_succ, List.sum_append]
    refine ⟨Nat.add_comm _ _, Nat.le_trans (Nat.add_le_add head.2.2 total) ?_⟩
    simp only [additions, blocks, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_succ]
    omega

/-- A predecessor with `a` legal additions appears `a` times when all
predecessor lists are concatenated. The permutation records precisely
this incidence condition, independent of the order of enumeration. -/
theorem bound (m h u : Nat) (g : List Nat) (rows : List Row)
    (incidence : (rows.flatMap Prod.snd).Perm
      (g.flatMap (fun a => List.replicate a a)))
    (step : ∀ r ∈ rows, Local m h u r) :
    m^2 * rows.length^2 ≤ g.length *
      (m*(additions rows+rows.length) + (h-1)*blocks u rows) := by
  obtain ⟨len, upper⟩ := sumRows m h u rows step
  have hsum : m * rows.length = g.sum :=
    len.symm.trans (incidence.length_eq.trans (repeated g).1)
  have hsq : (rows.flatMap Prod.snd).sum = squares g :=
    (permSum incidence).trans (repeated g).2
  rw [hsq] at upper
  calc
    _ = (m*rows.length)*(m*rows.length) := by grind
    _ = g.sum*g.sum := by rw [hsum]
    _ ≤ g.length*squares g := cauchy g
    _ ≤ _ := Nat.mul_le_mul_left _ upper

#print axioms cauchy
#print axioms bound
end Leaf
