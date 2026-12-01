import SatPrefixCounter
import ProgressionClauses

/-! The G2 sequential counter counts omitted sites on a staggered grid. Input positions
are one-based. Grid variables use prefix length and zero threshold, before DIMACS numbering. -/
namespace G2SequentialCounter

set_option autoImplicit false

inductive Lit where
  | input (p : Nat)
  | pos (p j : Nat)
  | neg (p j : Nat)
  deriving Repr, DecidableEq

def step (t b i j : Nat) : List (List Lit) :=
  let p := i + j - 1
  (if i < t then [[.neg p j, .pos (p+1) j]] else []) ++
  [if j < b then [.input (p+1), .neg p j, .pos (p+1) (j+1)]
   else [.input (p+1), .neg p j]]

def band (t b i : Nat) : List (List Lit) :=
  [.input i, .pos i 1] :: (List.range b).flatMap fun v => step t b i (v+1)

def grid (t b : Nat) : List (List Lit) :=
  (List.range t).flatMap fun u => band t b (u+1)

/-- Match the boundary order and clause order of the G2 encoder on 1 ≤ t ≤ n. -/
def clauses (n t : Nat) : List (List Lit) :=
  if t = n then (List.range n).map fun u => [.input (u+1)]
  else if t = 1 then [(List.range n).map fun u => .input (u+1)]
  else grid t (n-t)

def eval (bits : Nat → Bool) (aux : Nat → Nat → Bool) : Lit → Prop
  | .input p => bits p = true
  | .pos p j => aux p j = true
  | .neg p j => aux p j = false

def holds (bits : Nat → Bool) (aux : Nat → Nat → Bool) (c : List Lit) : Prop :=
  ∃ l ∈ c, eval bits aux l

def satisfies (bits : Nat → Bool) (aux : Nat → Nat → Bool) (cs : List (List Lit)) : Prop :=
  ∀ c ∈ cs, holds bits aux c

private theorem blocks_iff (bits : Nat → Bool) (aux : Nat → Nat → Bool) (n : Nat)
    (f : Nat → List (List Lit)) :
    satisfies bits aux ((List.range n).flatMap fun u => f (u+1)) ↔
      ∀ i, 1 ≤ i → i ≤ n → satisfies bits aux (f i) := by
  constructor
  · intro h i hi hn c hc
    apply h c
    exact List.mem_flatMap.mpr ⟨i-1, List.mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hi] using hc⟩
  · intro h c hc
    obtain ⟨u, hu, hc⟩ := List.mem_flatMap.mp hc
    exact h (u+1) (by omega) (by have := List.mem_range.mp hu; omega) c hc

private theorem sat_cons (bits : Nat → Bool) (aux : Nat → Nat → Bool) (c : List Lit)
    (cs : List (List Lit)) :
    satisfies bits aux (c::cs) ↔ holds bits aux c ∧ satisfies bits aux cs := by
  simp [satisfies]

/-- The carry and increment/overflow disjunctions emitted for a grid cell. -/
def gates (bits : Nat → Bool) (aux : Nat → Nat → Bool) (t b : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ t →
    (bits i = true ∨ aux i 1 = true) ∧
    ∀ j, 1 ≤ j → j ≤ b →
      let p := i+j-1
      (i < t → aux p j = false ∨ aux (p+1) j = true) ∧
      (bits (p+1) = true ∨ aux p j = false ∨ (j < b ∧ aux (p+1) (j+1) = true))

private theorem step_iff (bits : Nat → Bool) (aux : Nat → Nat → Bool) (t b i j : Nat) :
    satisfies bits aux (step t b i j) ↔
      let p := i+j-1
      (i < t → aux p j = false ∨ aux (p+1) j = true) ∧
      (bits (p+1) = true ∨ aux p j = false ∨ (j < b ∧ aux (p+1) (j+1) = true)) := by
  by_cases hi : i < t <;> by_cases hj : j < b <;>
    simp [step, satisfies, holds, eval, hi, hj]

theorem grid_iff_gates (bits : Nat → Bool) (aux : Nat → Nat → Bool) (t b : Nat) :
    satisfies bits aux (grid t b) ↔ gates bits aux t b := by
  unfold grid gates
  rw [blocks_iff bits aux t (band t b)]
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  rw [band, sat_cons, blocks_iff bits aux b (step t b i)]
  simp only [step_iff]
  simp [holds, eval]

abbrev ones := SatPrefixCounter.count
def zeros (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | p+1 => zeros bits p + (if bits (p+1) then 0 else 1)

private theorem partition (bits : Nat → Bool) (p : Nat) : zeros bits p + ones bits p = p := by
  induction p with
  | zero => rfl
  | succ p ih => cases h : bits (p+1) <;> simp [zeros, ones, SatPrefixCounter.count, h] at * <;> omega

private theorem zeros_mono (bits : Nat → Bool) {p n : Nat} (h : p ≤ n) :
    zeros bits p ≤ zeros bits n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [zeros]; omega
/-- Choose a cell exactly when its prefix already contains the indicated number of zeros. -/
def canonical (bits : Nat → Bool) (p j : Nat) : Bool := decide (j ≤ zeros bits p)

private theorem canonical_gates (bits : Nat → Bool) {t b : Nat}
    (budget : zeros bits (t+b) ≤ b) : gates bits (canonical bits) t b := by
  intro i hi hit
  constructor
  · by_cases h : bits i = true
    · exact Or.inl h
    · right
      have e : i-1+1 = i := by omega
      have z : zeros bits (i-1+1) = zeros bits (i-1)+1 := by simp [zeros, e, h]
      rw [e] at z
      simp only [canonical, decide_eq_true_eq]
      omega
  · intro j hj hjb
    let p := i+j-1
    change (_ → canonical bits p j = false ∨ canonical bits (p+1) j = true) ∧
      (bits (p+1) = true ∨ canonical bits p j = false ∨ (j < b ∧ canonical bits (p+1) (j+1) = true))
    have bound := zeros_mono bits (p := p+1) (n := t+b) (by dsimp [p]; omega)
    constructor
    · intro _
      by_cases h : j ≤ zeros bits p
      · right
        have m := zeros_mono bits (p := p) (n := p+1) (by omega)
        simp [canonical]; omega
      · simp [canonical, h]
    · by_cases h : bits (p+1) = true
      · exact Or.inl h
      · right
        by_cases c : j ≤ zeros bits p
        · right
          have z : zeros bits (p+1) = zeros bits p + 1 := by simp [zeros, h]
          constructor
          · omega
          · simp [canonical]; omega
        · simp [canonical, c]

/-- Every legal threshold reached inside the grid is forced, although unused cells
may admit more than one satisfying assignment. -/
private theorem forced {bits : Nat → Bool} {aux : Nat → Nat → Bool} {t b : Nat}
    (h : gates bits aux t b) (p j : Nat) (hj : 1 ≤ j) (hb : j ≤ b)
    (hp : j ≤ p) (ht : p < t+j) (hz : j ≤ zeros bits p) : aux p j = true := by
  induction p generalizing j with
  | zero => omega
  | succ p ih =>
    cases e : bits (p+1) with
    | true =>
      have z : j ≤ zeros bits p := by simpa [zeros, e] using hz
      have q := partition bits p
      have jp : j ≤ p := by omega
      have prev := ih j hj hb jp (by omega) z
      let i := p-j+1
      have gate := ((h i (by dsimp [i]; omega) (by dsimp [i]; omega)).2 j hj hb).1
      have eq : i+j-1 = p := by dsimp [i]; omega
      have carry := gate (by dsimp [i]; omega)
      simpa [eq, prev] using carry
    | false =>
      by_cases one : j = 1
      · subst j
        have seed := (h (p+1) (by omega) (by omega)).1
        simpa [e] using seed
      · have prev := ih (j-1) (by omega) (by omega) (by omega) (by omega) (by
          simp [zeros,e] at hz
          omega)
        let i := p-(j-1)+1
        have gate := ((h i (by dsimp [i]; omega) (by dsimp [i]; omega)).2 (j-1) (by omega) (by omega)).2
        have ep : i+(j-1)-1 = p := by dsimp [i]; omega
        have ej : j-1+1=j := by omega
        have step := gate
        simp [ep, e, prev, ej] at step
        exact step.2

private theorem no_overflow {bits : Nat → Bool} {aux : Nat → Nat → Bool} {t b : Nat}
    (h : gates bits aux t b) (hb : 1 ≤ b) (p : Nat) (hp : p ≤ t+b) : zeros bits p ≤ b := by
  induction p with
  | zero => simp [zeros]
  | succ p ih =>
    have prev := ih (by omega)
    cases e : bits (p+1) with
    | true => simpa [zeros,e] using prev
    | false =>
      by_cases eq : zeros bits p = b
      · have q := partition bits p
        have cell := forced h p b hb (by omega) (by omega) (by omega) (by omega)
        let i := p-b+1
        have stop := ((h i (by dsimp [i]; omega) (by dsimp [i]; omega)).2 b hb (by omega)).2
        have ep : i+b-1 = p := by dsimp [i]; omega
        simp [ep, e, cell] at stop
      · simp [zeros,e]; omega

private theorem all_inputs (bits : Nat → Bool) (n : Nat) :
    (∀ u, u < n → bits (u+1) = true) ↔ zeros bits n = 0 := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    have split : (∀ u, u < n+1 → bits (u+1) = true) ↔
        (∀ u, u < n → bits (u+1) = true) ∧ bits (n+1) = true := by
      constructor
      · intro h; exact ⟨fun u hu => h u (by omega), h n (by omega)⟩
      · rintro ⟨h, last⟩ u hu
        by_cases eq : u = n
        · simpa [eq] using last
        · exact h u (by omega)
    rw [split, ih]
    cases e : bits (n+1) <;> simp [zeros,e]

private theorem some_input (bits : Nat → Bool) (n : Nat) :
    (∃ u < n, bits (u+1) = true) ↔ 1 ≤ ones bits n := by
  induction n with
  | zero => simp [ones, SatPrefixCounter.count]
  | succ n ih =>
    have split : (∃ u < n+1, bits (u+1) = true) ↔
        (∃ u < n, bits (u+1) = true) ∨ bits (n+1) = true := by
      constructor
      · rintro ⟨u, hu, h⟩
        by_cases eq : u = n
        · right; simpa [eq] using h
        · exact Or.inl ⟨u, by omega, h⟩
      · rintro (⟨u,hu,h⟩ | h)
        · exact ⟨u, by omega, h⟩
        · exact ⟨n, by omega, h⟩
    rw [split, ih]
    cases e : bits (n+1) <;> simp [ones, SatPrefixCounter.count, e]

/-- Projection of the actual ordered clause list onto the one-based input variables.
No assumption is needed about how the auxiliary variables are chosen. -/
theorem exists_extension_iff (bits : Nat → Bool) {n t : Nat} (ht : 1 ≤ t) (hn : t ≤ n) :
    (∃ aux, satisfies bits aux (clauses n t)) ↔ t ≤ ones bits n := by
  have total := partition bits n
  by_cases full : t = n
  · subst t
    have units (aux) : satisfies bits aux (clauses n n) ↔ ∀ u, u < n → bits (u+1) = true := by
      simp [clauses, satisfies, holds, eval]
    simp only [units, exists_const, all_inputs]
    omega
  by_cases one : t = 1
  · subst t
    have line (aux) : satisfies bits aux (clauses n 1) ↔ ∃ u < n, bits (u+1) = true := by
      simp [clauses, full, satisfies, holds, eval]
      constructor
      · rintro ⟨_, ⟨u,hu,rfl⟩,h⟩
        exact ⟨u,hu,h⟩
      · rintro ⟨u,hu,h⟩
        exact ⟨.input (u+1), ⟨u,hu,rfl⟩, h⟩
    simp only [line, exists_const, some_input]
  · let b := n-t
    have size : t+b = n := by dsimp [b]; omega
    have pos : 1 ≤ b := by dsimp [b]; omega
    simp only [clauses, full, one, ↓reduceIte, grid_iff_gates]
    constructor
    · rintro ⟨aux,h⟩
      have bound := no_overflow h pos n (by omega)
      dsimp [b] at size
      omega
    · intro lower
      refine ⟨canonical bits, canonical_gates bits ?_⟩
      rw [size]
      omega


/-- Inputs use DIMACS site numbers 1,…,n; the interval AP predicate uses 0,…,n−1. -/
def selected (bits : Nat → Bool) (n : Nat) : List Nat :=
  (List.range n).filter fun a => bits (a+1)

theorem selected_length (bits : Nat → Bool) (n : Nat) : (selected bits n).length = ones bits n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.range (n+1)).filter _).length = ones bits (n+1)
    rw [List.range_succ, List.filter_append, List.length_append]
    cases h : bits (n+1) <;> simp [selected, ones, SatPrefixCounter.count, h] at * <;> exact ih

/-- Full G2 projection, pairing the negative AP clauses with the cardinality clauses. -/
theorem g2_model_iff (bits : Nat → Bool) {k n t : Nat} (hk : 2 ≤ k) (ht : 1 ≤ t) (hn : t ≤ n) :
    (∃ aux, Erdos142Sat.satisfies (selected bits n) (Erdos142Sat.rows k n) ∧
      satisfies bits aux (clauses n t)) ↔
    Erdos142Patched.APFreeList k (selected bits n) ∧ t ≤ (selected bits n).length := by
  have hbound : ∀ x ∈ selected bits n, x < n := by
    intro x hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  rw [← Erdos142Sat.satisfies_rows_iff_apFree hk _ hbound, selected_length,
      ← exists_extension_iff bits ht hn]
  exact exists_and_left

/-- Omitting the last-column overflow clauses accepts an all-zero, underweight input. -/
theorem missing_overflow_counterexample :
    let bits := fun _ : Nat => false
    let cut := (clauses 4 2).filter fun row => match row with
      | [.input _, .neg _ _] => false
      | _ => true
    satisfies bits (fun _ _ => true) cut ∧ ¬ ∃ aux, satisfies bits aux (clauses 4 2) := by
  constructor
  · simp [satisfies, holds, clauses, grid, band, step, eval, List.range_succ]
  · rw [exists_extension_iff _ (by decide) (by decide)]
    decide

end G2SequentialCounter
