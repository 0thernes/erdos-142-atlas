import LocalWindows

/-! The extremal density for arithmetic triples with common difference one or three. -/
namespace SparseSteps.OneThree

/-- Count occupied sites in the half-open interval [start,start+len). -/
def count (a : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => count a start len + (a (start + len)).toNat

/-- Only progressions entirely inside [0,n) constrain a finite prefix. -/
def Legal (a : Nat → Bool) (n : Nat) : Prop :=
  ∀ x d, (d = 1 ∨ d = 3) → x + 2*d < n →
    (!(a x && a (x+d) && a (x+2*d))) = true

private theorem count_split (a : Nat → Bool) (s m n : Nat) :
    count a s (m+n) = count a s m + count a (s+m) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp [count, ih, Nat.add_assoc]

private theorem count_le (a : Nat → Bool) (s n : Nat) : count a s n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    cases a (s+n) <;> simp [Bool.toNat] <;> omega

private theorem restrict {a : Nat → Bool} {m n : Nat} (h : Legal a n) (hm : m ≤ n) :
    Legal a m := fun x d hd hx => h x d hd (by omega)

private def pack (a b c d e f g : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat

private theorem pack_spec : ∀ a b c d e f g : Bool,
    let m := pack a b c d e f g
    m < 128 ∧
    weight m 7 = a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat ∧
    freeInWindow m 7 [1,3] =
      (!(a && b && c) && !(b && c && d) && !(c && d && e) &&
       !(d && e && f) && !(e && f && g) && !(a && d && g)) := by decide

theorem count_seven {a : Nat → Bool} {n s : Nat} (h : Legal a n) (hs : s+7 ≤ n) :
    count a s 7 ≤ 4 := by
  have h0 := h s 1 (.inl rfl) (by omega)
  have h1 := h (s+1) 1 (.inl rfl) (by omega)
  have h2 := h (s+2) 1 (.inl rfl) (by omega)
  have h3 := h (s+3) 1 (.inl rfl) (by omega)
  have h4 := h (s+4) 1 (.inl rfl) (by omega)
  have h6 := h s 3 (.inr rfl) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at h0 h1 h2 h3 h4 h6
  obtain ⟨bound, w, legal⟩ := pack_spec (a s) (a (s+1)) (a (s+2)) (a (s+3))
    (a (s+4)) (a (s+5)) (a (s+6))
  simp only [h0, h1, h2, h3, h4, h6, Bool.and_self] at legal
  have upper := sevenWindow ⟨_,bound⟩ legal
  rw [w] at upper
  simpa [count] using upper

/-- The sharp boundary correction is eight. A full seven-site block costs at most four. -/
theorem finite_upper {a : Nat → Bool} (n : Nat) (h : Legal a n) :
    7 * count a 0 n ≤ 4*n+8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases large : 7 ≤ n
    · let m := n-7
      have hm : m+7=n := by dsimp [m]; omega
      have prev := ih m (by omega) (restrict h (by omega))
      have block := count_seven (s := m) h (by omega)
      have eqn := count_split a 0 m 7
      simp only [Nat.zero_add, hm] at eqn
      omega
    · have three (s : Nat) (hs : s+3 ≤ n) : count a s 3 ≤ 2 := by
        have safe := h s 1 (.inl rfl) (by omega)
        have bits : ∀ u v w : Bool, (!(u && v && w)) = true →
            u.toNat+v.toNat+w.toNat ≤ 2 := by decide
        simpa [count] using bits _ _ _ safe
      have total := count_le a 0 n
      by_cases small : n < 3
      · omega
      · have first := three 0 (by omega)
        have rem := count_split a 0 3 (n-3)
        have eqn : 3+(n-3)=n := by omega
        simp only [eqn, Nat.zero_add] at rem
        by_cases six : n = 6
        · have second := three 3 (by omega)
          subst n
          change count a 0 6 = count a 0 3 + count a 3 3 at rem
          omega
        · have rest := count_le a 3 (n-3)
          omega

/-- Start the certified periodic mask 45 at residue 2. In this phase each prefix
    contains at least four sevenths of its length. -/
def witness (i : Nat) := (45 : Nat).testBit ((i + 2) % 7)

theorem witness_legal (n : Nat) : Legal witness n := by
  have safe := sevenPeriodic.1
  simp only [cyclicFree, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.all_eq_true, List.mem_range] at safe
  intro x d hd _
  have hr := Nat.mod_lt (x+2) (by decide : 0 < 7)
  rcases hd with rfl | rfl
  · simpa [witness, Nat.mod_add_mod, Nat.add_assoc] using safe.1 ((x+2)%7) hr
  · simpa [witness, Nat.mod_add_mod, Nat.add_assoc] using safe.2 ((x+2)%7) hr

private theorem witness_block (q : Nat) : count witness (7*q) 7 = 4 := by
  simp [count, witness, Nat.add_mod]
  decide

theorem witness_multiples (q : Nat) : count witness 0 (7*q) = 4*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, count_split, Nat.zero_add, ih, witness_block, Nat.mul_succ]

private def feasible (n c : Nat) := ∃ a : Nat → Bool, Legal a n ∧ count a 0 n = c

private noncomputable def sizes (n : Nat) : List Nat := by
  classical
  exact 0 :: (List.range (n+1)).filter fun c => decide (feasible n c)

private theorem sizes_ne_nil (n : Nat) : sizes n ≠ [] := by simp [sizes]

/-- The largest legal occupancy on [0,n), including the empty interval. -/
noncomputable def maximum (n : Nat) := (sizes n).max (sizes_ne_nil n)

theorem le_maximum {a : Nat → Bool} {n : Nat} (h : Legal a n) : count a 0 n ≤ maximum n := by
  classical
  apply List.le_max_of_mem
  simp only [sizes, List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact Or.inr ⟨by have := count_le a 0 n; omega, ⟨a,h,rfl⟩⟩

/-- The extremal count is attained, including when the maximum is zero. -/
theorem maximum_attained (n : Nat) :
    ∃ a : Nat → Bool, Legal a n ∧ count a 0 n = maximum n := by
  classical
  have hm := List.max_mem (sizes_ne_nil n)
  change maximum n ∈ sizes n at hm
  simp only [sizes, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hm
  rcases hm with hz | ⟨_, candidate⟩
  · refine ⟨fun _ => false, fun _ _ _ _ => rfl, ?_⟩
    rw [hz]
    clear hz
    induction n with
    | zero => rfl
    | succ n ih => simp [count, ih]
  · exact candidate

theorem maximum_upper (n : Nat) : 7*maximum n ≤ 4*n+8 := by
  obtain ⟨a, h, eqn⟩ := maximum_attained n
  rw [← eqn]
  exact finite_upper n h

private theorem maximum_step (n : Nat) : maximum (n+7) ≤ maximum n + 4 := by
  obtain ⟨a, h, eqn⟩ := maximum_attained (n+7)
  have head := le_maximum (restrict h (Nat.le_add_right n 7))
  have tail := count_seven (s := n) h (by omega)
  rw [← eqn, count_split, Nat.zero_add]
  exact Nat.add_le_add head tail

theorem maximum_at_multiples (q : Nat) : maximum (7*q) = 4*q := by
  have lower := le_maximum (witness_legal (7*q))
  rw [witness_multiples] at lower
  have upper_blocks : ∀ t, maximum (7*t) ≤ 4*t := by
    intro t
    induction t with
    | zero =>
      obtain ⟨a, _, eqn⟩ := maximum_attained 0
      simpa [count] using Nat.le_of_eq eqn.symm
    | succ t ih =>
      simpa [Nat.mul_succ] using Nat.le_trans (maximum_step (7*t)) (Nat.add_le_add_right ih 4)
  exact Nat.le_antisymm (upper_blocks q) lower

private theorem witness_tail (q r : Nat) (hr : r < 7) : 4*r ≤ 7*count witness (7*q) r := by
  have phases : ∀ t : Fin 7, 4*t.val ≤ 7*count witness 0 t.val := by decide
  have shift : ∀ t, count witness (7*q) t = count witness 0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [count, ih, witness, Nat.add_mod]
  rw [shift]
  exact phases ⟨r,hr⟩

/-- The scaled surplus 7*f(n)-4*n is between zero and eight at every length. -/
theorem maximum_sandwich (n : Nat) : 4*n ≤ 7*maximum n ∧ 7*maximum n ≤ 4*n+8 := by
  have low := le_maximum (witness_legal n)
  have eqn := count_split witness 0 (7*(n/7)) (n%7)
  rw [Nat.div_add_mod, witness_multiples] at eqn
  simp only [Nat.zero_add] at eqn
  have rem := Nat.mod_lt n (by decide : 0 < 7)
  have split := Nat.div_add_mod n 7
  have tail := witness_tail (n/7) (n%7) rem
  exact ⟨by omega, maximum_upper n⟩

/-- Rational epsilon formulation of lim maximum(n)/n = 4/7:
for every q>0 the error in 7*maximum(n)/n is at most 1/q eventually. -/
theorem density_four_sevenths (q : Nat) (_hq : 0 < q) :
    ∃ n₀, ∀ n ≥ n₀,
      q*(7*maximum n) ≤ q*(4*n)+n ∧ q*(4*n) ≤ q*(7*maximum n)+n := by
  refine ⟨8*q, fun n hn => ?_⟩
  obtain ⟨lo,hi⟩ := maximum_sandwich n
  have a := Nat.mul_le_mul_left q hi
  have b := Nat.mul_le_mul_left q lo
  simp only [Nat.mul_add] at a
  have ho : q*8 ≤ n := by omega
  omega

/-- The five-site support 0,1,3,4 realizes the finite surplus eight. -/
theorem sharp_boundary :
    ∃ a : Nat → Bool, Legal a 5 ∧ 7*count a 0 5 = 4*5+8 := by
  let a (i : Nat) := (27 : Nat).testBit i
  refine ⟨a, ?_, by decide +revert⟩
  intro x d hd hx
  have cert : ∀ i : Fin 5, (!((27 : Nat).testBit i.val &&
      (27 : Nat).testBit (i.val+1) && (27 : Nat).testBit (i.val+2))) = true := by decide
  rcases hd with rfl | rfl
  · have t := cert ⟨x,by omega⟩
    exact t
  · omega

/-- Exactly the integral constants at least eight work at every finite length. -/
theorem boundary_constant_iff (c : Nat) :
    (∀ n, 7*maximum n ≤ 4*n+c) ↔ 8 ≤ c := by
  constructor
  · intro h
    obtain ⟨a, ha, eqn⟩ := sharp_boundary
    have lo := le_maximum ha
    have hi := h 5
    omega
  · intro hc n
    have hi := maximum_upper n
    omega

/-- Four occupied sites in a legal five-site window force the pattern 11011. -/
private theorem five_rigid {a : Nat → Bool} {n s : Nat} (h : Legal a n)
    (hs : s+5 ≤ n) (hw : 4 ≤ count a s 5) :
    a s = true ∧ a (s+1) = true ∧ a (s+2) = false ∧ a (s+3) = true ∧ a (s+4) = true := by
  have localCases : ∀ u v w y z : Bool,
      (!(u && v && w)) = true → (!(v && w && y)) = true → (!(w && y && z)) = true →
      4 ≤ u.toNat+v.toNat+w.toNat+y.toNat+z.toNat →
      u = true ∧ v = true ∧ w = false ∧ y = true ∧ z = true := by decide
  have h0 := h s 1 (.inl rfl) (by omega)
  have h1 := h (s+1) 1 (.inl rfl) (by omega)
  have h2 := h (s+2) 1 (.inl rfl) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at h0 h1 h2
  exact localCases _ _ _ _ _ h0 h1 h2 (by simpa [count] using hw)

/-- If eight sites were occupied, both end five-site windows would be 11011.
    The occupied sites 1,4,7 would then form a forbidden step-three triple. -/
private theorem maximum_twelve : maximum 12 ≤ 7 := by
  obtain ⟨a, h, eqn⟩ := maximum_attained 12
  apply Nat.le_of_not_gt
  intro bad
  have left := count_split a 0 5 7
  have right := count_split a 0 7 5
  simp only [Nat.zero_add, Nat.reduceAdd] at left right
  have sevenL := count_seven (s := 0) h (by decide)
  have sevenR := count_seven (s := 5) h (by decide)
  obtain ⟨_, h1, _, _, h4⟩ := five_rigid (s := 0) h (by decide) (by omega)
  obtain ⟨h7, _⟩ := five_rigid (s := 7) h (by decide) (by omega)
  have noTriple := h 1 3 (.inr rfl) (by decide)
  change a 1 = true at h1
  change a 4 = true at h4
  change (!(a 1 && a 4 && a 7)) = true at noTriple
  simp [h1, h4, h7] at noTriple

/-- Exact finite extremum. The ceiling of 4*n/7 fails only on five sites. -/
theorem maximum_formula (n : Nat) :
    maximum n = if n = 5 then 4 else (4*n+6)/7 := by
  obtain ⟨lower, upper⟩ := maximum_sandwich n
  by_cases five : n = 5
  · subst n
    obtain ⟨a, h, eqn⟩ := sharp_boundary
    have lo := le_maximum h
    simp
    omega
  simp only [five, ↓reduceIte]
  by_cases r0 : n%7 = 0
  · have e : 7*(n/7) = n := by omega
    have hm := maximum_at_multiples (n/7)
    rw [e] at hm
    omega
  by_cases r5 : n%7 = 5
  · have progression : ∀ j, maximum (12+7*j) ≤ 7+4*j := by
      intro j
      induction j with
      | zero => simpa using maximum_twelve
      | succ j ih =>
        have step := Nat.le_trans (maximum_step (12+7*j)) (Nat.add_le_add_right ih 4)
        simpa [Nat.mul_succ, Nat.add_assoc] using step
    have e : 12+7*(n/7-1) = n := by omega
    have bound := progression (n/7-1)
    rw [e] at bound
    omega
  have rem : n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 3 ∨ n%7 = 4 ∨ n%7 = 6 := by omega
  rcases rem with h | h | h | h | h <;> omega

/-- The rejected 0,1,4,5 pattern already fails on [0,8) via the triple 1,4,7. -/
theorem rejected_word_fails : ¬ Legal (fun x => (51 : Nat).testBit (x%7)) 8 := by
  intro h
  have impossible := h 1 3 (.inr rfl) (by decide)
  contradiction

#print axioms finite_upper
#print axioms witness_legal
#print axioms maximum_sandwich
#print axioms boundary_constant_iff
#print axioms maximum_formula
#print axioms rejected_word_fails
#print axioms maximum_at_multiples
#print axioms density_four_sevenths
#print axioms sharp_boundary
end SparseSteps.OneThree
