-- SPDX-License-Identifier: Apache-2.0
/-! Two symmetric partial matchings on a finite set have a common two-colouring.
The proof uses no library imports. The injection into natural numbers chooses
an order for the state orbits. -/

namespace MatchingPair

universe u
variable {V : Type u} {r : V → V → Prop}

inductive Fwd (r : V → V → Prop) : Nat → V → V → Prop
  | refl (v) : Fwd r 0 v v
  | step {n x y z} : r x y → Fwd r n y z → Fwd r (n+1) x z

theorem last {x z : V} {n : Nat} (p : Fwd r (n+1) x z) :
    ∃ y, Fwd r n x y ∧ r y z := by
  induction n generalizing x with
  | zero =>
    cases p with
    | step h q =>
      cases q
      exact ⟨_, Fwd.refl _, h⟩
  | succ n ih =>
    cases p with
    | step h q =>
      obtain ⟨y,a,b⟩ := ih q
      exact ⟨y,Fwd.step h a,b⟩

theorem no_cross (j : V → V) (fix : ∀ x, x ≠ j x)
    (rev : ∀ x y, r x y → r (j y) (j x))
    (left : ∀ x y z, r x z → r y z → x = y)
    (apart : ∀ x, ¬r x (j x)) (n : Nat) (x : V) : ¬ Fwd r n x (j x) := by
  match n with
  | 0 =>
    intro p
    have eq : ∀ a b, Fwd r 0 a b → a = b := by
      intro a b h
      cases h
      rfl
    exact fix x (eq _ _ p)
  | 1 =>
    intro p
    obtain ⟨y,q,h⟩ := last p
    cases q
    exact apart x h
  | n+2 =>
    intro p
    cases p with
    | step h q =>
      obtain ⟨z,a,b⟩ := last q
      have e := left _ _ _ b (rev _ _ h)
      rw [e] at a
      exact no_cross j fix rev left apart n _ a

def orbit (r : V → V → Prop) (x z : V) : Prop :=
  (∃ n, Fwd r n x z) ∨ (∃ n, Fwd r n z x)

theorem same_orbit (right : ∀ x y z, r x y → r x z → y = z)
    (left : ∀ x y z, r x z → r y z → x = y)
    {x y : V} (e : r x y) : orbit r x = orbit r y := by
  funext z
  apply propext
  constructor
  · rintro (⟨n,p⟩ | ⟨n,p⟩)
    · cases p with
      | refl => exact .inr ⟨1,.step e (.refl _)⟩
      | step h q =>
        have he := right _ _ _ h e
        rw [he] at q
        exact .inl ⟨_,q⟩
    · right
      have tail : ∀ a b c, ∀ k, Fwd r k a b → r b c → Fwd r (k+1) a c := by
        intro a b c k p h
        induction p with
        | refl => exact .step h (.refl _)
        | step h' _ ih => exact .step h' (ih h)
      exact ⟨_,tail _ _ _ _ p e⟩
  · rintro (⟨n,p⟩ | ⟨n,p⟩)
    · exact .inl ⟨_,.step e p⟩
    · cases n with
      | zero =>
        cases p
        exact .inl ⟨1,.step e (.refl _)⟩
      | succ =>
        obtain ⟨_,a,b⟩ := last p
        have he := left _ _ _ b e
        rw [he] at a
        exact .inr ⟨_,a⟩

theorem orient (j : V → V) (inv : ∀ x, j (j x) = x) (fix : ∀ x, x ≠ j x)
    (rev : ∀ x y, r x y → r (j y) (j x))
    (right : ∀ x y z, r x y → r x z → y = z)
    (apart : ∀ x, ¬r x (j x))
    (key : V → Nat) (inj : ∀ x y, key x = key y → x = y) :
    ∃ c : V → Bool, (∀ x, c x ≠ c (j x)) ∧ (∀ x y, r x y → c x = c y) := by
  have left : ∀ x y z, r x z → r y z → x = y := by
    intro x y z h k
    have eq := congrArg j (right _ _ _ (rev _ _ h) (rev _ _ k))
    rw [inv,inv] at eq
    exact eq
  let rep := fun (p : V → Prop) (h : ∃ v, p v) => Classical.choose h
  have ex : ∀ x, ∃ v, orbit r x v := fun x => ⟨x,.inl ⟨0,.refl _⟩⟩
  let a := fun x => key (rep (orbit r x) (ex x))
  have congr : ∀ x y, orbit r x = orbit r y → a x = a y := by
    intro x y eq
    unfold a
    exact congrArg key (by
      have aux : ∀ p q, ∀ hp hq, p = q → rep p hp = rep q hq := by
        intro p q hp hq e
        subst q
        rfl
      exact aux _ _ _ _ eq)
  have diff : ∀ x, a x ≠ a (j x) := by
    intro x eq
    have same := inj _ _ eq
    have hx : orbit r x (rep (orbit r x) (ex x)) := Classical.choose_spec (ex x)
    have hy : orbit r (j x) (rep (orbit r (j x)) (ex (j x))) := Classical.choose_spec (ex (j x))
    rw [← same] at hy
    have cmp : ∀ x y, orbit r x y → orbit r x = orbit r y := by
      have tr : ∀ x y n, Fwd r n x y → orbit r x = orbit r y := by
        intro u v n h
        induction h with
        | refl => rfl
        | step e _ ih => exact (same_orbit right left e).trans ih
      rintro u v (⟨n,h⟩ | ⟨n,h⟩)
      · exact tr _ _ n h
      · exact (tr _ _ n h).symm
    have eo := (cmp _ _ hx).trans (cmp _ _ hy).symm
    have hit : orbit r x (j x) := by rw [eo]; exact .inl ⟨0,.refl _⟩
    rcases hit with ⟨n,h⟩ | ⟨n,h⟩
    · exact no_cross j fix rev left apart n _ h
    · apply no_cross j fix rev left apart n (j x)
      rw [inv]
      exact h
  refine ⟨fun x => decide (a x < a (j x)), ?_, ?_⟩
  · intro x
    simp only [inv]
    have h := diff x
    by_cases e : a x < a (j x)
    · simp [e, Nat.not_lt.mpr (Nat.le_of_lt e)]
    · have k : a (j x) < a x := by omega
      simp [e,k]
  · intro x y h
    change decide (a x < a (j x)) = decide (a y < a (j y))
    rw [congr x y (same_orbit right left h), congr (j y) (j x) (same_orbit right left (rev x y h))]

theorem two_matchings {K : Type u} (m : Bool → K → K → Prop)
    (sym : ∀ b x y, m b x y → m b y x)
    (uniq : ∀ b x y z, m b x y → m b x z → y = z)
    (key : K × Bool → Nat) (inj : ∀ x y, key x = key y → x = y) :
    ∃ c : K → Bool, ∀ b x y, x ≠ y → m b x y → c x ≠ c y := by
  let j := fun v : K × Bool => (v.1,!v.2)
  let r := fun x y : K × Bool => x.1 ≠ y.1 ∧ y.2 = !x.2 ∧ m x.2 x.1 y.1
  have inv : ∀ v, j (j v) = v := by rintro ⟨a,b⟩; cases b <;> rfl
  have fix : ∀ v, v ≠ j v := by rintro ⟨a,b⟩; cases b <;> simp [j]
  have rev : ∀ x y, r x y → r (j y) (j x) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨h,e,k⟩
    change d = !b at e
    subst d
    exact ⟨Ne.symm h, by simp [j], by simpa [j] using sym b a c k⟩
  have right : ∀ x y z, r x y → r x z → y = z := by
    rintro x y z h k
    exact Prod.ext (uniq _ _ _ _ h.2.2 k.2.2) (h.2.1.trans k.2.1.symm)
  obtain ⟨c,diff,eq⟩ := orient (r:=r) j inv fix rev right (fun _ h => h.1 rfl) key inj
  refine ⟨fun x => c (x,true), ?_⟩
  intro b x y ne e
  change c (x,true) ≠ c (y,true)
  cases b
  · have a := eq (x,false) (y,true) ⟨ne,rfl,e⟩
    rw [← a]
    exact diff (x,true)
  · have a := eq (x,true) (y,false) ⟨ne,rfl,e⟩
    rw [a]
    exact Ne.symm (diff (y,true))

#print axioms two_matchings
end MatchingPair
