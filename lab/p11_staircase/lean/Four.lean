import Std

/-!
An obstruction to strict endpoint-sum potentials for a doubled interval window.
All points are canonical representatives. A step may cross the modulus once.
This does not bound the size of a general four-progression-free set.
-/

namespace P11.Four

def InWindow (q x : Nat) : Prop :=
  3*x < q ∨ (q ≤ 2*x ∧ 4*x < 3*q)

def Step (q r a b : Nat) : Prop := a+r = b ∨ a+r = b+q

def Strict (q : Nat) (f : Nat → Int) : Prop :=
  ∀ (r a b c d : Nat), 0 < r → r < q →
    InWindow q a → InWindow q b → InWindow q c → InWindow q d →
    Step q r a b → Step q r b c → Step q r c d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    f b + f c < f a + f d

private theorem telescope (g : Nat → Int) (n : Nat)
    (h : ∀ j, j < n → g (j+1) ≤ g j) : g n ≤ g 0 := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.le_trans (h n (Nat.lt_succ_self _))
      (ih (fun j hj => h j (by omega)))

/-- An exact incidence obstruction at every odd modulus at least 35. -/
theorem no_strict (q : Nat) (hq : 35 ≤ q) (odd : q % 2 = 1) (f : Nat → Int) :
    ¬ Strict q f := by
  intro h
  let m := (q-3)/8
  let b := (q+1)/2
  let k := b-4*m-1
  have hm : 4 ≤ m := by omega
  have hb : 2*b = q+1 := by omega
  have hk : 1 ≤ k ∧ k ≤ 4 ∧ b = 1+k+4*m := by omega
  have lo : 3*(1+k+2*m) < q := by omega
  have hi : 4*(b+2*m) < 3*q := by omega
  have bridge : f (1+k+2*m) + f (b+0) < f (1+k) + f (b+2*m) := by
    apply h (2*m)
    all_goals first | (unfold Step; omega) | (unfold InWindow; omega) | omega
  have alt := telescope (fun j => f (b+j) - f (1+j)) (2*m) (by
    intro j hj
    have e : f (1+j) + f (b+(j+1)) < f (b+j) + f (1+(j+1)) := by
      apply h b
      all_goals first | (unfold Step; omega) | (unfold InWindow; omega) | omega
    omega)
  have small := telescope (fun i => f (1+i) - f (1+i+2*m)) k (by
    intro i hi'
    have chain := telescope (fun j => f (1+i+2*j) - f (1+(i+1)+2*j)) m (by
      intro j hj
      have e : f (1+(i+1)+2*j) + f (1+i+2*(j+1)) <
          f (1+i+2*j) + f (1+(i+1)+2*(j+1)) := by
        apply h 1
        all_goals first | (unfold Step; omega) | (unfold InWindow; omega) | omega
      omega)
    change f (1+i+2*m) - f (1+(i+1)+2*m) ≤ f (1+i) - f (1+(i+1)) at chain
    omega)
  change f (1+k) - f (1+k+2*m) ≤ f (1+0) - f (1+2*m) at small
  omega

theorem no_strict_37 (f : Nat → Int) : ¬ Strict 37 f :=
  no_strict 37 (by decide) (by decide) f

theorem no_strict_progression (t : Nat) (ht : 3 ≤ t) (f : Nat → Int) :
    ¬ Strict (12*t+1) f :=
  no_strict _ (by omega) (by omega) f

/-- The two steps 5 and 10 visit the same four points with the
endpoint pair and the interior pair interchanged. -/
theorem no_strict_25 (f : Nat → Int) : ¬ Strict 25 f := by
  intro h
  have firstAP : f 8 + f 13 < f 3 + f 18 := by
    apply h 5
    all_goals first | (unfold Step; decide) | (unfold InWindow; decide) | decide
  have secondAP : f 18 + f 3 < f 8 + f 13 := by
    apply h 10
    all_goals first | (unfold Step; decide) | (unfold InWindow; decide) | decide
  omega

def witness13 : Nat → Int
  | 0 | 4 | 8 => 1
  | 1 | 2 => -4
  | 7 => 3
  | 9 => 2
  | _ => 0

private instance windowDec (q a : Nat) : Decidable (InWindow q a) := by
  unfold InWindow
  infer_instance

private theorem check13 : ∀ a r : Fin 13,
    let b := (a.val + r.val) % 13
    let c := (b + r.val) % 13
    let d := (c + r.val) % 13
    0 < r.val → InWindow 13 a.val → InWindow 13 b →
    InWindow 13 c → InWindow 13 d →
    witness13 b + witness13 c < witness13 a.val + witness13 d := by
  decide +kernel

theorem strict_13 : Strict 13 witness13 := by
  intro r a b c d hr hr' ha hb hc hd hab hbc hcd _ _ _ _ _ _
  have ha' : a < 13 := by unfold InWindow at ha; omega
  have eqb : (a+r) % 13 = b := by unfold Step at hab; unfold InWindow at hb; omega
  have eqc : (b+r) % 13 = c := by unfold Step at hbc; unfold InWindow at hc; omega
  have eqd : (c+r) % 13 = d := by unfold Step at hcd; unfold InWindow at hd; omega
  have E := check13 ⟨a,ha'⟩ ⟨r,hr'⟩
  simp only [eqb, eqc, eqd] at E
  exact E hr ha hb hc hd

theorem strict_iff (t : Nat) :
    (∃ f, Strict (12*t+1) f) ↔ t < 2 := by
  constructor
  · rintro ⟨f, hf⟩
    by_cases h : 3 ≤ t
    · exact False.elim (no_strict_progression t h f hf)
    by_cases he : t = 2
    · subst t
      exact False.elim (no_strict_25 f hf)
    omega
  · intro h
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with h0 | h1
    · subst t
      refine ⟨fun _ => 0, ?_⟩
      intro r a b c d hr hr'
      omega
    · subst t
      exact ⟨witness13, strict_13⟩

#print axioms no_strict
#print axioms strict_iff

end P11.Four
