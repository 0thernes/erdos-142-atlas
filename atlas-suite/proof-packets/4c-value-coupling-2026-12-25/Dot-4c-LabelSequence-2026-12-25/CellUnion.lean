import Std
set_option autoImplicit false
namespace FourC.CellUnion
inductive Cell {L : Type} (M : Int) (A : L → Int → Prop) : List L → Int → Prop
  | nil : Cell M A [] 0
  | cons {i : L} {is : List L} {a q : Int} :
      A i a → Cell M A is q → Cell M A (i::is) (a+M*q)

theorem unique_low_high (M a b q r : Int) (hM : 0 < M)
    (ha : 0≤a ∧ a<M) (hb : 0≤b ∧ b<M)
    (he : a+M*q=b+M*r) : a=b ∧ q=r := by
  have hm := congrArg (fun t : Int => t%M) he
  simp only [Int.add_mul_emod_self_left] at hm
  rw [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at hm
  have hmul : M*q=M*r := by omega
  exact ⟨hm,Int.eq_of_mul_eq_mul_left (by omega) hmul⟩

theorem mixed_label_AP {L : Type} (M : Int) (hM : 0 < M)
    (A : L → Int → Prop)
    (nonempty : ∀ i, ∃ a, A i a)
    (bound : ∀ i a, A i a → 0 ≤ a ∧ a < M)
    (mix : ∀ i j, i≠j → ∃ a b c, A i a ∧ A i b ∧ A j c ∧ a+c=2*b ∧ a≠b)
    (l r : List L) (hlen : l.length=r.length) :
    ∃ x y z, Cell M A l x ∧ Cell M A l y ∧ Cell M A r z ∧
      x+z=2*y ∧ (l≠r → x≠y) := by
  classical
  induction l generalizing r with
  | nil =>
    have hr : r=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst r
    exact ⟨0,0,0,Cell.nil,Cell.nil,Cell.nil,by decide,by simp⟩
  | cons i is ih =>
    cases r with
    | nil => simp at hlen
    | cons j js =>
      have hlen' : is.length=js.length := by simpa using hlen
      obtain ⟨q,s,t,hq,hs,ht,he,hneq⟩ := ih js hlen'
      by_cases hij : i=j
      · subst j
        obtain ⟨a,ha⟩ := nonempty i
        refine ⟨a+M*q,a+M*s,a+M*t,Cell.cons ha hq,Cell.cons ha hs,Cell.cons ha ht,?_,?_⟩
        · grind
        · intro hdiff hsame
          have his : is≠js := by intro hh; apply hdiff; simp [hh]
          have hmul := (unique_low_high M a a q s hM (bound i a ha) (bound i a ha) hsame).2
          exact hneq his hmul
      · obtain ⟨a,b,c,ha,hb,hc,hmid,hab⟩ := mix i j hij
        refine ⟨a+M*q,b+M*s,c+M*t,Cell.cons ha hq,Cell.cons hb hs,Cell.cons hc ht,?_,?_⟩
        · grind
        · intro _ hsame
          exact hab (unique_low_high M a b q s hM (bound i a ha) (bound i b hb) hsame).1

def Safe (S : Int → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → x+z=2*y → x=y

theorem at_most_single_full_cell {L : Type} (M : Int) (hM : 0<M)
    (A : L → Int → Prop)
    (nonempty : ∀ i, ∃ a, A i a)
    (bound : ∀ i a, A i a → 0≤a ∧ a<M)
    (mix : ∀ i j, i≠j → ∃ a b c, A i a ∧ A i b ∧ A j c ∧ a+c=2*b ∧ a≠b)
    (S : Int → Prop) (hSafe : Safe S) (l r : List L) (hlen : l.length=r.length)
    (hl : ∀ x, Cell M A l x → S x) (hr : ∀ x, Cell M A r x → S x) : l=r := by
  classical
  by_cases h : l=r
  · exact h
  · obtain ⟨x,y,z,hx,hy,hz,he,hn⟩ := mixed_label_AP M hM A nonempty bound mix l r hlen
    exact False.elim (hn h (hSafe x y z (hl x hx) (hl y hy) (hr z hz) he))

#print axioms unique_low_high
#print axioms mixed_label_AP
#print axioms at_most_single_full_cell
end FourC.CellUnion
