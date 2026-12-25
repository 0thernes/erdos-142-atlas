import Lean
set_option autoImplicit false
set_option warningAsError true
namespace FourC.ParitySignature

theorem base5_complete : ∀ (a b c i o : Fin 2),
    (a.val+c.val+i.val)%2=o.val →
    ∃ (x y z : Fin 5), x.val%2=a.val ∧ y.val%2=b.val ∧ z.val%2=c.val ∧
      x.val+z.val+i.val=2*y.val+5*o.val := by decide

theorem odd_radix_complete (h : Nat) (a b c i o : Fin 2)
    (hc : (a.val+c.val+i.val)%2=o.val) :
    ∃ x y z : Nat, x < 5+2*h ∧ y < 5+2*h ∧ z < 5+2*h ∧
      x%2=a.val ∧ y%2=b.val ∧ z%2=c.val ∧
      x+z+i.val=2*y+(5+2*h)*o.val := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := base5_complete a b c i o hc
  have hb : o.val = 0 ∨ o.val = 1 := by have := o.isLt; omega
  cases hb with
  | inl ho =>
    refine ⟨x.val,y.val,z.val, ?_, ?_, ?_, hx,hy,hz,?_⟩
    · have := x.isLt; omega
    · have := y.isLt; omega
    · have := z.isLt; omega
    · simp [ho] at he ⊢; exact he
  | inr ho =>
    refine ⟨x.val+2*h,y.val,z.val, ?_, ?_, ?_, ?_,hy,hz,?_⟩
    · have := x.isLt; omega
    · have := y.isLt; omega
    · have := z.isLt; omega
    · omega
    · simp [ho] at he ⊢; omega

theorem no_carry_same_parity (B x y z : Int) (co : Int)
    (hb : B%2=1) (hc : -1≤co ∧ co≤1)
    (hp : x%2=z%2) (he : x+z-2*y=B*co) : co=0 := by
  have ht : co = -1 ∨ co=0 ∨ co=1 := by omega
  rcases ht with h | h | h
  · subst co; simp at he; omega
  · exact h
  · subst co; simp at he; omega

end FourC.ParitySignature
#print axioms FourC.ParitySignature.base5_complete
#print axioms FourC.ParitySignature.odd_radix_complete
#print axioms FourC.ParitySignature.no_carry_same_parity
