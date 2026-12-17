import Blocks
import LinearGrid
namespace Sharp
open Geometry Prefix
set_option maxHeartbeats 2500000
variable {q L U H V : Nat}

def Cell (L U H V n : Nat) : Prop := (L ≤ n ∧ n < U) ∨ (H ≤ n ∧ n < V)

theorem cushion (D : Dense q L U H V) :
    ∃ t c : Nat, ∀ j ≤ 2, t+j < q ∧ Cell L U H V (t+j) ∧ high q (t+j)=c := by
  rcases D with ⟨hq,hl,hu,hh,hv,ht,hw⟩
  by_cases h : L+3 ≤ U
  · refine ⟨L,0,?_⟩
    intro j hj
    exact ⟨by omega,Or.inl ⟨by omega, by omega⟩,ite_eq_left (by omega)⟩
  · refine ⟨H,1,?_⟩
    intro j hj
    exact ⟨by omega,Or.inr ⟨by omega,by omega⟩,ite_eq_right (by omega)⟩

def InPlace (q L U H V x h : Nat) : Prop :=
  q * (h/2) + (if h%2=0 then L else H) ≤ x ∧
  x < q * (h/2) + (if h%2=0 then U else V)

theorem splitCell (D : Dense q L U H V) {x h : Nat} (hit : InPlace q L U H V x h) :
    Cell L U H V (x%q) ∧ high q (x%q) = h%2 ∧ x/q=h/2 := by
  rcases D with ⟨hq,hl,hu,hh,hv,ht,hw⟩
  unfold InPlace at hit
  let z := x - q*(h/2)
  have t : x=z+q*(h/2) ∧ z<q := by
    unfold z
    split at hit <;> omega
  have mod : x%q = z := by
    rw [t.1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.2]
  have div : x/q = h/2 := by
    rw [t.1,Nat.add_mul_div_left _ _ (by omega : 0<q),Nat.div_eq_of_lt t.2,Nat.zero_add]
  rw [mod]
  refine ⟨?_,?_,div⟩
  · unfold Cell
    split at hit <;> omega
  · unfold high
    split at hit <;> split <;> omega

theorem alternating (D : Dense q L U H V) (p : Nat) (hp : p ≤ 1) :
    ∃ a b : Nat, ∀ i ≤ 4, InPlace q L U H V (a+i*b) (p+i) := by
  rcases D with ⟨hq,hl,hu,hh,hv,ht,hw⟩
  have cases {i : Nat} (hi : i ≤ 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · by_cases even : q%2=0
    · refine ⟨max L (H-q/2), q/2, ?_⟩
      intro i hi
      rcases cases hi with rfl|rfl|rfl|rfl|rfl <;> simp [InPlace] <;> omega
    · refine ⟨max (L+2) (H+1-q/2), q/2, ?_⟩
      intro i hi
      rcases cases hi with rfl|rfl|rfl|rfl|rfl <;> simp [InPlace] <;> omega
  · by_cases even : q%2=0
    · refine ⟨max H (q+L-q/2), q/2, ?_⟩
      intro i hi
      rcases cases hi with rfl|rfl|rfl|rfl|rfl <;> simp [InPlace] <;> omega
    · refine ⟨max (H+2) (q+L+1-q/2), q/2, ?_⟩
      intro i hi
      rcases cases hi with rfl|rfl|rfl|rfl|rfl <;> simp [InPlace] <;> omega

theorem seed (D : Dense q L U H V) (p r : Nat) (hp : p ≤ 1) (hr : r ≤ 1) :
    ∃ a b : Nat, ∀ i ≤ 4, InPlace q L U H V (a+i*b) (p+i*r) := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · rcases D with ⟨hq,hl,hu,hh,hv,ht,hw⟩
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · exact ⟨L,0,by intro i hi; simp [InPlace]; omega⟩
    · exact ⟨H,0,by intro i hi; simp [InPlace]; omega⟩
  · simpa using alternating D p hp

theorem altBlock (D : Dense q L U H V) (p : Nat) (hp : p ≤ 1) :
    ∃ c : Nat, Ach q L U H V (fun i => c + (p+i)%2) := by
  obtain ⟨a,b,h⟩ := alternating D p hp
  obtain ⟨t,c,ht⟩ := cushion D
  have hq : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 6) D.size
  let f := fun i => a+i*b+t*q
  have part (i : Nat) (hi : i ≤ 4) :
      f i < q^2 ∧ Word q L U H V 2 (f i) ∧ weight q (f i) 2 = c + (p+i)%2 := by
    obtain ⟨m,l,e⟩ := splitCell D (h i hi)
    obtain ⟨r,s,z⟩ := ht ((p+i)/2) (by omega)
    have div : f i/q = t+(p+i)/2 := by
      unfold f
      rw [Nat.add_mul_div_right _ _ hq,e,Nat.add_comm]
    have d0 : digit q (f i) 0 = (a+i*b)%q := by simp [digit,f]
    have d1 : digit q (f i) 1 = t+(p+i)/2 := by
      rw [digit,Nat.pow_one,div,Nat.mod_eq_of_lt r]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.pow_two,← Nat.div_lt_iff_lt_mul hq,div]
      exact r
    · intro j hj
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · rw [d0]; exact m
      · rw [d1]; exact s
    · simp [weight,d0,d1,l,z]
  refine ⟨c,2,f,?_,fun i hi => (part i hi).1,fun i hi => (part i hi).2.1,
    fun i hi => (part i hi).2.2⟩
  intro i _
  unfold f
  grind

#print axioms altBlock
end Sharp
