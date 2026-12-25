import Lean
set_option autoImplicit false
namespace F7Exact22

theorem incidence_cases (a b c : Nat) (h₁ : 2*a+3*b+4*c=184)
    (h₂ : 4*a+3*b=46) :
    (a=1 ∧ b=14 ∧ c=35) ∨ (a=7 ∧ b=6 ∧ c=38) := by omega

theorem exclude_low_odd_directions (a b c : Nat) (h₁ : 2*a+3*b+4*c=184)
    (h₂ : 4*a+3*b=46) (h₃ : 8≤b) :
    a=1 ∧ b=14 ∧ c=35 := by omega

theorem direction_types (a b c e : Nat) (h₁ : a+b+c+e=7)
    (h₂ : 2*a+3*b+4*c=23) :
    (a=0 ∧ b=1 ∧ c=5 ∧ e=1) ∨
    (a=0 ∧ b=5 ∧ c=2 ∧ e=0) ∨
    (a=1 ∧ b=3 ∧ c=3 ∧ e=0) ∨
    (a=2 ∧ b=1 ∧ c=4 ∧ e=0) := by omega

theorem direction_counts (a b c d : Nat) (h₁ : a+b+c+d=8)
    (h₂ : c+2*d=1) (h₃ : a+5*b+3*c+d=14) :
    a=6 ∧ b=1 ∧ c=1 ∧ d=0 := by omega

theorem empty_union_impossible (n : Nat) (h₁ : 27≤n) (h₂ : n≤49-23) :
    False := by omega

#print axioms incidence_cases
#print axioms exclude_low_odd_directions
#print axioms direction_types
#print axioms direction_counts
#print axioms empty_union_impossible
end F7Exact22
