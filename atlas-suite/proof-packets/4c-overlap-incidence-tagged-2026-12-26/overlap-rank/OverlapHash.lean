import Std
namespace FourC.OverlapHash
theorem equal_column_reset {B c c' : Int} (hB : 2 ≤ B)
 (hc : -1 ≤ c ∧ c ≤ 1) (hc' : -1 ≤ c' ∧ c' ≤ 1)
 (he : B*c'=c) : c=0 ∧ c'=0 := by
 have h : c' = -1 ∨ c'=0 ∨ c'=1 := by omega
 rcases h with h | h | h <;> subst c' <;> simp_all <;> omega

theorem two_values_AP {a b x y z : Int}
 (hx : x=a ∨ x=b) (hy : y=a ∨ y=b) (hz : z=a ∨ z=b)
 (h : x+z=2*y) : x=y ∧ y=z := by
 rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

theorem four_endpoints {B : Nat} (r : Nat) :
 (0:Nat)+(2+2*B^r)=2+2*B^r ∧
 2+2*B^r=2*(1+B^r) := by omega

def pairs : List (List Bool) := [[false,false,true,true],[false,true,false,true],[false,true,true,false]]
def zip (a b : List Bool) : List (Bool×Bool) := a.zip b
def singleton (x : Bool×Bool) (l : List (Bool×Bool)) : Bool :=
 (l.filter (· == x)).length == 1
theorem pair_switch_singleton :
 pairs.all (fun a=>pairs.all (fun b=> if a==b then true else (zip a b).any (fun x=>singleton x (zip a b)))) = true := by decide
#print axioms equal_column_reset
#print axioms two_values_AP
#print axioms four_endpoints
#print axioms pair_switch_singleton
end FourC.OverlapHash
