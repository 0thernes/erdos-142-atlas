import Std
namespace FourC.CRTCarryRepair
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
def T : List Nat := [0,1,10,11,15,18,23,33,38,41]
def U : List Nat := [6,8,13,17,23,27,32,36,42]
def digits (s : Bool) := if s then U else T
def advance (s : Bool) (d : Nat) : Bool :=
 if s then [23,27,32,36].contains d else [23,33].contains d
def residual (x y z : Nat) (c : Int) : Int :=
 (x:Int)+(z:Int)-2*(y:Int)+c
def flag (s₁ s₂ s₃ : Bool) (x y z : Nat) (c : Int) : Bool :=
 let v := residual x y z c
 if v % 45 != 0 then true else
 if c == 0 && x == y && y == z then
   v == 0 && advance s₁ x == advance s₂ y && advance s₂ y == advance s₃ z
 else
   v == -45 && !(advance s₁ x) && advance s₂ y && !(advance s₃ z)
def check (s₁ s₂ s₃ : Bool) (c : Int) : Bool :=
 (digits s₁).all fun x => (digits s₂).all fun y =>
 (digits s₃).all fun z => flag s₁ s₂ s₃ x y z c
theorem diagonalT : check false false false 0 = true := by decide
theorem diagonalU : check true true true 0 = true := by decide
theorem flagged : check false true false (-1) = true := by decide
theorem Tcounts : ((T.filter (advance false)).length, (T.filter (fun d => !(advance false d))).length) = (2,8) := by decide
theorem Ucounts : ((U.filter (advance true)).length, (U.filter (fun d => !(advance true d))).length) = (4,5) := by decide
def crt (a b : List Nat) := (List.range 45).filter fun x => a.contains (x%9) && b.contains (x%15)
theorem Tcrt : T = crt [0,1,2,5,6] [0,1,3,8,10,11] := by decide
theorem Ucrt : U = crt [0,4,5,6,8] [2,6,8,12,13] := by decide
#print axioms diagonalT
#print axioms diagonalU
#print axioms flagged
#print axioms Tcounts
#print axioms Ucounts
#print axioms Tcrt
#print axioms Ucrt
end FourC.CRTCarryRepair
