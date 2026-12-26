import Std
namespace FourC.CRTCover
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def range1 (n : Nat) : List Nat := (List.range n).map (·+1)
def good (m d : Nat) (A : List Nat) : Bool :=
  !(List.range m).any (fun x => A.contains x && A.contains ((x+d)%m) && A.contains ((x+2*d)%m))
def safe (m D : Nat) (A : List Nat) : Bool :=
  (range1 D).all (fun d => good m d A)
def lift (m n : Nat) (A B : List Nat) : List Nat :=
  (List.range (m*n / Nat.gcd m n)).filter (fun x => A.contains (x%m) && B.contains (x%n))
def counts (m g : Nat) (A : List Nat) : List Nat :=
  (List.range g).map (fun s => ((List.range m).filter (fun x => x%g == s && A.contains x)).length)
def mask (m : Nat) (A : List Nat) : List Bool :=
  (List.range m).map (fun d => good m d A)
def strongA : List Nat := [0,1,2,5,6]
def strongB : List Nat := [0,1,3,8,10,11]
def strong : List Nat := lift 9 15 strongA strongB
theorem strong_exact : strong = [0,1,10,11,15,18,23,33,38,41] := by decide
theorem strong_safe : safe 45 21 strong = true := by decide
theorem strong_bad22 : good 45 22 strong = false := by decide
theorem coarse_bad8 : good 9 8 strongA = false ∧ good 15 8 strongB = false := by decide
def loA : List Nat := [0,1,2]
def loB : List Nat := [0,1,2,5,6]
def hiA : List Nat := [0,4,5]
def hiB : List Nat := [2,4,7,8,9]
theorem same_profiles : counts 6 2 loA = counts 6 2 hiA ∧
  counts 10 2 loB = counts 10 2 hiB ∧ mask 6 loA = mask 6 hiA ∧
  mask 10 loB = mask 10 hiB := by decide
theorem same_sizes : (lift 6 10 loA loB).length = 8 ∧ (lift 6 10 hiA hiB).length = 8 := by decide
theorem low_bad1 : good 30 1 (lift 6 10 loA loB) = false := by decide
theorem high_safe4 : safe 30 4 (lift 6 10 hiA hiB) = true ∧ good 30 5 (lift 6 10 hiA hiB) = false := by decide
#print axioms strong_exact
#print axioms strong_safe
#print axioms strong_bad22
#print axioms coarse_bad8
#print axioms same_profiles
#print axioms same_sizes
#print axioms low_bad1
#print axioms high_safe4
end FourC.CRTCover
