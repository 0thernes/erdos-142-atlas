-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, Independent Researcher, Spokane, Washington.
import Packed
namespace MRST.Middle

def run (s n : Nat) : List Part := if n == 0 then [] else [(s,n,1)]

/-- The order affects cost only. The imported validator checks every occupancy. -/
def plan (p x y : Nat) : List Part :=
  let left := run 0 x
  let first : Part := (x,1,expectedOcc p x y x)
  if x == y then
    let right := run (x+1) (p-2-x)
    if x ≥ p-2-x then left ++ [first] ++ right else right ++ [first] ++ left
  else
    let mid := run (x+1) (y-x-1)
    let last : Part := (y,1,expectedOcc p x y y)
    let right := run (y+1) (p-2-y)
    let a := x
    let b := y-x-1
    let c := p-2-y
    if a ≥ b ∧ a ≥ c then left ++ [first] ++ mid ++ [last] ++ right
    else if c ≥ a ∧ c ≥ b then right ++ [last] ++ mid ++ [first] ++ left
    else if a ≥ c then mid ++ [first] ++ left ++ [last] ++ right
    else mid ++ [last] ++ right ++ [first] ++ left

def test (p x y : Nat) : Bool :=
  let ps := plan p x y
  validPattern p x y ps && reject (goalMask p) (input p ps) 0

def allTests (p : Nat) : Bool :=
  (List.range p).all (fun x => (List.range p).all (fun y => y < x || test p x y))

theorem upper {p : Nat} (hp : 5 ≤ p) (hm : p ≤ 512)
    (he : allTests p = true) :
    ∀ H : Nat → Bool, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H := by
  apply exclude_small_prime_from_certs hp (words p) (fun u _ _ => complete p u)
  intro x y hxy hy
  have a := List.all_eq_true.mp (List.all_eq_true.mp he x
    (List.mem_range.mpr (by omega))) y (List.mem_range.mpr hy)
  have ht : test p x y = true := by simpa [Nat.not_lt.mpr hxy] using a
  obtain ⟨ok,rej⟩ := (Bool.and_eq_true _ _).mp ht
  obtain ⟨c,hc⟩ := proofOfReject hm rej
  exact ⟨plan p x y,c,ok,hc⟩

theorem threshold {p : Nat} (prime : IsPrimeNat p) (hp : 5 ≤ p) (hm : p ≤ 512)
    (he : allTests p = true) :
    (∃ H, IsAPTransversal p (p*(p-1)+2) H ∧ countIcc (p*(p-1)+2) H = p+1) ∧
    (∀ H, IsAPTransversal p (p*(p-1)+3) H → p+2 ≤ countIcc (p*(p-1)+3) H) := by
  have hc : countIcc (p*(p-1)+2) (canonWitness p 2) = p-1+2 :=
    canonWitness_count (p:=p) (s:=2) (by omega) (by omega)
  exact ⟨⟨canonWitness p 2,canonWitness_isTransversal (s:=2) prime (by omega),by omega⟩,upper hp hm he⟩

#print axioms upper
#print axioms threshold
end MRST.Middle
