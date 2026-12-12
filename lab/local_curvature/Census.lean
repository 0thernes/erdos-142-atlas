-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
/- Exhaustive complement count for the AP hypergraph on 0,...,n-1.
   No input tables. Each bit represents one positive-step progression. -/
namespace APCount

def edges (n h : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter fun d => 0 < d && a + (h-1)*d < n).map (fun d => (a,d))

def bits (L : List (Nat × Nat)) (p : Nat → Nat → Bool) : Nat :=
  L.foldr (fun e mask => 2*mask + if p e.1 e.2 then 1 else 0) 0

/-- Visit the sites from right to left. The first mask marks the
progressions containing x. The second marks those with first term x. -/
def data (n h : Nat) : List (Nat × Nat) :=
  let L := edges n h
  (List.range n).reverse.map fun x =>
    (bits L fun a d => a ≤ x && x ≤ a+(h-1)*d && (x-a)%d == 0,
     bits L fun a _ => a == x)

/-- Count exact-size hitting complements. At (m,b) we may skip the
site only when every progression starting there is already hit.
Taking it hits all those progressions. The zero-hole branch tests
whether all progressions have been hit. -/
def covers (full : Nat) : List (Nat × Nat) → Nat → Nat → Nat
  | [], k, u => if k == 0 && u == full then 1 else 0
  | (m,b)::xs, k, u =>
    if k == 0 then (if u == full then 1 else 0)
    else (if (u ||| b) == u then covers full xs k u else 0) +
      covers full xs (k-1) (u ||| m)

def count (n h holes : Nat) : Nat :=
  covers (2^(edges n h).length - 1) (data n h) holes 0

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem row26 : (List.range 7).map (count 26 6) = [0,0,0,0,1,26,602] := by
  decide +kernel

theorem row43 : (List.range 6).map (count 43 11) = [0,0,0,1,60,3615] := by
  decide +kernel

/-- r = 40 because ranks 41,42,43 are empty and rank 40 is nonempty.
At rank 39 the ordinary coefficient inequality fails strictly. -/
theorem ordinary_failure :
    count 43 11 0 = 0 ∧ count 43 11 1 = 0 ∧ count 43 11 2 = 0 ∧
    0 < count 43 11 3 ∧ (count 43 11 4)^2 + 15 = count 43 11 5 * count 43 11 3 := by
  decide +kernel

/-- At rank 21 the ordinary minor is positive and the normalized
minor is negative, with the binomial denominators cleared. -/
theorem normalized_failure :
    count 26 6 6 * count 26 6 4 + 74 = (count 26 6 5)^2 ∧
    21*5*(count 26 6 5)^2 + 8484 = 22*6*count 26 6 6*count 26 6 4 := by
  decide +kernel

#print axioms row26
#print axioms row43
#print axioms ordinary_failure
#print axioms normalized_failure

end APCount
