-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Alexander Stephen Donahue, 2026
import Std

/-!
Check the 38 explicit exceptional transversals from ProjectedCounts.json.
These are lower bounds only. The SAT exhaustions are outside this file.
-/
namespace PrimeProjected

/-- A sorted list in [1,n] hitting every p-AP, with no full class mod p.
    A positive step d admits n - (p-1)*d starts, truncated at zero.
    Every relevant d is at most n since p ≥ 2. -/
def validException (p s : Nat) (h : List Nat) : Bool :=
  let n := p * (p - 1) + s
  decide (2 ≤ p) &&
  (h.length == p - 1 + s) &&
  decide (h.Pairwise (· < ·)) &&
  h.all (fun x => decide (1 ≤ x ∧ x ≤ n)) &&
  (List.range' 1 n).all (fun d =>
    (List.range' 1 (n - (p - 1) * d)).all (fun a =>
      (List.range p).any (fun i => h.contains (a + i * d)))) &&
  (List.range p).all (fun r =>
    (List.range' 1 n).any (fun x => (x % p == r) && !h.contains x))

/-- Exactly k distinct entries in this list, each passing the site test. -/
def checkedList (p s k : Nat) (rows : List (List Nat)) : Bool :=
  (rows.length == k) && decide rows.Nodup && rows.all (validException p s)

set_option maxHeartbeats 8000000

def p5s1 : List (List Nat) :=
  [[5, 6, 7, 12, 17],
   [5, 10, 11, 12, 17],
   [5, 10, 15, 16, 17]]

theorem p5s1_verified : checkedList 5 1 3 p5s1 = true := by
  decide +kernel

#print axioms p5s1_verified

def p5s2 : List (List Nat) :=
  [[1, 6, 7, 8, 13, 18],
   [1, 6, 11, 12, 13, 18],
   [1, 6, 11, 16, 17, 18],
   [2, 6, 7, 8, 13, 18],
   [2, 7, 11, 12, 13, 18],
   [2, 7, 12, 16, 17, 18],
   [3, 6, 11, 12, 13, 18],
   [4, 6, 7, 8, 13, 18],
   [4, 7, 11, 12, 13, 18],
   [4, 9, 11, 12, 13, 18],
   [5, 6, 7, 8, 13, 18],
   [5, 6, 7, 11, 16, 21],
   [5, 6, 7, 12, 17, 22],
   [5, 6, 11, 12, 13, 18],
   [5, 8, 11, 12, 13, 18],
   [5, 10, 11, 12, 13, 18],
   [5, 10, 11, 12, 14, 19],
   [5, 10, 11, 12, 15, 18],
   [5, 10, 11, 12, 16, 19],
   [5, 10, 11, 12, 16, 21],
   [5, 10, 11, 12, 17, 18],
   [5, 10, 11, 12, 17, 20],
   [5, 10, 11, 12, 17, 22],
   [5, 10, 15, 16, 17, 18],
   [5, 10, 15, 16, 17, 19],
   [5, 10, 15, 16, 17, 21],
   [5, 10, 15, 16, 17, 22]]

theorem p5s2_verified : checkedList 5 2 27 p5s2 = true := by
  decide +kernel

#print axioms p5s2_verified

def p7s2 : List (List Nat) :=
  [[5, 10, 15, 17, 23, 24, 31, 38],
   [6, 11, 16, 18, 25, 29, 32, 39],
   [6, 13, 16, 20, 27, 29, 34, 39],
   [7, 8, 9, 10, 17, 24, 31, 38],
   [7, 10, 15, 17, 23, 24, 31, 38],
   [7, 14, 21, 22, 28, 30, 35, 38],
   [7, 14, 21, 22, 28, 30, 35, 40],
   [7, 14, 21, 28, 35, 36, 37, 38]]

theorem p7s2_verified : checkedList 7 2 8 p7s2 = true := by
  decide +kernel

#print axioms p7s2_verified

/-- An initial interval of the right size cannot hit every progression. -/
theorem reject_initial_segment : validException 5 1 [1, 2, 3, 4, 5] = false := by
  decide +kernel

/-- A genuine transversal with a full class is ineligible. -/
theorem reject_full_class : validException 5 1 [1, 6, 11, 16, 21] = false := by
  decide +kernel

end PrimeProjected
