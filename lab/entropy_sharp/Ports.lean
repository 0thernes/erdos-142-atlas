/- SPDX-License-Identifier: Apache-2.0
   Local probability tables for the sharp deletion estimate.
   All comparisons in this file use exact rationals. -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace E1.Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Probability of a permitted selected set on one free unmatched triple,
    together with a specified set of r forced zero coordinates. -/
def free (r : ℕ) : ℚ := if r = 0 then 7/8 else (1/2)^r

theorem free_forced (r : Fin 4) : free r.val ≤ (7/8) * (4/7:ℚ)^r.val := by
  fin_cases r <;> decide +kernel

def both (f : Bool → ℚ) := (f false + f true)/2

def twice (a b : Bool) : ℚ := if a || b then 3/4 else 1

def mask (a b c : Bool) : ℚ := if a && b && c then 0 else 1

def closed (j : ℕ) (z : Bool) : ℚ :=
  both fun a => both fun b => mask a b z *
    (if j = 1 then twice a b else both fun c => twice a c * twice c b)

/-- Forced-zero branch tests for the two closed strings of double pairs.
    The weights include the output bit. -/
def source (j : ℕ) (forced : Bool) : ℚ :=
  if j = 1 then (if forced then 13/32 else 23/32)
  else (if forced then 85/256 else 19/32)

theorem source_eval (j : Fin 3) (hj : j.val ≠ 0) (z : Bool) :
    (both fun c => if z && c then 0 else closed j.val c) = source j.val z := by
  fin_cases j <;> cases z <;> first | exact (hj rfl).elim | decide +kernel

def x2 : ℚ := 19/28

theorem source_test (j : Fin 3) (hj : j.val ≠ 0) (z : Bool) :
    (source j.val z)^2 ≤ (7/8 * (if z then 4/7 else 1))^2 * x2^j.val := by
  fin_cases j <;> cases z <;> first | exact (hj rfl).elim | decide +kernel

/-- The conditional weight after one or two incoming bits of bias 3/7.
    A true argument means that all outputs are present. -/
def oneOut (allOn : Bool) : ℚ := if allOn then 3/4 else 1 - (1/4)*(3/7)
def twoOut (allOn : Bool) : ℚ := if allOn then 1/2 else 1 - (1/2)*(3/7)^2

def allow (force bit : Bool) : ℚ := if force && bit then 0 else 1

theorem one_forced (z : Bool) :
    (both fun a => allow z a * oneOut a) ≤
      23/28 * (if z then 11/20 else 1) := by
  cases z <;> decide +kernel

theorem two_forced (z w : Bool) :
    (both fun a => both fun b => allow z a * allow w b * twoOut (a && b)) ≤
      79/98 * (if z then 4/7 else 1) * (if w then 4/7 else 1) := by
  cases z <;> cases w <;> decide +kernel

inductive Port where
  | fair | unmatched | single | double
  deriving DecidableEq
open Port

def tilt : Port → ℚ
  | fair => 1
  | double => 9/20
  | _ => 3/7

def cost : Port → ℚ
  | single => 51/50
  | double => 201/200
  | _ => 1

theorem paid : (23/28:ℚ)^2 * cost double ≤ x2 ∧
    (79/98:ℚ)^2 * (cost single)^2 ≤ x2 := by decide +kernel

/-- For the selected-site model, all fair inputs to a side must be on.
    Private fair bits may be left in the dependency set. -/
def lit (a : Port) (b : Bool) : ℚ :=
  if a = fair then (if b then 1 else 0) else tilt a

def survive (p u v : ℚ) : ℚ := 1 - p * (u + v - u*v)

def norm1 (a b c d : Port) : ℚ :=
  both fun i => both fun j => both fun k => both fun l =>
    (survive (1/2) (lit a i * lit b j) (lit c k * lit d l))^2

def norm2 (a b : Port) : ℚ :=
  both fun i => both fun j =>
    (survive (1/4) (lit a i) (lit b j))^2

def ports : List Port := [fair, unmatched, single, double]
def ok1 (a b c d : Port) : Bool := decide
    ((a = unmatched ∧ b = unmatched) ∨ (c = unmatched ∧ d = unmatched) ∨
      norm1 a b c d < x2 * cost a * cost b * cost c * cost d)
def ok2 (a b : Port) : Bool := decide
    (a = unmatched ∨ b = unmatched ∨ norm2 a b < x2 * cost a * cost b)

private theorem single_table : (ports.all fun a => ports.all fun b =>
    ports.all fun c => ports.all fun d => ok1 a b c d) = true := by decide +kernel

private theorem double_table : (ports.all fun a => ports.all fun b => ok2 a b) = true := by
  decide +kernel

theorem mem_ports (a : Port) : a ∈ ports := by cases a <;> decide +kernel

theorem single_bound (a b c d : Port)
    (h : ¬ (a = unmatched ∧ b = unmatched)) (k : ¬ (c = unmatched ∧ d = unmatched)) :
    norm1 a b c d < x2 * cost a * cost b * cost c * cost d := by
  have t := single_table
  simp only [List.all_eq_true, ok1, decide_eq_true_eq] at t
  exact ((t a (mem_ports a) b (mem_ports b) c (mem_ports c) d (mem_ports d)).resolve_left h).resolve_left k

theorem double_bound (a b : Port)
    (h : a ≠ unmatched) (k : b ≠ unmatched) :
    norm2 a b < x2 * cost a * cost b := by
  have t := double_table
  simp only [List.all_eq_true, ok2, decide_eq_true_eq] at t
  exact ((t a (mem_ports a) b (mem_ports b)).resolve_left h).resolve_left k

#print axioms single_bound
#print axioms double_bound
#print axioms paid
#print axioms free_forced
#print axioms source_eval
#print axioms source_test
#print axioms one_forced
#print axioms two_forced
end E1.Ports
