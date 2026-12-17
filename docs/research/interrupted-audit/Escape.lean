/-
SPDX-License-Identifier: Apache-2.0
Four-term cyclic capacities with nonzero steps, including short orbits.
-/
import Std
set_option autoImplicit false
namespace Escape

-- p = 0 is the unrestricted history test for all periods greater than 14.
def hit (p x : Nat) : Bool :=
  ((x &&& 7 == 7)) ||
  ((x &&& 42 == 42)) ||
  ((x &&& 292 == 292)) ||
  ((x &&& 2184 == 2184)) ||
  ((x &&& 16912 == 16912)) ||
  ((x &&& 133152 == 133152)) ||
  ((x &&& 1056832 == 1056832)) ||
  ((x &&& 8421504 == 8421504)) ||
  ((x &&& 67240192 == 67240192)) ||
  ((x &&& 537395712 == 537395712)) ||
  ((x &&& 4297065472 == 4297065472)) ||
  ((p != 12 && x &&& 34368129024 == 34368129024)) ||
  ((p != 13 && x &&& 274911465472 == 274911465472)) ||
  ((p != 14 && x &&& 2199157481472 == 2199157481472))

def dead (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, n, x, s =>
    let free := p == 0 || n < p
    let old := x.testBit (p-1)
    (s <= 8 || (!free && old) || dead p fuel (n+1) (2*x) (s-8)) &&
    (hit p x || (!free && !old) || dead p fuel (n+1) (2*x+1) (s+9))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem small : dead 12 126 0 0 0 && dead 13 126 0 0 0 && dead 14 126 0 0 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem fork (k n x s : Nat)
    (a : (decide (s ≤ 8) || dead 0 k (n+1) (2*x) (s-8)) = true)
    (b : (hit 0 x || dead 0 k (n+1) (2*x+1) (s+9)) = true) :
    dead 0 (k+1) n x s = true := by
  simp only [dead, beq_self_eq_true, Bool.true_or, Bool.not_true,
    Bool.false_and, Bool.or_false]
  rw [a,b]
  rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 0

-- Split the finite language into disjoint subtrees to bound peak memory.
-- A nonempty surviving prefix starts in one. Its binary value indexes its lemma.
private theorem node10 : dead 0 122 4 10 2 = true := by decide +kernel

private theorem node108 : dead 0 119 7 108 12 = true := by decide +kernel

private theorem node114 : dead 0 119 7 114 12 = true := by decide +kernel

private theorem node12 : dead 0 122 4 12 2 = true := by decide +kernel

private theorem node15200 : dead 0 112 14 15200 7 = true := by decide +kernel

private theorem node15201 : dead 0 112 14 15201 24 = true := by decide +kernel

private theorem node182 : dead 0 118 8 182 21 = true := by decide +kernel

private theorem node183 : dead 0 118 8 183 38 = true := by decide +kernel

private theorem node218 : dead 0 118 8 218 21 = true := by decide +kernel

private theorem node23 : dead 0 121 5 23 28 = true := by decide +kernel

private theorem node230 : dead 0 118 8 230 21 = true := by decide +kernel

private theorem node26 : dead 0 121 5 26 11 = true := by decide +kernel

private theorem node30433 : dead 0 111 15 30433 33 = true := by decide +kernel

private theorem node3792 : dead 0 114 12 3792 6 = true := by decide +kernel

private theorem node438 : dead 0 117 9 438 30 = true := by decide +kernel

private theorem node439 : dead 0 117 9 439 47 = true := by decide +kernel

private theorem node44 : dead 0 120 6 44 3 = true := by decide +kernel

private theorem node440 : dead 0 117 9 440 13 = true := by decide +kernel

private theorem node472 : dead 0 117 9 472 13 = true := by decide +kernel

private theorem node473 : dead 0 117 9 473 30 = true := by decide +kernel

private theorem node56 : dead 0 120 6 56 3 = true := by decide +kernel

private theorem node58 : dead 0 120 6 58 20 = true := by decide +kernel

private theorem node60864 : dead 0 110 16 60864 8 = true := by decide +kernel

private theorem node60865 : dead 0 110 16 60865 25 = true := by decide +kernel

private theorem node7586 : dead 0 113 13 7586 15 = true := by decide +kernel

private theorem node7587 : dead 0 113 13 7587 32 = true := by decide +kernel

private theorem node882 : dead 0 116 10 882 22 = true := by decide +kernel

private theorem node883 : dead 0 116 10 883 39 = true := by decide +kernel

private theorem node90 : dead 0 119 7 90 12 = true := by decide +kernel

private theorem node924 : dead 0 116 10 924 22 = true := by decide +kernel

private theorem node925 : dead 0 116 10 925 39 = true := by decide +kernel

private theorem node949 : dead 0 116 10 949 39 = true := by decide +kernel

private theorem node91 : dead 0 119 7 91 29 = true :=
  fork 118 7 91 29
    (Bool.or_eq_true_iff.mpr (.inr node182))
    (Bool.or_eq_true_iff.mpr (.inr node183))

private theorem node45 : dead 0 120 6 45 20 = true :=
  fork 119 6 45 20
    (Bool.or_eq_true_iff.mpr (.inr node90))
    (Bool.or_eq_true_iff.mpr (.inr node91))

private theorem node22 : dead 0 121 5 22 11 = true :=
  fork 120 5 22 11
    (Bool.or_eq_true_iff.mpr (.inr node44))
    (Bool.or_eq_true_iff.mpr (.inr node45))

private theorem node11 : dead 0 122 4 11 19 = true :=
  fork 121 4 11 19
    (Bool.or_eq_true_iff.mpr (.inr node22))
    (Bool.or_eq_true_iff.mpr (.inr node23))

private theorem node5 : dead 0 123 3 5 10 = true :=
  fork 122 3 5 10
    (Bool.or_eq_true_iff.mpr (.inr node10))
    (Bool.or_eq_true_iff.mpr (.inr node11))

private theorem node2 : dead 0 124 2 2 1 = true :=
  fork 123 2 2 1
    (by decide +kernel)
    (Bool.or_eq_true_iff.mpr (.inr node5))

private theorem node219 : dead 0 118 8 219 38 = true :=
  fork 117 8 219 38
    (Bool.or_eq_true_iff.mpr (.inr node438))
    (Bool.or_eq_true_iff.mpr (.inr node439))

private theorem node109 : dead 0 119 7 109 29 = true :=
  fork 118 7 109 29
    (Bool.or_eq_true_iff.mpr (.inr node218))
    (Bool.or_eq_true_iff.mpr (.inr node219))

private theorem node54 : dead 0 120 6 54 20 = true :=
  fork 119 6 54 20
    (Bool.or_eq_true_iff.mpr (.inr node108))
    (Bool.or_eq_true_iff.mpr (.inr node109))

private theorem node441 : dead 0 117 9 441 30 = true :=
  fork 116 9 441 30
    (Bool.or_eq_true_iff.mpr (.inr node882))
    (Bool.or_eq_true_iff.mpr (.inr node883))

private theorem node220 : dead 0 118 8 220 21 = true :=
  fork 117 8 220 21
    (Bool.or_eq_true_iff.mpr (.inr node440))
    (Bool.or_eq_true_iff.mpr (.inr node441))

private theorem node110 : dead 0 119 7 110 29 = true :=
  fork 118 7 110 29
    (Bool.or_eq_true_iff.mpr (.inr node220))
    (by decide +kernel)

private theorem node55 : dead 0 120 6 55 37 = true :=
  fork 119 6 55 37
    (Bool.or_eq_true_iff.mpr (.inr node110))
    (by decide +kernel)

private theorem node27 : dead 0 121 5 27 28 = true :=
  fork 120 5 27 28
    (Bool.or_eq_true_iff.mpr (.inr node54))
    (Bool.or_eq_true_iff.mpr (.inr node55))

private theorem node13 : dead 0 122 4 13 19 = true :=
  fork 121 4 13 19
    (Bool.or_eq_true_iff.mpr (.inr node26))
    (Bool.or_eq_true_iff.mpr (.inr node27))

private theorem node6 : dead 0 123 3 6 10 = true :=
  fork 122 3 6 10
    (Bool.or_eq_true_iff.mpr (.inr node12))
    (Bool.or_eq_true_iff.mpr (.inr node13))

private theorem node462 : dead 0 117 9 462 30 = true :=
  fork 116 9 462 30
    (Bool.or_eq_true_iff.mpr (.inr node924))
    (Bool.or_eq_true_iff.mpr (.inr node925))

private theorem node231 : dead 0 118 8 231 38 = true :=
  fork 117 8 231 38
    (Bool.or_eq_true_iff.mpr (.inr node462))
    (by decide +kernel)

private theorem node115 : dead 0 119 7 115 29 = true :=
  fork 118 7 115 29
    (Bool.or_eq_true_iff.mpr (.inr node230))
    (Bool.or_eq_true_iff.mpr (.inr node231))

private theorem node57 : dead 0 120 6 57 20 = true :=
  fork 119 6 57 20
    (Bool.or_eq_true_iff.mpr (.inr node114))
    (Bool.or_eq_true_iff.mpr (.inr node115))

private theorem node28 : dead 0 121 5 28 11 = true :=
  fork 120 5 28 11
    (Bool.or_eq_true_iff.mpr (.inr node56))
    (Bool.or_eq_true_iff.mpr (.inr node57))

private theorem node236 : dead 0 118 8 236 21 = true :=
  fork 117 8 236 21
    (Bool.or_eq_true_iff.mpr (.inr node472))
    (Bool.or_eq_true_iff.mpr (.inr node473))

private theorem node3793 : dead 0 114 12 3793 23 = true :=
  fork 113 12 3793 23
    (Bool.or_eq_true_iff.mpr (.inr node7586))
    (Bool.or_eq_true_iff.mpr (.inr node7587))

private theorem node1896 : dead 0 115 11 1896 14 = true :=
  fork 114 11 1896 14
    (Bool.or_eq_true_iff.mpr (.inr node3792))
    (Bool.or_eq_true_iff.mpr (.inr node3793))

private theorem node948 : dead 0 116 10 948 22 = true :=
  fork 115 10 948 22
    (Bool.or_eq_true_iff.mpr (.inr node1896))
    (by decide +kernel)

private theorem node474 : dead 0 117 9 474 30 = true :=
  fork 116 9 474 30
    (Bool.or_eq_true_iff.mpr (.inr node948))
    (Bool.or_eq_true_iff.mpr (.inr node949))

private theorem node7600 : dead 0 113 13 7600 15 = true :=
  fork 112 13 7600 15
    (Bool.or_eq_true_iff.mpr (.inr node15200))
    (Bool.or_eq_true_iff.mpr (.inr node15201))

private theorem node3800 : dead 0 114 12 3800 23 = true :=
  fork 113 12 3800 23
    (Bool.or_eq_true_iff.mpr (.inr node7600))
    (by decide +kernel)

private theorem node1900 : dead 0 115 11 1900 31 = true :=
  fork 114 11 1900 31
    (Bool.or_eq_true_iff.mpr (.inr node3800))
    (by decide +kernel)

private theorem node950 : dead 0 116 10 950 39 = true :=
  fork 115 10 950 39
    (Bool.or_eq_true_iff.mpr (.inr node1900))
    (by decide +kernel)

private theorem node30432 : dead 0 111 15 30432 16 = true :=
  fork 110 15 30432 16
    (Bool.or_eq_true_iff.mpr (.inr node60864))
    (Bool.or_eq_true_iff.mpr (.inr node60865))

private theorem node15216 : dead 0 112 14 15216 24 = true :=
  fork 111 14 15216 24
    (Bool.or_eq_true_iff.mpr (.inr node30432))
    (Bool.or_eq_true_iff.mpr (.inr node30433))

private theorem node7608 : dead 0 113 13 7608 32 = true :=
  fork 112 13 7608 32
    (Bool.or_eq_true_iff.mpr (.inr node15216))
    (by decide +kernel)

private theorem node3804 : dead 0 114 12 3804 40 = true :=
  fork 113 12 3804 40
    (Bool.or_eq_true_iff.mpr (.inr node7608))
    (by decide +kernel)

private theorem node1902 : dead 0 115 11 1902 48 = true :=
  fork 114 11 1902 48
    (Bool.or_eq_true_iff.mpr (.inr node3804))
    (by decide +kernel)

private theorem node951 : dead 0 116 10 951 56 = true :=
  fork 115 10 951 56
    (Bool.or_eq_true_iff.mpr (.inr node1902))
    (by decide +kernel)

private theorem node475 : dead 0 117 9 475 47 = true :=
  fork 116 9 475 47
    (Bool.or_eq_true_iff.mpr (.inr node950))
    (Bool.or_eq_true_iff.mpr (.inr node951))

private theorem node237 : dead 0 118 8 237 38 = true :=
  fork 117 8 237 38
    (Bool.or_eq_true_iff.mpr (.inr node474))
    (Bool.or_eq_true_iff.mpr (.inr node475))

private theorem node118 : dead 0 119 7 118 29 = true :=
  fork 118 7 118 29
    (Bool.or_eq_true_iff.mpr (.inr node236))
    (Bool.or_eq_true_iff.mpr (.inr node237))

private theorem node59 : dead 0 120 6 59 37 = true :=
  fork 119 6 59 37
    (Bool.or_eq_true_iff.mpr (.inr node118))
    (by decide +kernel)

private theorem node29 : dead 0 121 5 29 28 = true :=
  fork 120 5 29 28
    (Bool.or_eq_true_iff.mpr (.inr node58))
    (Bool.or_eq_true_iff.mpr (.inr node59))

private theorem node14 : dead 0 122 4 14 19 = true :=
  fork 121 4 14 19
    (Bool.or_eq_true_iff.mpr (.inr node28))
    (Bool.or_eq_true_iff.mpr (.inr node29))

private theorem node7 : dead 0 123 3 7 27 = true :=
  fork 122 3 7 27
    (Bool.or_eq_true_iff.mpr (.inr node14))
    (by decide +kernel)

private theorem node3 : dead 0 124 2 3 18 = true :=
  fork 123 2 3 18
    (Bool.or_eq_true_iff.mpr (.inr node6))
    (Bool.or_eq_true_iff.mpr (.inr node7))

private theorem node1 : dead 0 125 1 1 9 = true :=
  fork 124 1 1 9
    (Bool.or_eq_true_iff.mpr (.inr node2))
    (Bool.or_eq_true_iff.mpr (.inr node3))

private theorem node0 : dead 0 126 0 0 0 = true :=
  fork 125 0 0 0
    (by decide +kernel)
    (Bool.or_eq_true_iff.mpr (.inr node1))

theorem large : dead 0 126 0 0 0 = true := node0

set_option maxHeartbeats 200000

def count (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count w n + if w n then 1 else 0

def weight (w : Nat → Bool) (n : Nat) : Int :=
  17 * ((count w n : Nat) : Int) - 8 * (n : Int)

def periodic (p : Nat) (w : Nat → Bool) := ∀ i, w (i+p) = w i

def clean (p : Nat) (w : Nat → Bool) : Prop :=
  ∀ a d, d % p ≠ 0 → w a → w (a+d) → w (a+2*d) → w (a+3*d) → False

theorem step (w : Nat → Bool) (n : Nat) :
    weight w (n+1) = weight w n + if w n then 9 else -8 := by
  unfold weight
  rw [count]
  cases w n <;> simp <;> omega

theorem cut (w : Nat → Bool) (i n : Nat) :
    weight w (i+n) = weight w i + weight (fun t => w (i+t)) n := by
  induction n with
  | zero => simp [weight, count]
  | succ n ih => rw [← Nat.add_assoc, step, step (fun t => w (i+t)), ih, Int.add_assoc]

theorem chooseLast (v : Nat → Int) (n : Nat) :
    ∃ i, i ≤ n ∧ (∀ j, j ≤ n → v i ≤ v j) ∧ (∀ j, i < j → j ≤ n → v i < v j) := by
  induction n with
  | zero =>
    exact ⟨0, by omega, fun j hj => by rw [show j = 0 by omega]; omega, fun j h k => by omega⟩
  | succ n ih =>
    obtain ⟨i,hi,lo,last⟩ := ih
    by_cases h : v (n+1) ≤ v i
    · refine ⟨n+1, by omega, ?_, fun j a b => by omega⟩
      intro j hj
      by_cases hj' : j ≤ n
      · exact Int.le_trans h (lo j hj')
      · rw [show j = n+1 by omega]; omega
    · refine ⟨i, by omega, ?_, ?_⟩
      · intro j hj
        by_cases hj' : j ≤ n
        · exact lo j hj'
        · rw [show j = n+1 by omega]; omega
      · intro j hji hj
        by_cases hj' : j ≤ n
        · exact last j hji hj'
        · rw [show j = n+1 by omega]; omega

theorem rise {p : Nat} {w : Nat → Bool} (hp : 0 < p) (per : periodic p w)
    (pos : 0 < weight w p) :
    ∃ i, ∀ n, 0 < n → 0 < weight (fun t => w (i+t)) n := by
  obtain ⟨i,hi,lo,last⟩ := chooseLast (weight w) (p-1)
  have bound : ∀ m, weight w i ≤ weight w m ∧ (i < m → weight w i < weight w m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < p
      · exact ⟨lo m (by omega), fun h => last m h (by omega)⟩
      have h := (ih (m-p) (by omega)).1
      have eq := cut w p (m-p)
      rw [show p+(m-p) = m by omega, show (fun t => w (p+t)) = w from
          funext fun t => (Nat.add_comm p t ▸ per t : w (p+t) = w t)] at eq
      omega
  refine ⟨i, fun n hn => ?_⟩
  have h := (bound (i+n)).2 (by omega)
  rw [cut] at h
  omega

def hist (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * hist w n + if w n then 1 else 0

theorem readHist (w : Nat → Bool) (n j : Nat) :
    (hist w n).testBit j = (decide (j < n) && w (n-1-j)) := by
  induction n generalizing j with
  | zero => simp [hist]
  | succ n ih =>
    cases j with
    | zero =>
      rw [hist, Nat.testBit_zero]
      cases h : w n <;> simp [Nat.add_mod,h]
    | succ j =>
      rw [hist, Nat.testBit_succ, show (2 * hist w n + (if w n then 1 else 0)) / 2 = hist w n by
          split <;> omega, ih, show n+1-1-(j+1) = n-1-j by omega]
      simp
def mask (d : Nat) := 2^(d-1) ||| 2^(2*d-1) ||| 2^(3*d-1)

theorem matchMask {x d : Nat} (h : x &&& mask d = mask d) (i : Nat)
    (hi : i = d-1 ∨ i = 2*d-1 ∨ i = 3*d-1) : x.testBit i = true := by
  have hm : (mask d).testBit i = true := by
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have a := congrArg (fun y : Nat => y.testBit i) h
  simp [Nat.testBit_and, hm] at a
  exact a

theorem noHit {w : Nat → Bool} {c p : Nat} (hp : 12 ≤ p)
    (mode : c = p ∨ (c = 0 ∧ 14 < p)) (safe : clean p w)
    (n : Nat) (one : w n = true) : hit c (hist w n) = false := by
  let x := hist w n
  have ok : ∀ d, 1 ≤ d → d ≤ 14 → c ≠ d → (x &&& mask d == mask d) = false := by
    intro d hd hd' hne
    have nz : d % p ≠ 0 := by
      by_cases h : d < p
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ d), Nat.mod_eq_of_lt (by omega : d-p < p)]
        omega
    apply Bool.eq_false_iff.mpr
    intro bad
    have e := matchMask (beq_iff_eq.mp bad)
    have a := e (3*d-1) (by omega)
    have b := e (2*d-1) (by omega)
    have g := e (d-1) (by omega)
    simp only [x,readHist,Bool.and_eq_true,decide_eq_true_eq] at a b g
    apply safe (n-3*d) d nz
    · rw [show n-3*d = n-1-(3*d-1) by omega]; exact a.2
    · rw [show n-3*d+d = n-1-(2*d-1) by omega]; exact b.2
    · rw [show n-3*d+2*d = n-1-(d-1) by omega]; exact g.2
    · rw [show n-3*d+3*d = n by omega]; exact one
  have h1 : (x &&& 7 == 7) = false := by
    exact ok 1 (by decide) (by decide) (by omega)
  have h2 : (x &&& 42 == 42) = false := by
    exact ok 2 (by decide) (by decide) (by omega)
  have h3 : (x &&& 292 == 292) = false := by
    exact ok 3 (by decide) (by decide) (by omega)
  have h4 : (x &&& 2184 == 2184) = false := by
    exact ok 4 (by decide) (by decide) (by omega)
  have h5 : (x &&& 16912 == 16912) = false := by
    exact ok 5 (by decide) (by decide) (by omega)
  have h6 : (x &&& 133152 == 133152) = false := by
    exact ok 6 (by decide) (by decide) (by omega)
  have h7 : (x &&& 1056832 == 1056832) = false := by
    exact ok 7 (by decide) (by decide) (by omega)
  have h8 : (x &&& 8421504 == 8421504) = false := by
    exact ok 8 (by decide) (by decide) (by omega)
  have h9 : (x &&& 67240192 == 67240192) = false := by
    exact ok 9 (by decide) (by decide) (by omega)
  have h10 : (x &&& 537395712 == 537395712) = false := by
    exact ok 10 (by decide) (by decide) (by omega)
  have h11 : (x &&& 4297065472 == 4297065472) = false := by
    exact ok 11 (by decide) (by decide) (by omega)
  have h12 : (c != 12 && (x &&& 34368129024 == 34368129024)) = false := by
    by_cases h : c = 12
    · simp [h]
    · rw [show (c != 12) = true by simp [h], Bool.true_and]
      exact ok 12 (by decide) (by decide) (by omega)
  have h13 : (c != 13 && (x &&& 274911465472 == 274911465472)) = false := by
    by_cases h : c = 13
    · simp [h]
    · rw [show (c != 13) = true by simp [h], Bool.true_and]
      exact ok 13 (by decide) (by decide) (by omega)
  have h14 : (c != 14 && (x &&& 2199157481472 == 2199157481472)) = false := by
    by_cases h : c = 14
    · simp [h]
    · rw [show (c != 14) = true by simp [h], Bool.true_and]
      exact ok 14 (by decide) (by decide) (by omega)
  change hit c x = false
  simp only [hit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,Bool.false_or]
theorem oldBit {w : Nat → Bool} {c p : Nat} (hp : 12 ≤ p)
    (mode : c = p ∨ (c = 0 ∧ 14 < p)) (per : periodic p w)
    (n : Nat) (h : (c == 0 || decide (n < c)) = false) :
    (hist w n).testBit (c-1) = w n := by
  simp at h
  have cp : c = p := by omega
  rw [cp, readHist, show decide (p-1 < n) = true by simp; omega, Bool.true_and,
    show n-1-(p-1) = n-p by omega]
  have e := per (n-p)
  rw [show n-p+p = n by omega] at e
  exact e.symm

theorem survives {w : Nat → Bool} {c p : Nat} (hp : 12 ≤ p)
    (mode : c = p ∨ (c = 0 ∧ 14 < p)) (per : periodic p w) (safe : clean p w)
    (pos : ∀ n, 0 < n → 0 < weight w n)
    (fuel n s : Nat) (hs : weight w n = s) : dead c fuel n (hist w n) s = false := by
  induction fuel generalizing n s with
  | zero => rfl
  | succ k ih =>
    have h := step w n
    have g := pos (n+1) (by omega)
    have old := oldBit hp mode per n
    cases b : w n with
    | false =>
      rw [b] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have zero := ih (n+1) (s-8) (by omega)
      rw [hist, b] at zero
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at zero
      have skip : (! (c == 0 || decide (n < c)) && (hist w n).testBit (c-1)) = false := by
        cases e : (c == 0 || decide (n < c))
        · simp [old e, b]
        · rfl
      rw [dead]
      simp only [show decide (s ≤ 8) = false by simp; omega, skip, zero, Bool.false_or, Bool.false_and]
    | true =>
      simp only [b, ↓reduceIte] at h
      have one := ih (n+1) (s+9) (by omega)
      simp only [hist, b, ↓reduceIte] at one
      have skip : (! (c == 0 || decide (n < c)) && !(hist w n).testBit (c-1)) = false := by
        cases e : (c == 0 || decide (n < c))
        · simp [old e,b]
        · rfl
      rw [dead]
      simp only [noHit hp mode safe n b, skip, one, Bool.false_or, Bool.and_false]

theorem allPeriods {p : Nat} {w : Nat → Bool} (hp : 12 ≤ p) (per : periodic p w)
    (safe : clean p w) : 17 * count w p ≤ 8 * p := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨i,pos⟩ := rise (by omega : 0 < p) per (by unfold weight; omega)
  let u := fun t => w (i+t)
  have per' : periodic p u := fun t => by
    change w (i+(t+p)) = w (i+t)
    rw [← Nat.add_assoc, per (i+t)]
  have safe' : clean p u := by
    intro a d hd
    simp only [u, ← Nat.add_assoc]
    exact safe (i+a) d hd
  have no : ∀ c, c = p ∨ (c = 0 ∧ 14 < p) → dead c 126 0 0 0 = false := by
    intro c mode
    exact survives hp mode per' safe' pos 126 0 0 (by simp [weight, count])
  have h := small
  simp only [Bool.and_eq_true] at h
  by_cases h15 : 14 < p
  · have e := no 0 (by omega)
    rw [large] at e
    exact Bool.noConfusion e
  rcases (show p = 12 ∨ p = 13 ∨ p = 14 by omega) with e | e | e
  · exact Bool.noConfusion ((no 12 (by omega)).symm.trans h.1.1)
  · exact Bool.noConfusion ((no 13 (by omega)).symm.trans h.1.2)
  · exact Bool.noConfusion ((no 14 (by omega)).symm.trans h.2)

def word (p x i : Nat) : Bool := x.testBit (i % p)

theorem repeats (p x : Nat) : periodic p (word p x) := by
  intro i
  simp [word, Nat.add_mod_right]

def four (w : Nat → Bool) (a d : Nat) : Bool :=
  w a && w (a+d) && w (a+2*d) && w (a+3*d)

def avoids (D : Nat) (w : Nat → Bool) :=
  ∀ a d, 0 < d → d ≤ D → four w a d = false

def test (p x D : Nat) : Bool :=
  (List.range p).all fun a =>
    (List.range D).all fun i => !(four (word p x) a (i+1))

theorem reduce (p x a d : Nat) :
    four (word p x) a d = four (word p x) (a%p) (d%p) := by
  have f (j : Nat) : (a + j*d) % p = (a%p + j*(d%p)) % p := by
    rw [Nat.add_mod a (j*d) p, Nat.add_mod (a%p) (j*(d%p)) p,
      Nat.mul_mod j d p, Nat.mul_mod j (d%p) p]
    simp
  have e := f 1
  simp only [Nat.one_mul] at e
  simp only [four, word, Nat.mod_mod,e,f 2,f 3]

theorem safeTest (p x D : Nat) (hp : 0 < p) (h : test p x D = true) :
    avoids D (word p x) := by
  intro a d hd hD
  simp only [test, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have e := h (a%p) (Nat.mod_lt _ hp) (d-1) (by omega)
  rw [show d-1+1=d by omega] at e
  rw [reduce p x (a%p) d, Nat.mod_mod] at e
  rw [reduce]
  exact e

def best := word 17 29719
def at11 := word 56 1255889009336759
def at13 := word 140 709044500653746165852195990894972380557786

theorem achieve : periodic 17 best ∧ clean 17 best ∧ count best 17 = 8 := by
  refine ⟨repeats _ _, ?_, by decide +kernel⟩
  have h : avoids 16 best := safeTest 17 29719 16 (by decide) (by decide +kernel)
  intro a d nz f g i j
  have hd : d % 17 < 17 := Nat.mod_lt _ (by decide)
  have b : four best a d = false := (reduce _ _ _ _).trans
    (h (a%17) (d%17) (by omega) (by omega))
  simp [four,f,g,i,j] at b

theorem escape11 :
    periodic 56 at11 ∧ avoids 11 at11 ∧ count at11 56 = 27 ∧ four at11 1 12 = true ∧
    ∀ p w, 11 < p → periodic p w → clean p w → 56 * count w p < 27 * p := by
  refine ⟨repeats _ _, safeTest _ _ _ (by decide) (by decide +kernel),
    by decide +kernel, by decide +kernel, ?_⟩
  intro p w hp per safe
  have := allPeriods hp per safe
  omega

theorem escape12and13 :
    periodic 140 at13 ∧ avoids 13 at13 ∧ count at13 140 = 66 ∧ four at13 1 14 = true ∧
    ∀ p w, 12 < p → periodic p w → clean p w → 140 * count w p < 66 * p := by
  refine ⟨repeats _ _, safeTest _ _ _ (by decide) (by decide +kernel),
    by decide +kernel, by decide +kernel, ?_⟩
  intro p w hp per safe
  have := allPeriods (by omega : 12 ≤ p) per safe
  omega

#print axioms allPeriods
#print axioms achieve
#print axioms escape11
#print axioms escape12and13
end Escape
