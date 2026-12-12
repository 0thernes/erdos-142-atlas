import Init

/-!
# Exact cutoff doubling, D = 26..42

We maximize the density of a periodic binary word avoiding triples of
differences 1 through D. The Atlas identifies this maximum with β₃(D).
The only external hypotheses below are upper bounds on every admissible
periodic word at the ten indicated cutoffs. Their Atlas BOUND_ZOO IDs, in
order, are B052, ASB10, ASB11, ASB12, ASB13, ASB14, NW11B1, NW14B1,
NW14B2 and AG21B8. The lower witnesses and ratio arithmetic are checked
here. No upper certificate or asymptotic theorem is asserted by this file.
-/

namespace P23Doubling

abbrev Frac := Nat × Nat

/-- A residue set is the support of a word repeated with period p.
Checking a start in the support suffices, including wraparound. -/
abbrev Good (p : Nat) (s : List Nat) (D : Nat) : Prop :=
  0 < p ∧ s.Nodup ∧ (∀ x ∈ s, x < p) ∧
    ∀ x ∈ s, ∀ e : Fin D,
      ¬ ((x + (e.val + 1)) % p ∈ s ∧ (x + 2 * (e.val + 1)) % p ∈ s)

theorem Good.weaken {p D E : Nat} {s : List Nat} (h : Good p s E) (le : D ≤ E) :
    Good p s D := by
  obtain ⟨hp, hn, hs, ha⟩ := h
  exact ⟨hp, hn, hs, fun x hx e => ha x hx ⟨e.val, Nat.lt_of_lt_of_le e.isLt le⟩⟩

/-- Each lower bound is attained by some actual word.
The upper bound is quantified over *all* periods. -/
def Encloses (D : Nat) (lo hi : Frac) : Prop :=
  0 < lo.2 ∧ 0 < hi.2 ∧
    (∃ p s, Good p s D ∧ s.length * lo.2 = lo.1 * p) ∧
    (∀ p s, Good p s D → s.length * hi.2 ≤ hi.1 * p)

structure Block where
  first : Nat
  last : Nat
  lo : Frac
  hi : Frac
  sites : List Nat

-- Each period equals last + 1. See check_doubling.py for witness sources.
def block (i : Fin 10) : Block :=
  match i.val with
  | 0 => ⟨26, 26, (8,27), (8,27), [0,1,3,4,9,10,12,13]⟩
  | 1 => ⟨27, 27, (2,7), (2,7), [0,1,3,4,9,10,12,13]⟩
  | 2 => ⟨28, 28, (8,29), (8,29), [0,1,3,4,9,10,12,13]⟩
  | 3 => ⟨29, 36, (10,37), (10,37), [0,1,3,7,17,24,25,28,29,35]⟩
  | 4 => ⟨37, 38, (10,39), (10,39), [0,1,3,7,17,25,26,29,30,37]⟩
  | 5 => ⟨39, 51, (3,13), (3,13), [0,1,3,7,8,10,18,32,37,38,41,43]⟩
  | 6 => ⟨52, 64, (14,65), (14,65), [0,1,7,8,17,18,21,22,31,32,38,39,51,53]⟩
  | 7 => ⟨65, 68, (14,69), (14,69), [0,4,9,11,17,20,27,28,35,38,44,46,51,55]⟩
  | 8 => ⟨69, 84, (1,5), (1,5), [0,2,6,11,13,14,18,29,32,33,38,39,41,42,54,61,77]⟩
  | _ => ⟨85, 90, (17,91), (5,26), [0,5,9,12,14,20,30,33,34,37,39,47,49,53,83,88,90]⟩

def slot (d : Nat) : Fin 10 :=
  if d ≤ 26 then 0 else if d ≤ 27 then 1 else if d ≤ 28 then 2 else
  if d ≤ 36 then 3 else if d ≤ 38 then 4 else if d ≤ 51 then 5 else
  if d ≤ 64 then 6 else if d ≤ 68 then 7 else if d ≤ 84 then 8 else 9

abbrev row (d : Nat) := block (slot d)

-- All ten lower witnesses are unconditional here.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem witnesses : ∀ i : Fin 10,
    0 < (block i).lo.2 ∧ 0 < (block i).hi.2 ∧
    Good ((block i).last + 1) (block i).sites (block i).last ∧
    (block i).sites.length * (block i).lo.2 = (block i).lo.1 * ((block i).last + 1) := by
  decide +kernel

/-- External input for one block, at its smallest cutoff only. -/
def Upper (i : Fin 10) : Prop :=
  ∀ p s, Good p s (block i).first → s.length * (block i).hi.2 ≤ (block i).hi.1 * p

theorem covers : ∀ t : Fin 65,
    (row (26 + t.val)).first ≤ 26 + t.val ∧ 26 + t.val ≤ (row (26 + t.val)).last := by
  decide +kernel

theorem enclosure {d : Nat} (a : 26 ≤ d) (b : d ≤ 90) (cap : Upper (slot d)) :
    Encloses d (row d).lo (row d).hi := by
  have h := covers ⟨d - 26, by omega⟩
  change (row (26 + (d - 26))).first ≤ 26 + (d - 26) ∧
    26 + (d - 26) ≤ (row (26 + (d - 26))).last at h
  rw [show 26 + (d - 26) = d by omega] at h
  obtain ⟨hl, hu, hw, hc⟩ := witnesses (slot d)
  exact ⟨hl, hu, ⟨_, _, hw.weaken h.2, hc⟩, fun p s hs => cap p s (hs.weaken h.1)⟩

/-- q = y / x, with positive inputs and q in lowest terms. -/
abbrev Quotient (x y q : Frac) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ 0 < y.1 ∧ 0 < y.2 ∧ 0 < q.1 ∧ 0 < q.2 ∧
  Nat.gcd q.1 q.2 = 1 ∧ q.1 * y.2 * x.1 = q.2 * y.1 * x.2

def ratio (d : Nat) : Frac :=
  if d < 26 then (0,1) else if d = 26 then (189,260) else
  if d = 27 then (49,65) else if d = 28 then (203,260) else
  if d ≤ 32 then (259,325) else if d ≤ 34 then (259,345) else
  if d ≤ 36 then (37,50) else if d ≤ 38 then (39,50) else
  if d ≤ 42 then (13,15) else (0,1)

abbrev Arithmetic (d : Nat) : Prop :=
  (row d).lo = (row d).hi ∧ (row (2*d)).lo = (row (2*d)).hi ∧
  Quotient (row d).lo (row (2*d)).lo (ratio d)

theorem arithmetic : ∀ t : Fin 17, Arithmetic (26 + t.val) := by decide +kernel

/-- Only the two relevant upper bounds are needed in each row. -/
theorem exact_doubling {d : Nat} (a : 26 ≤ d) (b : d ≤ 42)
    (h : Upper (slot d)) (k : Upper (slot (2*d))) :
    Encloses d (row d).lo (row d).lo ∧
    Encloses (2*d) (row (2*d)).lo (row (2*d)).lo ∧
    Quotient (row d).lo (row (2*d)).lo (ratio d) := by
  have t : Arithmetic (26 + (d - 26)) := arithmetic ⟨d - 26, by omega⟩
  rw [show 26 + (d - 26) = d by omega] at t
  have e := enclosure a (by omega) h
  have f := enclosure (d := 2*d) (by omega) (by omega) k
  rw [← t.1] at e
  rw [← t.2.1] at f
  exact ⟨e, f, t.2.2⟩

/-- The next three doubled cutoffs are covered only by a two-sided bound. -/
theorem next_three {d : Nat} (a : 43 ≤ d) (b : d ≤ 45)
    (h : Upper (slot d)) (k : Upper (slot (2*d))) :
    Encloses d (3,13) (3,13) ∧ Encloses (2*d) (17,91) (5,26) ∧
    Quotient (3,13) (17,91) (17,21) ∧ Quotient (3,13) (5,26) (5,6) := by
  have e := enclosure (d := d) (by omega) (by omega) h
  have f := enclosure (d := 2*d) (by omega) (by omega) k
  have splitD : d = 43 ∨ d = 44 ∨ d = 45 := by omega
  rcases splitD with rfl | rfl | rfl <;> exact ⟨e, f, by decide, by decide⟩

/-- For any rational in the next enclosure, every exact ratio from 26 to
38 lies strictly below it, and every ratio from 39 to 42 lies above it.
The last two inequalities clear the denominators of
1/30 ≤ 13/15 - a/b ≤ 2/35, without truncated natural subtraction. -/
theorem separation {a b : Nat} (hb : 0 < b)
    (hl : 17 * b ≤ 21 * a) (hu : 6 * a ≤ 5 * b) :
    (∀ d : Nat, 26 ≤ d → d ≤ 38 → (ratio d).1 * b < a * (ratio d).2) ∧
    (∀ d : Nat, 39 ≤ d → d ≤ 42 → a * (ratio d).2 < (ratio d).1 * b) ∧
    15 * b + 30 * 15 * a ≤ 30 * 13 * b ∧
    35 * 13 * b ≤ 35 * 15 * a + 2 * 15 * b := by
  refine ⟨?_, ?_, by omega, by omega⟩
  all_goals
    intro d hd kd
    unfold ratio
    repeat' split
    all_goals omega

#print axioms witnesses
#print axioms arithmetic
#print axioms exact_doubling
#print axioms next_three

#print axioms separation

end P23Doubling
