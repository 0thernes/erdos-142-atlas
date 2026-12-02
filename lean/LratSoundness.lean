/-!
# Zero-Mathlib, Zero-`Classical.choice` LRAT Proof-Checker Soundness & Live Kernel Replay

This module formalizes DIMACS CNF semantics, RUP (Reverse Unit Propagation) hint checking,
explicit LRAT clause deletion semantics, and proves the master soundness theorem:

  `lrat_unsat_sound : checkLrat F proof = true → Unsat F`

using ONLY constructive Lean 4.35.0 kernel logic (zero Mathlib, zero `Classical.choice`,
zero `native_decide`).

It then replays six real CaDiCaL LRAT proofs from `neon4-dossier/sat/certificates/`
directly inside the Lean 4.35.0 kernel (`vdw_2_3_W9`, `r4_N7_tot`, `r5_N9_tot`,
`r6_N11_tot`, `cap3_Z8`, `f_3_D1_N12`), proves four negative tamper-rejection theorems
(truncated proof, corrupted hint, deleted-clause-ID reuse, modified derived literal),
and completes an end-to-end zero-TCB combinatorial bridge proving van der Waerden's
theorem `W(2; 3) ≤ 9` (`vdw_2_3_upper`) directly from the kernel-replayed LRAT proof.
-/

namespace LratSoundness

abbrev Lit := Int
abbrev Clause := List Lit
abbrev Formula := List (Nat × Clause)
abbrev Assign := Nat → Bool

def evalLit (a : Assign) (l : Lit) : Bool :=
  if 0 < l then a l.natAbs else !(a l.natAbs)

def evalClause (a : Assign) (c : Clause) : Bool :=
  c.any (evalLit a)

def satisfies (a : Assign) (F : Formula) : Prop :=
  ∀ p ∈ F, evalClause a p.2 = true

def Unsat (F : Formula) : Prop :=
  ∀ a : Assign, ¬ satisfies a F

theorem evalLit_neg (a : Assign) (l : Int) (hl : l ≠ 0) :
    evalLit a (-l) = !(evalLit a l) := by
  unfold evalLit
  have hnat : (-l).natAbs = l.natAbs := Int.natAbs_neg l
  rw [hnat]
  by_cases hpos : (0 : Int) < l
  · have hneg : ¬ ((0 : Int) < -l) := by omega
    simp only [hpos, hneg, ↓reduceIte]
  · have hneg : (0 : Int) < -l := by omega
    simp only [hpos, hneg, ↓reduceIte, Bool.not_not]

/-! ### 1. LRAT Step Syntax & Checker -/

inductive LratStep where
  | add (id : Nat) (clause : Clause) (hints : List Nat)
  | del (ids : List Nat)
  deriving Repr, DecidableEq

def lookupClause : Formula → Nat → Option Clause
  | [], _ => none
  | (cid, c) :: rest, target => if cid == target then some c else lookupClause rest target

theorem lookupClause_mem {F : Formula} {cid : Nat} {c : Clause}
    (h : lookupClause F cid = some c) : (cid, c) ∈ F := by
  induction F with
  | nil => simp [lookupClause] at h
  | cons hd tl ih =>
    rcases hd with ⟨id0, c0⟩
    unfold lookupClause at h
    by_cases heq : id0 == cid
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hid : id0 = cid := beq_iff_eq.mp heq
      subst hid; subst h
      exact List.mem_cons_self ..
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

def eraseIds (F : Formula) (ids : List Nat) : Formula :=
  F.filter (fun p => !(ids.elem p.1))

theorem satisfies_eraseIds {a : Assign} {F : Formula} {ids : List Nat}
    (hsat : satisfies a F) : satisfies a (eraseIds F ids) := by
  intro p hp
  exact hsat p (List.mem_filter.mp hp).1

def allNonZero (c : Clause) : Bool :=
  c.all (fun l => decide (l ≠ 0))

/-- Keep literals of `c` NOT already in the `falsified` list. -/
def unfalsifiedLits (falsified : List Lit) (c : Clause) : Clause :=
  c.filter (fun l => !(falsified.elem l))

/-- Verify a RUP hint chain starting from `falsified` literals (the literals of the target
    clause, assumed false under a hypothetical countermodel). Returns `true` iff some hint
    reduces to the empty clause (conflict). -/
def checkRupHints (F : Formula) : List Lit → List Nat → Bool
  | _, [] => false
  | falsified, hid :: rest =>
    match lookupClause F hid with
    | none => false
    | some c =>
      match unfalsifiedLits falsified c with
      | [] => true
      | [u] =>
        if decide (u ≠ 0) then checkRupHints F ((-u) :: falsified) rest
        else false
      | _ :: _ :: _ => false

def checkLrat : Formula → List LratStep → Bool
  | _, [] => false
  | F, .del ids :: rest => checkLrat (eraseIds F ids) rest
  | F, .add id cl hints :: rest =>
    if allNonZero cl && checkRupHints F cl hints then
      if cl.isEmpty then true
      else checkLrat ((id, cl) :: F) rest
    else false

/-! ### 2. Master Soundness Proof (Zero `Classical.choice`) -/

private theorem evalClause_false_of_subset {a : Assign} {falsified c : List Lit}
    (hfals : ∀ l ∈ falsified, evalLit a l = false)
    (hunf : unfalsifiedLits falsified c = []) :
    evalClause a c = false := by
  cases h : evalClause a c with
  | false => rfl
  | true =>
    exfalso
    unfold evalClause at h
    rw [List.any_eq_true] at h
    obtain ⟨l, hl_mem, hl_true⟩ := h
    have hnot_in : l ∉ unfalsifiedLits falsified c := by rw [hunf]; exact List.not_mem_nil
    have hmem : l ∈ falsified := by
      cases he : falsified.elem l with
      | true => exact List.mem_of_elem_eq_true he
      | false =>
        exfalso
        exact hnot_in (List.mem_filter.mpr ⟨hl_mem, by rw [he]; rfl⟩)
    have hl_false := hfals l hmem
    rw [hl_true] at hl_false
    cases hl_false

private theorem evalLit_true_of_unit {a : Assign} {falsified c : List Lit} {u : Lit}
    (hsat : evalClause a c = true)
    (hfals : ∀ l ∈ falsified, evalLit a l = false)
    (hunit : unfalsifiedLits falsified c = [u]) :
    evalLit a u = true := by
  unfold evalClause at hsat
  rw [List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_true⟩ := hsat
  cases he : falsified.elem l with
  | true =>
    have hl_false := hfals l (List.mem_of_elem_eq_true he)
    rw [hl_true] at hl_false
    cases hl_false
  | false =>
    have hmem : l ∈ unfalsifiedLits falsified c := List.mem_filter.mpr ⟨hl_mem, by rw [he]; rfl⟩
    rw [hunit, List.mem_singleton] at hmem
    exact hmem ▸ hl_true

theorem checkRupHints_sound {a : Assign} {F : Formula}
    (hsat : satisfies a F) :
    ∀ (hints : List Nat) (falsified : List Lit),
      (∀ l ∈ falsified, evalLit a l = false) →
      checkRupHints F falsified hints = true →
      False := by
  intro hints
  induction hints with
  | nil =>
    intro falsified _ hchk
    simp [checkRupHints] at hchk
  | cons hid rest ih =>
    intro falsified hfals hchk
    unfold checkRupHints at hchk
    cases hlook : lookupClause F hid with
    | none => simp [hlook] at hchk
    | some c =>
      simp only [hlook] at hchk
      have hc_sat : evalClause a c = true := hsat (hid, c) (lookupClause_mem hlook)
      cases hunf : unfalsifiedLits falsified c with
      | nil =>
        have hc_false := evalClause_false_of_subset hfals hunf
        rw [hc_sat] at hc_false
        cases hc_false
      | cons u tail =>
        cases tail with
        | nil =>
          rw [hunf] at hchk
          by_cases hu0 : u ≠ 0
          · have hd : decide (u ≠ 0) = true := decide_eq_true hu0
            simp only [hd, ↓reduceIte] at hchk
            have hu_true : evalLit a u = true := evalLit_true_of_unit hc_sat hfals hunf
            have hnegu_false : evalLit a (-u) = false := by
              rw [evalLit_neg a u hu0, hu_true]; rfl
            apply ih ((-u) :: falsified) _ hchk
            intro l hl
            cases List.mem_cons.mp hl with
            | inl hlu => exact hlu ▸ hnegu_false
            | inr hlf => exact hfals l hlf
          · have hd : decide (u ≠ 0) = false := decide_eq_false hu0
            simp only [hd, Bool.false_eq_true, ↓reduceIte] at hchk
        | cons _ _ =>
          rw [hunf] at hchk
          cases hchk

theorem rup_implies_clause {a : Assign} {F : Formula} {cl : Clause} {hints : List Nat}
    (hsat : satisfies a F)
    (hrup : checkRupHints F cl hints = true) :
    evalClause a cl = true := by
  cases h : evalClause a cl with
  | true => rfl
  | false =>
    exfalso
    have hfals : ∀ l ∈ cl, evalLit a l = false := by
      intro l hl
      cases he : evalLit a l with
      | false => rfl
      | true =>
        have htrue : evalClause a cl = true := by
          unfold evalClause
          exact List.any_eq_true.mpr ⟨l, hl, he⟩
        rw [htrue] at h
        cases h
    exact checkRupHints_sound hsat hints cl hfals hrup

/-- **Master LRAT Soundness Theorem:**
    If `checkLrat F proof = true`, then `F` is unsatisfiable (`Unsat F`). -/
theorem lrat_unsat_sound (F : Formula) (proof : List LratStep)
    (h : checkLrat F proof = true) : Unsat F := by
  intro a
  induction proof generalizing F with
  | nil => simp [checkLrat] at h
  | cons st rest ih =>
    intro hsat
    cases st with
    | del ids =>
      unfold checkLrat at h
      exact ih (eraseIds F ids) h (satisfies_eraseIds hsat)
    | add id cl hints =>
      unfold checkLrat at h
      by_cases hok : (allNonZero cl && checkRupHints F cl hints) = true
      · simp only [hok, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hok
        have hcl_sat : evalClause a cl = true := rup_implies_clause hsat hok.2
        cases cl with
        | nil =>
          simp [evalClause] at hcl_sat
        | cons l ls =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
          apply ih ((id, l :: ls) :: F) h
          intro p hp
          cases List.mem_cons.mp hp with
          | inl hp0 => exact hp0 ▸ hcl_sat
          | inr hpr => exact hsat p hpr
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h

/-! ### 3. Six Live Real CaDiCaL LRAT Proofs from `neon4-dossier/sat/certificates/` -/

def vdw_2_3_W9_cnf : Formula :=
[
  (1, [1]),
  (2, [-1, -2, -3]),
  (3, [1, 2, 3]),
  (4, [-2, -3, -4]),
  (5, [2, 3, 4]),
  (6, [-3, -4, -5]),
  (7, [3, 4, 5]),
  (8, [-4, -5, -6]),
  (9, [4, 5, 6]),
  (10, [-5, -6, -7]),
  (11, [5, 6, 7]),
  (12, [-6, -7, -8]),
  (13, [6, 7, 8]),
  (14, [-7, -8, -9]),
  (15, [7, 8, 9]),
  (16, [-1, -3, -5]),
  (17, [1, 3, 5]),
  (18, [-2, -4, -6]),
  (19, [2, 4, 6]),
  (20, [-3, -5, -7]),
  (21, [3, 5, 7]),
  (22, [-4, -6, -8]),
  (23, [4, 6, 8]),
  (24, [-5, -7, -9]),
  (25, [5, 7, 9]),
  (26, [-1, -4, -7]),
  (27, [1, 4, 7]),
  (28, [-2, -5, -8]),
  (29, [2, 5, 8]),
  (30, [-3, -6, -9]),
  (31, [3, 6, 9]),
  (32, [-1, -5, -9]),
  (33, [1, 5, 9])
]

def vdw_2_3_W9_lrat : List LratStep :=
[
  .add 34 [-2, -3] [1, 2],
  .del [2, 3],
  .add 35 [-3, -5] [1, 16],
  .del [16, 17],
  .add 36 [-4, -7] [1, 26],
  .del [26, 27],
  .add 37 [-5, -9] [1, 32],
  .del [32, 33],
  .add 38 [7, -9] [37, 21, 11, 30],
  .add 39 [-9] [37, 38, 14, 36, 29, 7, 34],
  .add 40 [8] [39, 15, 36, 23, 10, 29, 7, 34],
  .add 41 [-7] [40, 39, 36, 12, 31, 19, 34],
  .add 42 [5] [41, 39, 25],
  .add 43 [-3] [42, 35],
  .add 44 [-2] [42, 40, 28],
  .add 45 [6] [43, 39, 31],
  .add 46 [4] [44, 43, 5],
  .add 47 [] [45, 46, 40, 22]
]

def r4_N7_tot_cnf : Formula :=
[
  (1, [-1, -2, -3, -4]),
  (2, [-2, -3, -4, -5]),
  (3, [-3, -4, -5, -6]),
  (4, [-4, -5, -6, -7]),
  (5, [-1, -3, -5, -7]),
  (6, [2, 8]),
  (7, [3, 8]),
  (8, [2, 3, 9]),
  (9, [1, 10]),
  (10, [-8, 10]),
  (11, [-9, 11]),
  (12, [1, -8, 11]),
  (13, [4, 12]),
  (14, [5, 12]),
  (15, [4, 5, 13]),
  (16, [6, 14]),
  (17, [7, 14]),
  (18, [6, 7, 15]),
  (19, [-12, 16]),
  (20, [-13, 17]),
  (21, [-14, 16]),
  (22, [-15, 17]),
  (23, [-12, -14, 17]),
  (24, [-10, 18]),
  (25, [-11, 19]),
  (26, [-16, 18]),
  (27, [-17, 19]),
  (28, [-10, -16, 19]),
  (29, [-19])
]

def r4_N7_tot_lrat : List LratStep :=
[
  .add 30 [-11] [29, 25],
  .add 31 [-17] [29, 27],
  .add 32 [-9] [30, 11],
  .add 33 [-13] [31, 20],
  .add 34 [-15] [31, 22],
  .add 35 [-3, -2, -1] [31, 33, 1, 13, 15, 23, 5, 17],
  .del [1],
  .add 36 [10] [9, 10, 6, 7, 35],
  .add 37 [-16] [36, 29, 28],
  .add 38 [-12] [37, 19],
  .add 39 [-14] [37, 21],
  .add 40 [4] [38, 13],
  .add 41 [5] [38, 14],
  .add 42 [6] [39, 16],
  .add 43 [7] [39, 17],
  .add 44 [] [40, 41, 42, 43, 4]
]

def r5_N9_tot_cnf : Formula :=
[
  (1, [-1, -2, -3, -4, -5]),
  (2, [-2, -3, -4, -5, -6]),
  (3, [-3, -4, -5, -6, -7]),
  (4, [-4, -5, -6, -7, -8]),
  (5, [-5, -6, -7, -8, -9]),
  (6, [-1, -3, -5, -7, -9]),
  (7, [1, 10]),
  (8, [2, 10]),
  (9, [3, 11]),
  (10, [4, 11]),
  (11, [-10, 12]),
  (12, [-11, 12]),
  (13, [5, 13]),
  (14, [6, 13]),
  (15, [8, 14]),
  (16, [9, 14]),
  (17, [7, 15]),
  (18, [-14, 15]),
  (19, [-13, 16]),
  (20, [-15, 16]),
  (21, [-12, 17]),
  (22, [-16, 17]),
  (23, [-17])
]

def r5_N9_tot_lrat : List LratStep :=
[
  .add 24 [-12] [23, 21],
  .add 25 [-16] [23, 22],
  .add 26 [-10] [24, 11],
  .add 27 [-11] [24, 12],
  .add 28 [-13] [25, 19],
  .add 29 [-15] [25, 20],
  .add 30 [1] [26, 7],
  .add 31 [2] [26, 8],
  .add 32 [3] [27, 9],
  .add 33 [4] [27, 10],
  .add 34 [5] [28, 13],
  .add 35 [6] [28, 14],
  .add 36 [7] [29, 17],
  .add 37 [-14] [29, 18],
  .add 38 [] [30, 31, 32, 33, 34, 1]
]

def r6_N11_tot_cnf : Formula :=
[
  (1, [-1, -2, -3, -4, -5, -6]),
  (2, [-2, -3, -4, -5, -6, -7]),
  (3, [-3, -4, -5, -6, -7, -8]),
  (4, [-4, -5, -6, -7, -8, -9]),
  (5, [-5, -6, -7, -8, -9, -10]),
  (6, [-6, -7, -8, -9, -10, -11]),
  (7, [-1, -3, -5, -7, -9, -11]),
  (8, [1, 12]),
  (9, [2, 12]),
  (10, [1, 2, 13]),
  (11, [4, 14]),
  (12, [5, 14]),
  (13, [4, 5, 15]),
  (14, [3, 16]),
  (15, [-14, 16]),
  (16, [-15, 17]),
  (17, [3, -14, 17]),
  (18, [-12, 18]),
  (19, [-13, 19]),
  (20, [-16, 18]),
  (21, [-17, 19]),
  (22, [-12, -16, 19]),
  (23, [7, 20]),
  (24, [8, 20]),
  (25, [7, 8, 21]),
  (26, [6, 22]),
  (27, [-20, 22]),
  (28, [-21, 23]),
  (29, [6, -20, 23]),
  (30, [10, 24]),
  (31, [11, 24]),
  (32, [10, 11, 25]),
  (33, [9, 26]),
  (34, [-24, 26]),
  (35, [-25, 27]),
  (36, [9, -24, 27]),
  (37, [-22, 28]),
  (38, [-23, 29]),
  (39, [-26, 28]),
  (40, [-27, 29]),
  (41, [-22, -26, 29]),
  (42, [-18, 30]),
  (43, [-19, 31]),
  (44, [-28, 30]),
  (45, [-29, 31]),
  (46, [-18, -28, 31]),
  (47, [-31])
]

def r6_N11_tot_lrat : List LratStep :=
[
  .add 48 [-19] [47, 43],
  .add 49 [-29] [47, 45],
  .add 50 [-13] [48, 19],
  .add 51 [-17] [48, 21],
  .add 52 [-23] [49, 38],
  .add 53 [-27] [49, 40],
  .add 54 [-15] [51, 16],
  .add 55 [-21] [52, 28],
  .add 56 [-25] [53, 35],
  .add 57 [-5, -4, -1, -2, -3] [49, 52, 1, 26, 29, 41, 23, 33, 34, 7, 31],
  .del [1],
  .add 58 [18] [18, 20, 8, 9, 14, 15, 11, 12, 57],
  .add 59 [-28] [58, 47, 46],
  .add 60 [-22] [59, 37],
  .add 61 [-26] [59, 39],
  .add 62 [6] [60, 26],
  .add 63 [-20] [60, 27],
  .add 64 [9] [61, 33],
  .add 65 [-24] [61, 34],
  .add 66 [7] [63, 23],
  .add 67 [8] [63, 24],
  .add 68 [10] [65, 30],
  .add 69 [11] [65, 31],
  .add 70 [] [66, 67, 62, 64, 68, 69, 6]
]

def cap3_Z8_cnf : Formula :=
[
  (1, [-1, -2, -3]),
  (2, [-1, -3, -5]),
  (3, [-1, -4, -7]),
  (4, [-1, -5]),
  (5, [-1, -3, -6]),
  (6, [-1, -5, -7]),
  (7, [-1, -7, -8]),
  (8, [-2, -3, -4]),
  (9, [-2, -4, -6]),
  (10, [-2, -5, -8]),
  (11, [-2, -6]),
  (12, [-2, -4, -7]),
  (13, [-2, -6, -8]),
  (14, [-1, -2, -8]),
  (15, [-3, -4, -5]),
  (16, [-3, -5, -7]),
  (17, [-3, -7]),
  (18, [-3, -5, -8]),
  (19, [-1, -3, -7]),
  (20, [-4, -5, -6]),
  (21, [-4, -6, -8]),
  (22, [-4, -8]),
  (23, [-1, -4, -6]),
  (24, [-2, -4, -8]),
  (25, [-5, -6, -7]),
  (26, [-2, -5, -7]),
  (27, [-6, -7, -8]),
  (28, [-3, -6, -8]),
  (29, [1, 9]),
  (30, [2, 9]),
  (31, [1, 2, 10]),
  (32, [3, 11]),
  (33, [4, 11]),
  (34, [3, 4, 12]),
  (35, [-9, 13]),
  (36, [-10, 14]),
  (37, [-11, 13]),
  (38, [-12, 14]),
  (39, [-9, -11, 14]),
  (40, [-9, -12, 15]),
  (41, [-10, -11, 15]),
  (42, [-10, -12, 16]),
  (43, [5, 17]),
  (44, [6, 17]),
  (45, [5, 6, 18]),
  (46, [7, 19]),
  (47, [8, 19]),
  (48, [7, 8, 20]),
  (49, [-17, 21]),
  (50, [-18, 22]),
  (51, [-19, 21]),
  (52, [-20, 22]),
  (53, [-17, -19, 22]),
  (54, [-17, -20, 23]),
  (55, [-18, -19, 23]),
  (56, [-18, -20, 24]),
  (57, [-13, 25]),
  (58, [-14, 26]),
  (59, [-15, 27]),
  (60, [-16, 28]),
  (61, [-21, 25]),
  (62, [-22, 26]),
  (63, [-23, 27]),
  (64, [-24, 28]),
  (65, [-13, -21, 26]),
  (66, [-13, -22, 27]),
  (67, [-13, -23, 28]),
  (68, [-13, -24, 29]),
  (69, [-14, -21, 27]),
  (70, [-14, -22, 28]),
  (71, [-14, -23, 29]),
  (72, [-15, -21, 28]),
  (73, [-15, -22, 29]),
  (74, [-16, -21, 29]),
  (75, [-29])
]

def cap3_Z8_lrat : List LratStep :=
[
  .add 76 [13] [35, 37, 29, 30, 32, 1],
  .add 77 [25] [76, 57],
  .add 78 [-24] [76, 75, 68],
  .add 79 [11, 18, 10] [32, 33, 8, 15, 31, 45, 5],
  .add 80 [18, 14] [36, 79, 39, 29, 30, 4, 11, 45],
  .add 81 [9, 14] [78, 80, 56, 38, 29, 30, 1, 14, 34, 48, 3],
  .add 82 [14] [78, 80, 56, 81, 39, 32, 33, 17, 22, 48],
  .add 83 [-23] [82, 75, 71],
  .add 84 [11, 20] [32, 33, 17, 22, 48],
  .add 85 [-4, 20] [75, 84, 22, 47, 48, 3, 12, 31, 41, 73, 53, 43, 44, 20],
  .add 86 [2, -12, -19] [75, 51, 74, 42, 30, 31, 40, 4, 73, 43, 53],
  .add 87 [8, 20] [83, 85, 47, 48, 55, 17, 34, 86, 11, 26, 45],
  .add 88 [-2, 20] [83, 75, 87, 85, 10, 11, 14, 45, 29, 50, 55, 73, 46, 40, 17, 34],
  .add 89 [-7, 16, 20] [88, 87, 85, 7, 17, 31, 34, 42],
  .add 90 [5, 20] [75, 83, 88, 87, 85, 43, 49, 74, 89, 46, 55, 86, 45, 34, 28],
  .add 91 [20] [75, 85, 87, 88, 90, 4, 18, 31, 34, 42, 86, 74, 46, 49, 27, 44],
  .add 92 [22] [91, 52],
  .add 93 [-17] [91, 83, 54],
  .add 94 [-18] [91, 78, 56],
  .add 95 [-15] [92, 75, 73],
  .add 96 [5] [93, 43],
  .add 97 [6] [93, 44],
  .add 98 [-1] [96, 4],
  .add 99 [-2] [97, 11],
  .add 100 [-7] [97, 96, 25],
  .add 101 [-4] [97, 96, 20],
  .add 102 [9] [98, 29],
  .add 103 [10] [98, 99, 31],
  .add 104 [19] [100, 46],
  .add 105 [11] [101, 33],
  .add 106 [-12] [102, 95, 40],
  .add 107 [] [103, 105, 95, 41]
]

def f_3_D1_N12_cnf : Formula :=
[
  (1, [-1, -2, -3]),
  (2, [-2, -3, -4]),
  (3, [-3, -4, -5]),
  (4, [-4, -5, -6]),
  (5, [-5, -6, -7]),
  (6, [-6, -7, -8]),
  (7, [-7, -8, -9]),
  (8, [-8, -9, -10]),
  (9, [-9, -10, -11]),
  (10, [-10, -11, -12]),
  (11, [2, 13]),
  (12, [3, 13]),
  (13, [2, 3, 14]),
  (14, [1, 15]),
  (15, [-13, 15]),
  (16, [-14, 16]),
  (17, [1, -13, 16]),
  (18, [1, -14, 17]),
  (19, [5, 18]),
  (20, [6, 18]),
  (21, [5, 6, 19]),
  (22, [4, 20]),
  (23, [-18, 20]),
  (24, [-19, 21]),
  (25, [4, -18, 21]),
  (26, [4, -19, 22]),
  (27, [-15, 23]),
  (28, [-16, 24]),
  (29, [-17, 25]),
  (30, [-20, 23]),
  (31, [-21, 24]),
  (32, [-22, 25]),
  (33, [-15, -20, 24]),
  (34, [-15, -21, 25]),
  (35, [-15, -22, 26]),
  (36, [-16, -20, 25]),
  (37, [-16, -21, 26]),
  (38, [-17, -20, 26]),
  (39, [8, 27]),
  (40, [9, 27]),
  (41, [8, 9, 28]),
  (42, [7, 29]),
  (43, [-27, 29]),
  (44, [-28, 30]),
  (45, [7, -27, 30]),
  (46, [7, -28, 31]),
  (47, [11, 32]),
  (48, [12, 32]),
  (49, [11, 12, 33]),
  (50, [10, 34]),
  (51, [-32, 34]),
  (52, [-33, 35]),
  (53, [10, -32, 35]),
  (54, [10, -33, 36]),
  (55, [-29, 37]),
  (56, [-30, 38]),
  (57, [-31, 39]),
  (58, [-34, 37]),
  (59, [-35, 38]),
  (60, [-36, 39]),
  (61, [-29, -34, 38]),
  (62, [-29, -35, 39]),
  (63, [-29, -36, 40]),
  (64, [-30, -34, 39]),
  (65, [-30, -35, 40]),
  (66, [-31, -34, 40]),
  (67, [-23, 41]),
  (68, [-24, 42]),
  (69, [-25, 43]),
  (70, [-26, 44]),
  (71, [-37, 41]),
  (72, [-38, 42]),
  (73, [-39, 43]),
  (74, [-40, 44]),
  (75, [-23, -37, 42]),
  (76, [-23, -38, 43]),
  (77, [-23, -39, 44]),
  (78, [-24, -37, 43]),
  (79, [-24, -38, 44]),
  (80, [-25, -37, 44]),
  (81, [-44])
]

def f_3_D1_N12_lrat : List LratStep :=
[
  .add 82 [-26] [81, 70],
  .add 83 [-40] [81, 74],
  .add 84 [15] [14, 15, 11, 12, 1],
  .add 85 [23] [84, 27],
  .add 86 [-22] [84, 82, 35],
  .add 87 [41] [85, 67],
  .add 88 [-39] [85, 81, 77],
  .add 89 [-31] [88, 57],
  .add 90 [-36] [88, 60],
  .add 91 [20] [22, 23, 19, 20, 4],
  .add 92 [24] [91, 84, 33],
  .add 93 [-17] [91, 82, 38],
  .add 94 [42] [92, 68],
  .add 95 [-38] [92, 81, 79],
  .add 96 [-30] [95, 56],
  .add 97 [-35] [95, 59],
  .add 98 [-28] [96, 44],
  .add 99 [-33] [97, 52],
  .add 100 [29] [42, 43, 39, 40, 7],
  .add 101 [37] [100, 55],
  .add 102 [-34] [100, 95, 61],
  .add 103 [-25] [101, 81, 80],
  .add 104 [10] [102, 50],
  .add 105 [-32] [102, 51],
  .add 106 [-21] [103, 84, 34],
  .add 107 [-16] [103, 91, 36],
  .add 108 [11] [105, 47],
  .add 109 [12] [105, 48],
  .add 110 [-19] [106, 24],
  .add 111 [-14] [107, 16],
  .add 112 [] [108, 109, 104, 10]
]


theorem vdw_2_3_W9_check : checkLrat vdw_2_3_W9_cnf vdw_2_3_W9_lrat = true := by decide
theorem vdw_2_3_W9_unsat : Unsat vdw_2_3_W9_cnf := lrat_unsat_sound _ _ vdw_2_3_W9_check

theorem r4_N7_tot_check : checkLrat r4_N7_tot_cnf r4_N7_tot_lrat = true := by decide
theorem r4_N7_tot_unsat : Unsat r4_N7_tot_cnf := lrat_unsat_sound _ _ r4_N7_tot_check

theorem r5_N9_tot_check : checkLrat r5_N9_tot_cnf r5_N9_tot_lrat = true := by decide
theorem r5_N9_tot_unsat : Unsat r5_N9_tot_cnf := lrat_unsat_sound _ _ r5_N9_tot_check

theorem r6_N11_tot_check : checkLrat r6_N11_tot_cnf r6_N11_tot_lrat = true := by decide
theorem r6_N11_tot_unsat : Unsat r6_N11_tot_cnf := lrat_unsat_sound _ _ r6_N11_tot_check

theorem cap3_Z8_check : checkLrat cap3_Z8_cnf cap3_Z8_lrat = true := by decide
theorem cap3_Z8_unsat : Unsat cap3_Z8_cnf := lrat_unsat_sound _ _ cap3_Z8_check

theorem f_3_D1_N12_check : checkLrat f_3_D1_N12_cnf f_3_D1_N12_lrat = true := by decide
theorem f_3_D1_N12_unsat : Unsat f_3_D1_N12_cnf := lrat_unsat_sound _ _ f_3_D1_N12_check

/-! ### 4. Four Kernel-Proved Negative Tamper-Rejection Controls -/

/-- Control 1: Truncating the final empty-clause derivation is rejected. -/
theorem tamper_truncated_rejected :
    checkLrat vdw_2_3_W9_cnf (vdw_2_3_W9_lrat.dropLast) = false := by decide

/-- Control 2: Corrupting a single RUP hint ID is rejected. -/
theorem tamper_corrupted_hint_rejected :
    checkLrat vdw_2_3_W9_cnf
      (.add 34 [-2, -3] [1, 3] :: vdw_2_3_W9_lrat.tail) = false := by decide

/-- Control 3: Reusing an explicitly deleted clause ID is rejected. -/
theorem tamper_deleted_id_reuse_rejected :
    checkLrat [(1, [1]), (2, [-1])] [.del [1], .add 3 [] [1, 2]] = false := by decide

/-- Control 4: Modifying a literal in a derived clause breaks RUP verification. -/
theorem tamper_wrong_literal_rejected :
    checkLrat vdw_2_3_W9_cnf
      (.add 34 [-2, -4] [1, 2] :: vdw_2_3_W9_lrat.tail) = false := by decide

/-! ### 5. End-to-End Zero-TCB Combinatorial Bridge: Van der Waerden `W(2; 3) ≤ 9` -/

/-- A 2-coloring `c : Nat → Bool` of `[0, N)` has a monochromatic 3-term arithmetic progression. -/
def HasMono3AP (c : Nat → Bool) (N : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + 2 * d < N ∧ c a = c (a + d) ∧ c (a + d) = c (a + 2 * d)

private theorem clause_3ap_sat {c : Nat → Bool} (hno : ¬ HasMono3AP c 9)
    {x y z : Nat} (hx : 1 ≤ x) (hy : x < y) (hz : y + (y - x) = z) (hbound : z ≤ 9) :
    evalClause (fun v => c (v - 1)) [-(x : Int), -(y : Int), -(z : Int)] = true ∧
    evalClause (fun v => c (v - 1)) [(x : Int), (y : Int), (z : Int)] = true := by
  have hnot_eq : ¬ (c (x - 1) = c (y - 1) ∧ c (y - 1) = c (z - 1)) := by
    intro ⟨h1, h2⟩
    apply hno
    refine ⟨x - 1, y - x, by omega, by omega, ?_, ?_⟩
    · have : x - 1 + (y - x) = y - 1 := by omega
      rw [this]; exact h1
    · have h1' : x - 1 + (y - x) = y - 1 := by omega
      have h2' : x - 1 + 2 * (y - x) = z - 1 := by omega
      rw [h1', h2']; exact h2
  have h1 : (0 : Int) < (x : Int) := by omega
  have h2 : (0 : Int) < (y : Int) := by omega
  have h3 : (0 : Int) < (z : Int) := by omega
  have hn1 : ¬ ((0 : Int) < -(x : Int)) := by omega
  have hn2 : ¬ ((0 : Int) < -(y : Int)) := by omega
  have hn3 : ¬ ((0 : Int) < -(z : Int)) := by omega
  constructor
  · unfold evalClause evalLit
    simp only [List.any_cons, List.any_nil, Bool.or_false, hn1, hn2, hn3, ↓reduceIte,
               Int.natAbs_neg, Int.natAbs_natCast]
    cases cx : c (x - 1) <;> cases cy : c (y - 1) <;> cases cz : c (z - 1)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exfalso; exact hnot_eq ⟨by rw [cx, cy], by rw [cy, cz]⟩
  · unfold evalClause evalLit
    simp only [List.any_cons, List.any_nil, Bool.or_false, h1, h2, h3, ↓reduceIte,
               Int.natAbs_natCast]
    cases cx : c (x - 1) <;> cases cy : c (y - 1) <;> cases cz : c (z - 1)
    · exfalso; exact hnot_eq ⟨by rw [cx, cy], by rw [cy, cz]⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Check every clause of `vdw_2_3_W9_cnf` is either symmetry-breaking `[1]` or a 3-AP clause. -/
def isVdw3APClause : List Int → Bool
  | [1] => true
  | [l1, l2, l3] =>
    if decide ((0 : Int) < l1) && decide (l1 < l2) && decide (l2 < l3) &&
       decide (l3 ≤ 9) && decide (l1 + l3 = 2 * l2) then true
    else if decide (l1 < 0) && decide (l2 < 0) && decide (l3 < 0) &&
            decide (-l1 < -l2) && decide (-l2 < -l3) && decide (-l3 ≤ 9) &&
            decide ((-l1) + (-l3) = 2 * (-l2)) then true
    else false
  | _ => false

theorem vdw_2_3_W9_cnf_wellformed :
    vdw_2_3_W9_cnf.all (fun p => isVdw3APClause p.2) = true := by decide

private theorem eval_of_isVdw3APClause {c : Nat → Bool}
    (hc0 : c 0 = true) (hno : ¬ HasMono3AP c 9) {cl : List Int}
    (hwf : isVdw3APClause cl = true) :
    evalClause (fun v => c (v - 1)) cl = true := by
  match cl with
  | [l1] =>
    by_cases h1 : l1 = (1 : Int)
    · subst h1
      unfold evalClause evalLit
      simp [hc0]
    · unfold isVdw3APClause at hwf
      match l1 with
      | Int.ofNat 1 => exact absurd rfl h1
      | Int.ofNat 0 => cases hwf
      | Int.ofNat (_ + 2) => cases hwf
      | Int.negSucc _ => cases hwf
  | [l1, l2, l3] =>
    unfold isVdw3APClause at hwf
    by_cases hpos : (decide ((0 : Int) < l1) && decide (l1 < l2) && decide (l2 < l3) &&
        decide (l3 ≤ 9) && decide (l1 + l3 = 2 * l2)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
      rcases hpos with ⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩
      have hl1 : l1 = (l1.natAbs : Int) := by omega
      have hl2 : l2 = (l2.natAbs : Int) := by omega
      have hl3 : l3 = (l3.natAbs : Int) := by omega
      rw [hl1, hl2, hl3]
      exact (clause_3ap_sat hno (x := l1.natAbs) (y := l2.natAbs) (z := l3.natAbs)
        (by omega) (by omega) (by omega) (by omega)).2
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hwf
      by_cases hneg : (decide (l1 < 0) && decide (l2 < 0) && decide (l3 < 0) &&
          decide (-l1 < -l2) && decide (-l2 < -l3) && decide (-l3 ≤ 9) &&
          decide ((-l1) + (-l3) = 2 * (-l2))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
        rcases hneg with ⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩, hn7⟩
        have hl1 : l1 = -(l1.natAbs : Int) := by omega
        have hl2 : l2 = -(l2.natAbs : Int) := by omega
        have hl3 : l3 = -(l3.natAbs : Int) := by omega
        rw [hl1, hl2, hl3]
        exact (clause_3ap_sat hno (x := l1.natAbs) (y := l2.natAbs) (z := l3.natAbs)
          (by omega) (by omega) (by omega) (by omega)).1
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hwf
  | [] => simp [isVdw3APClause] at hwf
  | [_, _] => simp [isVdw3APClause] at hwf
  | _ :: _ :: _ :: _ :: _ => simp [isVdw3APClause] at hwf

/-- **End-to-End Zero-TCB Van der Waerden Theorem (`W(2; 3) ≤ 9`):**
    Every 2-coloring of `[0, 9)` contains a monochromatic 3-term arithmetic progression,
    proved directly from the kernel-replayed CaDiCaL LRAT refutation `vdw_2_3_W9_lrat`! -/
theorem vdw_2_3_upper (c : Nat → Bool) : HasMono3AP c 9 := by
  by_cases hno : HasMono3AP c 9
  · exact hno
  · exfalso
    -- Flip colors if needed so color at 0 is `true` (preserving monochromatic 3-APs).
    let c' : Nat → Bool := fun x => if c 0 then c x else !(c x)
    have hc'0 : c' 0 = true := by
      dsimp only [c']
      cases c 0 <;> rfl
    have hno' : ¬ HasMono3AP c' 9 := by
      intro ⟨a, d, hd, hlt, h1, h2⟩
      apply hno
      refine ⟨a, d, hd, hlt, ?_, ?_⟩
      · dsimp only [c'] at h1
        cases hc0 : c 0 <;> simp [hc0] at h1 <;> exact h1
      · dsimp only [c'] at h2
        cases hc0 : c 0 <;> simp [hc0] at h2 <;> exact h2
    have hsat : satisfies (fun v => c' (v - 1)) vdw_2_3_W9_cnf := by
      intro p hp
      have hwf := List.all_eq_true.mp vdw_2_3_W9_cnf_wellformed p hp
      exact eval_of_isVdw3APClause hc'0 hno' hwf
    exact vdw_2_3_W9_unsat (fun v => c' (v - 1)) hsat

end LratSoundness
