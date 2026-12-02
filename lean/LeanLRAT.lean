import IntervalMaximum
import IntervalLaws
import Order64Abelian

/-!
# Verified Linear-Time LRAT SAT Proof Checker in Zero-Mathlib Lean 4.35.0

This module implements and proves sound a kernel-reducible LRAT proof checker
(`checkLRAT`) designed specifically for pure Lean 4 kernel reduction (`decide`,
zero `native_decide`, zero Mathlib, zero `sorry`, zero custom axioms).

## Performance Architecture
1. **O(1)-per-hint bitmask-clause arithmetic:**
   Each clause `c` is stored in the clause database as its falsification bitmask
   `clauseFMask 0 c`, where bit `flipLit l` is set for each literal `l ∈ c`.
   Given a partial assignment bitmask `mask` (where bit `l` means literal `l` is
   currently assigned true), checking a hint clause `fmask` reduces to:
   - `rem := Nat.xor fmask (Nat.land mask fmask)` (unfalsified literals of the hint)
   - `rem == 0` → conflict (all literals falsified; RUP derivation succeeds)
   - `rem &&& (rem - 1) == 0` → exactly one unfalsified literal `b`, so `rem = 2^b`;
     using `2^(2v) % 3 = 1` and `2^(2v+1) % 3 = 2`, the unit-propagated literal mask
     `2^(flipLit b)` is computed in O(1) via `if rem % 3 == 1 then rem * 2 else rem / 2`.
   All operations (`Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.pow`, `Nat.mod`, `Nat.mul`,
   `Nat.div`, `Nat.sub`, `Nat.beq`) reduce natively via Lean 4's GMP kernel primitives.
2. **O(log_8 N) clause store (`CTree8`):**
   An 8-way positional trie with structural recursion (`fuel = 8`, capacity `8^8 = 16,777,216`
   clause IDs) avoids `WellFounded.fix` kernel overhead and O(N) `Array`/`List` indexing.

## Main Theorems
- `lrat_unsat_sound`: `checkLRAT numVars initialClauses steps = true → ∀ α, ¬ (evalCNF α initialClauses = true)`
- `sinz_at_most_lits_extend` / `sinz_at_least_vars_extend` / `sinz_at_least_sound`:
  complete soundness of Sinz (2005) sequential cardinality counters with disjointness framing.
- `interval_ap_cnf_sound`: bridges `checkLRAT` directly to `Erdos142Patched.r k N < m`.
- `group_ap4_cnf_sound`: bridges `checkLRAT` directly to `Order64Abelian.FinGroup.UpperBound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000

namespace LeanLRAT

/-! ## 1. Literals, Clauses, and Semantics -/

/-- Literal encoded as `Nat`: `2 * v` is positive `v`, `2 * v + 1` is negative `¬v`. -/
abbrev Lit := Nat

/-- Clause as a list of literals. -/
abbrev Clause := List Lit

/-- Positive literal for 0-indexed variable `v`. -/
def posLit (v : Nat) : Lit := 2 * v

/-- Negative literal for 0-indexed variable `v`. -/
def negLit (v : Nat) : Lit := 2 * v + 1

/-- Complement of a literal (`2*v ↔ 2*v+1`). -/
def flipLit (l : Lit) : Lit :=
  if Nat.beq (Nat.mod l 2) 0 then Nat.add l 1 else Nat.sub l 1

/-- Underlying 0-indexed variable of a literal. -/
def litVar (l : Lit) : Nat := l / 2

/-- Evaluate a literal under total Boolean assignment `α : Nat → Bool`. -/
def evalLit (α : Nat → Bool) (l : Lit) : Bool :=
  if l % 2 == 0 then α (l / 2) else !(α (l / 2))

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit α)

/-- Evaluate a CNF (conjunction of clauses). -/
def evalCNF (α : Nat → Bool) (cnf : List Clause) : Bool :=
  cnf.all (evalClause α)

theorem evalLit_posLit (α : Nat → Bool) (v : Nat) : evalLit α (posLit v) = α v := by
  unfold evalLit posLit
  have h1 : (2 * v) % 2 = 0 := by omega
  have h2 : (2 * v) / 2 = v := by omega
  simp [h1, h2]

theorem evalLit_negLit (α : Nat → Bool) (v : Nat) : evalLit α (negLit v) = !(α v) := by
  unfold evalLit negLit
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  simp [h1, h2]

theorem flipLit_flipLit (l : Nat) : flipLit (flipLit l) = l := by
  unfold flipLit
  by_cases h : l % 2 = 0
  · have hb : Nat.beq (Nat.mod l 2) 0 = true := Nat.beq_eq.mpr h
    have h1 : (l + 1) % 2 = 1 := by omega
    have hb1 : Nat.beq (Nat.mod (l + 1) 2) 0 = false := by
      cases hc : Nat.beq (Nat.mod (l + 1) 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp hc; change (l + 1) % 2 = 0 at this; omega
    simp only [hb, ↓reduceIte]
    change (if Nat.beq (Nat.mod (l + 1) 2) 0 then Nat.add (l + 1) 1 else Nat.sub (l + 1) 1) = l
    rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]; change l + 1 - 1 = l; omega
  · have hmod : l % 2 = 1 := by omega
    have hb : Nat.beq (Nat.mod l 2) 0 = false := by
      cases hc : Nat.beq (Nat.mod l 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp hc; change l % 2 = 0 at this; omega
    have h1 : (l - 1) % 2 = 0 := by omega
    have hb1 : Nat.beq (Nat.mod (l - 1) 2) 0 = true := Nat.beq_eq.mpr h1
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    change (if Nat.beq (Nat.mod (l - 1) 2) 0 then Nat.add (l - 1) 1 else Nat.sub (l - 1) 1) = l
    rw [hb1]; simp only [↓reduceIte]; change l - 1 + 1 = l; omega

theorem evalLit_flipLit (α : Nat → Bool) (l : Nat) :
    evalLit α (flipLit l) = !(evalLit α l) := by
  unfold evalLit flipLit
  by_cases h : l % 2 = 0
  · have hb : Nat.beq (Nat.mod l 2) 0 = true := Nat.beq_eq.mpr h
    have h1 : (l + 1) % 2 = 1 := by omega
    have hdiv : (l + 1) / 2 = l / 2 := by omega
    simp only [hb, ↓reduceIte]
    change (if (l + 1) % 2 == 0 then α ((l + 1) / 2) else !α ((l + 1) / 2)) =
           !(if l % 2 == 0 then α (l / 2) else !α (l / 2))
    simp [h, h1, hdiv]
  · have hmod : l % 2 = 1 := by omega
    have hb : Nat.beq (Nat.mod l 2) 0 = false := by
      cases hc : Nat.beq (Nat.mod l 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp hc; change l % 2 = 0 at this; omega
    have h1 : (l - 1) % 2 = 0 := by omega
    have hdiv : (l - 1) / 2 = l / 2 := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    change (if (l - 1) % 2 == 0 then α ((l - 1) / 2) else !α ((l - 1) / 2)) =
           !(if l % 2 == 0 then α (l / 2) else !α (l / 2))
    simp [hmod, h1, hdiv]

theorem flipLit_posLit (v : Nat) : flipLit (posLit v) = negLit v := by
  unfold flipLit posLit negLit
  have h : (2 * v) % 2 = 0 := by omega
  have hb : Nat.beq (Nat.mod (2 * v) 2) 0 = true := Nat.beq_eq.mpr h
  simp only [hb, ↓reduceIte]

theorem flipLit_negLit (v : Nat) : flipLit (negLit v) = posLit v := by
  unfold flipLit posLit negLit
  have h : (2 * v + 1) % 2 = 1 := by omega
  have hb : Nat.beq (Nat.mod (2 * v + 1) 2) 0 = false := by
    cases hc : Nat.beq (Nat.mod (2 * v + 1) 2) 0
    · rfl
    · exfalso; have := Nat.beq_eq.mp hc; change (2 * v + 1) % 2 = 0 at this; omega
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  change 2 * v + 1 - 1 = 2 * v
  omega

theorem evalClause_iff (α : Nat → Bool) (c : Clause) :
    evalClause α c = true ↔ ∃ l ∈ c, evalLit α l = true := by
  unfold evalClause
  exact List.any_eq_true

theorem evalCNF_iff (α : Nat → Bool) (cnf : List Clause) :
    evalCNF α cnf = true ↔ ∀ c ∈ cnf, evalClause α c = true := by
  unfold evalCNF
  exact List.all_eq_true

theorem evalCNF_append (α : Nat → Bool) (c1 c2 : List Clause) :
    evalCNF α (c1 ++ c2) = (evalCNF α c1 && evalCNF α c2) := by
  unfold evalCNF
  exact List.all_append

/-! ## 2. Positional 8-Way Trie Clause Store (`CTree8`) -/

/-- Positional 8-way trie mapping clause IDs (`Nat`) to clause falsification bitmasks. -/
inductive CTree8 where
  | empty : CTree8
  | node (v : Option Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : CTree8) : CTree8

/-- Lookup a clause falsification mask by clause ID `k`. Structural recursion on `CTree8`. -/
def CTree8.get : CTree8 → Nat → Option Nat
  | .empty, _ => none
  | .node v c0 c1 c2 c3 c4 c5 c6 c7, k =>
    if Nat.beq k 0 then v
    else
      let r := Nat.mod k 8
      let q := Nat.div k 8
      if Nat.ble r 3 then
        if Nat.ble r 1 then (if Nat.beq r 0 then c0.get q else c1.get q)
        else (if Nat.beq r 2 then c2.get q else c3.get q)
      else
        if Nat.ble r 5 then (if Nat.beq r 4 then c4.get q else c5.get q)
        else (if Nat.beq r 6 then c6.get q else c7.get q)

/-- Structurally recursive update (insertion or deletion) bounded by depth `fuel`. -/
def CTree8.setAux : Nat → CTree8 → Nat → Option Nat → CTree8
  | 0, .empty, _, val => .node val .empty .empty .empty .empty .empty .empty .empty .empty
  | 0, .node _ c0 c1 c2 c3 c4 c5 c6 c7, _, val => .node val c0 c1 c2 c3 c4 c5 c6 c7
  | fuel + 1, .empty, k, val =>
    if Nat.beq k 0 then .node val .empty .empty .empty .empty .empty .empty .empty .empty
    else
      let r := Nat.mod k 8
      let q := Nat.div k 8
      if Nat.ble r 3 then
        if Nat.ble r 1 then
          if Nat.beq r 0 then .node none (CTree8.setAux fuel .empty q val) .empty .empty .empty .empty .empty .empty .empty
          else .node none .empty (CTree8.setAux fuel .empty q val) .empty .empty .empty .empty .empty .empty
        else
          if Nat.beq r 2 then .node none .empty .empty (CTree8.setAux fuel .empty q val) .empty .empty .empty .empty .empty
          else .node none .empty .empty .empty (CTree8.setAux fuel .empty q val) .empty .empty .empty .empty
      else
        if Nat.ble r 5 then
          if Nat.beq r 4 then .node none .empty .empty .empty .empty (CTree8.setAux fuel .empty q val) .empty .empty .empty
          else .node none .empty .empty .empty .empty .empty (CTree8.setAux fuel .empty q val) .empty .empty
        else
          if Nat.beq r 6 then .node none .empty .empty .empty .empty .empty .empty (CTree8.setAux fuel .empty q val) .empty
          else .node none .empty .empty .empty .empty .empty .empty .empty (CTree8.setAux fuel .empty q val)
  | fuel + 1, .node v c0 c1 c2 c3 c4 c5 c6 c7, k, val =>
    if Nat.beq k 0 then .node val c0 c1 c2 c3 c4 c5 c6 c7
    else
      let r := Nat.mod k 8
      let q := Nat.div k 8
      if Nat.ble r 3 then
        if Nat.ble r 1 then
          if Nat.beq r 0 then .node v (CTree8.setAux fuel c0 q val) c1 c2 c3 c4 c5 c6 c7
          else .node v c0 (CTree8.setAux fuel c1 q val) c2 c3 c4 c5 c6 c7
        else
          if Nat.beq r 2 then .node v c0 c1 (CTree8.setAux fuel c2 q val) c3 c4 c5 c6 c7
          else .node v c0 c1 c2 (CTree8.setAux fuel c3 q val) c4 c5 c6 c7
      else
        if Nat.ble r 5 then
          if Nat.beq r 4 then .node v c0 c1 c2 c3 (CTree8.setAux fuel c4 q val) c5 c6 c7
          else .node v c0 c1 c2 c3 c4 (CTree8.setAux fuel c5 q val) c6 c7
        else
          if Nat.beq r 6 then .node v c0 c1 c2 c3 c4 c5 (CTree8.setAux fuel c6 q val) c7
          else .node v c0 c1 c2 c3 c4 c5 c6 (CTree8.setAux fuel c7 q val)

/-- Update clause ID `k` (supports up to `8^8 = 16,777,216` clause IDs without collisions,
    and remains 100% sound even beyond that limit). -/
def CTree8.set (t : CTree8) (k : Nat) (val : Option Nat) : CTree8 :=
  CTree8.setAux 8 t k val

/-- Key soundness property of `CTree8`: every entry stored after `setAux` is either the newly
    written value `val` or was already stored in `t` at some key. -/
private def AllValues (P : Nat → Prop) : CTree8 → Prop
  | .empty => True
  | .node v c0 c1 c2 c3 c4 c5 c6 c7 =>
    (∀ fm, v = some fm → P fm) ∧
    AllValues P c0 ∧ AllValues P c1 ∧ AllValues P c2 ∧ AllValues P c3 ∧
    AllValues P c4 ∧ AllValues P c5 ∧ AllValues P c6 ∧ AllValues P c7

private theorem allValues_get {P : Nat → Prop} :
    ∀ {t : CTree8}, AllValues P t → ∀ {k fm : Nat}, t.get k = some fm → P fm
  | .empty, _, _, _, h => by simp [CTree8.get] at h
  | .node v c0 c1 c2 c3 c4 c5 c6 c7, hA, k, fm, h => by
    rcases hA with ⟨hv, h0, h1, h2, h3, h4, h5, h6, h7⟩
    unfold CTree8.get at h
    split at h
    · exact hv fm h
    · dsimp only at h
      split at h
      · split at h
        · split at h
          · exact allValues_get h0 h
          · exact allValues_get h1 h
        · split at h
          · exact allValues_get h2 h
          · exact allValues_get h3 h
      · split at h
        · split at h
          · exact allValues_get h4 h
          · exact allValues_get h5 h
        · split at h
          · exact allValues_get h6 h
          · exact allValues_get h7 h

private theorem allValues_setAux {P : Nat → Prop}
    (fuel : Nat) (t : CTree8) (k : Nat) (val : Option Nat)
    (ht : AllValues P t) (hval : ∀ fm, val = some fm → P fm) :
    AllValues P (CTree8.setAux fuel t k val) := by
  induction fuel generalizing t k with
  | zero =>
    cases t with
    | empty =>
      exact ⟨hval, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    | node _ c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases ht with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨hval, h0, h1, h2, h3, h4, h5, h6, h7⟩
  | succ fuel ih =>
    cases t with
    | empty =>
      unfold CTree8.setAux
      have hnone : ∀ fm, (none : Option Nat) = some fm → P fm := fun _ h => by cases h
      split
      · exact ⟨hval, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      · dsimp only
        split
        · split
          · split
            · exact ⟨hnone, ih .empty _ trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
            · exact ⟨hnone, trivial, ih .empty _ trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
          · split
            · exact ⟨hnone, trivial, trivial, ih .empty _ trivial, trivial, trivial, trivial, trivial, trivial⟩
            · exact ⟨hnone, trivial, trivial, trivial, ih .empty _ trivial, trivial, trivial, trivial, trivial⟩
        · split
          · split
            · exact ⟨hnone, trivial, trivial, trivial, trivial, ih .empty _ trivial, trivial, trivial, trivial⟩
            · exact ⟨hnone, trivial, trivial, trivial, trivial, trivial, ih .empty _ trivial, trivial, trivial⟩
          · split
            · exact ⟨hnone, trivial, trivial, trivial, trivial, trivial, trivial, ih .empty _ trivial, trivial⟩
            · exact ⟨hnone, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ih .empty _ trivial⟩
    | node v c0 c1 c2 c3 c4 c5 c6 c7 =>
      rcases ht with ⟨hv, h0, h1, h2, h3, h4, h5, h6, h7⟩
      unfold CTree8.setAux
      split
      · exact ⟨hval, h0, h1, h2, h3, h4, h5, h6, h7⟩
      · dsimp only
        split
        · split
          · split
            · exact ⟨hv, ih c0 _ h0, h1, h2, h3, h4, h5, h6, h7⟩
            · exact ⟨hv, h0, ih c1 _ h1, h2, h3, h4, h5, h6, h7⟩
          · split
            · exact ⟨hv, h0, h1, ih c2 _ h2, h3, h4, h5, h6, h7⟩
            · exact ⟨hv, h0, h1, h2, ih c3 _ h3, h4, h5, h6, h7⟩
        · split
          · split
            · exact ⟨hv, h0, h1, h2, h3, ih c4 _ h4, h5, h6, h7⟩
            · exact ⟨hv, h0, h1, h2, h3, h4, ih c5 _ h5, h6, h7⟩
          · split
            · exact ⟨hv, h0, h1, h2, h3, h4, h5, ih c6 _ h6, h7⟩
            · exact ⟨hv, h0, h1, h2, h3, h4, h5, h6, ih c7 _ h7⟩

/-! ## 3. LRAT Proof Steps and O(1) Bitmask Checker -/

/-- LRAT proof step: clause addition with ordered RUP hints, or clause deletion. -/
inductive LRATStep where
  | add (cid : Nat) (clause : List Lit) (hints : List Nat)
  | del (cids : List Nat)

/-- Falsification bitmask of a clause: bit `flipLit l` is set for every `l ∈ c`. -/
def clauseFMask : Nat → Clause → Nat
  | acc, [] => acc
  | acc, l :: ls => clauseFMask (Nat.lor acc (Nat.pow 2 (flipLit l))) ls

/-- Check a sequence of RUP hint clause IDs starting from partial assignment bitmask `mask`. -/
def checkHints (db : CTree8) : Nat → List Nat → Bool
  | _, [] => false
  | mask, h :: hs =>
    match db.get h with
    | none => false
    | some fmask =>
      let rem := Nat.xor fmask (Nat.land mask fmask)
      if Nat.beq rem 0 then true
      else if Nat.beq (Nat.land rem (Nat.sub rem 1)) 0 then
        let ubit := if Nat.beq (Nat.mod rem 3) 1 then Nat.mul rem 2 else Nat.div rem 2
        checkHints db (Nat.lor mask ubit) hs
      else false

/-- Load initial CNF clauses into `CTree8` at 1-based clause IDs `1, 2, ..., initialClauses.length`. -/
def loadClauses : CTree8 → Nat → List Clause → CTree8
  | db, _, [] => db
  | db, cid, c :: cs => loadClauses (db.set cid (some (clauseFMask 0 c))) (Nat.add cid 1) cs

/-- Execute and verify all LRAT proof steps, tracking whether the empty clause was derived. -/
def checkSteps : CTree8 → Bool → List LRATStep → Bool
  | _, derived, [] => derived
  | db, derived, .add cid c hints :: rest =>
    let fm := clauseFMask 0 c
    if checkHints db fm hints then
      checkSteps (db.set cid (some fm)) (derived || c.isEmpty) rest
    else false
  | db, derived, .del cids :: rest =>
    let db' := cids.foldl (fun t cid => t.set cid none) db
    checkSteps db' derived rest

/-- Verified linear-time LRAT proof checker.
    Returns `true` iff every `add` step is RUP-valid from the listed hints in order
    and the proof derives the empty clause `[]`. -/
def checkLRAT (_numVars : Nat) (initialClauses : List Clause) (steps : List LRATStep) : Bool :=
  checkSteps (loadClauses .empty 1 initialClauses) false steps

/-! ## 4. Bitmask Soundness Proof (`lrat_unsat_sound`, Zero `Classical.choice`) -/

/-- Semantic meaning of a falsification bitmask `fmask` under assignment `α`:
    at least one bit `b` set in `fmask` is currently FALSE under `α` (meaning its
    complement literal `flipLit b` in the clause is TRUE under `α`). -/
private def FMaskTrue (α : Nat → Bool) (fmask : Nat) : Prop :=
  ∃ b : Nat, fmask.testBit b = true ∧ evalLit α b = false

/-- Semantic invariant of an assignment bitmask `mask` under `α`:
    every bit `b` set in `mask` is TRUE under `α`. -/
private def AssignAgrees (α : Nat → Bool) (mask : Nat) : Prop :=
  ∀ b : Nat, mask.testBit b = true → evalLit α b = true

private theorem testBit_two_pow_eq (k b : Nat) :
    (Nat.pow 2 k).testBit b = decide (k = b) := by
  change (2 ^ k).testBit b = decide (k = b)
  exact Nat.testBit_two_pow

private theorem clauseFMask_testBit (acc : Nat) (c : Clause) (b : Nat) :
    (clauseFMask acc c).testBit b = true ↔
      acc.testBit b = true ∨ ∃ l ∈ c, flipLit l = b := by
  induction c generalizing acc with
  | nil =>
    simp [clauseFMask]
  | cons l ls ih =>
    unfold clauseFMask
    rw [ih]
    have hlor : (Nat.lor acc (Nat.pow 2 (flipLit l))).testBit b =
        (acc.testBit b || (Nat.pow 2 (flipLit l)).testBit b) := by
      change (acc ||| Nat.pow 2 (flipLit l)).testBit b = _
      exact Nat.testBit_or acc (Nat.pow 2 (flipLit l)) b
    rw [hlor, Bool.or_eq_true, testBit_two_pow_eq, decide_eq_true_eq]
    constructor
    · rintro ((hacc | hflip) | ⟨l', hl', heq⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨l, List.mem_cons_self, hflip⟩
      · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', heq⟩
    · rintro (hacc | ⟨l', hl', heq⟩)
      · exact Or.inl (Or.inl hacc)
      · cases List.mem_cons.mp hl' with
        | inl h => subst h; exact Or.inl (Or.inr heq)
        | inr h => exact Or.inr ⟨l', h, heq⟩

private theorem fMaskTrue_of_evalClause {α : Nat → Bool} {c : Clause}
    (h : evalClause α c = true) : FMaskTrue α (clauseFMask 0 c) := by
  obtain ⟨l, hl, hev⟩ := (evalClause_iff α c).mp h
  refine ⟨flipLit l, ?_, ?_⟩
  · exact (clauseFMask_testBit 0 c (flipLit l)).mpr (Or.inr ⟨l, hl, rfl⟩)
  · rw [evalLit_flipLit, hev]; rfl

private theorem assignAgrees_of_evalClause_false {α : Nat → Bool} {c : Clause}
    (h : evalClause α c = false) : AssignAgrees α (clauseFMask 0 c) := by
  intro b hb
  have hmem := (clauseFMask_testBit 0 c b).mp hb
  rcases hmem with h0 | ⟨l, hl, hflip⟩
  · simp at h0
  · subst hflip
    rw [evalLit_flipLit]
    cases hev : evalLit α l
    · rfl
    · exfalso
      have htrue : evalClause α c = true := (evalClause_iff α c).mpr ⟨l, hl, hev⟩
      rw [h] at htrue
      cases htrue

private theorem testBit_xor_and (fmask mask b : Nat) :
    (Nat.xor fmask (Nat.land mask fmask)).testBit b =
      (fmask.testBit b && !(mask.testBit b)) := by
  change (fmask ^^^ (mask &&& fmask)).testBit b = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases fmask.testBit b <;> cases mask.testBit b <;> rfl

private theorem testBit_div_two (n k : Nat) :
    (n / 2).testBit k = n.testBit (k + 1) := by
  rw [Nat.testBit_succ]

private theorem land_pred_zero_of_odd {rem : Nat}
    (hodd : rem % 2 = 1) (hz : Nat.land rem (rem - 1) = 0) : rem = 1 := by
  have hdiv : rem / 2 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    have h0 := congrArg (fun x => x.testBit (k + 1)) hz
    change (rem &&& (rem - 1)).testBit (k + 1) = Nat.testBit 0 (k + 1) at h0
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    have ht1 : rem.testBit (k + 1) = (rem / 2).testBit k := (testBit_div_two rem k).symm
    have ht2 : (rem - 1).testBit (k + 1) = (rem / 2).testBit k := by
      rw [← testBit_div_two (rem - 1) k]
      have hd : (rem - 1) / 2 = rem / 2 := by omega
      rw [hd]
    rw [ht1, ht2, Bool.and_self] at h0
    simpa using h0
  omega

private theorem eq_two_pow_of_land_pred_eq_zero :
    ∀ (b rem : Nat), Nat.land rem (rem - 1) = 0 → rem.testBit b = true → rem = 2 ^ b
  | 0, rem, hz, hb => by
    have hodd : rem % 2 = 1 := by
      have h0 : rem.testBit 0 = decide (rem % 2 = 1) := Nat.testBit_zero rem
      rw [hb] at h0
      exact of_decide_eq_true h0.symm
    simpa using land_pred_zero_of_odd hodd hz
  | b + 1, rem, hz, hb => by
    have heven : rem % 2 = 0 := by
      by_cases hodd : rem % 2 = 1
      · have h1 := land_pred_zero_of_odd hodd hz
        subst h1
        have hfalse : (1 : Nat).testBit (b + 1) = false := by simp [Nat.testBit_succ]
        rw [hfalse] at hb
        cases hb
      · omega
    have hpos : 0 < rem := by
      cases rem with
      | zero => simp at hb
      | succ _ => omega
    have hsubdiv : (rem - 1) / 2 = rem / 2 - 1 := by omega
    have hz' : Nat.land (rem / 2) (rem / 2 - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have h0 := congrArg (fun x => x.testBit (k + 1)) hz
      change (rem &&& (rem - 1)).testBit (k + 1) = Nat.testBit 0 (k + 1) at h0
      rw [Nat.testBit_and, Nat.zero_testBit] at h0
      change ((rem / 2) &&& (rem / 2 - 1)).testBit k = Nat.testBit 0 k
      rw [Nat.testBit_and, Nat.zero_testBit, testBit_div_two, ← hsubdiv, testBit_div_two]
      exact h0
    have hb' : (rem / 2).testBit b = true := by
      rw [testBit_div_two]; exact hb
    have ih := eq_two_pow_of_land_pred_eq_zero b (rem / 2) hz' hb'
    have : rem = 2 * (rem / 2) := by omega
    rw [this, ih, Nat.pow_succ, Nat.mul_comm]

private theorem two_pow_mod_three (b : Nat) :
    (2 ^ b) % 3 = if b % 2 = 0 then 1 else 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : b % 2 = 0
    · have h1 : (b + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (b + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem unitBit_eq_two_pow_flipLit (b : Nat) :
    (if Nat.beq (Nat.mod (2 ^ b) 3) 1 then Nat.mul (2 ^ b) 2 else Nat.div (2 ^ b) 2) =
      2 ^ (flipLit b) := by
  have hm := two_pow_mod_three b
  unfold flipLit
  by_cases h : b % 2 = 0
  · have hmod : (2 ^ b) % 3 = 1 := by simpa [h] using hm
    have hbeq1 : Nat.beq (Nat.mod (2 ^ b) 3) 1 = true := Nat.beq_eq.mpr hmod
    have hbeq2 : Nat.beq (Nat.mod b 2) 0 = true := Nat.beq_eq.mpr h
    simp only [hbeq1, hbeq2, ↓reduceIte]
    change 2 ^ b * 2 = 2 ^ (b + 1)
    rw [Nat.pow_succ]
  · have hmod1 : b % 2 = 1 := by omega
    have hmod3 : (2 ^ b) % 3 = 2 := by simp [h] at hm; exact hm
    have hbeq1 : Nat.beq (Nat.mod (2 ^ b) 3) 1 = false := by
      cases hc : Nat.beq (Nat.mod (2 ^ b) 3) 1
      · rfl
      · exfalso; have := Nat.beq_eq.mp hc; change (2 ^ b) % 3 = 1 at this; omega
    have hbeq2 : Nat.beq (Nat.mod b 2) 0 = false := by
      cases hc : Nat.beq (Nat.mod b 2) 0
      · rfl
      · exfalso; have := Nat.beq_eq.mp hc; change b % 2 = 0 at this; omega
    simp only [hbeq1, hbeq2, Bool.false_eq_true, ↓reduceIte]
    change (2 ^ b) / 2 = 2 ^ (b - 1)
    have hbp : b = (b - 1) + 1 := by omega
    conv => lhs; rw [hbp, Nat.pow_succ]
    omega

private theorem assignAgrees_lor_two_pow {α : Nat → Bool} {mask u : Nat}
    (hA : AssignAgrees α mask) (hu : evalLit α u = true) :
    AssignAgrees α (Nat.lor mask (2 ^ u)) := by
  intro k hk
  change (mask ||| 2 ^ u).testBit k = true at hk
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact hA k h1
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h2
    subst h2
    exact hu

private theorem checkHints_sound {α : Nat → Bool} {db : CTree8}
    (hdb : AllValues (FMaskTrue α) db) :
    ∀ (hints : List Nat) (mask : Nat),
      AssignAgrees α mask → checkHints db mask hints = true → False
  | [], _, _, h => by simp [checkHints] at h
  | hid :: hs, mask, hA, h => by
    unfold checkHints at h
    cases hget : db.get hid with
    | none => rw [hget] at h; cases h
    | some fmask =>
      rw [hget] at h
      dsimp only at h
      have hfm : FMaskTrue α fmask := allValues_get hdb hget
      obtain ⟨b, hbit, hfalse⟩ := hfm
      have hmaskFalse : mask.testBit b = false := by
        cases hmb : mask.testBit b
        · rfl
        · have ht := hA b hmb
          rw [hfalse] at ht
          cases ht
      let rem := Nat.xor fmask (Nat.land mask fmask)
      have hremBit : rem.testBit b = true := by
        show (Nat.xor fmask (Nat.land mask fmask)).testBit b = true
        rw [testBit_xor_and, hbit, hmaskFalse]
        rfl
      by_cases hrem0 : rem = 0
      · have h0 : rem.testBit b = false := by rw [hrem0]; simp
        rw [h0] at hremBit
        cases hremBit
      · have hb0 : Nat.beq rem 0 = false := by
          cases hc : Nat.beq rem 0
          · rfl
          · exact (hrem0 (Nat.beq_eq.mp hc)).elim
        change (if Nat.beq rem 0 then true
                else if Nat.beq (Nat.land rem (Nat.sub rem 1)) 0 then
                  let ubit := if Nat.beq (Nat.mod rem 3) 1 then Nat.mul rem 2 else Nat.div rem 2
                  checkHints db (Nat.lor mask ubit) hs
                else false) = true at h
        rw [hb0] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpow : Nat.land rem (Nat.sub rem 1) = 0
        · have hbp : Nat.beq (Nat.land rem (Nat.sub rem 1)) 0 = true := Nat.beq_eq.mpr hpow
          rw [hbp] at h
          simp only [↓reduceIte] at h
          have hpowEq : rem = 2 ^ b := eq_two_pow_of_land_pred_eq_zero b rem hpow hremBit
          have hubit :
              (if Nat.beq (Nat.mod rem 3) 1 then Nat.mul rem 2 else Nat.div rem 2) =
                2 ^ (flipLit b) := by
            rw [hpowEq]
            exact unitBit_eq_two_pow_flipLit b
          rw [hubit] at h
          have hflipTrue : evalLit α (flipLit b) = true := by
            rw [evalLit_flipLit, hfalse]; rfl
          exact checkHints_sound hdb hs (Nat.lor mask (2 ^ flipLit b))
            (assignAgrees_lor_two_pow hA hflipTrue) h
        · have hbp : Nat.beq (Nat.land rem (Nat.sub rem 1)) 0 = false := by
            cases hc : Nat.beq (Nat.land rem (Nat.sub rem 1)) 0
            · rfl
            · exact (hpow (Nat.beq_eq.mp hc)).elim
          rw [hbp] at h
          cases h

private theorem checkRUP_sound {α : Nat → Bool} {db : CTree8}
    (hdb : AllValues (FMaskTrue α) db) {c : Clause} {hints : List Nat}
    (h : checkHints db (clauseFMask 0 c) hints = true) :
    evalClause α c = true := by
  cases hc : evalClause α c
  · exact (checkHints_sound hdb hints (clauseFMask 0 c) (assignAgrees_of_evalClause_false hc) h).elim
  · rfl

private theorem loadClauses_sound {α : Nat → Bool} :
    ∀ (cs : List Clause) (db : CTree8) (cid : Nat),
      AllValues (FMaskTrue α) db →
      evalCNF α cs = true →
      AllValues (FMaskTrue α) (loadClauses db cid cs)
  | [], db, _, hdb, _ => hdb
  | c :: cs, db, cid, hdb, hcnf => by
    unfold loadClauses
    have hc : evalClause α c = true :=
      (evalCNF_iff α (c :: cs)).mp hcnf c List.mem_cons_self
    have hrest : evalCNF α cs = true :=
      (evalCNF_iff α cs).mpr fun c' hc' =>
        (evalCNF_iff α (c :: cs)).mp hcnf c' (List.mem_cons_of_mem c hc')
    have hdb' : AllValues (FMaskTrue α) (db.set cid (some (clauseFMask 0 c))) := by
      apply allValues_setAux 8 db cid (some (clauseFMask 0 c)) hdb
      intro fm hfm
      injection hfm with heq
      subst heq
      exact fMaskTrue_of_evalClause hc
    exact loadClauses_sound cs _ (Nat.add cid 1) hdb' hrest

private theorem foldl_del_sound {α : Nat → Bool} :
    ∀ (cids : List Nat) (db : CTree8),
      AllValues (FMaskTrue α) db →
      AllValues (FMaskTrue α) (cids.foldl (fun t cid => t.set cid none) db)
  | [], db, hdb => hdb
  | cid :: rest, db, hdb => by
    simp only [List.foldl_cons]
    apply foldl_del_sound rest
    exact allValues_setAux 8 db cid none hdb (fun _ h => by cases h)

private theorem checkSteps_sound {α : Nat → Bool} :
    ∀ (steps : List LRATStep) (db : CTree8),
      AllValues (FMaskTrue α) db →
      checkSteps db false steps = true → False
  | [], _, _, h => by cases h
  | .add cid c hints :: rest, db, hdb, h => by
    unfold checkSteps at h
    dsimp only at h
    split at h
    · rename_i hhints
      have hcTrue : evalClause α c = true := checkRUP_sound hdb hhints
      cases hemp : c.isEmpty
      · simp only [hemp, Bool.false_or] at h
        have hdb' : AllValues (FMaskTrue α) (db.set cid (some (clauseFMask 0 c))) := by
          apply allValues_setAux 8 db cid (some (clauseFMask 0 c)) hdb
          intro fm hfm
          injection hfm with heq
          subst heq
          exact fMaskTrue_of_evalClause hcTrue
        exact checkSteps_sound rest _ hdb' h
      · cases c with
        | nil => simp [evalClause] at hcTrue
        | cons _ _ => simp at hemp
    · cases h
  | .del cids :: rest, db, hdb, h => by
    unfold checkSteps at h
    dsimp only at h
    exact checkSteps_sound rest _ (foldl_del_sound cids db hdb) h

/-- **Main LRAT Soundness Theorem (`lrat_unsat_sound`)**:
    If `checkLRAT numVars initialClauses steps = true`, then `initialClauses` is
    unsatisfiable under every total Boolean assignment `α : Nat → Bool`. -/
theorem lrat_unsat_sound (numVars : Nat) (initialClauses : List Clause) (steps : List LRATStep)
    (h : checkLRAT numVars initialClauses steps = true) :
    ∀ α : Nat → Bool, ¬ (evalCNF α initialClauses = true) := by
  intro α hsat
  have hdb : AllValues (FMaskTrue α) (loadClauses .empty 1 initialClauses) :=
    loadClauses_sound initialClauses .empty 1 trivial hsat
  exact checkSteps_sound steps _ hdb h

/-! ## 5. Sinz (2005) Sequential Counter Encoder and Complete Soundness Bridge -/

/-- Auxiliary counter variable index `s(i, j)` for `0 ≤ i < n - 1`, `0 ≤ j < k`. -/
def sinzVar (auxBase k i j : Nat) : Nat :=
  auxBase + i * k + j

/-- Number of auxiliary variables allocated by `sinzAtMostLits` for `n` literals and cap `k`. -/
def sinzAuxCount (n k : Nat) : Nat :=
  if 0 < k ∧ k < n then (n - 1) * k else 0

/-- Sinz (2005) sequential counter clauses enforcing `countTrue(lits) ≤ k`. -/
def sinzAtMostLits (lits : List Lit) (k auxBase : Nat) : List Clause :=
  let n := lits.length
  if k ≥ n then []
  else if k == 0 then lits.map fun l => [flipLit l]
  else
    let x0 := lits.getD 0 0
    let row0 : List Clause :=
      [flipLit x0, posLit (sinzVar auxBase k 0 0)] ::
        ((List.range (k - 1)).map fun j0 => [negLit (sinzVar auxBase k 0 (j0 + 1))])
    let midRows : List Clause :=
      (List.range (n - 2)).flatMap fun i0 =>
        let i := i0 + 1
        let xi := lits.getD i 0
        let headCl : List Clause :=
          [ [flipLit xi, posLit (sinzVar auxBase k i 0)],
            [negLit (sinzVar auxBase k (i - 1) 0), posLit (sinzVar auxBase k i 0)] ]
        let jCl : List Clause :=
          (List.range (k - 1)).flatMap fun j0 =>
            let j := j0 + 1
            [ [flipLit xi, negLit (sinzVar auxBase k (i - 1) (j - 1)), posLit (sinzVar auxBase k i j)],
              [negLit (sinzVar auxBase k (i - 1) j), posLit (sinzVar auxBase k i j)] ]
        let tailCl : List Clause :=
          [[flipLit xi, negLit (sinzVar auxBase k (i - 1) (k - 1))]]
        headCl ++ jCl ++ tailCl
    let lastCl : List Clause :=
      [[flipLit (lits.getD (n - 1) 0), negLit (sinzVar auxBase k (n - 2) (k - 1))]]
    row0 ++ midRows ++ lastCl

/-- Sinz sequential counter enforcing `countTrue(vars) ≥ m` via `countFalse(vars) ≤ vars.length - m`. -/
def sinzAtLeastVars (vars : List Nat) (m auxBase : Nat) : List Clause :=
  if m > vars.length then [[]]
  else sinzAtMostLits (vars.map negLit) (vars.length - m) auxBase

/-- Number of literals in `lits` satisfied by `α`. -/
def countTrueLits (α : Nat → Bool) (lits : List Lit) : Nat :=
  (lits.filter (evalLit α)).length

/-- Number of variables in `vars` assigned `true` by `α`. -/
def countTrueVars (α : Nat → Bool) (vars : List Nat) : Nat :=
  (vars.filter α).length

/-- Number of variables in `[0, n)` assigned `true` by `α`. -/
def countTrue (α : Nat → Bool) (n : Nat) : Nat :=
  countTrueVars α (List.range n)

private theorem countTrueLits_take_succ (α : Nat → Bool) (lits : List Lit) (i : Nat)
    (hi : i < lits.length) :
    countTrueLits α (lits.take (i + 1)) =
      countTrueLits α (lits.take i) + (if evalLit α (lits.getD i 0) then 1 else 0) := by
  unfold countTrueLits
  have htake : lits.take (i + 1) = lits.take i ++ [lits[i]] := List.take_succ_eq_append_getElem hi
  have hgetD : lits.getD i 0 = lits[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [htake, hgetD, List.filter_append, List.length_append]
  cases h : evalLit α lits[i] <;> simp [h]

private theorem countTrueLits_take_mono (α : Nat → Bool) (lits : List Lit) {a b : Nat}
    (hab : a ≤ b) : countTrueLits α (lits.take a) ≤ countTrueLits α (lits.take b) := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    by_cases hm : m < lits.length
    · rw [countTrueLits_take_succ α lits m hm]; omega
    · have h1 : lits.take m = lits := List.take_of_length_le (by omega)
      have h2 : lits.take (m + 1) = lits := List.take_of_length_le (by omega)
      rw [h1] at ih
      rw [h2]
      exact ih

private theorem evalLit_congr_var {α β : Nat → Bool} {l : Lit} (h : α (litVar l) = β (litVar l)) :
    evalLit α l = evalLit β l := by
  unfold evalLit litVar at *
  rw [h]

private theorem sinzVar_div_mod (auxBase k i j : Nat) (hj : j < k) :
    (sinzVar auxBase k i j - auxBase) / k = i ∧
    (sinzVar auxBase k i j - auxBase) % k = j := by
  unfold sinzVar
  have hsub : auxBase + i * k + j - auxBase = j + k * i := by rw [Nat.mul_comm]; omega
  rw [hsub]
  have hk : 0 < k := by omega
  constructor
  · rw [Nat.add_mul_div_left j i hk, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- **Framed Sinz At-Most Soundness**:
    If `countTrueLits α lits ≤ k` and all literals in `lits` avoid the auxiliary range
    `[auxBase, auxBase + sinzAuxCount lits.length k)`, then `α` extends to `α'` agreeing
    with `α` everywhere outside that auxiliary range and satisfying all `sinzAtMostLits` clauses. -/
theorem sinz_at_most_lits_extend (α : Nat → Bool) (lits : List Lit) (k auxBase : Nat)
    (hcap : countTrueLits α lits ≤ k)
    (hdisj : ∀ l ∈ lits, litVar l < auxBase ∨ auxBase + sinzAuxCount lits.length k ≤ litVar l) :
    ∃ α' : Nat → Bool,
      (∀ v, (v < auxBase ∨ auxBase + sinzAuxCount lits.length k ≤ v) → α' v = α v) ∧
      evalCNF α' (sinzAtMostLits lits k auxBase) = true := by
  unfold sinzAtMostLits
  dsimp only
  by_cases hge : k ≥ lits.length
  · refine ⟨α, fun _ _ => rfl, ?_⟩
    simp [hge, evalCNF]
  · simp only [hge, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨α, fun _ _ => rfl, ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte, evalCNF_iff]
      intro c hc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
      apply (evalClause_iff α [flipLit l]).mpr
      refine ⟨flipLit l, List.mem_cons_self, ?_⟩
      rw [evalLit_flipLit]
      cases hev : evalLit α l
      · rfl
      · exfalso
        have hmem : l ∈ lits.filter (evalLit α) := List.mem_filter.mpr ⟨hl, hev⟩
        have hpos : 0 < countTrueLits α lits := List.length_pos_of_mem hmem
        omega
    · have hkb : (k == 0) = false := by simp [hk0]
      simp only [hkb, Bool.false_eq_true, ↓reduceIte]
      have hkpos : 0 < k := by omega
      have hklt : k < lits.length := by omega
      have hn2 : 2 ≤ lits.length := by omega
      have hcnt : sinzAuxCount lits.length k = (lits.length - 1) * k := by
        unfold sinzAuxCount; simp [hkpos, hklt]
      let auxEnd := auxBase + (lits.length - 1) * k
      let α' : Nat → Bool := fun v =>
        if auxBase ≤ v ∧ v < auxEnd then
          let off := v - auxBase
          decide (off % k + 1 ≤ countTrueLits α (lits.take (off / k + 1)))
        else α v
      have hagree : ∀ v, (v < auxBase ∨ auxBase + sinzAuxCount lits.length k ≤ v) → α' v = α v := by
        intro v hv
        rw [hcnt] at hv
        show (if auxBase ≤ v ∧ v < auxEnd then _ else α v) = α v
        have hnot : ¬ (auxBase ≤ v ∧ v < auxEnd) := by dsimp [auxEnd]; omega
        simp [hnot]
      have hlitsEq : ∀ (i : Nat), i < lits.length → evalLit α' (lits.getD i 0) = evalLit α (lits.getD i 0) := by
        intro i hi
        have hgetD : lits.getD i 0 = lits[i] := by simp [List.getD_eq_getElem?_getD, hi]
        have hmem : lits.getD i 0 ∈ lits := by rw [hgetD]; exact List.getElem_mem hi
        exact evalLit_congr_var (hagree _ (hdisj _ hmem))
      have hsinzEval : ∀ i j, i < lits.length - 1 → j < k →
          α' (sinzVar auxBase k i j) = decide (j + 1 ≤ countTrueLits α (lits.take (i + 1))) := by
        intro i j hi hj
        have hlo : auxBase ≤ sinzVar auxBase k i j := by unfold sinzVar; omega
        have hhi : sinzVar auxBase k i j < auxEnd := by
          unfold sinzVar; dsimp [auxEnd]
          have hm : (i + 1) * k ≤ (lits.length - 1) * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.succ_mul] at hm
          omega
        have hdm := sinzVar_div_mod auxBase k i j hj
        show (if auxBase ≤ sinzVar auxBase k i j ∧ sinzVar auxBase k i j < auxEnd then _ else _) = _
        simp [hlo, hhi, hdm.1, hdm.2]
      refine ⟨α', hagree, ?_⟩
      rw [evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- row0
        rw [evalCNF_iff]
        intro c hc
        cases List.mem_cons.mp hc with
        | inl h0 =>
          subst h0
          rw [evalClause_iff]
          cases hx : evalLit α (lits.getD 0 0)
          · refine ⟨flipLit (lits.getD 0 0), List.mem_cons_self, ?_⟩
            rw [evalLit_flipLit, hlitsEq 0 (by omega), hx]; rfl
          · refine ⟨posLit (sinzVar auxBase k 0 0), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            rw [evalLit_posLit, hsinzEval 0 0 (by omega) hkpos, decide_eq_true_eq]
            have hc0 := countTrueLits_take_succ α lits 0 (by omega)
            have hz0 : countTrueLits α (lits.take 0) = 0 := rfl
            rw [hz0, hx] at hc0
            simp only [↓reduceIte] at hc0
            omega
        | inr htail =>
          obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp htail
          have hjlt : j0 < k - 1 := List.mem_range.mp hj0
          rw [evalClause_iff]
          refine ⟨negLit (sinzVar auxBase k 0 (j0 + 1)), List.mem_cons_self, ?_⟩
          rw [evalLit_negLit, hsinzEval 0 (j0 + 1) (by omega) (by omega)]
          have hc0 := countTrueLits_take_succ α lits 0 (by omega)
          have hz0 : countTrueLits α (lits.take 0) = 0 := rfl
          rw [hz0] at hc0
          have hle1 : countTrueLits α (lits.take 1) ≤ 1 := by
            cases h0b : evalLit α (lits.getD 0 0) <;> rw [h0b] at hc0 <;> simp at hc0 <;> omega
          have hnot : ¬ (j0 + 1 + 1 ≤ countTrueLits α (lits.take 1)) := by omega
          simp [hnot]
      · -- midRows
        rw [evalCNF_iff]
        intro c hc
        obtain ⟨i0, hi0, hmem⟩ := List.mem_flatMap.mp hc
        have hi0lt : i0 < lits.length - 2 := List.mem_range.mp hi0
        let i := i0 + 1
        have hilt : i < lits.length - 1 := by dsimp [i]; omega
        have hiN : i < lits.length := by dsimp [i]; omega
        have hstep := countTrueLits_take_succ α lits i hiN
        have hmono : countTrueLits α (lits.take (i - 1 + 1)) ≤ countTrueLits α (lits.take (i + 1)) :=
          countTrueLits_take_mono α lits (by omega)
        have hisub : i - 1 + 1 = i := by dsimp [i]
        rw [List.mem_append, List.mem_append] at hmem
        rcases hmem with (hhead | hjcl) | htail
        · -- headCl: 2 clauses
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl
          · rw [evalClause_iff]
            cases hx : evalLit α (lits.getD i 0)
            · refine ⟨flipLit (lits.getD i 0), List.mem_cons_self, ?_⟩
              rw [evalLit_flipLit, hlitsEq i hiN, hx]; rfl
            · refine ⟨posLit (sinzVar auxBase k i 0), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              rw [evalLit_posLit, hsinzEval i 0 hilt hkpos, decide_eq_true_eq]
              simp only [hx, ↓reduceIte] at hstep; omega
          · rw [evalClause_iff]
            by_cases hs : 1 ≤ countTrueLits α (lits.take i)
            · refine ⟨posLit (sinzVar auxBase k i 0), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              rw [evalLit_posLit, hsinzEval i 0 hilt hkpos, decide_eq_true_eq]
              rw [hisub] at hmono; omega
            · refine ⟨negLit (sinzVar auxBase k (i - 1) 0), List.mem_cons_self, ?_⟩
              rw [evalLit_negLit, hsinzEval (i - 1) 0 (by omega) hkpos, hisub]
              simp [hs]
        · -- jCl: 2 clauses per j = j0 + 1
          obtain ⟨j0, hj0, hjmem⟩ := List.mem_flatMap.mp hjcl
          have hj0lt : j0 < k - 1 := List.mem_range.mp hj0
          let j := j0 + 1
          have hjlt : j < k := by dsimp [j]; omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hjmem
          rcases hjmem with rfl | rfl
          · rw [evalClause_iff]
            cases hx : evalLit α (lits.getD i 0)
            · refine ⟨flipLit (lits.getD i 0), List.mem_cons_self, ?_⟩
              rw [evalLit_flipLit, hlitsEq i hiN, hx]; rfl
            · by_cases hs : j ≤ countTrueLits α (lits.take i)
              · refine ⟨posLit (sinzVar auxBase k i j),
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
                rw [evalLit_posLit, hsinzEval i j hilt hjlt, decide_eq_true_eq]
                simp only [hx, ↓reduceIte] at hstep; omega
              · refine ⟨negLit (sinzVar auxBase k (i - 1) (j - 1)),
                  List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
                rw [evalLit_negLit, hsinzEval (i - 1) (j - 1) (by omega) (by omega), hisub]
                have hj1 : j - 1 + 1 = j := by dsimp [j]
                rw [hj1]; simp [hs]
          · rw [evalClause_iff]
            by_cases hs : j + 1 ≤ countTrueLits α (lits.take i)
            · refine ⟨posLit (sinzVar auxBase k i j), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              rw [evalLit_posLit, hsinzEval i j hilt hjlt, decide_eq_true_eq]
              rw [hisub] at hmono; omega
            · refine ⟨negLit (sinzVar auxBase k (i - 1) j), List.mem_cons_self, ?_⟩
              rw [evalLit_negLit, hsinzEval (i - 1) j (by omega) hjlt, hisub]
              simp [hs]
        · -- tailCl: overflow guard ¬(x_i ∧ s(i-1, k-1))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
          subst htail
          rw [evalClause_iff]
          cases hx : evalLit α (lits.getD i 0)
          · refine ⟨flipLit (lits.getD i 0), List.mem_cons_self, ?_⟩
            rw [evalLit_flipLit, hlitsEq i hiN, hx]; rfl
          · refine ⟨negLit (sinzVar auxBase k (i - 1) (k - 1)),
              List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            rw [evalLit_negLit, hsinzEval (i - 1) (k - 1) (by omega) (by omega), hisub]
            have hk1 : k - 1 + 1 = k := by omega
            have hleAll : countTrueLits α (lits.take (i + 1)) ≤ countTrueLits α lits := by
              calc countTrueLits α (lits.take (i + 1))
                  ≤ countTrueLits α (lits.take lits.length) := countTrueLits_take_mono α lits (by omega)
                _ = countTrueLits α lits := by rw [List.take_of_length_le (Nat.le_refl _)]
            simp only [hx, ↓reduceIte] at hstep
            have hnot : ¬ (k ≤ countTrueLits α (lits.take i)) := by omega
            rw [hk1]; simp [hnot]
      · -- lastCl: overflow guard ¬(x_{n-1} ∧ s(n-2, k-1))
        rw [evalCNF_iff]
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        rw [evalClause_iff]
        cases hx : evalLit α (lits.getD (lits.length - 1) 0)
        · refine ⟨flipLit (lits.getD (lits.length - 1) 0), List.mem_cons_self, ?_⟩
          rw [evalLit_flipLit, hlitsEq (lits.length - 1) (by omega), hx]; rfl
        · refine ⟨negLit (sinzVar auxBase k (lits.length - 2) (k - 1)),
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [evalLit_negLit, hsinzEval (lits.length - 2) (k - 1) (by omega) (by omega)]
          have hk1 : k - 1 + 1 = k := by omega
          have hstep := countTrueLits_take_succ α lits (lits.length - 1) (by omega)
          have hn1 : lits.length - 1 + 1 = lits.length := by omega
          have hn2eq : lits.length - 2 + 1 = lits.length - 1 := by omega
          rw [hn1, List.take_of_length_le (Nat.le_refl _)] at hstep
          simp only [hx, ↓reduceIte] at hstep
          rw [hk1, hn2eq]
          have hnot : ¬ (k ≤ countTrueLits α (lits.take (lits.length - 1))) := by omega
          simp [hnot]

private theorem countTrueLits_map_negLit (α : Nat → Bool) (vars : List Nat) :
    countTrueLits α (vars.map negLit) + countTrueVars α vars = vars.length := by
  unfold countTrueLits countTrueVars
  induction vars with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, evalLit_negLit, List.length_cons]
    cases α v <;> simp <;> omega

/-- **Framed Sinz At-Least Soundness** for an arbitrary list of base variables `vars`. -/
theorem sinz_at_least_vars_extend (α : Nat → Bool) (vars : List Nat) (m auxBase : Nat)
    (hge : m ≤ countTrueVars α vars)
    (hdisj : ∀ v ∈ vars, v < auxBase ∨ auxBase + sinzAuxCount vars.length (vars.length - m) ≤ v) :
    ∃ α' : Nat → Bool,
      (∀ v, (v < auxBase ∨ auxBase + sinzAuxCount vars.length (vars.length - m) ≤ v) → α' v = α v) ∧
      evalCNF α' (sinzAtLeastVars vars m auxBase) = true := by
  have hpart := countTrueLits_map_negLit α vars
  have hleLen : m ≤ vars.length := by omega
  unfold sinzAtLeastVars
  have hnotgt : ¬ (m > vars.length) := by omega
  simp only [hnotgt, ↓reduceIte]
  have hcap : countTrueLits α (vars.map negLit) ≤ vars.length - m := by omega
  have hdisj' : ∀ l ∈ vars.map negLit,
      litVar l < auxBase ∨ auxBase + sinzAuxCount (vars.map negLit).length (vars.length - m) ≤ litVar l := by
    intro l hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    have hlv : litVar (negLit v) = v := by unfold litVar negLit; omega
    rw [hlv, List.length_map]
    exact hdisj v hv
  obtain ⟨α', hagree, hsat⟩ := sinz_at_most_lits_extend α (vars.map negLit) (vars.length - m) auxBase hcap hdisj'
  refine ⟨α', ?_, hsat⟩
  simpa [List.length_map] using hagree

/-- **Sinz At-Least Soundness on `[0, n)`** (`sinz_at_least_sound`):
    If `countTrue α n ≥ m`, there is an extension `α'` agreeing with `α` on `0..n-1`
    that satisfies all Sinz sequential-counter clauses `sinzAtLeastVars (List.range n) m n`. -/
theorem sinz_at_least_sound (α : Nat → Bool) (n m : Nat) (hge : m ≤ countTrue α n) :
    ∃ α' : Nat → Bool,
      (∀ v, v < n → α' v = α v) ∧
      evalCNF α' (sinzAtLeastVars (List.range n) m n) = true := by
  obtain ⟨α', hagree, hsat⟩ := sinz_at_least_vars_extend α (List.range n) m n hge (fun v hv =>
    Or.inl (List.mem_range.mp hv))
  exact ⟨α', fun v hv => hagree v (Or.inl hv), hsat⟩

/-! ## 6. Interval `k`-AP-Free CNF Bridge (`Erdos142Patched.r`) -/

/-- Forbidden non-constant `k`-term progression clauses on `[0, N)`. -/
def intervalAPClauses (k N : Nat) : List Clause :=
  (List.range N).flatMap fun step =>
    let d := step + 1
    if (k - 1) * d < N then
      (List.range (N - (k - 1) * d)).map fun a =>
        (List.range k).map fun i => negLit (a + i * d)
    else []

/-- Full CNF for `k`-AP-free subset of `[0, N)` of cardinality `≥ m`. -/
def intervalAPCNF (k N m : Nat) : List Clause :=
  intervalAPClauses k N ++ sinzAtLeastVars (List.range N) m N

/-- Total number of variables in `intervalAPCNF k N m`. -/
def intervalAPNumVars (N m : Nat) : Nat :=
  N + sinzAuxCount N (N - m)

private theorem countTrue_elem_eq_length (N : Nat) (S : List Nat)
    (hnodup : S.Nodup) (hbound : ∀ x ∈ S, x < N) :
    countTrue (fun v => S.elem v) N = S.length := by
  unfold countTrue countTrueVars
  have hperm : ((List.range N).filter (fun v => S.elem v)).Perm S := by
    have hnd : ((List.range N).filter (fun v => S.elem v)).Nodup :=
      List.nodup_range.sublist List.filter_sublist
    rw [List.perm_ext_iff_of_nodup hnd hnodup]
    intro x
    simp only [List.mem_filter, List.mem_range]
    constructor
    · exact fun h => List.mem_of_elem_eq_true h.2
    · exact fun hx => ⟨hbound x hx, List.elem_eq_true_of_mem hx⟩
  exact hperm.length_eq

private theorem evalCNF_intervalAPClauses {k N : Nat} {S : List Nat}
    (hfree : Erdos142Patched.APFreeList k S)
    {α' : Nat → Bool} (hagree : ∀ v, v < N → α' v = S.elem v) :
    evalCNF α' (intervalAPClauses k N) = true := by
  rw [evalCNF_iff]
  intro c hc
  obtain ⟨step, hstep, hinner⟩ := List.mem_flatMap.mp hc
  dsimp only at hinner
  split at hinner
  · rename_i hlt
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hinner
    have halt : a < N - (k - 1) * (step + 1) := List.mem_range.mp ha
    rw [evalClause_iff]
    by_cases hex : ∃ i < k, S.elem (a + i * (step + 1)) = false
    · obtain ⟨i, hik, hfalse⟩ := hex
      have hibound : a + i * (step + 1) < N := by
        have hm : i * (step + 1) ≤ (k - 1) * (step + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨negLit (a + i * (step + 1)), List.mem_map.mpr ⟨i, List.mem_range.mpr hik, rfl⟩, ?_⟩
      rw [evalLit_negLit, hagree _ hibound, hfalse]; rfl
    · exfalso
      apply hfree a (step + 1) (by omega)
      intro i hik
      cases he : S.elem (a + i * (step + 1))
      · exact (hex ⟨i, hik, he⟩).elim
      · exact List.mem_of_elem_eq_true he
  · simp at hinner

/-- Pure zero-`Classical.choice` interval cardinality upper bound from an LRAT proof. -/
theorem interval_admissible_card_lt_of_lrat {k N m numVars : Nat} {steps : List LRATStep}
    (hcheck : checkLRAT numVars (intervalAPCNF k N m) steps = true)
    (S : List Nat) (hadm : Erdos142Patched.IntervalAdmissible k N S) :
    S.length < m := by
  by_cases hlt : S.length < m
  · exact hlt
  · exfalso
    let α : Nat → Bool := fun v => S.elem v
    have hcard : countTrue α N = S.length := countTrue_elem_eq_length N S hadm.1 hadm.2.1
    have hge : m ≤ countTrue α N := by omega
    obtain ⟨α', hagree, hsinz⟩ := sinz_at_least_sound α N m hge
    have hap : evalCNF α' (intervalAPClauses k N) = true :=
      evalCNF_intervalAPClauses hadm.2.2 hagree
    have hsat : evalCNF α' (intervalAPCNF k N m) = true := by
      unfold intervalAPCNF
      rw [evalCNF_append, hap, hsinz]
      rfl
    exact lrat_unsat_sound numVars (intervalAPCNF k N m) steps hcheck α' hsat

/-- **Interval `k`-AP-Free LRAT Bridge (`interval_ap_cnf_sound`)**:
    Connects `checkLRAT` directly to `Erdos142Patched.r k N < m`. -/
theorem interval_ap_cnf_sound {k N m numVars : Nat} (hk : 1 ≤ k) {steps : List LRATStep}
    (hcheck : checkLRAT numVars (intervalAPCNF k N m) steps = true) :
    Erdos142Patched.r k N < m := by
  obtain ⟨S, hadm, hlen⟩ := Erdos142Patched.interval_r_attained hk N
  rw [← hlen]
  exact interval_admissible_card_lt_of_lrat hcheck S hadm

/-! ### Computable Interval Witness Lower-Bound Verifier (for Exact Two-Sided `r k N = m`) -/

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

def checkIntervalAPFree (k N : Nat) (S : List Nat) : Bool :=
  (List.range N).all fun step =>
    let d := step + 1
    if (k - 1) * d < N then
      (List.range (N - (k - 1) * d)).all fun a =>
        !((List.range k).all fun i => S.elem (a + i * d))
    else true

def checkIntervalWitness (k N : Nat) (S : List Nat) : Bool :=
  isStrictlyInc S && S.all (fun x => decide (x < N)) && checkIntervalAPFree k N S

private theorem mem_tail_gt_of_strictlyInc {a x : Nat} {xs : List Nat}
    (h : isStrictlyInc (a :: xs) = true) (hx : x ∈ xs) : a < x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons b rest ih =>
    unfold isStrictlyInc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h.1
    | inr hmem => exact Nat.lt_trans h.1 (ih h.2 hmem)

private theorem nodup_of_strictlyInc {S : List Nat} (h : isStrictlyInc S = true) : S.Nodup := by
  induction S with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => Nat.lt_irrefl a (mem_tail_gt_of_strictlyInc h hmem), ?_⟩
    cases xs with
    | nil => simp
    | cons b rest =>
      unfold isStrictlyInc at h
      simp only [Bool.and_eq_true] at h
      exact ih h.2

theorem interval_witness_admissible {k N : Nat} {S : List Nat} (hk : 2 ≤ k)
    (h : checkIntervalWitness k N S = true) :
    Erdos142Patched.IntervalAdmissible k N S := by
  unfold checkIntervalWitness at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hinc, hlt⟩, hap⟩
  refine ⟨nodup_of_strictlyInc hinc, hlt, ?_⟩
  intro a d hd hall
  have hlast : a + (k - 1) * d < N := hlt _ (hall (k - 1) (by omega))
  have hdlt : d - 1 < N := by
    have hmul : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  unfold checkIntervalAPFree at hap
  have h1 := List.all_eq_true.mp hap (d - 1) (List.mem_range.mpr hdlt)
  dsimp only at h1
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1] at h1
  have hkd : (k - 1) * d < N := by omega
  simp only [hkd, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr (by omega))
  have hallB : ((List.range k).all fun i => S.elem (a + i * d)) = true := by
    rw [List.all_eq_true]
    intro i hi
    exact List.elem_eq_true_of_mem (hall i (List.mem_range.mp hi))
  rw [hallB] at h2
  cases h2

theorem interval_r_ge_of_witness {k N : Nat} {S : List Nat} (hk : 2 ≤ k)
    (h : checkIntervalWitness k N S = true) : S.length ≤ Erdos142Patched.r k N :=
  Erdos142Patched.interval_length_le_r k N S (interval_witness_admissible hk h)

/-! ## 7. Finite-Group 4-AP-Free CNF Bridge (`Order64Abelian.FinGroup`) -/

/-- Forbidden 4-distinct-term right AP clauses on `G : FinGroup n` (`t0 < t3` canonical orientation). -/
def groupAP4Clauses {n : Nat} (G : Order64Abelian.FinGroup n) : List Clause :=
  (List.finRange n).flatMap fun a =>
    (List.finRange n).flatMap fun g =>
      let t0 := a
      let t1 := G.mul t0 g
      let t2 := G.mul t1 g
      let t3 := G.mul t2 g
      if decide (t0.val < t3.val) && (t0 != t1) && (t0 != t2) &&
         (t1 != t2) && (t1 != t3) && (t2 != t3) then
        [[negLit t0.val, negLit t1.val, negLit t2.val, negLit t3.val]]
      else []

/-- Full CNF for a 4-AP-free subset of `G : FinGroup n` with cardinality `≥ m`. -/
def groupAP4CNF {n : Nat} (G : Order64Abelian.FinGroup n) (m : Nat) : List Clause :=
  groupAP4Clauses G ++ sinzAtLeastVars (List.range n) m n

/-- Helper: any 4-AP-free subset `S : Fin n → Bool` satisfies `groupAP4Clauses G` under any
    assignment `α'` agreeing with `S` on `0..n-1`. -/
theorem evalCNF_groupAP4Clauses {n : Nat} (G : Order64Abelian.FinGroup n)
    {S : Fin n → Bool} (hfree : G.AP4Free S)
    {α' : Nat → Bool} (hagree : ∀ i : Fin n, α' i.val = S i) :
    evalCNF α' (groupAP4Clauses G) = true := by
  rw [evalCNF_iff]
  intro c hc
  obtain ⟨a, _, hg⟩ := List.mem_flatMap.mp hc
  obtain ⟨g, _, hcl⟩ := List.mem_flatMap.mp hg
  dsimp only at hcl
  split at hcl
  · rename_i hcond
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨h03lt, d01⟩, d02⟩, d12⟩, d13⟩, d23⟩
    have d03 : a ≠ G.mul (G.mul (G.mul a g) g) g := by
      intro heq
      have hval := congrArg Fin.val heq
      omega
    rw [evalClause_iff]
    cases h0 : S a
    · exact ⟨negLit a.val, by simp, by rw [evalLit_negLit, hagree a, h0]; rfl⟩
    · cases h1 : S (G.mul a g)
      · exact ⟨negLit (G.mul a g).val, by simp, by rw [evalLit_negLit, hagree _, h1]; rfl⟩
      · cases h2 : S (G.mul (G.mul a g) g)
        · exact ⟨negLit (G.mul (G.mul a g) g).val, by simp, by rw [evalLit_negLit, hagree _, h2]; rfl⟩
        · cases h3 : S (G.mul (G.mul (G.mul a g) g) g)
          · exact ⟨negLit (G.mul (G.mul (G.mul a g) g) g).val, by simp,
              by rw [evalLit_negLit, hagree _, h3]; rfl⟩
          · exact (hfree ⟨a, g, h0, h1, h2, h3, d01, d02, d03, d12, d13, d23⟩).elim
  · simp at hcl

/-- Relate `Order64Abelian.subsetCard S` to `countTrue` on `0..n-1`. -/
theorem subsetCard_eq_countTrue {n : Nat} (S : Fin n → Bool) :
    Order64Abelian.subsetCard S = countTrue (fun v => if h : v < n then S ⟨v, h⟩ else false) n := by
  unfold Order64Abelian.subsetCard countTrue countTrueVars
  suffices ∀ k (hk : k ≤ n),
      (((List.finRange n).take k).filter S).length =
      ((List.range k).filter (fun v => if h : v < n then S ⟨v, h⟩ else false)).length by
    have h := this n (Nat.le_refl n)
    rw [List.take_of_length_le (by simp)] at h
    exact h
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : k < n := by omega
    have htk : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hklt⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hlen : ((List.finRange n).take k).length = k := by simp; omega
        by_cases hik : i < k
        · have hl : i < ((List.finRange n).take k).length := by omega
          rw [List.getElem_append_left hl]; simp
        · have hge : ((List.finRange n).take k).length ≤ i := by omega
          rw [List.getElem_append_right hge]
          have hik' : i = k := by simp at h1; omega
          subst hik'
          apply Fin.ext; simp [hlen]
    rw [htk, List.filter_append, List.length_append, ih (by omega),
        List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, hklt, ↓reduceDIte]
    cases S ⟨k, hklt⟩ <;> simp

/-- **Finite-Group 4-AP-Free LRAT Bridge (`group_ap4_cnf_sound`)**:
    Connects `checkLRAT` directly to `Order64Abelian.FinGroup.UpperBound`. Zero `Classical.choice`. -/
theorem group_ap4_cnf_sound {n m numVars : Nat} (G : Order64Abelian.FinGroup n)
    {steps : List LRATStep}
    (hcheck : checkLRAT numVars (groupAP4CNF G m) steps = true) :
    G.UpperBound (m - 1) := by
  intro S hfree
  by_cases hle : Order64Abelian.subsetCard S ≤ m - 1
  · exact hle
  · exfalso
    by_cases hm0 : m = 0
    · subst hm0
      let α : Nat → Bool := fun v => if h : v < n then S ⟨v, h⟩ else false
      obtain ⟨α', hagree, hsinz⟩ := sinz_at_least_sound α n 0 (Nat.zero_le _)
      have hap : evalCNF α' (groupAP4Clauses G) = true :=
        evalCNF_groupAP4Clauses G hfree (fun i => by rw [hagree i.val i.isLt]; simp [α, i.isLt])
      have hsat : evalCNF α' (groupAP4CNF G 0) = true := by
        unfold groupAP4CNF; rw [evalCNF_append, hap, hsinz]; rfl
      exact lrat_unsat_sound numVars (groupAP4CNF G 0) steps hcheck α' hsat
    · let α : Nat → Bool := fun v => if h : v < n then S ⟨v, h⟩ else false
      have hcard : countTrue α n = Order64Abelian.subsetCard S := (subsetCard_eq_countTrue S).symm
      have hge : m ≤ countTrue α n := by omega
      obtain ⟨α', hagree, hsinz⟩ := sinz_at_least_sound α n m hge
      have hap : evalCNF α' (groupAP4Clauses G) = true :=
        evalCNF_groupAP4Clauses G hfree (fun i => by rw [hagree i.val i.isLt]; simp [α, i.isLt])
      have hsat : evalCNF α' (groupAP4CNF G m) = true := by
        unfold groupAP4CNF; rw [evalCNF_append, hap, hsinz]; rfl
      exact lrat_unsat_sound numVars (groupAP4CNF G m) steps hcheck α' hsat

/-- Helper: preserve `evalCNF` across any two assignments agreeing on all variables occurring in `cnf`. -/
theorem evalCNF_congr {α β : Nat → Bool} {cnf : List Clause}
    (h : ∀ c ∈ cnf, ∀ l ∈ c, α (litVar l) = β (litVar l)) :
    evalCNF α cnf = evalCNF β cnf := by
  rw [Bool.eq_iff_iff, evalCNF_iff, evalCNF_iff]
  constructor
  · intro hα c hc
    obtain ⟨l, hl, hev⟩ := (evalClause_iff α c).mp (hα c hc)
    exact (evalClause_iff β c).mpr ⟨l, hl, by rw [← evalLit_congr_var (h c hc l hl)]; exact hev⟩
  · intro hβ c hc
    obtain ⟨l, hl, hev⟩ := (evalClause_iff β c).mp (hβ c hc)
    exact (evalClause_iff α c).mpr ⟨l, hl, by rw [evalLit_congr_var (h c hc l hl)]; exact hev⟩


/-! ## 8. Live Kernel-Checked Interval `r_k(N)` LRAT Proofs (Pure `decide`, Zero `native_decide`) -/

-- r_3(14) ≤ 8: 79 vars, 180 orig clauses, 42 LRAT steps, 309 hints
private def lrat_r3_14 : List LRATStep := [
  .add 181 [68] [81,82,70,71,3,59],
  .add 182 [78] [181,93],
  .add 183 [88] [182,104],
  .add 184 [19,92,25,27] [181,29,36,107,94],
  .add 185 [21,25,27] [181,182,11,21,30,168,156,145,133,120,184,144,131,118,106,105,95,94,33,5,59,83,71],
  .add 186 [17,70,25,27] [35,40,83,70],
  .add 187 [80,112,25,27] [181,182,183,95,94,186,129,117,116,105,6],
  .add 188 [92,25,27] [184,12,185,168,155,142,130,187,106,107,117,118,7,129],
  .add 189 [25,27] [12,185,188,168,119,155,130,143,142,132,131,8,120],
  .add 190 [19,123,17,27] [22,9,153,189,166,179],
  .add 191 [113,17,27] [181,141,189,190,179,142,167,154,156,155,166,144,30,19,28,132,94,120,107],
  .add 192 [90,59,17] [182,106,105,95,17,83],
  .add 193 [17,27] [40,191,70,130,192,119,118,42,7,48,107,60,95,72,84],
  .add 194 [80,49,15] [181,95,94,16,84,72],
  .add 195 [15,27] [189,193,30,42,179,48,167,60,155,194,106,117,129,141,142,153,22,166],
  .add 196 [115,27] [143,189,154,179,166,167,22,156,144],
  .add 197 [27] [181,182,183,189,193,195,196,179,116,131,167,129,118,106,105,95,94,36,5,142,83,155,71,33,59],
  .add 198 [157] [197,180],
  .add 199 [147] [198,178],
  .add 200 [137] [199,167],
  .add 201 [125] [198,199,200,154,155,165,166,177,11],
  .add 202 [115] [201,143],
  .add 203 [100] [181,182,183,117,116,106,105,6,94],
  .add 204 [23,16] [182,198,201,202,203,131,129,141,142,10,20,153,118,165,105,177,29],
  .add 205 [16] [181,182,198,201,202,203,131,204,129,119,141,142,152,164,177,29,105,107,118,94,18],
  .add 206 [105] [202,132],
  .add 207 [90] [181,205,106,192,94,71,25,59],
  .add 208 [102] [181,205,207,119,118,7,107,94,194,25,59],
  .add 209 [112] [208,130],
  .add 210 [122] [209,141],
  .add 211 [18] [201,209,142],
  .add 212 [21] [205,211,9],
  .add 213 [15] [205,211,8],
  .add 214 [134] [210,212,153],
  .add 215 [93] [206,213,120],
  .add 216 [144] [214,165],
  .add 217 [22] [199,214,166],
  .add 218 [24] [198,216,177],
  .add 219 [11] [205,217,28],
  .add 220 [13] [211,218,29],
  .add 221 [80] [181,219,94],
  .add 222 [] [215,220,221,107]
]

theorem r_3_14_le : Erdos142Patched.r 3 14 ≤ 8 := by
  have hlt : Erdos142Patched.r 3 14 < 9 :=
    interval_ap_cnf_sound (k := 3) (N := 14) (m := 9) (numVars := 79) (steps := lrat_r3_14) (by decide) (by decide)
  omega

-- r_3(20) ≤ 9: 210 vars, 479 orig clauses, 187 LRAT steps, 2617 hints
private def lrat_r3_20_c0 : List LRATStep := [
  .add 480 [19,106,2,4,31,37] [74,89,149,91,126,103],
  .add 481 [21,31,33,37,39] [45,59,66,75,87,90,47,16,60,101,457,124,435,146,414,168,392,191,369,213,346,234,323,301,280,259,238,217,195,172,480,279,257,256,236,25,214],
  .add 482 [2,4,8,166] [101,213,124,192,146,170,168,148,147,190,126,212,103,35,91],
  .add 483 [4,8,206,31] [122,255,144,234,166,482,188,80,209,254,232,231,211,210,189,6],
  .add 484 [3,8,206,31] [80,483,254,2,1,232,91,211,102,190,123,168,145],
  .add 485 [144,81,5,8,206] [190,144,168,166,145,188,189,209,22,37,231,254],
  .add 486 [145,206] [211,255,232,233,234,254,212,7],
  .add 487 [8,206,31] [483,486,484,485,101,123],
  .add 488 [5,206,31] [486,487,190,21,19,3,169,91,143,147,165,125,186,103,208,36,80,231,254],
  .add 489 [162,121,9] [209,186,187,208,5],
  .add 490 [15,4,9,144] [36,190,101,169,124,146,147,167,4,189],
  .add 491 [206,31,33] [486,487,488,190,122,490,169,144,148,165,126,489,231,254,80,49,103,91],
  .add 492 [3,125,19,208,31] [80,50,256,191,234,213],
  .add 493 [31,33,37,39] [16,15,491,47,481,60,48,457,435,414,392,369,346,323,300,278,277,257,74,81,89,236,91,215,102,194,124,147,169,492,480,171,172,192,193,214,5],
  .add 494 [14,208,145,2,4] [257,211,235,233,212,482,256,23],
  .add 495 [208,19,125,2,4] [190,494,8,24,256,191,234,213],
  .add 496 [22,16,147,249,292,37] [321,345,344,323,77,301,214,280,236,258],
  .add 497 [16,147,10,249,85,292,37,39] [496,345,83,88,324,149,303,172,282,195,260,217,238],
  .add 498 [17,229,19,292,33] [57,9,344,300,322],
  .add 499 [10,16,249,85,125,292,37,39] [191,497],
  .add 500 [19,125,2,4,33,37,39] [89,495,17,493,33,48,91,278,457,103,299,435,126,413,390,367,498,499,84,344,322,321,300,10],
  .add 501 [11,249,18,145,292,33,39] [84,344,322,321,301,40,67,279,212,256,234],
  .add 502 [16,147,249,210,292,33,37] [496,258,67,236,214],
  .add 503 [125,2,4,207,33,37,39] [190,500,277,17,33,48,493,299,457,435,413,390,367,345,501,324,191,303,281,259,502,238,57,85,217,344,91,195,321,103,83,88,126,172,149],
  .add 504 [2,4,207,33,37,39] [101,503,17,33,48,493,124,169,457,146,148,147,435,168,126,88,413,75,103,390,91,367,89,345,277,323,300],
  .add 505 [124,83,188,19,3] [169,146,50,147,167,168,189,38,36,212,235],
  .add 506 [228,210,249,3,4,207,292,33,37] [278,277,50,89,257,91,236,102,124,505,191,213,214,502,235,7],
  .add 507 [4,207,33,37,39] [122,504,276,17,33,48,493,90,457,298,435,413,390,367,345,324,302,280,506,300,322,323,344,83,88,57,84,145,502,168,191],
  .add 508 [207,33,37,39] [507,17,33,48,493,81,87,457,415,277,435,392,300,413,369,322,390,347,367,326,345,344,304,323,57,77,84,63,281,83,88,258,235,143,212,166,189],
  .add 509 [21,33,37,39] [75,90,87,508,482,255,234],
  .add 510 [4,8,206] [122,255,486,144,234,190,166,482,168,189,145,20],
  .add 511 [5,8,144,206] [485,123,101,102,1,91],
  .add 512 [8,206] [510,486,511],
  .add 513 [5,206] [255,486,512,190,21,19,3,169,91,147,102,125,123,103,145,36,167,233,188,210],
  .add 514 [33,37,39] [508,509,17,33,48,493,255,486,512,513,457,190,83,122,490,435,169,144,233,413,148,165,390,126,489,367,231,253,254,57,85,23,344,91,210,321,103,187,298,50,275],
  .add 515 [206,4,9] [255,486,122,490,144,233,165,489,231,254,49,23,91,210,102,188,124,167,146],
  .add 516 [144,83,9] [190,146,169,167,147,189,4],
  .add 517 [17,273,9,316,37] [53,346,69,369],
  .add 518 [28,273,356,37] [345,412,366,390,388,368,411,346,47],
  .add 519 [211,22,37,39] [280,18,514,301,457,434,323,412,518,391,59,70,370,281,349,304,327],
  .add 520 [189,210,9,336,37] [257,258,83,391,278,517,323,301,300,279,9],
  .add 521 [14,41,4,9,37,39] [102,124,83,18,514,516,519,457,434,211,412,233,391,520,370,235,213,212,23,5,77,256,191,348,169,325,148,147,126,38,103,279,90,302],
  .add 522 [24,20,26,207,22,336,39] [276,391,298,369,321,346,344,323,367,300,390,277,70],
  .add 523 [41,4,9,37,39] [521,515,83,519,18,514,36,78,39,457,434,103,412,126,520,522,148,236,77,84,169,214,191],
  .add 524 [25,273,356,37] [47,345,518,411,13,389,367],
  .add 525 [20,229,207,22,37,39] [300,18,514,323,457,434,518,524,412,346,522,368,14,389,411],
  .add 526 [4,9,37,39] [515,523,83,18,514,91,457,434,89,277,525,39,59,90,518,101,323,124,301,516,279,494],
  .add 527 [14,123,208,12,5,188] [235,188,212,210,189,233,37,256],
  .add 528 [9,37,39] [83,526,19,3,87,18,514,513,21,91,525,457,434,102,278,412,123,257,145,167,527,78,63,522],
  .add 529 [15,19,5,37,39] [78,63,26,81,513,87,18,522,457,412,434],
  .add 530 [228,5,37,39] [278,513,528,257,277,89,529,91,235,102,213,123,192,144,170,166,527,38,145,147,168,125,191,103,50],
  .add 531 [19,291,334,23,39] [70,388,28,365],
  .add 532 [26,14,18,123,334,271,5,37] [389,343,87,368,367,365,347,345,344,388,326,324,77,73,304,302,281,279,258,527],
  .add 533 [14,18,334,271,6,23,5,8,37] [389,143,87,368,166,347,532,326,69,12,304,346,281,324,258,302,279,527,256,62,233,101,211,123,190,145,168],
  .add 534 [5,37,39] [513,87,530,528,18,514,525,88,60,300,457,322,434,343,411,531,389,533,78,63,367,344],
  .add 535 [26,210,271,23,37,39] [343,83,534,18,514,88,60,365,122,457,145,434,168,411,389,388,367,43,344,258,77,84,236,214,191],
  .add 536 [166,145,23,4,8] [482,212,62],
  .add 537 [188,127,13,167] [236,235,215,6,193],
  .add 538 [13,294,6,23,18,4,8,37] [62,77,101,482,346,124,324,147,303,170,281,537,257,258,279,25,302],
  .add 539 [24,231,334,37] [301,389,322,368,344,346,366,324,388,302,59],
  .add 540 [231,334,23,356,37] [539,524,11,324,302],
  .add 541 [23,18,37,39] [83,18,514,88,60,534,457,122,434,145,411,168,389,540,190,368,279,536,538,257,234,236,256,214,40,191],
  .add 542 [18,37,39] [541,528,18,514,534,512,457,277,525,434,299,59,90,412,321,518,390,482,323,234,301,279,256,69,27,367,344],
  .add 543 [208,83,19,4,8] [257,146,236,168,215,495,50,193,191,170,214,147,38],
  .add 544 [20,37,39] [542,89,528,18,514,534,70,91,512,457,434,518,102,324,124,302,543,280,278,300,525,322,535,28],
  .add 545 [37,39] [542,89,544,528,534,91,9,10,90,519,482,103,258,235,126,236,24,148,215,193,170],
  .add 546 [8,4,188,2,19] [236,101,482,215,124,235,146,24,168,193,191,170,214,147,38],
  .add 547 [4,188,21,2,19] [546,101,39,124,235,516,213,212,38,5,147,191,169],
  .add 548 [9,5,188,21,2] [39,21,19,235,91,212,103,516,125],
  .add 549 [144,8,21,2] [190,101,168,123,146,144,125,166,103,189,91,61],
  .add 550 [188,21,22,2,19,39] [547,81,9,534,70,548,51,478,549,456,212,434,234,235,412,256,63,42,390,278,367,299,344,321],
  .add 551 [32,335,39] [410,545,432,478,455,456,34,434,411],
  .add 552 [273,19,39] [345,70,545,366,478,388,456,551,435,48,414,367,392,390,369,413,346,44],
  .add 553 [21,22,2,19,39] [550,9,552,258,323,280,301],
  .add 554 [4,208,2,19] [257,495,101,546,169,124,516,147,494,38,8,212,256,234],
  .add 555 [22,2,19,39] [553,545,70,552,478,323,300,278,554,513,81,276,551,298,388,321,366,343,344,364,365,44,386,58,409,455,432],
  .add 556 [290,123,14,20,2,19] [343,322,300,278,257,554,513,527,276,41,298,342,320],
  .add 557 [2,19,39] [101,545,552,555,123,478,324,88,60,10,26,302,145,280,167,259,556,237,531,551,411,81,67,433,124,214,455,147,76,169,191],
  .add 558 [23,81,19,39] [88,60,10,26,557,545,145,86,50,62,478,167,455,189,433,212,411,235,531,257,343,278,322,300],
  .add 559 [206,4] [512,515]
]

private def lrat_r3_20_c1 : List LRATStep := [
  .add 560 [312,271,19,39] [366,343,344,557,545,70,364,365,44,86,478,386,48,455,409,432],
  .add 561 [4,19,39] [122,559,557,545,70,558,276,86,90,478,298,455,321,433,560,412,388,551,411,48,44,522],
  .add 562 [19,39] [557,561,70,90,513,81,1,276,551,91,298,388,102,560,123,321,558],
  .add 563 [5,312,269,250,23,39] [513,301,88,562,143,277,279,300,257,90,11,548,51,342,166,365,527,78],
  .add 564 [312,269,250,23,39] [563,301,88,562,559,277,279,300,90,11,101,342,124,365,147,78,169,494,190],
  .add 565 [313,32,334,30,23,398] [387,388,409,46,432,455],
  .add 566 [206] [512,513,515],
  .add 567 [226] [566,276],
  .add 568 [312,23,39] [566,366,562,277,299,320,564,322,343,344,365,12],
  .add 569 [29,334,23,39] [566,43,389,60,568,545,562,478,277,565,48,67,31,367,344,322,301,300,279,90,75,256,549,234,212],
  .add 570 [334,23,39] [569,568,388],
  .add 571 [250,23,39] [566,301,60,570,545,562,88,279,551,411,478,277,257,67,433,300,236,455,90,75,214,76,101,191,123,168,145],
  .add 572 [23,39] [60,570,571,545,562,88,551,411,322,478,143,48,67,433,456,165,455,435,76,46,413,187,390,210,367,345,344,324,11,57,68,302,233,279,256],
  .add 573 [337,33,398] [412,456,433,435,455,413,16],
  .add 574 [33,273,39] [345,545,48,367,478,573,391,390,369,31,346],
  .add 575 [273,39] [345,574,366,551,389,388,368,367,346,13],
  .add 576 [144,39] [566,562,572,575,277,323,301,300,279,90,549,257,101,548,516,124],
  .add 577 [167,314,39] [566,234,562,572,575,277,323,299,301,300,321,279,257,256,235,27,78,344,367],
  .add 578 [166,39] [566,562,572,575,576,277,323,212,301,300,51,279,90,494,482,39],
  .add 579 [39] [566,545,562,572,575,578,478,277,323,234,577,301,300,389,279,90,551,257,256,573,75,85,236,25,390,91,214,73,103,192,126,170,148],
  .add 580 [419] [579,479],
  .add 581 [399] [580,477],
  .add 582 [379] [581,456],
  .add 583 [359] [582,435],
  .add 584 [30,315,21] [580,583,413,389,390,411,59,433,476,454],
  .add 585 [29,315,21] [580,59,389,584,476,410,15,454,432],
  .add 586 [337] [581,582,412,573,434],
  .add 587 [317] [586,391],
  .add 588 [315,21] [586,585,390],
  .add 589 [3,230,35,31,187] [86,80,279,256],
  .add 590 [377,31,187,12,21] [580,581,586,454,455,588,82,66,476,32,367,87,47,344,322,301,280,589,259,101,238,124,216,147,193,169,170,191,520,214,236],
  .add 591 [15,17,31,21] [566,8,42,56,27,588,277,367,299,344,321],
  .add 592 [17,31,167,21] [27,9,591,588,235,368,257,346,279,301,322,323,344,30,367],
  .add 593 [293,376,28,21] [586,366,390,388,367,410,45,432],
  .add 594 [270,209,21] [322,278,301,299,279,321,10],
  .add 595 [31,28,167,12,21] [234,592,590,256,593,594,345,344,44,11,279,323,301],
  .add 596 [16,292,30,28,167,21] [581,345,234,256,594,343,344,11,323,301,280,258,235,42,68,365,455,388,433,411],
  .add 597 [80] [122,123,101,102,1,91],
  .add 598 [100] [597,144],
  .add 599 [120] [598,165],
  .add 600 [377,124,23,21] [580,581,597,454,455,476,82,83,145,168],
  .add 601 [30,376,28,291,21] [433,364,411,386,388,409,365,432,45],
  .add 602 [17,292,21] [566,27,25,9,344,277,594,299,257,320,321,236,342,43,40,214,191,600,601,595,80,212,101,549,516,548,124],
  .add 603 [209,292,21] [580,581,594,345,602,343,344,11,29,323,301,280,279,258,44,601,454,455,476,86,87,547],
  .add 604 [25,143,37,35,186] [77,68,210,233],
  .add 605 [377,22,292,21] [566,580,581,597,454,455,602,603,82,476,256,145,87,167,188,604,344,321,299,277,554,86],
  .add 606 [2,19,292,21] [9,603,257,256,554,234,51,548,212,549],
  .add 607 [5,10,3,166,21] [597,51,2,212,145,189,167],
  .add 608 [12,4,10,186] [598,599,187,234,210,212,233,189,490,166],
  .add 609 [24,22,292,21] [566,597,344,602,603,321,256,299,234,277,213,606,50,607,191,608,38,145,167,168,189,39,211,233],
  .add 610 [19,25,292,21] [9,606,29,41,44,603,50,596,256,607,608],
  .add 611 [83,396,124,353,21] [146,169,168,147,75,82,430,453],
  .add 612 [4,82,10,25,186] [124,608,102,71,91],
  .add 613 [22,292,21] [566,580,605,609,602,603,610,29,257,256,277,234,299,213,321,343,364,601,386,66,47,408,191,476,611,612,51,607,548,212,549],
  .add 614 [2,144,5,188,21] [549,548],
  .add 615 [5,292,21] [597,51,602,603,257,256,234,212,190,614,2,145,167,168,527,39],
  .add 616 [11,292,21] [566,580,581,61,66,602,603,613,615,91,256,11,10,76,102,234,277,455,124,299,320,342,364,601,385,55,59,407,212,476,190,611],
  .add 617 [292,21] [602,603,613,615,616,256,608,234,62,101,482,124,516,39,494],
  .add 618 [28,21] [581,582,586,390,617,366,593,367,388,455,45,32,434,411],
  .add 619 [21] [580,588,617,618,366,367,59,14,387,45,476,409,454,432],
  .add 620 [248] [567,619,298],
  .add 621 [268] [620,320],
  .add 622 [288] [621,341],
  .add 623 [376,29,35,30,293] [566,619,433,46,411,389,368,367,13,58,346,277,323,300],
  .add 624 [29,35,30,293] [566,580,582,619,623,46,454,476,17,434,411,389,368,367,13,58,346,277,323,300],
  .add 625 [35,30,293] [580,582,624,366,388,411,433,434,454,17,476],
  .add 626 [30,293] [580,581,625,366,455,387,433,409,411,431,432,388,453,33,476],
  .add 627 [28,34,293,12] [566,580,581,586,619,390,455,366,626,367,433,388,30,410,431,432,453,476,518,69,323,300,278,277,256,81,54,608],
  .add 628 [34,293,12] [581,455,627,626,15,14,432,367,410,389],
  .add 629 [293,12] [566,580,586,587,597,598,619,626,628,32,16,369,367,389,390,410,46,432,454,476,47,346,323,300,278,277,257,74,65,86,236,145,166,168,546,214,527,191,24],
  .add 630 [22,31,292] [566,619,620,321,345,344,323,44,300,277],
  .add 631 [18,10,14,12] [566,598,599,619,277,187,629,300,210,345,322,233,324,344,302,279,257,256,235,53,212,166,189],
  .add 632 [35,31,12] [597,619,629,630,76,56,631,74,44,145,344,167,322,189,300,212,278,235,257],
  .add 633 [19,31,12] [597,619,74,44,629,145,344,630,167,322,56,188,300,210,278,233,257,256,527,80,554],
  .add 634 [31,12] [566,580,619,632,633,629,277,630,300,30,322,343,344,365,47,387,476,408,453,431,430,410,15,388],
  .add 635 [376,313,25,30] [433,387,411,409,388,432,31],
  .add 636 [18,12] [566,581,619,277,629,634,300,345,322,323,343,344,12,365,635,455,76,68,631],
  .add 637 [35,291,25,12] [580,581,582,598,619,68,629,634,636,345,86,58,365,635,454,476,17,89,434,91,411,103,388,565,125,65,323,146,166,300,168,278,495,257,527],
  .add 638 [291,25,12] [581,619,364,637,629,634,636,455,345,635,365,13,54,12,386,323,409,300,432,278,57,81,256,608],
  .add 639 [355,34,228,12] [566,580,581,619,620,431,455,278,277,629,453,432,345,476,81,324,554,302,506,280]
]

private def lrat_r3_20_c2 : List LRATStep := [
  .add 640 [29,270,12] [598,619,620,322,321,636,300,43,26,65,278,256,166,233,188,210],
  .add 641 [290,12] [597,598,619,620,621,622,343,342,634,636,322,321,640,12,300,26,363,278,386,409,639,86,556,554,167,166,145,3],
  .add 642 [12] [582,619,620,629,634,636,641,364,638,344,322,321,640,300,28,386,278,365,409,388,639,411,86,434,554,81],
  .add 643 [125,14,208,19] [190,257,211,235,233,213,256,191,50,37,554],
  .add 644 [14,208,19] [597,642,643,38,145,167,168,23,5,256,189,233,211],
  .add 645 [208,19] [597,642,644,38,7,24,145,256,234,213,191,168,36,21,554],
  .add 646 [295,31] [586,587,368,369,390,14],
  .add 647 [19] [581,586,619,642,645,41,278,300,322,344,626,646,346,323,28,67,367,389,390,410,46,432,455],
  .add 648 [228] [566,647,277],
  .add 649 [250] [619,648,300],
  .add 650 [270] [649,322],
  .add 651 [290] [650,343],
  .add 652 [24,26,32,29,294] [581,649,650,346,344,323,367,46,389,455,410,432],
  .add 653 [29,31] [580,642,651,15,14,646,365,652,387,77,408,476,430,454,453,432,46,410,630,389,367],
  .add 654 [26,376,31] [586,642,651,365,653,390,388,367,410,630,432,67],
  .add 655 [396,31] [454,653,654,30,32,630,453,366,431,388,410],
  .add 656 [31] [580,586,649,650,646,653,655,390,476,47,344,346,367,323,30],
  .add 657 [293] [656,626],
  .add 658 [273] [657,345],
  .add 659 [24] [650,657,344],
  .add 660 [22] [649,658,323],
  .add 661 [37] [642,659,77],
  .add 662 [27] [659,660,12],
  .add 663 [397] [580,661,476],
  .add 664 [312] [651,662,365],
  .add 665 [377] [663,454],
  .add 666 [] [656,659,664,665,635]
]

private def lrat_r3_20 : List LRATStep := lrat_r3_20_c0 ++ lrat_r3_20_c1 ++ lrat_r3_20_c2

theorem r_3_20_le : Erdos142Patched.r 3 20 ≤ 9 := by
  have hlt : Erdos142Patched.r 3 20 < 10 :=
    interval_ap_cnf_sound (k := 3) (N := 20) (m := 10) (numVars := 210) (steps := lrat_r3_20) (by decide) (by decide)
  omega

-- r_4(12) ≤ 8: 45 vars, 92 orig clauses, 23 LRAT steps, 142 hints
private def lrat_r4_12 : List LRATStep := [
  .add 93 [9,13,38,15,21] [17,32,22,24,31,19,10],
  .add 94 [13,50,15,19,21] [46,39,93,45,36,37,16,30,19,23],
  .add 95 [15,19,21,23] [8,15,77,69,62,54,94,61,52,43,44,17,37,22,30],
  .add 96 [42] [36,37,29,30,22,23,1,19],
  .add 97 [48] [96,44],
  .add 98 [54] [97,51],
  .add 99 [62] [96,97,98,60,59,53,52,46,45,4,38,29,30,10,23,19],
  .add 100 [68] [99,67],
  .add 101 [74] [100,74],
  .add 102 [80] [101,81],
  .add 103 [56,15,21,23] [96,97,100,53,52,95,46,45,84,39,17,75,22,18,31],
  .add 104 [70,21,23] [96,99,100,69,68,62,95,103,84,61,75,14,6,45,54],
  .add 105 [21,23] [104,76,77,84,9],
  .add 106 [23] [97,99,100,101,105,91,83,82,76,75,69,68,15,7,52,61],
  .add 107 [89] [106,92],
  .add 108 [83] [107,90],
  .add 109 [20] [102,107,89],
  .add 110 [77] [108,83],
  .add 111 [18] [101,108,82],
  .add 112 [71] [110,76],
  .add 113 [16] [100,110,75],
  .add 114 [14] [99,112,68],
  .add 115 [] [109,111,113,114,8]
]

theorem r_4_12_le : Erdos142Patched.r 4 12 ≤ 8 := by
  have hlt : Erdos142Patched.r 4 12 < 9 :=
    interval_ap_cnf_sound (k := 4) (N := 12) (m := 9) (numVars := 45) (steps := lrat_r4_12) (by decide) (by decide)
  omega

-- r_4(14) ≤ 9: 66 vars, 139 orig clauses, 41 LRAT steps, 379 hints
private def lrat_r4_14 : List LRATStep := [
  .add 140 [11,46,17,19,23,27] [22,26,42,31],
  .add 141 [13,17,19,23,25,27] [7,18,23,120,49,110,101,91,81,72,63,53,140,71,61,60,51,14,40],
  .add 142 [17,19,23,25,27] [141,9,19,120,110,101,91,80,70,61,52,140,69,58,59,25,50,27,41,32],
  .add 143 [10,78,19,25] [67,79,78,69,23,59,49],
  .add 144 [19,23,25,27] [11,19,142,120,110,100,89,79,143,70,26,61,31,52,41,42,50,51,3,60],
  .add 145 [7,69,9,46,11,88] [4,3,78,42,89,31,13],
  .add 146 [53,62,11,96,23] [59,60,61,99,68,52,145,51,40,41,22,32,98,27,88,12,78],
  .add 147 [52] [49,50,40,41,31,32,1,27],
  .add 148 [60] [147,59],
  .add 149 [68] [148,68],
  .add 150 [76] [149,77],
  .add 151 [84] [150,86],
  .add 152 [92] [151,95],
  .add 153 [11,96,23] [147,99,146,90,70,79,80,88,89,98,6],
  .add 154 [23,25,27] [147,148,11,144,120,109,99,153,90,69,81,79,80,71,88,61,60,98,52,25,14,27,42,32],
  .add 155 [100] [152,104],
  .add 156 [10,96,114,27] [147,148,69,99,79,90,88,89,81,80,97,98,71,7,60,107,24,118],
  .add 157 [79,11,96,25] [147,149,88,99,98,90,89,6,80,70,61,60,52,25,145,27,51,32,41],
  .add 158 [11,96,25] [147,149,150,157,79,78,70,61,60,5,4,87,51,98,40,14],
  .add 159 [96,25,27] [158,154,156,129],
  .add 160 [62,37,11] [147,61,60,41,52,51,42,3],
  .add 161 [81,21,19,98] [90,101,100,91,8],
  .add 162 [70,19,27] [148,70,69,26,160,31],
  .add 163 [25,27] [147,154,159,129,108,119,118,110,109,161,162,81,80,79,72,23,18,100,89,24,60,62,71,51,26,41,31],
  .add 164 [97,27] [108,163,117,138,128,127,119,118,110,109,162,19,9,79,89,100],
  .add 165 [71,27] [79,163,164,88,138,99,98,128,90,89,156,80,6],
  .add 166 [27] [147,148,150,152,163,164,165,138,70,69,162,60,153,105,127,117,116,107,24,97,87],
  .add 167 [131] [166,139],
  .add 168 [123] [167,137],
  .add 169 [115] [168,128],
  .add 170 [107] [169,119],
  .add 171 [70,96] [147,148,149,155,167,70,69,99,61,60,160,158,153,52,145,31,32,136,51,27,125,40,114,12,21,78,89],
  .add 172 [96] [147,169,99,171,90,79,80,81,88,89,97,98,6,7,71,107,60,118,16],
  .add 173 [104] [172,108],
  .add 174 [18] [170,172,109],
  .add 175 [112] [173,117],
  .add 176 [20] [169,173,118],
  .add 177 [120] [175,126],
  .add 178 [22] [168,175,127],
  .add 179 [24] [167,177,136],
  .add 180 [] [174,176,178,179,10]
]

theorem r_4_14_le : Erdos142Patched.r 4 14 ≤ 9 := by
  have hlt : Erdos142Patched.r 4 14 < 10 :=
    interval_ap_cnf_sound (k := 4) (N := 14) (m := 10) (numVars := 66) (steps := lrat_r4_14) (by decide) (by decide)
  omega

-- r_4(16) ≤ 10: 91 vars, 195 orig clauses, 93 LRAT steps, 1048 hints
private def lrat_r4_16_c0 : List LRATStep := [
  .add 196 [15,10,21,23,27,29,31] [21,28,34,11,63,172,76,160,89,149,137,125,114,103,102,91,33,78,52,65],
  .add 197 [63,96,10,17,21] [75,101,87,89,100,76,18],
  .add 198 [62] [63,64,52,53,41,42,1,36],
  .add 199 [72] [198,75],
  .add 200 [82] [199,86],
  .add 201 [92] [200,97],
  .add 202 [17,96,23,21,29] [198,29,197],
  .add 203 [74,106,21,27,29] [198,199,200,77,76,28,111,99,98,87,33,4,52,65],
  .add 204 [96,129,27,29,31] [101,147,13,90,172,160,159,149,148,23,202,137,124,203,88,99,100,111,33,28,34,52,78,65],
  .add 205 [129,27,29,31] [147,204,13,112,172,160,159,149,148,23,137,125,124,113,29,196],
  .add 206 [15,17,21,128,27] [198,28,8,135,76,123,88,112,100,197,6],
  .add 207 [106,14,21,27,29] [203,111,88,99],
  .add 208 [17,21,27,29,31] [198,205,136,206,125,207,113,123,101,197,135,90,35,32,79,36,68,43,55,56,66,67,78,3],
  .add 209 [21,27,29,31] [208,205,136,124,112,203,207,101,88,28,90,89,100,78,35,33,66,36,54,42],
  .add 210 [117,15,20,128,150,27] [134,135,146,21,159],
  .add 211 [15,16,20,128,150,27] [198,199,200,210,122,110,99,98,88,87,76,5],
  .add 212 [117,20,128,150,27,31] [134,135,146,23,159],
  .add 213 [104,17] [199,200,201,110,109,99,98,87,6],
  .add 214 [11,15,17,96,20,150,27,29] [6,29,213,100,159,121,88,146,77,133,32,17,41,65,53],
  .add 215 [15,27,29,31] [198,199,209,205,13,172,212,211,123,213,112,121,101,214,87,89,100,77,76,7,16,133,52,146,65,159,34],
  .add 216 [27,29,31] [198,199,200,201,209,215,205,13,109,172,212,123,122,111,99,98,88,87,77,76,4,16,65,52],
  .add 217 [22,14,115,20,160,31] [200,132,171,144,159,157,146,170,134,133,30,123,98,111],
  .add 218 [14,17,20,29,31] [199,201,109,216,121,183,217,171,29,160,87,148,99,136,111,125,123,113,134,135,100,146,30,158,170],
  .add 219 [13,10,15,17,20,150,31] [198,7,213,160,121,148,133,135,146,123,159,112,34,101,89,77,76,65,16,52],
  .add 220 [10,15,17,20,160,31] [198,199,87,171,160,219,148,100,136,112,125,123,114,134,102,146,89,158,159,77,76,170,34,65,31,53,36,42],
  .add 221 [17,20,29,31] [198,213,218,216,121,183,132,171,220,144,6,29,159,157,146,170,134,133,123,17,112,100,88,77,76,65,31,53,36,42],
  .add 222 [117,11,15,20,150] [134,160,146,148,159,135,19],
  .add 223 [11,15,16,20,150] [198,200,222,122,110,99,98,88,5,76],
  .add 224 [85,16,20,160,31] [99,171,110,160,122,148,134,135,136,146,124,158,112,170,100,30],
  .add 225 [20,29,31] [199,200,201,216,221,183,224,171,87,160,223,148,109,136,122,124,134,135,111,146,98,158,30,170],
  .add 226 [106,65,13,11] [112,77,101,88,90,99,78,111,5],
  .add 227 [13,11,16,29,31] [216,225,183,33,35,171,36,160,42,149,54,66,226,124,136,137,147,30,158,170],
  .add 228 [119,21,160] [136,171,147,160,158,159,149,170,137,10],
  .add 229 [11,23,16,29,31] [200,227,216,225,35,98,183,228,36,124,42,112,111,53,100,34,88,65,77],
  .add 230 [10,106,21,29] [198,199,87,112,99,101,100,111,89,33,77,76,66,25,54,41],
  .add 231 [16,29,31] [200,225,216,183,171,228,124,112,230,227,229,35,98,100,159,36,110,111,88,147,42,122,77,135,53,65,17],
  .add 232 [94,17,21] [198,200,99,98,18,88,76],
  .add 233 [106,148,17,21,29] [112,213,232,202,121,111,157,8,145,133],
  .add 234 [29,31] [225,231,22,216,183,170,158,233,147,123,134,135,145,9,157],
  .add 235 [22,21,117,17,31] [198,134,234,145,194,157,182,169,171,228,170,181,159,125,20,147,135,206,113,197,100,35,32,88,36,43,77,55,66],
  .add 236 [21,117,17,31] [235,234,9,194,135,182,147,158,169,170,181,11],
  .add 237 [117,17,31] [134,236,234,146,194,158,182,169,171,181,160,212,148],
  .add 238 [94,23,106,17] [198,199,200,99,98,88,87,226,76,26,4,52,65],
  .add 239 [23,20,17,31] [234,237,194,123,182,112,238,111,34,220,26,6,52,100,65,88,77],
  .add 240 [20,17,31] [239,213,234,237,121,194,123,132,182,112,144,171,217,157,159,220,169,146,6,181,133,100,32,17,88,41,77,53,65],
  .add 241 [17,31] [198,240,237,232,123,111,112,197,6,35,100,36,88,77,76,66,25,55,43],
  .add 242 [84,15,31] [198,199,88,87,234,241,77,76,194,66,182,55,171,223,35,25,36,43],
  .add 243 [74,13,21,15] [198,77,76,25,66,41,55,54,43,14,36],
  .add 244 [15,31] [234,241,242,194,182,224,228,124,112,101,100,243,89,35,226,36,66,42,55,53,43,65,15],
  .add 245 [85,31] [99,234,241,244,194,111,182,124,224,228],
  .add 246 [21,31] [198,199,245,88,87,77,76,35,66,36,55,42,43,53,54,2,65],
  .add 247 [31] [201,234,241,244,246,194,109,182,122,171,134,160,146,148,158,212,169,181],
  .add 248 [181] [247,195],
  .add 249 [171] [248,193],
  .add 250 [161] [249,182],
  .add 251 [151] [250,171],
  .add 252 [139] [248,249,250,251,158,159,169,170,180,181,192,12],
  .add 253 [129] [252,147],
  .add 254 [119] [253,136],
  .add 255 [94] [198,199,200,99,98,88,87,77,76,4,65,52,53,14,42,36],
  .add 256 [104] [255,110],
  .add 257 [13,1,64,16] [248,252,253,254,255,256,124,122,112,111,134,135,101,145,146,24,243,65,89,52,19,33,157,192,169,180],
  .add 258 [84,16] [198,199,249,251,253,254,255,256,88,87,124,122,76,111,134,135,223,19,145,28,157,181,169],
  .add 259 [64,16] [252,253,254,255,256,124,122,258,112,111,134,135,100,101,146,257,243,36,89,42,17,53,65],
  .add 260 [16] [254,124,258,259,112,100,77,226,101,89],
  .add 261 [109] [254,125],
  .add 262 [114] [256,121],
  .add 263 [124] [262,132],
  .add 264 [117,13] [250,252,253,260,134,135,145,146,9,20,157,170],
  .add 265 [13] [198,252,255,260,262,264,123,112,111,6,7,197,133,146],
  .add 266 [20] [199,248,249,251,252,255,260,262,263,265,146,144,134,133,123,112,111,100,87,19,157,169,180,181,192,214],
  .add 267 [126] [255,260,262,266,134,133,123,8,111],
  .add 268 [136] [267,145],
  .add 269 [146] [268,156],
  .add 270 [156] [269,167],
  .add 271 [26] [248,249,260,266,269,270,181,179,168,192,22],
  .add 272 [15] [253,260,266,271,206],
  .add 273 [97] [261,272,113],
  .add 274 [106] [255,272,111],
  .add 275 [85] [265,273,100]
]

private def lrat_r4_16_c1 : List LRATStep := [
  .add 276 [10] [199,275,87],
  .add 277 [116] [274,123],
  .add 278 [75] [275,88],
  .add 279 [18] [253,277,135],
  .add 280 [65] [278,77],
  .add 281 [8] [198,278,76],
  .add 282 [3] [271,276,279,32],
  .add 283 [55] [280,66],
  .add 284 [42] [282,41],
  .add 285 [52] [284,53],
  .add 286 [4] [283,284,54],
  .add 287 [6] [280,285,65],
  .add 288 [] [276,281,286,287,3]
]

private def lrat_r4_16 : List LRATStep := lrat_r4_16_c0 ++ lrat_r4_16_c1

theorem r_4_16_le : Erdos142Patched.r 4 16 ≤ 10 := by
  have hlt : Erdos142Patched.r 4 16 < 11 :=
    interval_ap_cnf_sound (k := 4) (N := 16) (m := 11) (numVars := 91) (steps := lrat_r4_16) (by decide) (by decide)
  omega

-- r_4(18) ≤ 11: 120 vars, 260 orig clauses, 108 LRAT steps, 1846 hints
private def lrat_r4_18_c0 : List LRATStep := [
  .add 261 [72] [78,79,65,66,52,53,1,46],
  .add 262 [84] [261,92],
  .add 263 [19,14,25,27,31,33,35] [261,262,34,42,27,13,106,233,121,219,136,206,192,178,165,152,151,138,41,123,93,108],
  .add 264 [99,138,14,21,25] [120,150,134,136,149,121,22],
  .add 265 [21,25,27,31,33,35] [261,262,35,26,11,233,219,206,192,178,263,164,264,107,106,94,93,43,81,46,53,66,67,80,3],
  .add 266 [98,150,25,27,33,35] [261,262,107,106,105,93,42,118,41,162,147,133,132,119,5],
  .add 267 [136,99,25,33] [261,148,120,135,134,133,122,121,147,41,6,93,108],
  .add 268 [25,27,31,33,35] [261,27,13,233,219,206,192,265,177,163,266,150,267,137,162,34,42,121,123,108,135,93,149,41],
  .add 269 [113,9,162,27] [135,176,148,163,161,162,150,149,175,136,8],
  .add 270 [17,13,9,19,111,162] [7,20,134,175,148,161],
  .add 271 [9,19,99,162,27] [120,176,133,163,269,121,270,147,149,161,134,175,32],
  .add 272 [19,99,162,27,35] [261,42,176,163,150,137,271,93,108,122,123,135,136,149,7],
  .add 273 [99,162,27,33,35] [120,272,176,133,162,146,148,160,134,175,35],
  .add 274 [15,18,9,11,162,27] [262,5,32,105,119,175,133,160,146],
  .add 275 [27,31,33,35] [261,262,27,14,105,233,118,219,268,205,190,176,273,107,106,93,42,162,148,274,132,134,146,147,119,160,20,175],
  .add 276 [37,86] [261,53,94,93,66,81,80,68,67,54,2],
  .add 277 [136,14,98] [261,262,148,107,106,105,134,94,276,93,119,46,4,16,80,65],
  .add 278 [14,98,188,31,33] [261,262,277,107,106,204,105,161,276,93,191,46,43,177,175,163,162,189,203,41,34,149,119,134],
  .add 279 [163,15,150,9,11,188,33] [262,189,5,204,105,203,119,190,41,133,21,147,162],
  .add 280 [98,188,31,33] [261,262,107,106,204,105,276,93,191,46,43,177,278,5,119,133,146,159,173,279,175,161,160,147,21,41,188,203],
  .add 281 [148,15,99] [161,120,148,133,135,146,147,121,160,7],
  .add 282 [136,149,9,99,188,33] [148,267,120,135,203,133,121,189,147,20,175],
  .add 283 [17,137,149,15,9,188,33] [41,203,189,176,175,162,8],
  .add 284 [162,16,137,15,9,99,188,31] [176,161,163,162,174,175,149,29,135,52,122,121,66,5,34,108,203,94,188,80,40],
  .add 285 [21,4,6,102,15,9,31] [29,111,52,98,67,84,82,69,96,54,110,46,43],
  .add 286 [15,9,31,33,35] [15,275,233,218,204,280,191,281,178,165,282,283,151,137,124,284,189,190,203,40,45,285,177,163,162,149,34,135,121],
  .add 287 [20,125,9,188,33] [148,204,161,191,175,177,189,163,203,149,41],
  .add 288 [25,21,14,9,99,152,31,33] [264,41,165,164,151,34,136,121],
  .add 289 [9,31,33,35] [15,275,233,218,204,191,178,286,280,120,134,148,161,174,287,288,203,189,188,176,163,162,149,9],
  .add 290 [174,21,125] [189,148,176,161,163,162,174,149,188,9],
  .add 291 [21,14,99,188] [120,204,134,191,290,178,203,264,163,164,176,10,190],
  .add 292 [14,99,188,31] [291,120,204,134,191,148,177,161,162,163,175,150,189,136,203,121,34],
  .add 293 [20,31,33,35] [261,15,289,275,233,93,218,107,204,191,177,163,150,137,292,281,175,189,190,203,267,162,34,21,123,108],
  .add 294 [19,138,25,21,15,99,31] [8,34,149,121,135],
  .add 295 [138,4,25,21,15,8,99,176,31,33] [150,65,267,137,124,111,97,294,162,176,190,40,80,82,95,67,109,52,123,44],
  .add 296 [25,31,33,35] [261,15,289,293,275,233,93,218,107,204,291,191,45,178,295,163,164,176,10,190],
  .add 297 [31,33,35] [261,15,233,289,293,296,275,93,218,107,291,203,120,281,189,290,133,174,176,135,188,122,121,108,6,21,147,162],
  .add 298 [98,21,15] [261,262,107,106,94,93,81,29,52,66,67,80,3],
  .add 299 [24,21,15,214,33] [298,281,232,35,174,218,187,203,201,188,290,216,135,231,122,121,39,109,44,96,52,67,81,82,94,95,4,108],
  .add 300 [21,15,214,33] [298,281,35,174,299,267,26,231,216,202,189,188,176,10,162],
  .add 301 [165,214] [191,232,204,219,217,218,206,205,231,192,12],
  .add 302 [112,10,19,61,99,25] [122,121,108,31,94,80],
  .add 303 [25,27,15,33,35] [261,45,35,297,65,246,301,177,163,150,137,266,267,162,42,302,135,149,7,41,123,93,108],
  .add 304 [99,27,15,33,35] [120,281,303,35,297,133,175,246,189,232,301,203,219,177,217,205,231,190,36,23,147,162],
  .add 305 [27,15,33,35] [261,262,35,297,105,246,232,301,219,177,303,304,205,107,106,93,42,5,162,119,133,146,147,160,175,189,190,203,36,217,231],
  .add 306 [174,20,15] [261,262,189,105,175,281,107,106,93,5,119,133,146,159,160,173,21,188],
  .add 307 [98,4,15] [262,107,106,65,94,81,80,67,17,52],
  .add 308 [15,33,35] [297,246,232,301,300,177,306,163,202,305,216,218,231,204,203,45,65,307,120,281,133,175,190,36,147,149,162,135,21,122,121,108,31,94,80],
  .add 309 [21,99,25,14,214,33] [26,291,231,217],
  .add 310 [99,25,33,35] [261,120,308,297,134,246,148,232,161,309,175,301,177,163,162,150,149,136,41,122,121,93,109,31,108,95,80,42,65,218,30,204,190],
  .add 311 [20,188,1,9,74,137,25,14,164,33] [262,177,41,105,163,149,134,120,119,106,4,16,80,65],
  .add 312 [150,21,25,33,35] [262,26,310,308,297,106,277,246,161,162,231,174,42,10,216,188,202],
  .add 313 [188,25,33,35] [261,204,310,308,297,191,107,277,246,94,276,93,46,311,26,231,312,176,189,190,202,11,216],
  .add 314 [25,33,35] [262,308,297,246,232,219,206,310,313,106,277,217,218,42,231,162,26,12,177,192],
  .add 315 [98,150,27,14,35] [262,106,277,42,162],
  .add 316 [150,189,33,35] [163,217,308,297,314,246,232,231,219,218,205,315,120,134,148,149,162,36,272,190],
  .add 317 [99,189,33,35] [120,217,316,308,297,314,134,176,246,232,231,219,218,205,191,190,178,177,36,165,149,151,164,136,42,122,121,108,44,39,94,52,81,67],
  .add 318 [189,33,35] [261,262,217,308,314,105,316,317,176,107,106,94,276,93,46,297,246,232,231,219,218,205,42,191,190,178,36,164,149,134,119,4,16,80,65],
  .add 319 [21,174,188,14] [261,262,291,290,105,107,106,134,94,276,93,119,46,4,16,80,65],
  .add 320 [33,35] [308,318,314,203,189,319,175,161,148,277,134,120],
  .add 321 [14,99,20,188,35] [120,204,320,134,191,259,148,177,161,162,163,175,150,149,189,190,136,36,202,203,121,215,34,229,244],
  .add 322 [125,23,187,15,150,35] [148,163,320,162,149,259,23,36,245,216,231],
  .add 323 [19,112,61,23,25,15,99] [21,122,121,108,31,94,80],
  .add 324 [99,20,188,35] [120,204,320,133,191,259,177,245,321,306,281,202,203,175,215,45,190,65,322,135,323,162,147,36,229,231,244,216,27],
  .add 325 [15,20,188,35] [306,324,203,307,45],
  .add 326 [20,188,35] [261,262,204,320,105,191,259,177,163,324,325,107,276,93,46,277,315,161,162,175,189,202,203,216,37,230,149,244,134,34,119],
  .add 327 [98,188,35] [261,262,107,106,204,326,320,105,276,93,298,259,118,46,132,319,43,202,203,244,37,230,147,216,11,42,190,162,176],
  .add 328 [23,175,188,35] [202,203,204,326,327,291,320,45,191,11,10,259,65,178,216,164,245,230,231,244,24,40,149,80,135,94,122,121,109,108,95,5],
  .add 329 [201,150,25,15,99,21,226] [230,163,120,245,244,133,231,24,147,149,162,135,34,121],
  .add 330 [175,188,35] [202,203,204,326,327,291,320,120,259,133,328,190,176,329,216,272,162,148,147,135,22,121],
  .add 331 [25,13,150,23,123,21] [22,10,162,147],
  .add 332 [17,13,100,15,21] [261,20,6,93,108],
  .add 333 [188,35] [261,320,259,245,326,327,330,291,120,189,133,176,290,135,122,121,281,174,187,188,331,332,201,147,162,272,21,216,108,231,94,93,39,81,29,67,52],
  .add 334 [99,16,35] [120,320,333,133,259,217,147,245,230,231,232,244,219,218,13,27,205,190,176,272,162],
  .add 335 [98,21,35] [262,107,106,320,333,276,259,217,46,230,43,244],
  .add 336 [21,35] [261,320,333,259,217,245,230,231,232,244,219,218,13,27,205,190,176,335,120,334,272,162,148,135,134,122,121,32,6,93,108],
  .add 337 [99,148] [120,161,133,148,146,147,135,134,160,121,7],
  .add 338 [35] [261,262,105,118,320,333,336,259,217,245,230,231,232,244,219,218,13,27,205,190,175,337,107,106,93,42,160,146,133,132,119,5],
  .add 339 [239] [260,338],
  .add 340 [165] [339,191,258,204,245,217,232,230,231,219,218,244,205,13]
]

private def lrat_r4_18_c1 : List LRATStep := [
  .add 341 [148,3,123,175,98] [261,262,339,161,146,107,93,106,258,147,160,276,245,38,46,232,218,37,203],
  .add 342 [17,163,5,98] [261,262,339,107,93,106,258,276,30,245,46,190,232,37,219,205],
  .add 343 [15,20,98] [261,262,339,340,177,107,93,105,106,258,94,5,245,119,232,133,307,306,3,80,66,52,341,175,342,147,162,21,38,190,218,204],
  .add 344 [13,98] [261,262,107,93,106,94,276,4,46,80,16,65],
  .add 345 [20,98] [262,339,340,177,107,105,106,258,163,276,245,46,232,219,261,93,343,344,119,134,148,149,161,37,175,205,189,190,203,33,217,231],
  .add 346 [98] [339,107,258,262,106,345,276,46,43,244,230,217,298,319,202,203,215,228,229,242,26,257],
  .add 347 [148] [346,161,120,148,133,135,134,146,147,121,160,7],
  .add 348 [122] [346,133,120],
  .add 349 [160] [347,174],
  .add 350 [177] [339,204,258,217,245,230,231,232,243,244,218,257,14],
  .add 351 [136,20,15,9] [339,346,347,348,350,148,147,175,190,135,189,122,121,202,18,6,215,65,108,228,94,81,80,67,40,52,242,44,257],
  .add 352 [20,15,9] [339,346,347,175,258,189,245,202,232,340,350,177,190,163,351,162,23,218,216,203,230,243,244,257,34,41,121,149,135],
  .add 353 [15,9] [339,348,349,258,187,245,200,352,300,32,257,214,243,230,229,216,202,201,189,188,24,176,10,147,162],
  .add 354 [189] [339,217,258,230,245,243,244,232,231,257,14,218],
  .add 355 [9] [339,346,354,120,204,191,347,353,291,134,177,175,148,163,162,189,150,149,202,203,136,215,41,121,228,257,34,242],
  .add 356 [86] [355,93,78,79,65,66,52,53,1,46],
  .add 357 [14] [346,354,356,120,204,134,191,148,161,355,291,177,175,163,162,189,190,150,149,203,136,122,121,109,108,31,95,30,80,65],
  .add 358 [136] [357,148,135,122,346,348,356,121,147,108,6],
  .add 359 [20] [339,354,357,358,258,204,161,191,175,177,189,190,163,162,202,203,150,23,21,216,137,230,243,244,257,40,34,78,123,92,108,106,93,121,41,135,149],
  .add 360 [33] [339,258,245,357,359,300],
  .add 361 [225] [339,360,257],
  .add 362 [26] [349,358,361,187,161,243,230,216,202,201,189,188,176,175,10,162],
  .add 363 [210] [349,358,362,228,187,161,215,202,201,189,188,175,11],
  .add 364 [28] [349,358,361,362,187,161,243,229,215,202,201,189,188,175,11],
  .add 365 [174] [361,362,189,176,349,358,363,188,162,242,25],
  .add 366 [30] [365,202,215,228,242,361],
  .add 367 [24] [354,365,203],
  .add 368 [] [362,364,366,367,13]
]

private def lrat_r4_18 : List LRATStep := lrat_r4_18_c0 ++ lrat_r4_18_c1

theorem r_4_18_le : Erdos142Patched.r 4 18 ≤ 11 := by
  have hlt : Erdos142Patched.r 4 18 < 12 :=
    interval_ap_cnf_sound (k := 4) (N := 18) (m := 12) (numVars := 120) (steps := lrat_r4_18) (by decide) (by decide)
  omega

-- r_4(20) ≤ 12: 153 vars, 335 orig clauses, 223 LRAT steps, 3094 hints
private def lrat_r4_20_c0 : List LRATStep := [
  .add 336 [11,98,21,31] [51,113,58,98,66,83,81,82,67,96,97,2,112],
  .add 337 [96] [110,111,95,96,80,81,2,65],
  .add 338 [110] [337,126],
  .add 339 [124] [338,141],
  .add 340 [175,31,35,37,39] [337,209,17,31,224,304,239,288,255,273,272,257,241,240,226,225,41,211,210,40,50,195,49,178,161,144,128,127,336],
  .add 341 [55,112] [337,81,128,127,96,113,112,98,97,3,82],
  .add 342 [16,127,158,18,20,204,31,39] [158,176,174,159,191,50,208,225],
  .add 343 [82,54] [95,96,65,66,80,1,58],
  .add 344 [127,158,29,112,218,31,39] [337,158,128,127,341,241,336,173,66,343,58,112,55,342,189,37,43,206,223,240],
  .add 345 [13,112] [337,128,127,341,113,66,343,58,112,18,4,80,97],
  .add 346 [24,201,112,26,31,248,39] [337,338,238,128,127,341,345,259,336,273,255,343,142,242,257,272,112,226,344,55,210,193],
  .add 347 [25,112,174,204,31,37,39] [337,338,128,127,341,345,336,41,66,343,142,193,58,112,342,43],
  .add 348 [112,174,26,31,248,37,39] [337,338,128,127,345,336,273,142,257,158,241,173,347,188,346,204,222,221,206,50,190,159,175],
  .add 349 [200,20,127,31,39] [222,158,206,173,190,188,175,204,159,221,50],
  .add 350 [170,113] [190,143,175,158,160,159,173,174,144,189,7],
  .add 351 [15,20,31,35,37,39] [50,31,17,340,304,288,273,348,257,143,350,241,206,225,223,208,240,192,41,53,191,342,175,160,145,144,6,56,129,58,113,66,98,82],
  .add 352 [189,17,26,248,35] [224,273,239,257,255,241,272,225,40],
  .add 353 [24,17,187,201,26,248,35] [238,273,255,257,272,240,40,223],
  .add 354 [17,157,187,201,20,26,31,248,35,37] [352,353,208,41,191],
  .add 355 [20,31,35,37,39] [31,16,351,340,304,288,273,348,257,143,350,349,159,206,175,354,176,192,193,208,41,224,240],
  .add 356 [24,187,144,21,113,26,31,248,37,39] [222,273,238,257,255,240,272,223,49,50,144,161],
  .add 357 [187,16,21,174,26,31,248,37,39] [194,348,178,143,356,41,193,176,160,159,144,50,49,223,272,239,255],
  .add 358 [16,21,174,26,31,248,37,39] [357,348,207,143,350,192,158,205,176,174,160,159,191,144,50,41,49,221,238,272,255],
  .add 359 [19,144,17,21,113,26,31,248,37] [41,8,9,350,161,205,144,221,49,238,272,255],
  .add 360 [142,17,21,113,26,31,248,37,39] [160,143,350,144,159,205,49,24,50,221,272,238,255],
  .add 361 [15,202,157,17,21,31,39] [50,8,223,191,207],
  .add 362 [172,157,17,21,113,26,31,248,37] [192,191,177,359],
  .add 363 [31,35,37,39] [355,31,16,340,304,288,348,358,360,175,362,207,222,353,26,41,24,272,193,144,255,177,161,239,361],
  .add 364 [187,26,17,246,35] [222,271,237,255,253,239,270,223,40],
  .add 365 [201,26,21,17,246] [237,271,253,255,270,238,26],
  .add 366 [170,21] [338,190,350,175,128,341,345,65,343,142,112,159,33],
  .add 367 [25,142,21,17,35] [338,24,160,142,144,159,128,341,65,343,33,112],
  .add 368 [26,21,17,246,35] [365,366,364,205,207,220,221,9,40,191,270,175,253,367,236],
  .add 369 [112,23,6,17] [337,128,127,113,34,97,80],
  .add 370 [113,142,83,21,17] [143,160,159,145,144,22,6,112,129],
  .add 371 [142,83,27,21,17] [338,370,128,345,112,142,36,159],
  .add 372 [112,157,6,27,17,218,35] [337,128,127,341,95,369,48,112,66,191,58,207,43,223,240],
  .add 373 [98,113,6,27,21,17,218] [113,95,97,112,81,22,36,66,144,58,161,43,177,240,192,224,207,209,223,193,9],
  .add 374 [23,201,21,17,246,35] [40,365,270,11,254,238],
  .add 375 [203,21,17,246] [239,271,254,256,270,240,26],
  .add 376 [172,99,157,27,21,17,35] [192,191,177,8,48,161,129,145],
  .add 377 [21,17,246,35,37] [271,375,368,54,256,95,371,175,372,373,376,207,222,223,374],
  .add 378 [189,17,246,35] [224,271,239,256,254,255,241,240,270,225,12],
  .add 379 [19,99,27,144,17,35] [48,162,129,145,146,161,7],
  .add 380 [99,113,27,172,17,35] [143,192,177,379,191,175,160,159,145,144,129,6],
  .add 381 [113,6,27,172,17,35,39] [380,95,192,113,112,177,97,80,81,20,65,144,57,161],
  .add 382 [27,17,35,37,39] [338,54,17,31,304,287,271,378,377,256,208,381,341,345,372,65,142,175,57,159],
  .add 383 [17,35,37,39] [337,338,382,17,363,304,287,271,377,364,255,206,190,350,175,128,127,341,345,65,66,343,142,58,112,158,159,43,173,19,238,188,369,221,204],
  .add 384 [12,15,186,16] [338,142,207,158,192,174,176,190,160,206,144,128,341,65,343,33,112],
  .add 385 [13,26,186,16,246,37] [345,207,143,350,158,205,206,174,220,49,191,270,253,237,236,221,10],
  .add 386 [12,186,16] [338,142,384,207,159,192,176],
  .add 387 [186,35,37,39] [207,383,17,363,192,386,304,176,345,287,160,143,350,385,145,158,159,206,36,174,57,191,65,48,81,129,96,112],
  .add 388 [21,100,55,27,13,15,201,246,35,37] [49,36,270,114,254,98,238,82,53],
  .add 389 [8,20,114,55,27,157,15,218,35] [130,81,114,96,98,97,112,82,129,53,21,240,191,224,208],
  .add 390 [114,2,27,157,13,15,201,246,35,37] [130,65,271,388,256,389,5,129,113,98,83,82,67,18,58],
  .add 391 [20,159,27,15,204] [192,226,208,210,225,193,25],
  .add 392 [27,13,15,35,37,39] [345,363,57,383,387,17,143,222,304,158,287,174,271,390,256,145,241,160,176,391,49,270,254,239,238,223,11],
  .add 393 [13,15,35,37,39] [345,392,363,383,387,17,143,289,222,304,158,273,237,287,174,257,253,271,241,270,255,226,49,239,238,210,224,223,53,194,208,80,178,191,162,35,23,55,147,97,131,114],
  .add 394 [19,114,83,23,29,15,39] [23,55,129,112],
  .add 395 [26,12,15,187,16,246,35,39] [338,142,222,271,158,237,255,174,253,239,238,270,224,223,53,209,80,194,96,178,162,146,394,191,193,208,176,160,144,128,341,112,65,33],
  .add 396 [23,159,27,15,218] [25,241,193,391,209,11,224,240],
  .add 397 [15,35,37,39] [393,383,387,17,363,304,287,271,395,256,57,241,65,81,341,96,144,160,176,396,391,225,36,209,112,194,193,178,48,162,129,146],
  .add 398 [12,27,174,14,16,35] [337,338,142,194,159,178,176,161,193,144,48,127],
  .add 399 [22,14,187,16,246,35,37] [223,271,239,256,254,255,241,270,225,209,398,345,49,143,208,159,192,176],
  .add 400 [21,27,13,23,201,246,37] [49,11,270,238,254],
  .add 401 [27,173,13,23,201,246,37] [400,271,208,256,224,239,240,254,12,270],
  .add 402 [13,23,14,201,16,246,37] [345,237,271,143,159,176,192,401,253,255,270,239,49,224,208],
  .add 403 [216,159,23,201] [239,238,192,224,209,208,193,10],
  .add 404 [35,37,39] [338,397,17,363,383,387,304,222,287,271,399,256,402,142,159,176,403,254,255,270,398,12,209,240,224],
  .add 405 [246,23,203,27] [271,239,256,254,240,270,12],
  .add 406 [23,203,16,27,37,39] [405,404,286,319,303,302,288,287,42,14,27,272,256,241,240,226,210,193,347,342,143],
  .add 407 [205,27,262] [241,288,256,273,271,272,258,287,242,13],
  .add 408 [189,16,27,37,39] [224,404,406,319,225,303,407],
  .add 409 [247,23,188,157,27,276,39] [286,303,302,287,42,27,208,191],
  .add 410 [18,246,23,188,16,27,14,37] [338,339,209,157,193,174,176,191,159,207,208,142,222,400],
  .add 411 [21,30,23,199,16,27,37,39] [11,42,404,236,319,252,302,285,269,268,254,49,238,386,222],
  .add 412 [23,16,27,14,37,39] [338,339,408,157,404,174,319,190,409,205,410,220,27,411,208,206,192,222,176,402,159,142],
  .add 413 [126] [338,143,142,345],
  .add 414 [173,22,27,276,39] [207,223,303,239,407,254,225,269,208,42,302,286,285,271,270,256,13,240],
  .add 415 [21,231,31,128,158,27,37,39] [413,42,31,319,302,286,271,270,256,49,344,144]
]

private def lrat_r4_20_c1 : List LRATStep := [
  .add 416 [31,128,19,22,27,171,37,39] [31,41,205,319,221,303,414,238,288,192,254,415,206,223,240,256,271,272,286,14,302],
  .add 417 [203,30,276,37] [239,303,254,287,269,271,270,285,256,302,240,30],
  .add 418 [22,27,14,37,39] [413,159,404,175,319,190,414,205,192,191,221,177,176,237,161,252,416,417,223,206,42,302,285,269,268,254,26,238],
  .add 419 [186,17,23,157] [207,190,191,206,9],
  .add 420 [244,201,23,27] [269,237,254,252,238,268,12],
  .add 421 [30,27,14,37,39] [413,418,159,412,404,175,419,54,319,222,369,417,420,224,285,302,42,208,192,177,161,145,144,130,52,115,65,99,81,82,97,20,114],
  .add 422 [33,27,14,37,39] [413,42,418,421,159,412,404,14,27,175,54,319,191,95,303,208,288,407,224,272,226,256,210,240,193,47,177,112,161,145,130,129,114,34,97,80],
  .add 423 [27,14,37,39] [413,418,421,422,159,412,404,27,175,419,54,319,191,222,369,302,286,405,401,224,144,209,161,193,177],
  .add 424 [173,246,31,26,37,39] [207,271,404,222,255,319,237,239,238,303,253,224,288,270,209,208,358,26],
  .add 425 [246,31,23,14,37,39] [413,271,159,423,255,175,424,192,191,176,9,41,349,238],
  .add 426 [172,31,23,14,37,39] [413,192,425,159,423,404,177,176,286,175,319,161,419,302,191,303,145,222,41,288,238,346,255,144,272,52,37,55,65,129,81,112,96],
  .add 427 [203,33,26,248,37] [239,273,255,257,272,240,30],
  .add 428 [17,31,23,14,37,39] [425,426,423,404,286,207,319,302,303,288,427,224,209,208,348,9,193,177,161,356,144,24],
  .add 429 [31,23,14,37,39] [425,426,428,423,404,286,319,302,303,288,427,224,209,208,358],
  .add 430 [159,216,23] [192,403,207,222],
  .add 431 [23,14,37,39] [413,159,423,429,404,175,319,303,287,271,255,430,176,419,222,237,238,253,269,270,285,30,302],
  .add 432 [203,26,276,37] [239,303,255,288,271,427,286,302],
  .add 433 [17,14,37,39] [413,159,423,431,404,175,319,190,303,432,205,288,224,223,221,209,207,206,192,191,365,177,287,359,348],
  .add 434 [14,37,39] [413,159,423,431,433,404,176,319,192,432,207,223],
  .add 435 [140] [413,158],
  .add 436 [154] [435,173],
  .add 437 [168] [436,188],
  .add 438 [182] [437,203],
  .add 439 [186,16,26,37,39] [435,386,387,385,174,319,190,303,432,206,288,287,224,358,209],
  .add 440 [187,26,37,39] [222,434,404,237,319,253,303,432,269,223,50,287,285,271,270,302,255,30,238],
  .add 441 [29,23,17,186,37] [337,37,419,127,175,350,160,206,144,49],
  .add 442 [112,23,17,15] [337,127,341,369,65,19],
  .add 443 [23,26,37,39] [440,387,434,439,419,441,319,50,442,175,303,287,350,160,270,205,206,144,253,220,24,236],
  .add 444 [113,26,37,39] [350,440,443,387,434,205,206,207,439,221,319,8,365,303,191,287,288,175,360],
  .add 445 [26,37,39] [436,438,440,443,444,387,434,439,219,128,341,319,65,66,343,303,432,58,112,288,224,33,43,209,206,236,348,189,253,287,55,270],
  .add 446 [186,17,171,83,27,15] [207,206,371,8,175,191],
  .add 447 [21,17,37,39] [366,445,404,434,42,54,319,95,302,446,371,286,222,175,375,361,223,285,420],
  .add 448 [173,20,37,39] [208,445,404,434,224,319,417,414,50],
  .add 449 [19,17,37,39] [447,445,404,434,57,448,54,25,319,7,65,192,303,81,341,177,288,97,350,162,206,146,223,130,417,114,41,55,240,272,256],
  .add 450 [17,37,39] [447,449,445,434,57,448,191,54,65,175,81,341,160,97,145,144,113,129,6],
  .add 451 [172,37,39] [435,192,445,450,404,434,57,174,176,319,65,190,191,160,341,205,25,416,144,221,417,237,223,252,206,42,49,302,268,285],
  .add 452 [37,39] [445,451,404,434,207,448,319,222,42,414,302,50,420,285],
  .add 453 [173,15,27,39] [207,452,222,334,318,303,414,50,420,287,285,405,302,224,42,208],
  .add 454 [30,20,114,15,157,27,39] [453,190,57,452,191,206,65,334,25,318,223,303,239,287,254,271,269,270,256,285,55,301,389,317],
  .add 455 [20,13,114,15,157,27,39] [454,453,190,452,50,31,191,206,334,223,317,38,301,240,286,256,271],
  .add 456 [15,16,27,39] [435,453,174,57,192,191,65,176,81,341,160,96,145,144,130,455,36,112,114,129,97,21],
  .add 457 [32,245,27,39] [284,452,300,334,317,318,31,302,285],
  .add 458 [159,27,39] [192,452,207,334,222,318,303,414,407,420,226,457,42,210,208,193,224,27,405,287],
  .add 459 [16,27,39] [413,456,458,159,176],
  .add 460 [15,8,25,35,172,23,17,27] [53,442,80,380,96,112],
  .add 461 [25,35,33,172,23,27,39] [337,413,192,459,177,47,460,159,161,175,191,48,127,381,144,35],
  .add 462 [245,23,30,20,27,39] [413,457,285,459,452,301,334,317,318,40,303,287,270,378,254,208,461,238,222,419,206,175,350,159,442],
  .add 463 [23,30,20,27,39] [413,462,459,420,222,419,206,175,350,159,442],
  .add 464 [112,172,27,39] [337,413,127,341,65,44,57,191,159,175],
  .add 465 [82] [96,343,81],
  .add 466 [203,260,13,19] [239,286,254,271,269,270,256,255,285,13,240],
  .add 467 [21,13,201,27,39] [42,459,457,24,269,238,254],
  .add 468 [13,19,22,27,39] [465,345,459,452,350,334,205,318,221,303,414,467,206,223,239,466,254,301,317,31,380,287,112,270,55],
  .add 469 [157,22,27,39] [465,190,458,459,452,177,334,162,318,414,464,191,468,144,146,161,8,446,454,223,31,239,317,254,301,269,286,457,270,14],
  .add 470 [22,27,39] [413,465,469,459,175,160,159,145,453,57,464,65,144,6,129,113,112,98,20,82],
  .add 471 [142,113,27,39] [413,465,159,459,470,371,463,50],
  .add 472 [20,157,27,39] [470,452,463,334,31,27,317,191,301,208,286,224,405],
  .add 473 [157,27,39] [472,459,470,42,419,457,222,420],
  .add 474 [27,39] [413,459,470,473,175,159,471,442],
  .add 475 [156,23,39] [413,435,465,175,174,452,474,159,334,442,50,318,350,370,303,206,287,222,364,237,317,253,301,269,285],
  .add 476 [20,142,23,39] [413,465,160,159,475,452,474,50,145,190,334,206,318,222,303,237,287,253,271,270,255,394,239,191,224,208],
  .add 477 [19,142,23,39] [413,465,160,159,476,452,474,50,145,394,366,10,334,205,318,220,303,236,287,253,270],
  .add 478 [142,23,39] [413,159,476,477,475,452,474,50,191,334,207,318,222,303,237,287,253,271,269,270,255,285,238,302,28],
  .add 479 [30,23,39] [475,478,452,474,334,318,303,287,271,255,430,176,419,364,222,317,237,301,253,285,269],
  .add 480 [246,23,39] [413,271,475,478,479,474,256,255,50,239,430,224,177,176,161,419,222,237,238,365,253,208,270,191,344,38,144],
  .add 481 [23,39] [465,475,478,479,480,452,474,50,286,334,301,318,317,303,302,15,288,272,255,430,177,176,161,419,145,222,130,238,47,112,114,128,129,98,144,34,52,82,65],
  .add 482 [247,14,143,157,39] [465,286,434,190,474,481,301,334,205,221,317,318,303,302,288,287,15,272,255,239,238,223,207,192,191,177,176,38,161,47,144,112,128],
  .add 483 [246,143,171,39] [271,205,474,481,255,221,239,223,207,206,192,365,176],
  .add 484 [143,157,39] [190,452,474,481,483,334,286,482,318,301,302,303,317,288,287,15,272,255,239,223,207,206,192,361,176],
  .add 485 [247,157,39] [413,286,190,484,452,474,481,301,205,159,334,221,317,318,303,302,288,287,15,272,255,239,238,223,207,206,191,361,38,386],
  .add 486 [157,39] [190,485,452,474,481,205,271,334,221,255,318,237,239,238,253,223,269,270,207,206,26,191,28,386,302,38,285],
  .add 487 [21,246,39] [435,366,474,481,486,205,221,174,365],
  .add 488 [246,39] [436,437,465,271,487,474,481,255,204,221,239,237,223,253,206,270,350,189,128,55,112],
  .add 489 [20,39] [435,437,465,204,452,474,481,486,488,334,221,174,286,318,301,302,303,317,288,287,15,272,255,239,238,223,47,206,112,350,128],
  .add 490 [39] [337,435,465,452,486,488,489,334,175,174,370,318,128,127,303,336,287],
  .add 491 [305] [490,335],
  .add 492 [291] [491,333],
  .add 493 [277] [492,318],
  .add 494 [263] [493,303],
  .add 495 [249] [494,288]
]

private def lrat_r4_20_c2 : List LRATStep := [
  .add 496 [112,200,21] [413,465,128,341,345,222,366,112,65,386,205,33,221,159,419,175],
  .add 497 [17,200,21] [465,222,496,366,370,205,175,221,419],
  .add 498 [200,21] [413,435,465,222,497,366,207,174,386,205,192,191,221,176,160,159,145,23,129,113,112,98,33,83,65,67,82,58,18],
  .add 499 [9,114,15,19,13,21] [5,33,129,65,113,81,98,97,83,32,67,58],
  .add 500 [16,186,21] [413,435,465,494,174,386,207,498,191,192,237,176,160,159,145,130,499,112,114,129,21,97,80,81,45,65,66,44,58,253,51,270,287],
  .add 501 [54,11,19,17,21] [494,65,66,498,44,58,365,51,287],
  .add 502 [8,128,19,17,21] [465,495,112,145,498,128,129,130,144,501,114,24,81,98,238,97,83,82,32,45,58,272,67,255,44],
  .add 503 [128,19,21,17] [337,502,22,144,127,341,501],
  .add 504 [19,186,21] [207,500,192,8,503,177,161],
  .add 505 [186,21] [337,465,494,207,500,504,498,191,175,370,371,128,127,365,336,287],
  .add 506 [247] [491,492,493,494,286,287,301,302,316,317,332,16],
  .add 507 [233] [506,271],
  .add 508 [219] [507,256],
  .add 509 [17,21] [492,506,498,505,375,365,223,374,420,11,317,284,238,301,300,254,285,14,270],
  .add 510 [27,202,31,21] [413,492,224,498,505,509,209,223,420,27,29,284,193,317,176,300,159,39],
  .add 511 [202,31,21] [413,491,492,506,507,510,498,505,509,255,237,223,238,430,253,176,269,270,160,159,284,28,46,300,316,317,332,53,49,80,144,97,128,113],
  .add 512 [31,21] [506,507,508,511,239,240,254,255,270,13],
  .add 513 [203,30] [491,493,239,417,254,332,269,316,285,301],
  .add 514 [217,21] [491,492,493,506,507,254,255,498,505,509,512,269,513,285,224,223,301,302,209,316,317,39,332,398,402],
  .add 515 [21] [493,506,498,505,512,514,237,513,238,223,11,253,269,270,285,28,302],
  .add 516 [184] [437,515,204],
  .add 517 [231,216,30] [435,491,492,493,506,515,516,269,270,285,301,302,316,317,332,30,238,222,221,206,40,190,174],
  .add 518 [16,230,202] [413,435,515,174,224,190,208,206,192,191,222,223,176,237,159,253,25],
  .add 519 [201,261,17,230,216,172] [465,492,493,237,238,301,302,253,47,317,112,128,380],
  .add 520 [200,17] [413,515,516,222,221,206,419,350,175,442,159],
  .add 521 [216,30] [337,436,515,239,517,224,518,208,520,237,519,253,285,420,223,206,350,189,127,341,44,65],
  .add 522 [170,30] [337,436,507,350,189,521,127,341,255,65,44],
  .add 523 [30] [413,435,492,506,507,515,513,521,522,224,254,255,206,208,269,270,223,192,285,301,317,40,174,176,191,159,25],
  .add 524 [203,27] [506,508,523,239,240,13,254,270],
  .add 525 [27,187,112] [413,435,515,523,524,224,223,208,27,191,175,174,159,442],
  .add 526 [187,112] [337,413,435,465,507,515,222,525,128,127,341,255,112,66,239,238,58,224,223,43,208,430,174,176,191,159,23],
  .add 527 [112] [337,436,465,507,515,128,127,341,345,526,112,65,66,206,386,58,189,520,43,44,238,255],
  .add 528 [170] [527,350],
  .add 529 [186] [515,528,206],
  .add 530 [200] [529,222],
  .add 531 [214] [530,237],
  .add 532 [19,26] [491,506,507,523,530,531,255,253,238,269,270,41,284,332,299,316,315,300,15],
  .add 533 [26] [435,465,492,506,507,515,529,530,531,255,532,253,239,238,269,270,224,223,284,208,191,175,174,160,364,37,145,317,129,300,112,47],
  .add 534 [203] [533,524],
  .add 535 [189] [534,224],
  .add 536 [22] [529,534,223],
  .add 537 [173] [515,535,208],
  .add 538 [244] [530,533,536,420],
  .add 539 [19] [523,533,536,27],
  .add 540 [35] [523,533,536,29],
  .add 541 [258] [538,284],
  .add 542 [157] [537,539,191],
  .add 543 [275] [492,540,317],
  .add 544 [143] [542,175],
  .add 545 [16] [435,542,174],
  .add 546 [32] [541,543,300],
  .add 547 [129] [544,160],
  .add 548 [14] [413,544,159],
  .add 549 [29] [523,533,546,14],
  .add 550 [115] [547,145],
  .add 551 [12] [527,547,144],
  .add 552 [231] [506,549,270],
  .add 553 [11] [545,548,551,6],
  .add 554 [217] [552,254],
  .add 555 [99] [550,553,129],
  .add 556 [24] [530,554,238],
  .add 557 [8] [465,555,112],
  .add 558 [] [545,546,556,557,47]
]

private def lrat_r4_20 : List LRATStep := lrat_r4_20_c0 ++ lrat_r4_20_c1 ++ lrat_r4_20_c2

theorem r_4_20_le : Erdos142Patched.r 4 20 ≤ 12 := by
  have hlt : Erdos142Patched.r 4 20 < 13 :=
    interval_ap_cnf_sound (k := 4) (N := 20) (m := 13) (numVars := 153) (steps := lrat_r4_20) (by decide) (by decide)
  omega

-- r_5(12) ≤ 10: 23 vars, 44 orig clauses, 9 LRAT steps, 44 hints
private def lrat_r5_12 : List LRATStep := [
  .add 45 [17,19,23,21] [8,34,29,30,27,23,24,11,21,17],
  .add 46 [19,21,23] [45,37,32,33,30,26,27,12,24,20],
  .add 47 [40] [35,36,32,33,29,30,26,27,5,23],
  .add 48 [42] [47,39],
  .add 49 [18] [47,40],
  .add 50 [20] [48,43],
  .add 51 [23] [49,50,46],
  .add 52 [44] [48,42],
  .add 53 [] [51,52,44]
]

theorem r_5_12_le : Erdos142Patched.r 5 12 ≤ 10 := by
  have hlt : Erdos142Patched.r 5 12 < 11 :=
    interval_ap_cnf_sound (k := 5) (N := 12) (m := 11) (numVars := 23) (steps := lrat_r5_12) (by decide) (by decide)
  omega

-- r_5(13) ≤ 11: 25 vars, 50 orig clauses, 9 LRAT steps, 44 hints
private def lrat_r5_13 : List LRATStep := [
  .add 51 [19,21,25,23] [9,40,35,36,33,29,30,13,27,23],
  .add 52 [21,23,25] [51,43,38,39,36,32,33,14,30,26],
  .add 53 [44] [41,42,38,39,35,36,32,33,6,29],
  .add 54 [46] [53,45],
  .add 55 [20] [53,46],
  .add 56 [22] [54,49],
  .add 57 [25] [55,56,52],
  .add 58 [48] [54,48],
  .add 59 [] [57,58,50]
]

theorem r_5_13_le : Erdos142Patched.r 5 13 ≤ 11 := by
  have hlt : Erdos142Patched.r 5 13 < 12 :=
    interval_ap_cnf_sound (k := 5) (N := 13) (m := 12) (numVars := 25) (steps := lrat_r5_13) (by decide) (by decide)
  omega

-- r_5(15) ≤ 12: 43 vars, 89 orig clauses, 9 LRAT steps, 79 hints
private def lrat_r5_15 : List LRATStep := [
  .add 90 [62] [59,60,54,55,49,50,44,45,5,39],
  .add 91 [50] [44,45,39,40,34,35,29,30,2,24],
  .add 92 [54] [91,50],
  .add 93 [72] [90,91,92,72,65,66,55,67,71,61,62,57,56,51,7],
  .add 94 [58] [92,55],
  .add 95 [68] [93,67,77,62,83,57,52,90,91,92,94,66,51,56,61,6,46,40,34,35,19,30,22,25],
  .add 96 [29] [93,77,78,82,83,88,11,73,95],
  .add 97 [84] [87,82,77,93],
  .add 98 [] [96,97,89]
]

theorem r_5_15_le : Erdos142Patched.r 5 15 ≤ 12 := by
  have hlt : Erdos142Patched.r 5 15 < 13 :=
    interval_ap_cnf_sound (k := 5) (N := 15) (m := 13) (numVars := 43) (steps := lrat_r5_15) (by decide) (by decide)
  omega

-- r_5(16) ≤ 13: 46 vars, 97 orig clauses, 14 LRAT steps, 115 hints
private def lrat_r5_16 : List LRATStep := [
  .add 98 [12,21,62,27] [52,60,59,54,48,42,43,22,38,27,33],
  .add 99 [21,25,27,29,31] [12,81,75,70,65,98,19,62,64,69,58,24,53,37,48,43],
  .add 100 [68] [67,68,62,63,57,58,52,53,6,47],
  .add 101 [72] [100,73],
  .add 102 [76] [101,78],
  .add 103 [15,23,21,70,27,31] [20,69,62,63,58,52,53,47,48,5,42],
  .add 104 [74,27,29,31] [100,101,75,74,70,65,99,86,79,103,57,59,64,53,47,48,23,43,32,38],
  .add 105 [27,29,31] [104,80,81,86,12],
  .add 106 [60] [57,58,52,53,47,48,42,43,4,37],
  .add 107 [64] [106,63],
  .add 108 [82] [85,80,75,70,100,101,102,106,107,74,79,84,64,69,9],
  .add 109 [31] [108,90,91,96,105],
  .add 110 [90] [95,90,108],
  .add 111 [] [109,110,97]
]

theorem r_5_16_le : Erdos142Patched.r 5 16 ≤ 13 := by
  have hlt : Erdos142Patched.r 5 16 < 14 :=
    interval_ap_cnf_sound (k := 5) (N := 16) (m := 14) (numVars := 46) (steps := lrat_r5_16) (by decide) (by decide)
  omega

-- r_5(17) ≤ 14: 49 vars, 106 orig clauses, 18 LRAT steps, 133 hints
private def lrat_r5_17 : List LRATStep := [
  .add 107 [14,23,68,29] [61,69,68,63,57,51,52,25,47,36,42],
  .add 108 [8,17,23,56,29] [46,54,53,48,25,42,36],
  .add 109 [23,27,29,31,33] [13,90,84,79,74,69,107,64,21,59,71,73,78,66,27,108],
  .add 110 [74] [76,77,71,72,66,67,61,62,7,56],
  .add 111 [78] [110,82],
  .add 112 [82] [111,87],
  .add 113 [17,80,29,31,33] [110,111,84,83,79,109,74,95,107,88,22,78,71,72,67,62,56,57,6,51],
  .add 114 [80,29,31,33] [110,111,84,113,83,79,66,109,74,73,95,68,88,62,56,57,26,52,41,47],
  .add 115 [29,31,33] [114,89,90,95,13],
  .add 116 [67,88] [110,111,112,72,94,93,89,88,84,83,79,78,10,73],
  .add 117 [66] [66,67,61,62,56,57,51,52,5,46],
  .add 118 [88] [117,116],
  .add 119 [92] [118,99],
  .add 120 [28] [118,100],
  .add 121 [30] [119,105],
  .add 122 [33] [120,121,115],
  .add 123 [96] [119,104],
  .add 124 [] [122,123,106]
]

theorem r_5_17_le : Erdos142Patched.r 5 17 ≤ 14 := by
  have hlt : Erdos142Patched.r 5 17 < 15 :=
    interval_ap_cnf_sound (k := 5) (N := 17) (m := 15) (numVars := 49) (steps := lrat_r5_17) (by decide) (by decide)
  omega

-- r_5(18) ≤ 15: 52 vars, 115 orig clauses, 8 LRAT steps, 75 hints
private def lrat_r5_18 : List LRATStep := [
  .add 116 [80] [85,86,80,81,75,76,70,71,8,65],
  .add 117 [68] [70,71,65,66,60,61,55,56,5,50],
  .add 118 [72] [117,76],
  .add 119 [90] [116,117,118,98,91,92,81,93,97,87,88,83,82,77,10],
  .add 120 [76] [118,81],
  .add 121 [35] [119,103,104,108,109,114,14,99,93,88,83,78,116,117,118,120,92,77,82,87,9,72,66,60,61,28,56,45,51],
  .add 122 [102] [113,108,103,119],
  .add 123 [] [121,122,115]
]

theorem r_5_18_le : Erdos142Patched.r 5 18 ≤ 15 := by
  have hlt : Erdos142Patched.r 5 18 < 16 :=
    interval_ap_cnf_sound (k := 5) (N := 18) (m := 16) (numVars := 52) (steps := lrat_r5_18) (by decide) (by decide)
  omega

-- r_5(20) ≤ 16: 77 vars, 170 orig clauses, 21 LRAT steps, 263 hints
private def lrat_r5_20 : List LRATStep := [
  .add 171 [17,23,72,25,29,33,35] [34,74,65,66,37,59,41,52,45],
  .add 172 [23,96,25,27,29,33,35] [103,96,89,82,171,93,95,102,86,87,22,80,72],
  .add 173 [94] [100,101,93,94,86,87,79,80,6,72],
  .add 174 [100] [173,108],
  .add 175 [106] [174,115],
  .add 176 [109,29,122,33,35,37] [173,124,133,132,126,125,119,27,109,111,118,172],
  .add 177 [29,33,35,37,39] [173,174,175,15,148,140,176,117,116,110,109,103,27,96,123,132,36,86,88,95,80,34,72],
  .add 178 [33,35,39,37] [173,174,175,16,122,148,177,139,131,130,124,123,117,116,110,109,10,36,102,86,94],
  .add 179 [120,134,35,39] [173,174,175,131,122,124,123,129,130,117,116,109,28,11,146,137],
  .add 180 [83,25,21,96,23] [94,103,102,95,9],
  .add 181 [108,31,122,35,39] [173,174,175,117,116,110,109,28,132,123,180,86,87,40,80,58,73,66],
  .add 182 [13,21,96,25,31,29,37] [35,23,102,93],
  .add 183 [35,37,39] [173,178,155,147,140,133,126,179,138,139,146,181,124,125,132,12,118,110,109,103,96,89,182,79,81,88,73,65,66,30,59,44,52],
  .add 184 [109,140] [124,154,131,147,138,139,140,145,146,133,132,153,125,13],
  .add 185 [82] [86,87,79,80,72,73,65,66,4,58],
  .add 186 [88] [185,94],
  .add 187 [37,39] [173,174,175,185,186,183,162,154,184,147,117,116,110,109,103,102,96,95,8,9,88,123,80,131,72,73,139,31,66,51,59],
  .add 188 [146] [161,154,147,173,174,175,185,186,184,117,116,110,109,103,102,96,95,8,9,88,123,80,131,72,73,139,31,66,51,59],
  .add 189 [36] [188,169],
  .add 190 [38] [170,168,188],
  .add 191 [] [189,190,187]
]

theorem r_5_20_le : Erdos142Patched.r 5 20 ≤ 16 := by
  have hlt : Erdos142Patched.r 5 20 < 17 :=
    interval_ap_cnf_sound (k := 5) (N := 20) (m := 17) (numVars := 77) (steps := lrat_r5_20) (by decide) (by decide)
  omega

theorem r_3_14_eq : Erdos142Patched.r 3 14 = 8 := by
  have hlo0 : ([0, 1, 3, 4, 9, 10, 12, 13] : List Nat).length ≤ Erdos142Patched.r 3 14 :=
    interval_r_ge_of_witness (k := 3) (N := 14) (by decide) (by decide)
  have hlo : 8 ≤ Erdos142Patched.r 3 14 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 3 14 ≤ 8 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_3_14_le
  exact Nat.le_antisymm hhi hlo

theorem r_3_20_eq : Erdos142Patched.r 3 20 = 9 := by
  have hlo0 : ([0, 2, 5, 6, 11, 13, 14, 18, 19] : List Nat).length ≤ Erdos142Patched.r 3 20 :=
    interval_r_ge_of_witness (k := 3) (N := 20) (by decide) (by decide)
  have hlo : 9 ≤ Erdos142Patched.r 3 20 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 3 20 ≤ 9 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_3_20_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_10_eq : Erdos142Patched.r 4 10 = 8 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9] : List Nat).length ≤ Erdos142Patched.r 4 10 :=
    interval_r_ge_of_witness (k := 4) (N := 10) (by decide) (by decide)
  have hlo : 8 ≤ Erdos142Patched.r 4 10 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 10 ≤ 8 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_12_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_11_eq : Erdos142Patched.r 4 11 = 8 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9] : List Nat).length ≤ Erdos142Patched.r 4 10 :=
    interval_r_ge_of_witness (k := 4) (N := 10) (by decide) (by decide)
  have hlo : 8 ≤ Erdos142Patched.r 4 11 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 11 ≤ 8 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_12_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_12_eq : Erdos142Patched.r 4 12 = 8 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9] : List Nat).length ≤ Erdos142Patched.r 4 10 :=
    interval_r_ge_of_witness (k := 4) (N := 10) (by decide) (by decide)
  have hlo : 8 ≤ Erdos142Patched.r 4 12 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 12 ≤ 8 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_12_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_13_eq : Erdos142Patched.r 4 13 = 9 := by
  have hlo0 : ([0, 2, 3, 5, 6, 7, 10, 11, 12] : List Nat).length ≤ Erdos142Patched.r 4 13 :=
    interval_r_ge_of_witness (k := 4) (N := 13) (by decide) (by decide)
  have hlo : 9 ≤ Erdos142Patched.r 4 13 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 13 ≤ 9 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_14_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_14_eq : Erdos142Patched.r 4 14 = 9 := by
  have hlo0 : ([0, 2, 3, 5, 6, 7, 10, 11, 12] : List Nat).length ≤ Erdos142Patched.r 4 13 :=
    interval_r_ge_of_witness (k := 4) (N := 13) (by decide) (by decide)
  have hlo : 9 ≤ Erdos142Patched.r 4 14 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 14 ≤ 9 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_14_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_15_eq : Erdos142Patched.r 4 15 = 10 := by
  have hlo0 : ([0, 1, 3, 6, 7, 8, 10, 11, 13, 14] : List Nat).length ≤ Erdos142Patched.r 4 15 :=
    interval_r_ge_of_witness (k := 4) (N := 15) (by decide) (by decide)
  have hlo : 10 ≤ Erdos142Patched.r 4 15 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 15 ≤ 10 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_16_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_16_eq : Erdos142Patched.r 4 16 = 10 := by
  have hlo0 : ([0, 1, 3, 6, 7, 8, 10, 11, 13, 14] : List Nat).length ≤ Erdos142Patched.r 4 15 :=
    interval_r_ge_of_witness (k := 4) (N := 15) (by decide) (by decide)
  have hlo : 10 ≤ Erdos142Patched.r 4 16 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 16 ≤ 10 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_16_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_17_eq : Erdos142Patched.r 4 17 = 11 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9, 14, 15, 16] : List Nat).length ≤ Erdos142Patched.r 4 17 :=
    interval_r_ge_of_witness (k := 4) (N := 17) (by decide) (by decide)
  have hlo : 11 ≤ Erdos142Patched.r 4 17 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 17 ≤ 11 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_18_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_18_eq : Erdos142Patched.r 4 18 = 11 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9, 14, 15, 16] : List Nat).length ≤ Erdos142Patched.r 4 17 :=
    interval_r_ge_of_witness (k := 4) (N := 17) (by decide) (by decide)
  have hlo : 11 ≤ Erdos142Patched.r 4 18 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 18 ≤ 11 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_18_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_19_eq : Erdos142Patched.r 4 19 = 12 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9, 14, 15, 16, 18] : List Nat).length ≤ Erdos142Patched.r 4 19 :=
    interval_r_ge_of_witness (k := 4) (N := 19) (by decide) (by decide)
  have hlo : 12 ≤ Erdos142Patched.r 4 19 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 19 ≤ 12 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_20_le
  exact Nat.le_antisymm hhi hlo

theorem r_4_20_eq : Erdos142Patched.r 4 20 = 12 := by
  have hlo0 : ([0, 1, 2, 4, 5, 7, 8, 9, 14, 15, 16, 18] : List Nat).length ≤ Erdos142Patched.r 4 19 :=
    interval_r_ge_of_witness (k := 4) (N := 19) (by decide) (by decide)
  have hlo : 12 ≤ Erdos142Patched.r 4 20 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 4 20 ≤ 12 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_4_20_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_12_eq : Erdos142Patched.r 5 12 = 10 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11] : List Nat).length ≤ Erdos142Patched.r 5 12 :=
    interval_r_ge_of_witness (k := 5) (N := 12) (by decide) (by decide)
  have hlo : 10 ≤ Erdos142Patched.r 5 12 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 12 ≤ 10 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_12_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_13_eq : Erdos142Patched.r 5 13 = 11 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12] : List Nat).length ≤ Erdos142Patched.r 5 13 :=
    interval_r_ge_of_witness (k := 5) (N := 13) (by decide) (by decide)
  have hlo : 11 ≤ Erdos142Patched.r 5 13 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 13 ≤ 11 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_13_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_14_eq : Erdos142Patched.r 5 14 = 12 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] : List Nat).length ≤ Erdos142Patched.r 5 14 :=
    interval_r_ge_of_witness (k := 5) (N := 14) (by decide) (by decide)
  have hlo : 12 ≤ Erdos142Patched.r 5 14 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 14 ≤ 12 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_15_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_15_eq : Erdos142Patched.r 5 15 = 12 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] : List Nat).length ≤ Erdos142Patched.r 5 14 :=
    interval_r_ge_of_witness (k := 5) (N := 14) (by decide) (by decide)
  have hlo : 12 ≤ Erdos142Patched.r 5 15 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 15 ≤ 12 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_15_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_16_eq : Erdos142Patched.r 5 16 = 13 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15] : List Nat).length ≤ Erdos142Patched.r 5 16 :=
    interval_r_ge_of_witness (k := 5) (N := 16) (by decide) (by decide)
  have hlo : 13 ≤ Erdos142Patched.r 5 16 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 16 ≤ 13 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_16_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_17_eq : Erdos142Patched.r 5 17 = 14 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16] : List Nat).length ≤ Erdos142Patched.r 5 17 :=
    interval_r_ge_of_witness (k := 5) (N := 17) (by decide) (by decide)
  have hlo : 14 ≤ Erdos142Patched.r 5 17 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 17 ≤ 14 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_17_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_18_eq : Erdos142Patched.r 5 18 = 15 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17] : List Nat).length ≤ Erdos142Patched.r 5 18 :=
    interval_r_ge_of_witness (k := 5) (N := 18) (by decide) (by decide)
  have hlo : 15 ≤ Erdos142Patched.r 5 18 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 18 ≤ 15 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_18_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_19_eq : Erdos142Patched.r 5 19 = 16 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18] : List Nat).length ≤ Erdos142Patched.r 5 19 :=
    interval_r_ge_of_witness (k := 5) (N := 19) (by decide) (by decide)
  have hlo : 16 ≤ Erdos142Patched.r 5 19 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 19 ≤ 16 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_20_le
  exact Nat.le_antisymm hhi hlo

theorem r_5_20_eq : Erdos142Patched.r 5 20 = 16 := by
  have hlo0 : ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18] : List Nat).length ≤ Erdos142Patched.r 5 19 :=
    interval_r_ge_of_witness (k := 5) (N := 19) (by decide) (by decide)
  have hlo : 16 ≤ Erdos142Patched.r 5 20 :=
    Nat.le_trans hlo0 (Erdos142Patched.interval_r_mono (by decide) (by decide))
  have hhi : Erdos142Patched.r 5 20 ≤ 16 :=
    Nat.le_trans (Erdos142Patched.interval_r_mono (by decide) (by decide)) r_5_20_le
  exact Nat.le_antisymm hhi hlo


/-! ## 9. Negative Tamper Controls (Kernel-Checked Rejections via `decide`) -/

private def toyUnsatCNF : List Clause :=
  [[0, 2], [0, 3], [1, 2], [1, 3]]

-- Sanity positive control (including valid unused deletion of clauses 1 and 2 after deriving cid 5)
example : checkLRAT 2 toyUnsatCNF
    [.add 5 [0] [1, 2], .del [1, 2], .add 6 [] [5, 3, 4]] = true := by decide

-- Tamper 1: Corrupted hint ID (clause 99 does not exist)
example : checkLRAT 2 toyUnsatCNF
    [.add 5 [0] [1, 99], .add 6 [] [5, 3, 4]] = false := by decide

-- Tamper 2: Missing final empty clause (all steps valid, but `[]` never derived)
example : checkLRAT 2 toyUnsatCNF
    [.add 5 [0] [1, 2]] = false := by decide

-- Tamper 3: Flipped literal in derived clause (claims `¬x0` using hints that prove `x0`)
example : checkLRAT 2 toyUnsatCNF
    [.add 5 [1] [1, 2], .add 6 [] [5, 3, 4]] = false := by decide

-- Tamper 4: Wrong cardinality bound (proof of `r 4 12 < 9` rejected on SAT instance `r 4 12 ≥ 8`)
example : checkLRAT 45 (intervalAPCNF 4 12 8) lrat_r4_12 = false := by decide

-- Tamper 5: Deleted needed clause (deletes clause 3 before cid 6 cites hint 3)
example : checkLRAT 2 toyUnsatCNF
    [.add 5 [0] [1, 2], .del [3], .add 6 [] [5, 3, 4]] = false := by decide

-- Tamper 6: Out-of-order / non-unit hint (clause 3 has 2 unassigned literals before cid 5 propagates)
example : checkLRAT 2 toyUnsatCNF
    [.add 5 [0] [1, 2], .add 6 [] [3, 5, 4]] = false := by decide

end LeanLRAT
