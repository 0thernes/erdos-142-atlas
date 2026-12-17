import Cycle54Formula

/-! Check a long RUP refutation in smaller kernel reductions.
Only nonempty additions may occur before the last block. -/
namespace Cycle54
open LeanLRAT

def after : CTree8 → List LRATStep → CTree8
  | db, [] => db
  | db, .add cid c _ :: rest => after (db.set cid (some (clauseFMask 0 c))) rest
  | db, .del _ :: _ => db

def validPrefix : CTree8 → List LRATStep → Bool
  | _, [] => true
  | db, .add cid c hints :: rest =>
    !c.isEmpty && checkHints db (clauseFMask 0 c) hints &&
      validPrefix (db.set cid (some (clauseFMask 0 c))) rest
  | _, .del _ :: _ => false

theorem joinChecks {db : CTree8} {xs ys : List LRATStep}
    (h : validPrefix db xs = true)
    (tail : checkSteps (after db xs) false ys = true) :
    checkSteps db false (xs ++ ys) = true := by
  induction xs generalizing db with
  | nil => exact tail
  | cons st rest ih =>
    cases st with
    | del => simp [validPrefix] at h
    | add cid c hints =>
      simp only [validPrefix, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨notEmpty,checked⟩,more⟩ := h
      simp only [List.cons_append, checkSteps, checked, ite_true, Bool.false_or, notEmpty]
      exact ih more tail

#print axioms joinChecks
end Cycle54
