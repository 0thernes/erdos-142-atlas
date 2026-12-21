/-
INCOMPLETE DRAFT / STATEMENT SKETCHES — not certified theorems, not a solution of Erdős #142.
Erdős #142 remains OPEN. Each `sorry` marks an unproved sketch.

AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (repo campaign, Lean backlog builder), 2026-12-01 PT.

LBSketches2.lean : second batch of statement sketches (F007, F013, F016, T001, T003 and the constant arithmetic)
for research_notes/.../reconciled/LB_backlog.csv. Scratch artefact; `sorry` marks a sketch, never an open claim.
-/
import LBSketches

open Filter Topology Asymptotics

namespace LB

/-! ## LB-F007 OpenAI Theorem 1.1 (paper-only) as a hypothesis, never a theorem -/
def OpenAIThm11 (k : ℕ) : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, 3 ≤ N → (rO k N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ε)

/-- The Lean-checked bound is implied by the paper bound (so the paper is the stronger statement). -/
theorem LB_F007_paper_implies_lean (k : ℕ) (h : OpenAIThm11 k) : QuantitativeDensityBound k := by sorry

/-- A conditional consequence: the weak ratio theorem at every index would need Theorem 1.1. -/
theorem LB_F007_infinitely_many_j (h : ∀ k, 3 ≤ k → OpenAIThm11 k) (k : ℕ) :
    ∃ j : ℕ, k ≤ j ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, (rO j N : ℝ) < ε * rO (j + 1) N := by sorry

/-! ## LB-F013 the 555tery constant as a statement about Mathlib's rothNumberNat -/
theorem LB_F013_555tery (C : ℝ) (hC : 2 * Real.sqrt (Real.log (250 / 73)) < C) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ rothNumberNat N := by sorry

/-! ## LB-F016 no junk values: log log N > 0 for N >= 3 -/
theorem LB_F016_loglog_pos (N : ℕ) (hN : 3 ≤ N) : 0 < Real.log (Real.log N) := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h1 : (1 : ℝ) < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  exact Real.log_pos h1

/-! ## LB-T001 certificate-checker infrastructure: does Lean core expose a reflective LRAT checker? -/
#check @Std.Tactic.BVDecide.LRAT.Formula
#check @Std.Tactic.BVDecide.Reflect.verifyCert
#check @Std.Sat.CNF
#check @Std.Tactic.BVDecide.LRAT.parseLRATProof

/-- Encoding statement (sketch): "there is a k-AP-free subset of [1,N] with at least m elements". -/
def FreeSubsetOfSize (k N m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ m ≤ S.card ∧ ¬ HasAPd S k

/-- Soundness shape of the intended checker: an UNSAT certificate for the CNF encoding gives an upper bound. -/
theorem LB_T001_upper_of_unsat (k N m : ℕ) (hunsat : ¬ FreeSubsetOfSize k N (m + 1)) : rd k N ≤ m := by sorry

/-! ## LB-T003 shape of the affine-density certificate (the statement the checker must establish) -/
def AffineBound (k D p q C : ℕ) : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n → BDFreeS k (Finset.Icc 1 D) S → p * S.card ≤ q * n + C

theorem LB_T003_density_of_affine (k D p q C : ℕ) (hp : 0 < p)
    (h : AffineBound k D p q C) (R : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hfree : cycFreeK k D m R) :
    (R.card : ℚ) / m ≤ (q : ℚ) / p := by sorry

/-! ## LB-L002 off-by-one instance: Lemma G needs M + 2L <= N + 1; at M + 2L = N + 2 it fails -/
theorem LB_L002_offbyone : rd 4 2 < rd 3 2 + rd 4 1 := by decide +kernel

/-! ## LB-E011 / LB-E016 negative-result instances (must be provable as negations) -/
theorem LB_E011_mask_has_triple : ¬ cycFree 3 7 ({0, 1, 4, 5} : Finset ℕ) := by decide +kernel
theorem LB_E016_period_two_seed : ¬ cycFreeK 5 7 2 ({0} : Finset ℕ) := by decide +kernel
theorem LB_E016_repeated_10 : ¬ cycFree 10 2 ({0} : Finset ℕ) := by decide +kernel
theorem LB_E019_integer : (27 : ℕ) ^ 11 = 5559060566555523 := by norm_num
theorem LB_V016_sunit_count :
    (((Finset.range 41).product (Finset.range 26)).filter (fun p : ℕ × ℕ => 2 ^ p.1 * 3 ^ p.2 ≤ 10 ^ 12)).card = 534 := by
  decide +kernel
theorem LB_D012_drop : (6 : ℚ) / 19 - 8 / 27 = 10 / 513 := by norm_num

end LB
