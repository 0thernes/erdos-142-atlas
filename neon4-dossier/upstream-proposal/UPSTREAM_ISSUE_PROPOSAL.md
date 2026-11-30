# Upstream Contribution Proposal for `google-deepmind/formal-conjectures` (`142.lean`)

**Author:** Alexander Stephen Donahue (`0thernes`, Spokane, WA, USA; ORCID `0009-0006-8168-9648`)
**Date:** 2026-11-29
**Target File:** `FormalConjectures/ErdosProblems/142.lean` (compared against `FormalConjectures/ErdosProblems/3.lean`)
**Status:** Ready-to-apply proposal artifact (archived locally and pushed to `0thernes/erdos-142-frontier-dossier`; no unsolicited PR opened).

---

## Summary of 4 Audited Issues in `FormalConjectures/ErdosProblems/142.lean`

1. **Stale `@[category research open]` on `erdos_142.variants.lower` (lines 49–52):**
   - `142.lean` currently marks:
     ```lean
     @[category research open, AMS 11]
     theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
         (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
       sorry
     ```
   - Yet `FormalConjectures/ErdosProblems/3.lean` (lines 53–58) in the **same repository** already marks `erdos_3` as `@[category research solved]` citing `openai/math` (`Conclusions.lean#L38`), whose Lean-checked `QuantitativeDensityTheorem` proves $r_k(N) \le N \exp(-c_k (\log\log N)^{1+\eta_k})$ for all $k \ge 3$ (strictly $o(N / \log N)$), while $k = 2$ gives $r_2(N) = 1 = o(N / \log N)$ trivially.
   - **Action:** Either update the status/cross-reference on `erdos_142.variants.lower` with a documented bridge note (keeping human-review caveats transparent), or document explicitly why `3.lean` and `142.lean` carry conflicting tags. Note also the misnomer: `variants.lower` states an **upper** bound on $r_k(N)$ (`=o[atTop]`), not a lower bound.

2. **Missing `3 ≤ k` guard on `erdos_142` (line 42) and `erdos_142.variants.isTheta` (line 63):**
   - In `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` (lines 198–231), `Set.IsAPOfLengthFree s l` requires `l ≤ 1` to hold vacuously, so `maxCard 0 N = N` AND `maxCard 1 N = N`, while `maxCard 2 N = 1`.
   - Furthermore, `OAI.Erdos3.APFree` (`openai/math`) gives `0` at `k ∈ {0, 1}`, so the two definitions **diverge at `k ∈ {0, 1}`** (`0` vs `N`, machine-proved in `Neon4Erdos142/FormalAudit.lean` without `Classical.choice`) and coincide for all `k ≥ 2`.
   - **Action:** Add `(hk : 3 ≤ k)` uniformly to `erdos_142` and `erdos_142.variants.isTheta`.

3. **Tautological vacuity of `erdos_142.answer := sorry` (lines 34, 55, 70):**
   - Setting `def erdos_142.answer (k : ℕ) : ℕ → ℝ := fun N => (r k N : ℝ)` proves `erdos_142`, `erdos_142.variants.isTheta`, and `erdos_142.variants.three` in one line (`Asymptotics.IsEquivalent.refl`, machine-audited in `Neon4Erdos142/FormalAudit.lean` and `Opus142Vacuity.lean`; note upstream `AGENTS.md` documents this as policy while still accepting syntactic-class proposals).
   - Adding a custom `axiom erdos_142.answer_pos` (as suggested in `FORMALIZATION.md` §6) or a non-inductive `structure FormulaClass` (`eval : ℕ → ℝ`) does **NOT** cure vacuity and introduces an unsound custom axiom.
   - **Action:** Restrict candidate answers via an **inductive syntactic AST** (`HardyLETerm`, class $\mathcal{F}_1$: closed-form Hardy logarithmico-exponential terms built from constants, `N`, `+`, `-`, `*`, `/`, `exp`, `log`, real powers — cf. Astra's `FormulaAudit.lean` countable rational/log/exp grammar with Cantor diagonalization) — OR via an explicit polylog-time computable specification ($\mathcal{F}_3$).

4. **Note on eventual nonzeroness of `~[atTop]` (Self-Correction crediting Grok `R30` & Astra `FormulaAudit.lean`):**
   - Earlier drafts flagged missing `∀ᶠ N in atTop, f N ≠ 0` as a defect on `erdos_142`. As shown by Grok `R30` and formally proved in Astra's `FormulaAudit.lean` (`maxCard_candidate_nonzero`), because `r k N ≥ 1` for all `N ≥ 1`, Mathlib's `r ~[atTop] f` (`(r - f) =o[atTop] f`) **already implies** `∀ᶠ N in atTop, 0 < f N` (and `f N ≠ 0`). Thus `0 ~ 0` cannot trigger on `r`; bundling `0 < e.eval N` remains harmless clarity, not a missing soundness fix.
   - *Tracking note:* Fable/Opus subsequently filed `google-deepmind/formal-conjectures#8740` covering `variants.lower` and `[Er80]`.

---

## Companion Patch File

See [`FormalConjectures142Patch.lean`](FormalConjectures142Patch.lean) for the concrete Lean 4 specification (inductive `HardyLETerm` $\mathcal{F}_1$ + `3 ≤ k` + eventual positivity without any custom axioms).
