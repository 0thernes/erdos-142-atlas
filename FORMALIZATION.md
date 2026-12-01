# Formalisation — Erdős #142

The atlas uses Lean both to audit the formulation of Erdős #142 and to prove auxiliary results. The following statements have different mathematical inputs. Each link leads to the declaration with its complete hypotheses.

| Lean declaration | Mathematical content | Evidence supplied separately |
|---|---|---|
| `CosetCounterexample.heisenberg_four_counterexample`, `heisenberg_counterexample` and `seven_bad_and_good` | In the order-64 Heisenberg group, explicit four- and five-term progressions satisfy the corresponding cardinality bound on every cyclic coset. In the cyclic group of order seven, two three-element sets passing the same bounds differ in whether they contain a triple. | Lean checks the cyclic capacities, the witnesses and the inequalities over all starts and increments. [Formal counterexamples](lab/astra_heisenberg/CosetCounterexample.lean) · [Independent enumeration](lab/astra_heisenberg/coset_cuts.py) |
| `HeisenbergFive.heisenberg_maximum` and `abelian_maximum` | On 64 sites, the maxima avoiding five distinct right-progression terms are 48 for the Heisenberg law and 64 for coordinatewise addition modulo four. The theorems quantify over all Boolean supports. | Both the upper bounds and the attaining supports are checked in Lean. [Source](lab/astra_heisenberg/FiveTerm.lean) · [Axiom output](lab/astra_heisenberg/five-term-axioms.txt) |
| `CyclicDensity.sharp_over_all_periods` | Among all cyclically triple-free sets of period at least 13, density is at most 6/19 and a six-site word of period 19 attains it. Every nonzero residue step is forbidden. | The Lean theorem assumes two all-length interval inequalities. The Python certificate replay supplies the cutoff-12 and cutoff-13 inequalities used here. [Lean theorem](lab/atlas_review_20261130/CyclicDensity.lean) · [Certificate verifier](erdos142-codex-computation/finite_range.py) |
| `Comb042.checkedWalk`, `uniqueMaxReturn`, `secondMomentRank`, and `participationRank` | Lean recomputes all five observables for every row of the deposited table. The ternary support ranks first by decreasing return, thirteenth by increasing raw spatial second moment, and sixteenth by increasing participation. | Two independent exhaustive enumeration programs establish that the 20 rows cover every maximum support. [Lean recurrence and ranks](lab/comb042_replay/WalkRankings.lean) · [Enumeration and dynamics](lab/comb042_replay/README.md) |

These files use Lean 4.35.0 and the standard library. The Heisenberg maxima are unconditional finite theorems. In the cyclic comparison, repeating a period removes the constant error in each interval inequality. At period 13 the cutoff-12 bound yields at most four occupied sites. Lean checks the period-19 witness directly. The asymptotic formula itself remains an open declaration. [Upstream statement and vacuity audit](#1-the-upstream-statement)

---

## 1. The upstream statement

`FormalConjectures/ErdosProblems/142.lean` (commit in use: the file imported by the repo; the vacuity proof copies definitions from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` at commit `b33be91e8e889f85f7de0506442871927212ab35`):

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry
```

Variants:

```lean
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by sorry

theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by sorry

theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer := by sorry
```

---

## 2. The vacuity proof (`opus-dossier/lean/Opus142Vacuity.lean`)

The file copies the definitions verbatim (with attribution, Apache-2.0) into namespace `Opus142` and proves:

```lean
theorem erdos_142_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) :=
  IsEquivalent.refl

theorem erdos_142_exists_answer (k : ℕ) :
    ∃ f : ℕ → ℝ, (fun N => (r k N : ℝ)) ~[atTop] f :=
  ⟨_, IsEquivalent.refl⟩

theorem erdos_142_isTheta_with_tautological_answer (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] (fun N => (r k N : ℝ)) :=
  Asymptotics.isTheta_refl _ _

theorem isAPOfLengthFree_zero (s : Set α) : IsAPOfLengthFree s 0 := by
  intro _ _ _
  exact zero_le_one
```

**Interpretation.** The literal upstream statement is a *template*. Replacing the `sorry`-valued `answer` by `r k` makes it a one-line theorem. The mathematical content lives in the informal convention that the answer must be an explicit formula; Lean does not encode that convention. The existential reading is also trivially true. The `k=0` case is degenerate (`maxCard 0 N = N`; `IsAPOfLengthFree s 0` always holds).

**What the vacuity proof does not say.** It does not say the problem is trivial; it says the *formal statement* is under-specified. The mathematical problem is real; the formalisation needs a formula class.

---

## 3. The bugs (verified by reading the files)

| ID | Class | Bug | Fix |
|---|---|---|---|
| F01 | bug | `erdos_142 (k : ℕ)` lacks `3 ≤ k`; k=0,1,2 degenerate | add `3 ≤ k` (or `2 < k`) |
| F02 | hole | `answer` is `sorry`; `answer := r` trivialises | formula-class constraint |
| F03 | hole | The quotient characterization uses eventual nonvanishing. Eventual positivity of the target transfers under equivalence. | [Checked distinction](seats/astra-formula-audit.md) |
| F04 | bug | `variants.isTheta` lacks `3 ≤ k` | add `3 ≤ k` |
| F05 | issue | `variants.lower` uses `1 < k`; main uses none | unify the hypothesis |
| F06 | issue | `answer` codomain `ℕ → ℝ`, not `ℝ≥0` | check/document |
| F07 | issue | `r` definition's `d>0` vs `d≠0` convention needs audit | audit `IsAPOfLengthFree` |
| F08 | issue | `formal_status: unformalized` vs `formalized: yes` in teorth YAML | document schema |

The `r` definition (`Set.IsAPOfLengthFree.maxCard`) is the maximum cardinality of a subset of `Finset.Icc 1 N` with no `k`-term AP; the `IsAPOfLengthFree s l` definition says every subset `t ⊆ s` that is an AP of length `l` has `l ≤ 1`. The convention is `d > 0` in the upstream `IsAPOfLengthWith` (the set `{a + n • d | n < l}` with `d` a natural; `n • d` is the repeated addition). The audit should confirm that `d=0` is not allowed; for `d=0` the set is a singleton, so `l ≤ 1` would fail for `l ≥ 2`; this is the intended "nonconstant" convention. The informal "non-trivial" (d≠0) and the Lean "d>0" agree for sets of positive integers.

---

## 4. The #3 status conflict

Teorth `data/problems.yaml` (fetched 2026-11-29):

```yaml
- number: "3"
  prize: "$5000"
  informal_status:
    state: "open"
  formal_status:
    state: "Lean"
    last_update: "2026-10-16"
    note: "Linked as the formal proof of erdos_3 in formal-conjectures (#6898). Not
      yet digested by a human reader, so the informal status remains open."
  status:
    state: "open (Lean)"
```

The distinction is epistemic: kernel-checked is not the same as human-digested. #142 should inherit it: a formal proof of a weaker statement is not a solution; a paper-only headline is not a kernel-checked theorem.

---

## 5. The OpenAI scope

- Paper: `r_k(N) ≤ C_k N exp(−c_k(log N)^{ε_k})` for all k≥3 (Theorem 1.1, 198 pp, 2026-09-23).
- Lean: `r_k(N) ≤ C N exp(−c(log log N)^{1+η})` (the selected theorem; `lean/docs/159.md` says the quantitative bound is outside the statement).
- The Lean proves a weaker bound; the paper's headline is paper-only; the k=3 exponent is not improved by the paper (authors' claim).
- For #142: the paper narrows k≥4 but does not give an asymptotic formula; do not cite the paper's `(log N)^{ε}` as kernel-checked.

---

## 6. The fix (P10)

Proposed patch:

```lean
-- add the intended range
theorem erdos_142 (k : ℕ) (hk : 3 ≤ k) : ... := by sorry

-- make the answer eventually nonzero and explicit
def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry
axiom erdos_142.answer_pos : ∀ k N, 3 ≤ k → 0 < erdos_142.answer k N  -- or a hypothesis

-- or: a formula-class structure
structure FormulaClass where
  eval : ℕ → ℕ → ℝ
  eventually_pos : ∀ k, 3 ≤ k → ∀ᶠ N in atTop, 0 < eval k N
  -- closure under exp/log/...
```

The minimal fix: add `3 ≤ k`, add `∀ᶠ N, answer k N ≠ 0`, and document that `answer` must be replaced by an explicit formula before the theorem is meaningful. The stronger fix: define a `FormulaClass` and state the problem as "there exists `f ∈ FormulaClass` with `r k ~ f`"; this makes the theorem non-vacuous.

---

## 7. Verification status

- The vacuity proof is checked by reading; the Lean file is in `opus-dossier/lean/`.
- It uses `IsEquivalent.refl`, `Asymptotics.isTheta_refl`, and `zero_le_one`; no `sorry`.
- It does not require Mathlib beyond the imported definitions; the copied definitions are from upstream (Apache-2.0).
- The upstream `142.lean` is not modified in this repo; the patch is a proposal.

## 8. The P10 artifact: `lean/Erdos142Patched.lean` (2026-11-29/30)

A standalone zero-Mathlib Lean 4.35.0 project (`lean/`) containing the patched statement:

- `APFreeList`, `r` (the extremal function on `[0, N)`, classical), `RelOne` (core-only `f/g → 1` for ℕ-valued functions: `∀ m ≥ 2, eventually (1−1/m)·g ≤ f ≤ (1+1/m)·g`), `Formula` grammar (`var, const, add, sub, mul, div, pow, log₂`) with `eval`, `candLogPow` (`N / log₂ᶜ N`), `class_nonempty`.
- **Kernel-checked theorems** (`lake build`, Lean 4.35.0, zero Mathlib):
  - `r_three_one : r 3 1 = 1`;
  - `relOne_refl : RelOne f f`;
  - `zero_answer_fails : ¬ RelOne (fun _ => 1) (fun _ => 0)` — the F03 hole closed *constructively*: the patched statement cannot be satisfied by a vanishing answer;
  - `erdos_142_patched (k) (hk : 3 ≤ k) : ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N)` — the open problem, `sorry` on purpose.
- **Axiom audit** (`lab/out/lean_axioms.log`): `r_three_one` = [propext, Classical.choice, Quot.sound]; `relOne_refl`, `zero_answer_fails` = [propext, Quot.sound]; `class_nonempty` = none; the conjectures add `sorryAx`.

### Relation to Astra's `FormulaAudit` (dedupe)

Astra's seat report `seats/astra-formula-audit.md` (Mathlib, against the host formal-conjectures checkout) goes further on the class question and **supersedes part of P10's motivation**:

1. **Eventual positivity transfers through `~`** (since `r_k(N) > 0` for `N ≥ 1` and equivalence transfers it to the candidate): a separate eventual-nonzero requirement "adds no information" in the Mathlib `~` setting. Our `RelOne` version *does* exclude the zero fill (proved), because `RelOne` is ratio-based rather than little-o-based — the two formulations differ exactly at zero. Both are recorded; the canonical statement should fix one.
2. **A countable grammar can always be escaped**: for every enumerated family `(g_j)` of real sequences there is a `{1,2}`-valued sequence asymptotically incomparable to every member (kernel-checked diagonalization). So "explicit formula" is inherently language-dependent; the grammar must be *chosen*, not derived.
3. **No fixed log-power works for k=3**: `r_3(N) / (C·N/(log N)^A) → 0` for every `A, C` (from Kelley–Meka/Raghavan already). So the **T2 shape is refuted as a ratio-1 formula for k=3** — the deficit exponent must be positive (`θ > 0`), i.e. the truth is of stretched-exponential-deficit type or the limit fails.
4. **Defect precision**: `N·exp(−E)` is ratio-1 for `r` iff `D_k(N) − E_k(N) → 0` with *additive* `o(1)`; an `O(1)` error leaves a constant factor (kernel-checked, with the `D≡1, E≡0` counterexample).

The `3 ≤ k` hypothesis is (as of this artifact) present only here; the upstream template and Astra's grammar file do not add it. Proposed upstream patch: `hk : 3 ≤ k` + a chosen grammar + the Astra positivity observation.
