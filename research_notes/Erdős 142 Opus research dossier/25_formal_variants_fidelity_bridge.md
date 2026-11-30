AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, formal-variants researcher FV), 2026-11-30 PT.

# 25 · Formal variants, statement fidelity and two bridges to `erdos_142.variants.lower`

**What this is.** The formal-statement layer of the #142 dossier, done statically where it must be and in Lean where a working environment allowed it. It covers the dropped brief "formal-replay-and-fc-variants". Six tasks: (1) pin and quote the current formal statements; (2) a statement-fidelity table per 00 §(a); (3) non-vacuous Lean variants of #142; (4) two bridges to formal-conjectures' `erdos_142.variants.lower`; (5) the local Lean environment; (6) a kernel-replay plan. "I" is the model named in the author line. Nothing here was checked by a human; my agreement with other notes of this folder is correlated (same model family).

**Outputs (paths relative to the project root).**
- This note: `research_notes/Erdős 142 Opus research dossier/25_formal_variants_fidelity_bridge.md`.
- Lean drafts: `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean`, `FV142BridgeA.lean`, `FV142Variants.lean`; scratch copies and the exact elaboration log in `erdos142-opus-computation/lean_drafts/scratch_elab/` (`elab_output.txt`).
- Registers: `research_notes/Erdős 142 Opus research dossier/reconciled/FV_claims.csv`, `FV_gaps.csv`, `FV_conflicts.csv`, `FV_nulls.csv`. This note is their README (they carry no banner).

**Inputs read.** In full: notes 08a, 10, 14; ledgers `V_meaning-logic.md`, `V_formal-ai.md`, `V_openai-2026-preprint.md`; 00 §0 and §(a); 91 entries E142-SP-01 to SP-04 and SP-07; `opus-dossier/lean/Opus142Vacuity.lean` (read-only). Read as leads only (other models' files, never run): `opus-dossier/lean/Opus142Bridge.lean`, its `bridge_output.txt`, `lean_output.txt`, `variants_output.txt`, `TamperMustFail.lean`, and `lean/Erdos142Patched.lean`. Skimmed for overlap: `reconciled/R_formal-ai_digest.md`, `reconciled/XM_post-snapshot-delta.md`; note 23 by keyword (thresholds); `V_k3-upper.md`, `V_k4plus.md`, `V_k3-lower.md`, `04`, `21` by keyword (publication status).

**Fetched today (2026-11-30 PT), primary.** `git ls-remote` of google-deepmind/formal-conjectures and openai/math; raw files at the pinned commits (listed in §1); GitHub API metadata of commits and of issues #7590, #8176, #8740; `gh search` for open PRs and issues on #142. erdosproblems.com was **not** fetched: its robots.txt disallows AI crawlers (V_openai OD6), so every site-text row uses the dossier's recorded fetches.

**Run today.** Lean 4 elaboration of my three drafts with `lean` v4.33.1 against a prebuilt Mathlib (§5), `#print axioms`, a forbidden-token grep and one `leanchecker` module replay. Nothing was downloaded or installed. No code of other models, and none of OpenAI's library, was run.

**Conventions.**
- Claim tags (00 §(a)): kernel-checked, certificate-checked, paper proof, numerical, conjecture, plus **documentary** (what a source says, a date, the state of a page or repository). "documentary" is an addition to 00 and is recorded as a deviation. Qualifiers as in 00.
- "kernel-checked (here)" means: elaborated by Lean v4.33.1 in this session with the exact `#print axioms` output pasted in §5, all axioms within `propext`, `Classical.choice`, `Quot.sound`. It does **not** mean `lake check --paranoid`, Comparator or a second kernel (none was run; §6).
- Fidelity traps of 00 §(a): **T1** k fixed or growing; **T2** "non-trivial" = nonzero difference; **T3** ground set ({1..N}, [0,N), ℤ/Nℤ, 𝔽_q^n); **T4** relation (asymptotic ~, order Θ, bounds only); **T5** size or density; **T6** k = 3 only or all k ≥ 3. Lean-specific traps I add: **L1** an `answer := sorry` slot closable by the tautological answer; **L2** degenerate k ≤ 2 inside a ∀ k statement; **L3** junk values (`Real.log 0 = 0`, `x / 0 = 0`, `rpow` of a negative base); **L4** existential constants weaker than the literature's explicit exponent; **L5** statement and proof in different toolchains.
- Status vocabulary of the fidelity table (00 §(a), D-SF). My reading, recorded as a derived interpretation: **Match** = a faithful formal statement has a kernel-checked proof (by us or reported by third parties; the row says which); **Match (reviewer)** = refereed human proof, statement read as faithful, no kernel check; **Match (X not formalized)** = proved except the named part X; **Certificate-only** = only a computational certificate; **Open** = no accepted proof (open problem, or an unrefereed or paper-only claim). The sign-off column is always "pending": no model may fill it.

---

## 1. Pinned formal statements (task 1)

### Takeaway
Both upstream `main` branches are **exactly at the dossier's earlier pins**: formal-conjectures (FC) `d0fda09…` and openai/math `3344da5…`. Nothing in the #142 or #3 files changed since the 2026-11-29 reads. The declarations are quoted below verbatim. One provenance trap: other models' Lean files and FC issue #8740 cite FC commit `b33be91`, which is a **fork-only** commit (upstream `f606af1` plus two fork commits that add one Arxiv file); the files that matter are byte-identical to `d0fda09` (ignoring CR).

### Pins

| Object | Pin (today) | Dossier's earlier pin | Change |
|---|---|---|---|
| FC `main` | `d0fda0934a9d758a213534fe0c14936c4386f777` (2026-11-29T22:20:24Z, "feat(Arxiv): Disjoint Golomb rulers … (#8136)"); `git ls-remote` 2026-11-30 PT | `d0fda09` (08a; V_openai E3; 91) | none |
| FC `FormalConjectures/ErdosProblems/142.lean` | last commit `c55b4a316a` (2026-11-23T19:39:17Z, "fix: more parameterized answers (#7990)"); SHA-256 `7ed339a865dc0d03894b67915c8215c2a02286221f2f5eac79e43ad7d6b22de5`, 2,711 bytes | `c55b4a3` | none |
| FC `FormalConjectures/ErdosProblems/3.lean` | last commit `d9f6ffa8dd` (2026-10-29T17:12:38Z, Palomar linter #7631); SHA-256 `ed3a9d58e44f5ac42d0678afb03051b483682474e83bb74508e95c44faf442f4`, 4,681 bytes | `d9f6ffa` | none |
| FC `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` | last commit `ee4aaef565` (2026-08-02); SHA-256 `62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3` | — | — |
| FC `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean` (notation `≪`) | SHA-256 `575587f1e453476ac68dd3939614f70be912084a150a3a7803089ba72dbe4c30` | — | — |
| FC toolchain / Mathlib | `leanprover/lean4:v4.33.1`; mathlib4 `0df444a360eaa60ab8c11dca51a86af692955474` (inputRev `v4.33.1`) | v4.33.1 / `0df444a` (V_openai E8) | none |
| FC 765.lean, 139.lean (precedents) | SHA-256 `9386046e…bccf`, `ca4b2685…14c0` | — | — |
| openai/math `main` | `3344da59991ed94f9ba711217b29c1d760badfa6` (2026-11-25T00:18:47Z, merge PR #6) | `3344da5` (14; V_openai) | none |
| `lean/OAI/Combinatorics/Progressions/` tree | `dcf2e25bcbfb1ff00a273c86db21592b80695a5c` at `3344da5` **and** at `adc7f12` | `dcf2e25` | none |
| `Model.lean` | 1,073 bytes, SHA-256 `35a9de981b6ca7c218f86848167e3c369d37474653f966a2c716bf822ff2101e` | 1,073 bytes | none |
| `Estimates/UniformRelativePatchSource.lean` | 28,171 bytes, SHA-256 `df57df35f6186e109d3b83e3b423ab6ff8bb61901fb5b292cea1f132bb5d2d55`; `logarithmic` at line 53 | L53 (V_openai L8) | none |
| `Results/Conclusions.lean`; `ComparatorChallenges/ErdosReciprocal.lean`, `.json` | SHA-256 `db1b84d9…d603`; `0df84b7d…bc3f`; `fc7ad136…4a2d` | — | — |
| OpenAI toolchain | `leanprover/lean4:v4.34.1` (`lean/lean-toolchain`); Mathlib `d13f23b…` per 14 and V_openai L1/L4 (not re-fetched) | same | none |

### The #142 declarations at `d0fda09` (Apache-2.0, verbatim; docstrings shortened to their first line)

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

/-- Prove an asymptotic formula for $r_k(N)$ … find $f_k$ with $r_k(N) / f_k(N) \to 1$ … -/
@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry

/-- Show that $r_k(N) = o_k(N / \log N)$ … -/
@[category research open, AMS 11]
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  sorry

def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry

/-- Determine the order of magnitude … find $f_k$ with $r_k(N) \asymp_k f_k(N)$. -/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by
  sorry

-- TODO(firsching): at known upper bounds for small k

def erdos_142.variants.three.answer : ℕ → ℝ := sorry

/-- Prove an asymptotic formula for $r_3(N)$ … -/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer
    := by
  sorry
```

### The #3 declarations at `d0fda09` (verbatim statements and attributes)

```lean
set_option linter.style.formal_proof_palomar false in
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L38"]
theorem erdos_3 : ∀ A : Set ℕ,
    (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
    ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  sorry

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

@[category research solved, AMS 11]
theorem erdos_3.variants.kelley_meka : ∃ β > (0 : ℝ), ∃ c > (0 : ℝ),
    (fun N ↦ (r 3 N : ℝ)) ≪ fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * Real.log N ^ β) := by
  sorry

set_option linter.style.formal_proof_palomar false in
@[category research solved, AMS 11,
  conditional formal_proof using lean4 at
    "https://github.com/wilsonwu-ai/sundai-erdos-3/blob/8a58287a16558bf1e708eaa2d0f7cba4c86566a3/lean/Erdos3ThreeCase.lean#L96-L97"
    assuming erdos_3.variants.kelley_meka]
theorem erdos_3.variants.three : ∀ A : Set ℕ,
    (¬ Summable fun a : A ↦ 1 / (a : ℝ)) → ∃ S ⊆ A, S.IsAPOfLength 3 := by
  sorry

@[category research solved, AMS 11]
theorem erdos_3.variants.green_tao : ∃ c > (0 : ℝ),
    (fun N ↦ (r 4 N : ℝ)) ≪ fun N : ℕ ↦ (N : ℝ) * Real.log N ^ (-c) := by
  sorry

@[category research solved, AMS 11]
theorem erdos_3.variants.gowers (k : ℕ) (hk : 3 ≤ k) : ∃ c > (0 : ℝ),
    (fun N ↦ (r k N : ℝ)) ≪ fun N : ℕ ↦ (N : ℝ) * Real.log (Real.log N) ^ (-c) := by
  sorry

@[category research solved, AMS 11]
theorem erdos_3.variants.leng_sah_sawhney (k : ℕ) (hk : 5 ≤ k) : ∃ c > (0 : ℝ),
    (fun N ↦ (r k N : ℝ)) ≪
      fun N : ℕ ↦ (N : ℝ) * Real.exp (-Real.log (Real.log N) ^ c) := by
  sorry
```

Notation and parsing facts (checked in the pinned sources):
- `g ≪ f` is `Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)` (`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean` @ `d0fda09`). It is eventual big-O along ℕ.
- `-c * Real.log N ^ β` parses as `(-c) * ((log N)^β)`; `-Real.log (Real.log N) ^ c` parses as `-((log log N)^c)`. Both match the intended shapes.
- The FC definitions: `Set.IsAPOfLengthWith s l a d := ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}`; `Set.IsAPOfLengthFree s l := ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1`; `maxCard k N := sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}`; `maxCard_zero N = N`, `maxCard_one N = N`.

### The OpenAI family-159 statements at `3344da5` (Apache-2.0, verbatim)

From `lean/OAI/Combinatorics/Progressions/Model.lean` (namespace `OAI.Erdos3`):

```lean
def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card

noncomputable def reciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

def ReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k
```

From `Estimates/UniformRelativePatchSource.lean`, line 53:

```lean
theorem QuantitativeDensityBound.logarithmic {k : ℕ}
    (h : QuantitativeDensityBound k) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B := by
```

From `Results/Conclusions.lean`: `theorem manuscript_main_theorems : QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem`, `theorem manuscriptQuantitativeDensityTheorem : QuantitativeDensityTheorem := manuscript_main_theorems.1`, `theorem manuscriptReciprocalProgressionTheorem : ReciprocalProgressionTheorem := manuscript_main_theorems.2`. The Comparator challenge (`ErdosReciprocal.json`) targets only `OAI.Erdos3.manuscriptReciprocalProgressionTheorem`, permits `propext`, `Quot.sound`, `Classical.choice`, and sets `"enable_nanoda": false`. `lean/docs/159.md` states that the paper's quantitative bound is outside the selected statement.

### Comparison with earlier pins and with other models' pins
- Every pin above equals the dossier's 2026-11-29 pin. FC's `142.lean` has had no commit since `c55b4a3`, so the 08a/10 quotes remain exact.
- `opus-dossier/lean/Opus142Vacuity.lean` and `Opus142Bridge.lean` (another model) say their FC definitions come from "google-deepmind/formal-conjectures … commit b33be91…". FC issue #8740 (§4c) says it "checked at `b33be91`". That commit is not on upstream `main`: the GitHub API resolves it through the fork network, the compare API reports it "diverged" from `d0fda09` (ahead by 2, behind by 52, merge base `f606af1`, 2026-11-27, #8227), and it is the head of no upstream branch. The two fork-only commits add one Arxiv file. `AP/Basic.lean` and `142.lean` there are byte-identical to `d0fda09` (ignoring CR). So the contents are right and the pin is imprecise (FV-X-008).

---

## 2. Statement-fidelity table (task 2)

Site-text rows use only the dossier's recorded fetches (10 §2, 14 §§4 and 6, V_formal-ai V12 and V21, V_openai R1 and E1). Status vocabulary as defined in the conventions. **User sign-off: pending** on every row.

| # | Declared or formal statement | Informal claim | Literature anchor | Fidelity notes (T1–T6, L1–L5) | Status | User sign-off |
|---|---|---|---|---|---|---|
| F01 | erdosproblems.com/142 text, last edited 27 Nov 2026 (recorded fetches; not re-fetched) | Prove an asymptotic formula for r_k(N), the largest subset of {1,…,N} with no non-trivial k-term AP. The page also records Erdős's order-of-magnitude question ([Er80], [Va99]) and the [Er80] ratio remark; it points to #3 for upper bounds | [Er80, p.92], [Er81, p.4], [Er97c], [Va99, 1.27] | T1 each fixed k; T2 non-trivial; T3 {1..N}; T4 ~ (ratio → 1), with Θ and the ratio question as separate remarks; T5 size; T6 all k ≥ 3. "Explicit formula" is undefined (08a Q3) | Open | pending |
| F02 | erdosproblems.com/3 text, last edited 16 Oct 2026 (cache 2026-11-21) | Must A ⊆ ℕ with Σ 1/a = ∞ contain arbitrarily long APs? The page links OpenAI's formal proof and says a companion PDF *claims* the stronger bound | Erdős–Turán 1936; [Er81] | T1 "arbitrarily long" = every k (equivalent, V_openai L24); T2 non-trivial; T3 subsets of ℕ. Status labels differ by venue (FV-X-005) | Match (kernel acceptance third-party; human digestion pending: teorth "open (Lean)") | pending |
| F03 | FC `erdos_142` (above) | F01, for each k | as F01 | L1 vacuous: `answer k := r k` closes it by `IsEquivalent.refl` (kernel-checked: `FV142V.erdos_142_tautological`; also Opus142Vacuity, a lead). L2 ∀ k includes k = 0, 1, 2 (no `3 ≤ k`). T4 ~ correct; T3 `Icc 1 N` correct; T2 via cardinality (k ≥ 2). Cannot express a negative answer | Open (formal statement vacuous) | pending |
| F04 | FC `erdos_142.variants.lower` (`hk : 1 < k`, `=o N / log N`) | r_k(N) = o(N / log N) for every k ≥ 2 | Not a #142 question: born from the page's prize remark about #3 (10 §1) | Name inverted: it is an **upper** bound. T3, T2 fine; L2 handled by `hk`. Pre-2026 human literature proves it only for k = 2 (trivial) and k = 3 (Kelley–Meka). Follows from OpenAI's `QuantitativeDensityTheorem` (bridge (b), kernel-checked here with QDT as a hypothesis) and from FC's own `erdos_3` statement (bridge (a), one lemma unformalized). FC still tags it `research open` (FV-X-004) | Match (cross-toolchain composition with OpenAI's QDT proof not formalized) | pending |
| F05 | FC `erdos_142.variants.isTheta` | Order of magnitude r_k ≍ f_k | [Er80], [Va99] | L1 vacuous (`isTheta_refl`). L2 as F03. T4 Θ correct for the Erdős question | Open (formal statement vacuous) | pending |
| F06 | FC `erdos_142.variants.three` | Asymptotic formula for r_3 | as F01, k = 3 | L1 vacuous. T6 k = 3 only (correctly labelled). Answer not parameterized, which is right for fixed k = 3 | Open (formal statement vacuous) | pending |
| F07 | FC `erdos_3` (∃ᶠ k, ∃ S ⊆ A, `S.IsAPOfLength k`; summability over the subtype) | F02 | F02; OpenAI ReciprocalProgressionTheorem | T2 via cardinality; ℕ includes 0 (Lean `1/0 = 0`, harmless). ∃ᶠ k ⇔ every k: the direction used in bridge (a) is kernel-checked here (`FV142A.erdos3At_of_statement`). L5: linked proof states `∀ k, HasAP A k` in another toolchain; no transport lemma is cited (10 §Gaps; V_openai L20 calls the two equivalent by inspection) | Match (FC↔OpenAI statement transport not formalized) | pending |
| F08 | FC `erdos_3.variants.kelley_meka` (∃ β > 0, c > 0, r_3 ≪ N exp(−c (log N)^β)) | Kelley–Meka bound | Kelley–Meka, FOCS 2023, pp. 933–973, doi:10.1109/FOCS57990.2023.00059 | L4 existential β: a faithful *weakening* (KM gives β = 1/12). ≪ = eventual IsBigO. No formal proof (LeanAPAP `int` is `sorry`, 10 §3) | Match (reviewer) | pending |
| F09 | FC `erdos_3.variants.three` (divergent reciprocal sum ⇒ a 3-AP) | 3-AP case of #3 | Attributed to Bloom–Sisask 2020, arXiv:2007.03528 (no journal ref, V_k3-upper V13); also implied by KM (refereed) | Conditional formal proof link assumes `kelley_meka` (not inspected by me). Attribution to an unrefereed preprint while a refereed route exists (FV-X-010) | Match (Kelley–Meka input not formalized) | pending |
| F10 | FC `erdos_3.variants.green_tao` (∃ c > 0, r_4 ≪ N (log N)^(−c)) | Green–Tao | Mathematika 63 (2017) 944–1040, doi:10.1112/S0025579317000316 | L4 existential c (GT give an unspecified c). T6 k = 4 | Match (reviewer) | pending |
| F11 | FC `erdos_3.variants.gowers` (k ≥ 3, ∃ c > 0, r_k ≪ N (log log N)^(−c)) | Gowers | GAFA 2001, doi:10.1007/s00039-001-0332-9 | c depends on k (∃ inside ∀ k: correct). L3 `log log N` negative for small N, harmless (eventual) | Match (reviewer) | pending |
| F12 | FC `erdos_3.variants.leng_sah_sawhney` (k ≥ 5, ∃ c > 0, r_k ≪ N exp(−(log log N)^c)) | LSS | arXiv:2402.17995v2 (no journal ref, V_k4plus V06); k = 5 separately in MPCPS (V_k4plus) | Tagged `research solved` on an **unrefereed preprint** for k ≥ 6 (FV-X-009). L3 rpow of negative log log N for small N, harmless | Match (reviewer) for k = 5; Open (refereed sense) for k ≥ 6 | pending |
| F13 | OpenAI Theorem 1.1 (paper §1, p. 4): r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k}), N ≥ 2, each k ≥ 3 | Quasipolynomial Szemerédi bounds | openai/math family 159 @ `adc7f12` (198 pp., 23 Sep 2026) | No formal statement exists (V_openai L26). Constants and ε_k not explicit. No human has checked it | Open (paper only, unrefereed) | pending |
| F14 | OpenAI `ReciprocalProgressionTheorem` (Comparator target) | #3 for every k | F02 | T2 d > 0. ∀ k ⇔ arbitrarily long. Single kernel (`enable_nanoda: false`); replays third-party (oai-math-revised, McBurnett) | Match (third-party kernel replays) | pending |
| F15 | OpenAI `QuantitativeDensityBound k` | r_k(N) ≤ C N exp(−c (log log N)^{1+η}), N ≥ 3 | Bloom blog:10 (para.); docs/159.md | `extremalNumber` = r_k on {1..N} for k ≥ 2 (kernel-checked here, both directions); 0 at k ≤ 1 (L2, harmless since k ≥ 3). η ≤ ≈ 0.0856 for the proof's witness (V_openai L10). Not a Comparator target | Match (third-party: checked as a subterm of the Comparator target; no own challenge) | pending |
| F16 | OpenAI `QuantitativeDensityTheorem` (∀ k ≥ 3) | as F15 for all k ≥ 3 | as F15 | Constants depend on k (∃ inside ∀ k). New for k ≥ 4 if sound | Match (third-party, as F15) | pending |
| F17 | OpenAI `QuantitativeDensityBound.logarithmic` | r_k(N) ≤ C_B N/(log N)^B for every B > 0, N ≥ 3 | [Er81] r_k ≪_C N/(log N)^C | In the library, outside the Comparator closure (V_openai L8). Its statement is re-derived and kernel-checked here from QDB as a hypothesis (`FV142B.logarithmicBound_of_quantitativeDensityBound`) | Match (statement re-derived here; OpenAI's own proof term third-party only) | pending |
| F18 | Raghavan, Theorem 1.4 (v3): r_3(N) ≤ N exp(−c (log N / log log N)^{1/6}) | k = 3 exponent 1/6 | arXiv:2603.27045v3 (15 May 2026) | Abstracts of v1–v3 state the weaker (log log N)^(−1) form (C3). Hypothesis `FV142V.RaghavanBound` encodes v3 | Open (unrefereed preprint) | pending |
| F19 | Kelley–Meka: r_3(N) ≤ N exp(−c (log N)^{1/12}) | k = 3 exponent 1/12 | FOCS 2023 (as F08) | Exponent from Thm 1.2 (arXiv abstract gives an unspecified β, V_k3-upper V07) | Match (reviewer) | pending |
| F20 | Bloom–Sisask exposition: exponent 1/12 | Exposition of KM | Essential Number Theory 2 (2023) 15–44; arXiv:2302.07211 (v1/v2 abstracts say 1/11; v3 and ENT say 1/12, C1) | Version trap (FV-X-002) | Match (reviewer) for 1/12 | pending |
| F21 | Bloom–Sisask: exponent 1/9 | k = 3 exponent 1/9 | arXiv:2309.02353 (single version, no journal ref, C2) | — | Open (unrefereed preprint) | pending |
| F22 | Bloom–Sisask 2020: r_3 ≪ N/(log N)^{1+c} | Breaking the log barrier | arXiv:2007.03528 (v2 2021; no journal ref) | Cited by FC as the source of `erdos_3.variants.three` | Open (refereed sense; implied by F19) | pending |
| F23 | Leng–Sah–Sawhney: r_k ≪ N exp(−(log log N)^{c_k}), k ≥ 5 | as F12 | arXiv:2402.17995; MPCPS for k = 5 | as F12 | Match (reviewer) k = 5; Open k ≥ 6 | pending |
| F24 | Green–Tao: r_4 ≪ N (log N)^{−c} | as F10 | as F10 | — | Match (reviewer) | pending |
| F25 | O'Bryant (Rankin refined): r_k(N) > C N 2^{−n 2^{(n−1)/2} (log₂ N)^{1/n} + (1/(2n)) log₂ log₂ N}, n = ⌈log₂ k⌉ | Lower bounds for every k | EJC 18 (2011) P59; arXiv:0811.3057 | Base-2 logs. Exponent 1/⌈log₂ k⌉, not 1/(k−1) (C9). Encoded as `FV142V.limsup_rankin` (statement only) | Match (reviewer) | pending |
| F26 | Behrend 1946; Mathlib `Behrend.roth_lower_bound : ↑N * Real.exp (-4 * √(Real.log ↑N)) ≤ ↑(rothNumberNat N)` | r_3(N) ≥ N exp(−C √log N) | PNAS 32 (1946) 331–332, doi:10.1073/pnas.32.12.331; Mathlib `0df444a` | T3 Mathlib counts {0..N−1} (translation-equivalent). Constant 4 (cruder than 2√(2 ln 2) ≈ 2.355). The bridge `rothNumberNat N = maxCard 3 N` is not written anywhere (08a Q1; FV-G-023) | Match (Mathlib kernel; constant 4) | pending |
| F27 | FC `erdos_139` (`hk : 1 < k`, r_k(N)/N → 0) | Szemerédi: r_k = o(N) | Szemerédi 1975; plby Lean proof link | Proof AI-written; its build not checked by this team (10 §3) | Match (third-party link; not replayed) | pending |
| F28 | `FV142B.variants_lower_of_quantitativeDensityTheorem` (ours): `OAI.QuantitativeDensityTheorem → ∀ k, 1 < k → (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => N / Real.log N)` | QDT ⇒ FC `variants.lower` | F04, F16 | Definitions copied verbatim (namespaces changed). QDT is a hypothesis, not an axiom. Axioms clean (§5). L5: v4.33.1 / Mathlib `0df444a`, not OpenAI's toolchain | Match (kernel-checked here, conditional on QDT) | pending |
| F29 | `FV142A.variants_lower_of_erdos3` (ours): FC `erdos_3` statement ⇒ `variants.lower` for every k > 1 | #3 ⇒ o(N/log N), with no quantitative input | V_meaning-logic P2; 91 SP-01; C7 | One `sorry`: the block-gluing lemma (A3). Everything else kernel-checked (§4a) | Match (gluing lemma A3 not formalized) | pending |
| F30 | `FV142V.ThetaExists k` (ours) | θ_k = lim log G_k(N)/log log N exists | 08a H3 | Answer-free; witness pair kernel-checked (θ exists for a Behrend-shaped model; fails for an oscillating model). L3 guarded by eventual quantifiers | Open | pending |
| F31 | `FV142V.window_three_refereed : LamWindow 3 (1/12) (1/2)` (ours; proof `sorry`) | 1/12 ≤ liminf λ_3 ≤ limsup λ_3 ≤ 1/2 | F19 + F26 | ε-form instead of `Filter.liminf` (avoids junk on unbounded data; FV-G-020) | Match (reviewer); not formalized | pending |
| F32 | `FV142V.Er80Some` / `Er80All` / `WeakRatioUpTo 4096` (ours) | [Er80] ratio question; weak liminf form | [Er80] via site; 08a Q2; note 23 | No ratio statement exists in any FC commit (V_k4plus V23); FC issue #8740 proposes one (§4c) | Open (Er80Some, Er80All); Open for J = 4096 too (elementary derivation from refereed inputs, itself unrefereed; not formalized) | pending |
| F33 | `FV142V.RegVarDoubling` / `RegVarFull` / `RegVarLogDensity` / `RegVarNatDensity` (ours) | Regular variation of index 1 and density forms | note 22; C18 | Log-density form derived (unrefereed); natural-density form ⇔ full RV (C18) | Open (doubling, full, natural density); Open for the log-density form too (derived in the dossier, unrefereed, not formalized) | pending |
| F34 | `FV142V.NoPowerLaw`, `NoPolylog`, `NoStretchedExp`, `Erdos142ParamNeg` (ours; #765 model) | "No formula of type X" | 08a Q6; 91 SP-07; FC 765.lean `variants.second_term` | Negated statements cannot be closed by the tautological answer. ParamClass witness pair kernel-checked | Match (reviewer) for k = 3 exclusions (not formalized); Open for `Erdos142ParamNeg` | pending |
| F35 | `lean/Erdos142Patched.lean` `erdos_142_patched` (another model's, Lean core only; a lead) | "Faithful formalization of prove an asymptotic formula" with an explicit `Formula` grammar | commit 0bdf2c9 (XM delta) | Adds `3 ≤ k` and excludes the tautological answer. But the grammar is ℕ-valued with floor `Nat.log2` and truncating division, and has no exp or real exponents. Floors inside exponents change values by factors up to 2, so a Behrend-shaped answer N·exp(−c√log N) is probably not expressible to ratio precision 1 + o(1). The patched statement may then be false for reasons of the grammar (FV-X-012) **[Correction, Finalize pass 2026-11-30 PT: refuted (SY-G-001): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with 0^0 = 1 and x/0 = 0), so it expresses r_k itself and `erdos_142_patched` holds by `relOne_refl`: the patched statement is vacuous, not too weak (SY-C-001 = E142-C-0644; E142-X-216). This is a derived argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not read), not kernel-checked; the original wording is kept]** | Open (fidelity disputed) **[closed 2026-11-30: vacuous, not too weak; SY-G-001, E142-X-216]** | pending |

---

## 3. Non-vacuous #142 variants (task 3)

### Takeaway
`erdos142-opus-computation/lean_drafts/FV142Variants.lean` states 26 proposition-valued definitions (plus the candidate class `ParamClass`), 7 known-result theorems whose proofs are `sorry` (each labelled), and 7 proved lemmas. No statement has an `answer := sorry` slot, so `IsEquivalent.refl` closes none of them. Two witness pairs are kernel-checked: the "θ exists" shape is satisfiable (a Behrend-shaped model has θ = 1/2) and refutable (an oscillating model has no θ); the parametric-class shape is satisfiable (N ↦ N) and refutable (the zero sequence). Elaborated with Lean v4.33.1 against Mathlib `0df444a` (§5).

### Design rules
- Every variant is answer-free (a limit exists, a window holds, a ratio tends to 0, a doubling ratio tends to 2) or a negation on the FC #765 model (`erdos_765.variants.second_term` is a `¬ … =O …` statement tagged `research solved`).
- Open questions are `def … : Prop`. Known results are `theorem … := by sorry` with the literature named. A `sorry` here never means "open".
- The defect is `G_k(N) = log(N / r_k(N))` and `λ_k(N) = log G_k(N) / log log N`. For k ≥ 3 and N ≥ 3, 1 ≤ r_k(N) < N, so the logs are honest; Lean's junk values matter only at N ≤ 2 or k ≤ 2 (trap L3) and are removed by eventual quantifiers.
- liminf/limsup are written in ε-form (`∀ ε > 0, ∀ᶠ N, a − ε ≤ λ_k N`). Mathlib's `Filter.liminf` on ℝ returns junk for unbounded sequences; the ε-form is the honest reading. This is a choice a reviewer may want changed (FV-G-020).

### The variants (Lean name → informal meaning → status)

| Lean name | Informal meaning | Status |
|---|---|---|
| `ThetaExists k` | θ_k = lim log G_k / log log N exists | open, every k ≥ 3 |
| `LiminfLamGe k a`, `LimsupLamLe k b`, `LamWindow k a b` | a ≤ liminf λ_k ≤ limsup λ_k ≤ b | shapes |
| `window_three_refereed : LamWindow 3 (1/12) (1/2)` | refereed window for k = 3 (KM + Behrend) | known; `sorry` (KM not in Mathlib) |
| `RaghavanBound`; `window_three_of_raghavan` | window [1/6, 1/2] if Raghavan v3 holds | conditional; `sorry` |
| `limsup_rankin k : LimsupLamLe k (1 / Nat.clog 2 k)` | O'Bryant upper end 1/⌈log₂ k⌉ | known; `sorry` |
| `RatioToZero k`; `Er80Some`; `Er80All` | r_k/r_{k+1} → 0 for some / every k ≥ 3 | open |
| `LiminfRatioZero j`; `WeakRatioUpTo J`; `WeakRatioInfinitelyOften` | some j ∈ [3, J] with liminf r_j/r_{j+1} = 0; infinitely many such j | `weakRatio_4096` known from refereed inputs (derived; `sorry`); J = 512 (BS preprint), J = 64 (Raghavan); infinitely often only from OpenAI Thm 1.1 (paper-only) |
| `RegVarDoubling k`; `RegVarFull k` | r_k(2N)/r_k(N) → 2; r_k(⌊tN⌋)/r_k(N) → t for all t > 0 | open (equivalent, C18) |
| `BadDoubling`, `logDensityPartial`, `natDensityPartial`, `RegVarLogDensity k`, `RegVarNatDensity k` | ε-bad doubling scales have log density 0 / natural density 0 | log-density form derived (V_meaning-logic P4; note 22), unrefereed; natural-density form ⇔ full RV, open |
| `NoPowerLaw k`; `three_noPowerLaw` | r_k ≁ c N^α | k = 3 known (Behrend, Roth); `sorry` (bridge to Mathlib missing) |
| `NoPolylog k`; `three_noPolylog` | r_k ≁ c N/(log N)^A | k = 3 known (KM); `sorry`. For k ≥ 4 it follows from QDT by the FV142BridgeB analysis (not written as a lemma) |
| `NoStretchedExp k θ`; `three_noStretchedExp_outside` | r_3 ≁ a N exp(−c (log N)^θ) for θ < 1/12 or θ > 1/2 | known; `sorry` |
| `ParamClass`, `AsymptoticInClass`, `Erdos142Param k`, `Erdos142ParamNeg k` | #142 inside the class a N exp(−c (log N)^θ (log log N)^b), a > 0, and its negation | open, either way |
| `LadderConstant`, `LadderBoundedFactor`, `LadderRelative` | the precision ladder inside the stretched-exponential family: constant, O(1), o(1) in G_k | open |
| `erdos_142_tautological` (proved) | the FC headline is closed by f := r_k | kernel-checked |
| `paramClass_witness_true`, `paramClass_witness_false` (proved) | N ↦ N is in the class; 0 is asymptotic to no member | kernel-checked |
| `behrendModel_thetaExists`, `lamOf_rpowModel`, `oscillatingModel_not_thetaExists` (proved) | θ = 1/2 for N/exp(√log N); λ ≡ θ for N/exp((log N)^θ), N ≥ 3; no θ for a model alternating 1/2 and 1/3 | kernel-checked |

Not drafted: a "no Hardy-field formula" negation (it needs a Hardy-field library that Mathlib lacks), and a joint (k, N) asymptotic (08a Q7). Both stay as gaps (FV-G-021).

### Mathlib names used, confirmed by `#check` under Mathlib `0df444a`
`rothNumberNat`, `addRothNumber`, `mulRothNumber`, `ThreeAPFree`, `ThreeGPFree`, `Behrend.roth_lower_bound`, `Behrend.roth_lower_bound_explicit`, `rothNumberNat_isLittleO_id`, `roth_3ap_theorem_nat`, `rothNumberNat_add_le`, `addRothNumber_Ico`, `le_addRothNumber_product`, `le_mulRothNumber_product`, `rothNumberNat_le`, `ThreeAPFree.le_rothNumberNat`, `Asymptotics.IsEquivalent`, `Asymptotics.IsEquivalent.refl`, `Asymptotics.isTheta_refl`, `Asymptotics.IsTheta`, `Asymptotics.IsLittleO`, `Asymptotics.IsBigO`, `Asymptotics.isLittleO_iff`, `Asymptotics.isLittleO_irrefl`, `Asymptotics.IsLittleO.congr_left`, `Filter.Tendsto`, `Filter.liminf`, `Filter.limsup`, `Filter.Frequently`, `Nat.clog`, `Nat.floor`, `Nat.log`, `Nat.le_log_of_pow_le`, `Nat.lt_pow_succ_log_self`, `Nat.pow_log_le_self`, `Nat.tendsto_div_const_atTop`, `SimpleGraph.extremalNumber` (used by FC 765), `Set.encard`, `Set.encard_le_encard`, `Set.encard_singleton`, `Set.encard_coe_eq_coe_finsetCard`, `ENat.card`, `Summable.sum_le_tsum`, `summable_nat_add_iff`, `tendsto_sum_nat_add`, `Summable.tendsto_atTop_zero`, `squeeze_zero`, `Real.tendsto_log_atTop`, `tendsto_natCast_atTop_atTop`, `tendsto_rpow_atTop`, `Real.log_sqrt`, `Real.log_rpow`, `Real.log_le_sub_one_of_pos`, `Real.rpow_def_of_pos`, `Real.rpow_neg`, `Real.rpow_two`, `Real.lt_log_iff_exp_lt`, `Real.exp_one_lt_d9`, `pow_le_pow_left₀`, `le_div_iff₀`, `div_le_iff₀`, `lt_div_iff₀`.

### Names I tried that do not exist in Mathlib `0df444a` (unknown identifier)
`Nat.tendsto_log_atTop`, `Nat.pow_le_iff_le_log`, `Asymptotics.IsLittleO.eventuallyEq_zero`, root-level `sum_le_tsum` (the lemma is `Summable.sum_le_tsum`, which now takes a `SummationFilter`), `Finset.filter_card_add_filter_neg_card_eq_card` (use `Finset.card_filter_add_card_filter_not`), `Nat.tendsto_pow_atTop_atTop_of_one_lt` (the root `tendsto_pow_atTop_atTop_of_one_lt` exists). `Set.mem_setOf_eq` is deprecated in favour of `Set.mem_ofPred_eq`, and `push_neg` in favour of `push Not`. No Olivier/Pringsheim lemma exists (grep of the Mathlib source for "olivier", "pringsheim"), so (A4) is proved by hand.

---

## 4. Bridges (task 4)

### 4a. Bridge (a): #3(k) ⇒ `variants.lower`, by dyadic block gluing

**Takeaway.** FC's own `erdos_3` statement (tagged solved) implies `erdos_142.variants.lower` (tagged open) for every k > 1, with no quantitative input from OpenAI. The proof is elementary. In Lean (`FV142A`) everything is kernel-checked except one lemma, the block gluing (A3), which carries the only `sorry`. This settles the ledger disagreement on the dyadic criterion (FV-X-001): #3(k) is **equivalent** to Σ_m r_k(2^m)/2^m < ∞, not merely implied by it.

**Notation.** r = r_k = `maxCard k`, k ≥ 3 fixed; a_m = r(2^m)/2^m.

**Lemma A0 (truncation; kernel-checked: `FV142A.erdos3At_of_statement`).** If ∃ᶠ l, A contains an FC progression of length l, then for each k, A contains one of length exactly k. Proof: take l ≥ max(k, 2); an FC progression {a + n d : n < l} with exactly l ≥ 2 elements has d ≠ 0 (otherwise it is {a}); its first k terms form an FC progression of length k (distinct since d > 0).

**Lemma A1 (monotonicity; kernel-checked).** r(N) ≤ r(M) for N ≤ M.

**Lemma A2 (doubling; kernel-checked: `extremalNumber_two_mul_le`, `maxCard_two_mul_le`).** r(2N) ≤ 2 r(N). Split S ⊆ [1, 2N] at N; shift the upper half down by N; progressions are translation-invariant (done in the OpenAI normalization `HasAP`, where translation is pointwise, then transported by `maxCard = extremalNumber` for k ≥ 2). Hence a_{m+1} ≤ a_m (`dyadic_antitone`).

**Lemma A3 (block gluing; UNPROVED in Lean, informal proof here).** If Σ_m a_m = ∞, there is a k-AP-free A ⊆ ℕ with Σ_{a∈A} 1/a = ∞.
- Construction (the block layout of V_meaning-logic P2). Put L_m = 4^m, Q_0 = 0, P_m = L_m + 2 Q_{m−1}, Q_m = P_m + L_m. Block m is the interval [P_m, Q_m). Let A_m ⊆ [1, L_m] be k-AP-free with |A_m| = r(L_m), and put A = ⋃_{m ≥ 1} (A_m + P_m − 1).
- Blocks are increasing: P_m > Q_{m−1}.
- **No 3-AP crosses blocks.** Let x < y < z with z − y = y − x, all in A, z in block m.
  - If y is in an earlier block, then y ≤ Q_{m−1} − 1, so z = 2y − x < 2y ≤ 2Q_{m−1} − 2 < P_m, contradicting z ≥ P_m.
  - If y is in block m and x in an earlier block, then x = 2y − z ≥ 2P_m − (Q_m − 1) = P_m − L_m + 1 = 2Q_{m−1} + 1 > Q_{m−1}, so x lies in no earlier block, a contradiction.
- **No k-AP (k ≥ 3) crosses blocks.** An FC progression of length k ≥ 3 in ℕ is increasing with d ≥ 1; every three consecutive terms form a 3-AP and so lie in one block; overlapping triples put all terms in one block. Each block is a translate of a k-AP-free set, and translation preserves progressions. So A is k-AP-free.
- **Divergence.** Q_m ≤ 4L_m by induction (Q_m = 2L_m + 2Q_{m−1} ≤ 2L_m + 2L_m). Block m contributes Σ 1/a ≥ |A_m|/Q_m ≥ r(4^m)/(4·4^m) = a_{2m}/4. Since a is non-increasing, Σ_m a_m = Σ_m (a_{2m} + a_{2m+1}) ≤ 2 Σ_m a_{2m}, so Σ_m a_{2m} = ∞ and Σ_{a∈A} 1/a = ∞.
- Lean statement left as `sorry`: `exists_free_not_summable (k) (hk : 3 ≤ k) (h : ¬ Summable (dyadic k)) : ∃ A : Set ℕ, IsAPOfLengthFree A k ∧ ¬ Summable fun a : A ↦ 1 / (a : ℝ)`. Formalizing it needs the union construction, the 3-AP case split and the reciprocal comparison: an estimated 150–250 lines (not attempted; FV-G-001).

**Lemma A4 (Olivier; kernel-checked: `tendsto_nat_mul_of_antitone_summable`).** If a ≥ 0 is non-increasing and summable then m·a_m → 0. With n = ⌊m/2⌋: (m − n)·a_m ≤ Σ_{n≤i<m} a_i ≤ t_n := Σ_{i≥n} a_i, and m ≤ 2(m − n) + 1, so 0 ≤ m a_m ≤ 2 t_{⌊m/2⌋} + a_m → 0.

**Lemma A5 (interpolation; kernel-checked: `isLittleO_of_tendsto_nat_mul_dyadic`).** If m·a_m → 0 then r(N) = o(N/log N). For 2^m ≤ N < 2^{m+1}: r(N) ≤ r(2^{m+1}) = 2^{m+1} a_{m+1} ≤ 2N a_{m+1}, and log N ≤ (m+1) log 2, so r(N)/(N/log N) ≤ 2 log 2 · (m+1) a_{m+1} → 0.

**Assembly (kernel-checked modulo A3: `variants_lower_of_erdos3`).** For k = 2, r_2 ≤ 1 (`extremalNumber_two_le_one`) and 1 = o(N/log N). For k ≥ 3: `erdos_3` ⇒ (A0) #3(k) ⇒ (A3, contrapositive) Σ a_m < ∞ ⇒ (A2, A4) m a_m → 0 ⇒ (A5) `variants.lower`. Exact `#print axioms` output in §5: `sorryAx` appears only in the declarations that depend on A3.

**Converse direction (C7, for completeness).** Σ_m a_m < ∞ ⇒ #3(k): a k-AP-free A has Σ_{a∈A∩[2^m,2^{m+1})} 1/a ≤ r(2^m)/2^m by translation, so Σ 1/a ≤ Σ a_m < ∞. Not formalized (OpenAI's `hasAP_of_not_summable_reciprocal` proves it in their library). The equivalence is a paper proof in this dossier (unreviewed): V_meaning-logic P2, V_critique V30 (per 91), and the proof above, all by the same model family.

**Consequence.** The "$5000 for essentially o(N/log N)" remark on /142 becomes precise: #3(k) is equivalent to Σ r_k(2^m)/2^m < ∞, which is strictly stronger than o(N/log N) (a_m = 1/(m log m) is monotone, o(1/m), and not summable).

### 4b. Bridge (b): OpenAI `QuantitativeDensityBound.logarithmic` at B = 2 ⇒ `variants.lower`

**Takeaway.** `erdos142-opus-computation/lean_drafts/FV142BridgeB.lean` has **no `sorry`**. It proves, with axioms `[propext, Classical.choice, Quot.sound]`:
1. `maxCard_eq_extremalNumber : 2 ≤ k → maxCard k N = OAI.extremalNumber k N` (both inequalities: FC-free ⇔ OpenAI-free for k ≥ 2);
2. `isLittleO_of_logarithmicBound_two : LogarithmicBound k 2 → extremalNumber k =o N/log N`;
3. `logarithmicBound_two_two : LogarithmicBound 2 2` (C = 4, since r_2 ≤ 1 and (log N)² ≤ 4N);
4. `variants_lower_of_logarithmic : (∀ k ≥ 3, LogarithmicBound k 2) → ∀ k > 1, maxCard k =o N/log N`;
5. `logarithmicBound_of_quantitativeDensityBound : QuantitativeDensityBound k → 0 < B → LogarithmicBound k B` (my own proof of the statement of OpenAI's lemma);
6. `variants_lower_of_quantitativeDensityTheorem : QuantitativeDensityTheorem → ∀ k > 1, maxCard k =o N/log N`;
7. the r_1 convention witnesses `maxCard_one`, `extremalNumber_one`, `conventions_disagree_at_one`.

`LogarithmicBound k B` is the conclusion of OpenAI's `logarithmic`, written as a stand-alone proposition. OpenAI's QDT enters only as a hypothesis.

**Informal proof.**
- *Agreement for k ≥ 2.* An FC progression of length k ≥ 2 is a set of exactly k elements {a + n d}, which forces d ≠ 0, hence d > 0 in ℕ: an OpenAI `HasAP` witness. Conversely an OpenAI progression with d > 0 has k distinct terms, so the set of its first k terms is an FC progression of length k. Both extremal functions are maxima over subsets of `Icc 1 N`, so they agree.
- *Analysis.* r_k(N) ≤ C N/(log N)² gives r_k(N)/(N/log N) ≤ C/log N → 0.
- *k = 2.* r_2 ≤ 1 and log N ≤ 2√N give 1 ≤ 4N/(log N)².
- *QDB ⇒ logarithmic.* c(log log N)^{1+η} ≥ B log log N once (log log N)^η ≥ B/c, so exp(−c(log log N)^{1+η}) ≤ (log N)^{−B} eventually; small N are absorbed into the constant via r_k(N) ≤ N.

**Status and limits.**
- Kernel-checked here, conditional on QDT as a hypothesis. The composition with OpenAI's actual proof of QDT is **not** one kernel object (L5, FV-G-002): FC and my drafts use Lean v4.33.1 / Mathlib `0df444a`; OpenAI uses v4.34.1 / Mathlib `d13f23b`. Two routes close it: build OpenAI's library and re-elaborate `FV142BridgeB` there (it imports only Mathlib, so small API drift is the only risk), or port OpenAI's library to FC's toolchain (large). V_openai E8 already flagged that FC links external proofs by URL, so FC itself would need a `formal_proof` link to a version-aligned artefact.
- **Leads, not sources.** Another model's `opus-dossier/lean/Opus142Bridge.lean` proves QDT ⇒ `variants.lower` by a direct route (its `bridge_output.txt` reports clean axioms under the same Lean v4.33.1 and Mathlib build). I did not run it. My file is an independent re-derivation by the same model family against the same Mathlib build: agreement is correlated evidence (FV-G-004). The GPT-6 Astra audit reportedly checked the core equivalence in an unpublished scratch file (V_formal-ai V35).

### 4c. Toolchain gap, the r_1 convention and the formal-conjectures inconsistency

- **Toolchain gap.** FC `d0fda09`: Lean v4.33.1, Mathlib `0df444a`, module system. OpenAI `3344da5`: Lean v4.34.1, Mathlib `d13f23b`. The local v4.35.0 toolchain ships `lake check` and `lake comparator` (Comparator merged into core, V_openai L3), but its exporter must match the compiler that produced the `.olean` files (`lake help check`), so it cannot directly check either project's oleans (§6).
- **r_1 convention.** Kernel-checked here: `maxCard 1 N = N` (FC) and `extremalNumber 1 N = 0` (OpenAI), so `maxCard 1 N ≠ extremalNumber 1 N` for N ≥ 1 (`conventions_disagree_at_one`). FC issue #8176 (open since 2026-11-22) asserts "r_1(N) = 0", contradicting FC's own lemma. Bridges must assume k ≥ 2; `variants.lower` already has `hk : 1 < k`, so neither bridge is affected (FV-X-003).
- **FC inconsistency.** `erdos_3` is `research solved` (linked to OpenAI's proof); `erdos_142.variants.lower` is `research open`. Bridge (a) shows the second follows from the *statement* of the first (one unformalized lemma); bridge (b) shows it follows from OpenAI's QDT (formal, conditional). Whether to raise this upstream is the user's decision (FV-G-022).
- **Issue #8740** (opened 2026-11-30 07:56 UTC; open; 0 comments; its footer says it was prepared with AI assistance). It proposes an [Er80] ratio variant (`∃ k ≥ 3, Tendsto (r k / r (k+1)) atTop (𝓝 0)`, the same shape as `FV142V.Er80Some`), a rename of `variants.lower`, and a status change for `variants.lower` via the other model's bridge. It notes the r_1 convention and that #8176's arity item is fixed. Bridge (a), the route through FC's own `erdos_3` that needs no OpenAI bound, is **not** in it. Two precision issues: it cites the fork-only pin `b33be91` (FV-X-008), and it attributes the (log log N)^{1+η} description to "erdosproblems.com/3, the moderator", while the dossier's recorded fetches of /3 do not contain it; that description is in Bloom's forum post blog:10 (FV-X-007; not re-checkable today because of robots.txt).

---

## 5. Lean environment (task 5)

### Takeaway
A working Lean + Mathlib environment exists on this machine, but **not under the project folder**. I used an existing Mathlib `0df444a` build read-only via `LEAN_PATH` with `lean` v4.33.1, executed no lakefile, and wrote no file outside our folders except an `.olean` in the session scratchpad. All three drafts elaborate; the exact output is below and in `erdos142-opus-computation/lean_drafts/scratch_elab/elab_output.txt`.

### What exists
- `elan` 4.2.4 on PATH (user profile), with toolchains `v4.33.1`, `v4.34.1`, `v4.35.0`, `v4.37.0-rc1`; the default is `v4.35.0`. The `v4.35.0` toolchain also ships `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`, `leanexport` and Lake 5.0.0 with `lake check` and `lake comparator`; the `v4.33.1` and `v4.34.1` toolchains ship `leanchecker` but not those.
- `.lake` folders under the project: `lean/.lake` (project "erdos142-patched", toolchain v4.35.0, manifest `packages: []`) and `neon4-dossier/lean/.lake` (project "neon4-erdos142", v4.35.0, `packages: []`). Both are other models' and contain **no Mathlib**. Not run.
- Outside the project: elan's project list includes a formal-conjectures checkout (path withheld) at the fork-only commit `b33be91`, whose `.lake/packages` hold clean git checkouts of mathlib `0df444a…` (= FC `d0fda09`'s pin) and of batteries `4488d40`, aesop `3448c0b`, Qq `92c15be`, plausible `b7eb330`, proofwidgets `4be2e3d`, importGraph `16f02aa`, LeanSearchClient `5f4d51b`, all with built `.olean` files. The same list names projects called "openai-math-verify" and "erdos-142-frontier-dossier" (other agents' workspaces); I did not inspect or run them.
- No `bwrap` (bubblewrap) on the Windows host, so `lake check` and `lake comparator` cannot start here. WSL (Ubuntu) and Docker Desktop are installed. Another lane recorded that openai/math does not build on Windows (a colon in a path) and moved its builds to WSL (XM delta, commit `ea0e96d`; another model's claim, unverified).

### How I ran it
`LEAN_PATH` = the eight package `.lake/build/lib/lean` directories above (forward-slash paths; no lakefile evaluated), plus a session-scratchpad directory for `FV142BridgeB.olean`. Commands, from `erdos142-opus-computation/lean_drafts/scratch_elab/`:
1. `lean FV142BridgeB.lean -o <scratchpad>/FV142BridgeB.olean`
2. `lean FV142BridgeA.lean`
3. `lean FV142Variants.lean`
4. `leanchecker FV142BridgeB` (v4.33.1 leanchecker; module replay, not `--fresh`)

Each run took about 15–75 s with warm caches; the leanchecker replay took 73 s.

### Exact output (pasted from `elab_output.txt`)

```
Toolchain: Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
SHA-256 of inputs:
84552731c8969515d211772e2b9a22d25494d1fd630bb29cd74a38c6497e0c87 *FV142BridgeB.lean
69c04f85a6fbfd75ca0e23aa57650681979d0916332e2595c33e1be930edd517 *FV142BridgeA.lean
cafeae02a13473ece26330d4c8a360a31a40e69e455da484bc12b3fd002b3440 *FV142Variants.lean

=== 1. lean FV142BridgeB.lean -o <outside>/FV142BridgeB.olean ===
'FV142B.fc_isAPOfLength_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.maxCard_eq_extremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.extremalNumber_two_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.logarithmicBound_two_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.isLittleO_of_logarithmicBound_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.variants_lower_of_logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.logarithmicBound_of_quantitativeDensityBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.variants_lower_of_quantitativeDensityTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.maxCard_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.extremalNumber_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142B.conventions_disagree_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0

=== 2. lean FV142BridgeA.lean (imports FV142BridgeB) ===
FV142BridgeA.lean:174:8: warning: declaration uses `sorry`
'FV142A.erdos3At_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.maxCard_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.extremalNumber_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.dyadic_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.summable_dyadic_of_erdos3At' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'FV142A.tendsto_nat_mul_of_antitone_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.isLittleO_of_tendsto_nat_mul_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142A.variants_lower_of_erdos3' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
exit=0

=== 3. lean FV142Variants.lean (imports FV142BridgeB) ===
FV142Variants.lean:81:8: warning: declaration uses `sorry`
FV142Variants.lean:92:8: warning: declaration uses `sorry`
FV142Variants.lean:97:8: warning: declaration uses `sorry`
FV142Variants.lean:127:8: warning: declaration uses `sorry`
FV142Variants.lean:182:8: warning: declaration uses `sorry`
FV142Variants.lean:187:8: warning: declaration uses `sorry`
FV142Variants.lean:192:8: warning: declaration uses `sorry`
'FV142V.erdos_142_tautological' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.paramClass_witness_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.behrendModel_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.lamOf_rpowModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.oscillatingModel_not_thetaExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'FV142V.window_three_refereed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
exit=0

=== 4. leanchecker FV142BridgeB (v4.33.1 leanchecker, module replay, not --fresh) ===
exit=0
```

The `sorry` warnings are exactly the declared unproved steps: in A, line 174 is the gluing lemma (A3); in V, the seven lines are the known-result theorems (`window_three_refereed`, `window_three_of_raghavan`, `limsup_rankin`, `weakRatio_4096`, `three_noPowerLaw`, `three_noPolylog`, `three_noStretchedExp_outside`).

**Forbidden-token grep** (lines containing the token, comments included; `elab_output.txt` has the full table). B: `sorry` 1, `native_decide` 1, `implemented_by` 1 — all three in the header comment that says they are absent; the elaboration shows no `sorry`. A: `sorry` 3 (two in comments, one use). V: `sorry` 10 (three in comments, seven uses). Zero `admit`, `axiom` declarations, `@[extern`, `unsafe`, `opaque`, `set_option`, `debug.skipKernelTC`, `#exit`, `run_cmd`, `elab`, `macro` in all three files.

**Labels.** All three drafts are **elaborated** (not "not elaborated"). Kernel-checked here: every declaration whose axiom list above lacks `sorryAx`. Not done: `lake check --paranoid`, Comparator, nanoda, lean4lean, con-leche, `leanchecker --fresh`.

**Environment caveats.** (1) The Mathlib oleans were built outside our folders by another workspace; I did not rebuild them. Their git checkouts are clean at the pinned commits, but olean integrity was not otherwise verified (FV-G-004). (2) The other model's bridge ran against the same build, so environment-level errors would be shared. (3) One `leanchecker --help` call crashed reading a core `.olean.private` file that exists on disk (a flaky read, FV-G-011); the module replay itself exited 0.

---

## 6. Kernel-replay plan (task 6)

### Targets
- **R1: OpenAI family 159**: openai/math `3344da5` (Progressions tree `dcf2e25` = `adc7f12`), `lean/`, Lean v4.34.1, Mathlib `d13f23b`, solution module `OAI.Combinatorics.Progressions.Main`, challenge `ErdosReciprocal`; plus two new challenges (QDT and `logarithmic`).
- **R2: our Lean**: `erdos142-opus-computation/lean_drafts/FV142*.lean`.
- **R3: other models' Lean in the repository**: `opus-dossier/lean/*.lean`, `lean/Erdos142Patched.lean`, `neon4-dossier/lean/`. Untrusted code: replay only in a sandbox, only with the user's approval, and read-only.

### The pipeline (00 §(a); D§1) and its cost

| Step | What | R1 cost (reported) | R2 cost | Needs the user's approval? | Done? |
|---|---|---|---|---|---|
| P1 forbidden-token grep | `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `opaque`, `set_option`, `debug.skipKernelTC`, metaprogramming | minutes over 4,774 files (V_openai L14 did it: zero hits) | seconds | no (static read of a fetched text file is fine; a full clone is a download → yes) | R2 yes; R1 by V_openai (static) |
| P2 `#print axioms` | paste exact output; only `propext`, `Classical.choice`, `Quot.sound`; no `_native` | needs a full build: 13,697 jobs, about 14.3 h, 14.3 GiB peak (third-party, V_formal-ai V23) | 15–75 s per file with warm Mathlib | R1: yes (downloads; runs OpenAI's lakefile, which applies 27 patches via `git apply` at configuration time) | R2 yes (§5) |
| P3 `lake check --paranoid` | Lean kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` | v4.35+ only; exporter must match the oleans' compiler, so R1 needs a port to v4.35+ or a `--from-export` NDJSON made by a v4.34-compatible exporter (format compatibility unknown, FV-G-012) | needs Mathlib built for v4.35+ and `bwrap`; minutes to hours | yes: Linux toolchain and Mathlib cache downloads into WSL or Docker; `bwrap` install | no |
| P4 `lake comparator --paranoid` | statement match against a short Mathlib-only challenge; permitted axioms; external kernels | 2,472 s at 14.3 GiB for one challenge after a build (McBurnett, third-party) | short | yes, as P3 | no |
| P5 nanoda (Nat and String extensions on) | second kernel | shipped config has `enable_nanoda: false`; enable via `external_kernels` | short | yes | no |
| P6 lean4checker / `leanchecker` | replay of compiled environment; `--fresh` replays the whole import closure | `--fresh` about 3 h 08 min (erdosproblemaday, weak source) | module replay 73 s (done for B); `--fresh` over Mathlib: hours (not run) | R1 yes; R2 no | R2 module replay only |
| P7 mutation test | plant a false lemma; every checker must reject | small | small | as P3 | no (TamperMustFail.lean by another model is a lead) |

### Recommended order (smallest first)
1. **No approval needed:** keep R2's grep and axiom outputs current whenever the drafts change (done today).
2. **Approval: downloads and a sandbox.** In WSL or Docker: install `bwrap`, a Linux `v4.35.x` toolchain and a matching Mathlib cache. Wrap `FV142Bridge*.lean` and `FV142Variants.lean` in a Lake project with a committed `lake-manifest.json`, then run `lake check --paranoid`. Cost (my estimate, unmeasured): a few GB of disk and under an hour, apart from downloads.
3. **Approval: clone, build untrusted code in the sandbox.** Clone openai/math at `3344da5`; do **not** run `lake update` (V_openai OD11); build from the committed manifest; run `lake env comparator` on `ErdosReciprocal.json` with nanoda enabled. Add two Mathlib-only challenges, with statements copied verbatim from `Model.lean`:
   - `manuscriptQuantitativeDensityTheorem : QuantitativeDensityTheorem` (solution `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`);
   - `logarithmic_two : ∀ k, 3 ≤ k → LogarithmicBound k 2` (proved from QDT plus `logarithmic`).

   Cost: about 14 h and 15 GiB RAM, by the third-party reports.
4. **Approval as 3.** In that environment, add a module that imports `OAI.Combinatorics.Progressions.Model` and proves `variants.lower` from `manuscriptQuantitativeDensityTheorem` with `FV142BridgeB`'s proof. `#print axioms` then gives a single kernel object for "OpenAI's Lean ⇒ an FC-definition copy of `variants.lower`". Transport to FC's own `maxCard` across Mathlib versions stays a meta-level identification (FV-G-002).
5. **Approval: other models' code, sandbox only.** R3 replay, if the user wants the other lanes' Lean certified independently.
6. Prefer a non-OpenAI, non-Claude lane for steps 3–5 (91 SP-03); every check so far comes from correlated model families.

---

## Gaps, holes and blindspots

Each item has a row in `reconciled/FV_gaps.csv` (FV-G-nnn).
- **hole**: the block-gluing lemma (A3) is the one unformalized step of bridge (a) (FV-G-001).
- **gap**: no single kernel object composes `FV142BridgeB` (v4.33.1 / `0df444a`) with OpenAI's proof of QDT (v4.34.1 / `d13f23b`) (FV-G-002).
- **hole**: no `lake check --paranoid`, Comparator, nanoda, lean4lean, con-leche or `--fresh` replay has been run by this team on anything; `bwrap` is absent on the host (FV-G-003).
- **concern**: correlated verification. My elaboration used the same Mathlib build as the other model's bridge run, and both authors are Claude-family models (FV-G-004).
- **issue**: `variants.lower` is misnamed (an upper bound) and comes from the #3 prize remark, not from a #142 question (FV-G-005).
- **gap**: FC 142.lean has no non-vacuous variant (θ_k, windows, ratio, regular variation, negations). Our drafts are statements only and nothing was submitted; #8740 proposes only the ratio variant (FV-G-006).
- **hole**: the FC headline statements (`erdos_142`, `isTheta`, `three`) are closed by the tautological answer and cannot register a negative answer (FV-G-007).
- **gap**: the seven known-result theorems in `FV142Variants.lean` are `sorry`; Kelley–Meka is not in Mathlib, and the bridge `rothNumberNat N = maxCard 3 N` is not written (FV-G-008, FV-G-023).
- **gap**: no Mathlib-only Comparator challenge exists for OpenAI's QDT or `logarithmic`; `logarithmic` is outside the Comparator closure (FV-G-009, FV-G-016).
- **problem**: erdosproblems.com disallows AI crawlers, so the site-text rows (F01, F02) and the #8740 attribution check rest on recorded fetches and caches (FV-G-010).
- **issue**: a flaky `leanchecker` read of a present core olean (FV-G-011).
- **blindspot**: whether NDJSON exports from a v4.34-era exporter are accepted by v4.35 `lake check --from-export` (FV-G-012).
- **issue**: FC `leng_sah_sawhney` is `research solved` on an unrefereed preprint for k ≥ 6, and FC `erdos_3.variants.three` is attributed to an unrefereed preprint (FV-G-013, FV-G-014).
- **issue**: other models' Lean files and #8740 pin the fork-only commit `b33be91` (FV-G-015).
- **hole**: the shipped Comparator configuration trusts one kernel (`enable_nanoda: false`) (FV-G-017).
- **gap**: Raghavan v3 Theorem 1.4 enters only as a hypothesis (`RaghavanBound`); abstracts state a weaker form (FV-G-018).
- **blindspot**: Lean junk values in the variant statements were reviewed by me only (L3) (FV-G-019).
- **gap**: the window variants use ε-forms rather than `Filter.liminf`/`limsup`; equivalence not proved (FV-G-020).
- **gap**: no "no Hardy-field formula" negation and no joint (k, N) variant (FV-G-021).
- **dilemma**: whether to propose bridge (a), the FV variants, or the status change of `variants.lower` upstream; outreach is the user's (FV-G-022).
- **gap**: [Er81] r_k ≪ N/(log N)^C for every C is not stated in FC 142.lean (only in prose on /3); 142.lean's "TODO(firsching): at known upper bounds" has been open since 2025-08-27 (FV-G-024).
- **gap**: FC's own toolchain (v4.33.1) predates `lake check`/`lake comparator` (v4.35), so FC-side certification needs the external comparator or a port (FV-G-025).
- **concern**: the patched statement in `lean/Erdos142Patched.lean` (another model) may be unsatisfiable for grammar reasons (FV-G-026; FV-X-012). **[Correction, Finalize pass 2026-11-30 PT: refuted (SY-G-001; FV-G-026 now refuted): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with 0^0 = 1 and x/0 = 0), so it expresses r_k itself and `erdos_142_patched` holds by `relOne_refl`: the patched statement is vacuous, not too weak (SY-C-001 = E142-C-0644; E142-X-216). This is a derived argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not read), not kernel-checked; the original wording is kept]**
- **blindspot**: OpenAI's library is reported not to build on Windows (another model's claim) (FV-G-027).
- **gap**: the converse half of the dyadic criterion (Σ a_m < ∞ ⇒ #3(k)) is not formalized in FC's vocabulary (FV-G-028).

## Contradictions / disputed points

Each item has a row in `reconciled/FV_conflicts.csv` (FV-X-nnn).
- **FV-X-001, resolved.** Dyadic criterion. V_formal-ai Overclaim 2 says Σ r_k(2^m)/2^m < ∞ is only sufficient for #3(k). Note 10, V_meaning-logic P2/F-15, 91 SP-01 (citing V_critique V30 and 90 C-06) and C7 say it is an equivalence. Settled by the proof in §4a (gluing) plus the converse; the analytic half is kernel-checked and the gluing is a paper proof.
- **FV-X-002, resolved.** Refereed weak-ratio threshold. Note 23 D2 gives j ≤ 2048 from "Bloom–Sisask exposition (ENT) 1/11". C1, note 21 and V_meaning-logic's version trap say the published ENT version has 1/12 (1/11 is in arXiv v1/v2 only). With 1/12: n = ⌈log₂ k⌉ ≥ 13, so k ≥ 4097 and j ≤ 4096. Unrefereed variants: 1/11 → j ≤ 2048 (old arXiv abstract), 1/9 → 512, Raghavan → 64.
- **FV-X-003, source-dependent.** r_1: FC `maxCard_one N = N`; OpenAI `extremalNumber 1 N = 0` (kernel-checked here); issue #8176 asserts 0. A convention clash, not a mathematical one.
- **FV-X-004, open.** FC tags `erdos_3` solved and `variants.lower` open, although the latter follows from the former's statement (bridge (a)) and from OpenAI's QDT (bridge (b)).
- **FV-X-005, equivocation.** Status of #3: FC "research solved"; teorth "open (Lean)"; erdosproblems.com/3 no status but "formalised proof"; erdosproblemaday "closed" (carried from 10 and 14).
- **FV-X-006, resolved.** What OpenAI proves in Lean: QDT and #3, not Theorem 1.1. CONTENTS.md still puts "(Lean)" next to the stronger bound (carried from 14 and V_openai).
- **FV-X-007, open.** Issue #8740 attributes the (log log N)^{1+η} description to "erdosproblems.com/3, the moderator". The dossier's recorded fetches of /3 contain the "formalised proof" link, the PDF's stronger claim and "[Er81] now known for all k ≥ 3"; the log-log description is in Bloom's blog:10. It cannot be re-checked today (robots.txt).
- **FV-X-008, resolved.** Pin provenance: "google-deepmind/formal-conjectures commit b33be91" is fork-only; the relevant files are identical to `d0fda09`.
- **FV-X-009, source-dependent.** FC `leng_sah_sawhney` "research solved" versus the refereed-only standard (C2 style): refereed for k = 5 (MPCPS), preprint for k ≥ 6.
- **FV-X-010, resolved.** FC attributes `erdos_3.variants.three` to Bloom–Sisask 2020 (no journal ref); the statement is true via refereed Kelley–Meka.
- **FV-X-011, moving-target.** V_formal-ai V35 (2026-11-29) says the bridge was "not formalized or submitted". Since then, another model formalized it (bridge_output 2026-11-29 23:53 PT) and #8740 submitted it (2026-11-30 07:56 UTC); this note adds bridge (a).
- **FV-X-012, open.** `lean/Erdos142Patched.lean` calls its grammar-based statement "a faithful formalization". Its ℕ-valued grammar (floor `log2`, truncating division, no exp or real exponents) likely cannot express Behrend-shaped answers to ratio precision 1 + o(1), so the statement could be false for grammar reasons. Needs a human ruling on the answer class. My reading is derived and single-model; I did not prove that √(log N) is inexpressible. **[Correction, Finalize pass 2026-11-30 PT: resolved (SY-G-001; FV-X-012 now resolved): the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with 0^0 = 1 and x/0 = 0), so it expresses r_k itself and `erdos_142_patched` holds by `relOne_refl`: the patched statement is vacuous, not too weak (SY-C-001 = E142-C-0644; E142-X-216). This is a derived argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not read), not kernel-checked; the original wording is kept]**

### Weird, opposite and distorted angles (speculation where tagged)
- **Solved implies open.** FC's solved `erdos_3` already implies its own open `variants.lower` (a "#3 ⇒ #142-variant" arrow inside one repository). The arrow is invisible to FC's tags because value-question bookkeeping and solved/open tags never talk to each other.
- **A grammar can make #142 false.** A formula class meant to block the tautological answer (F35) may also block the true answer. Over-restriction is the mirror image of vacuity. [speculation until someone proves √ is inexpressible in that grammar] **[Correction, Finalize pass 2026-11-30 PT: not this grammar: the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with 0^0 = 1 and x/0 = 0), so it expresses r_k itself and `erdos_142_patched` holds by `relOne_refl`: the patched statement is vacuous, not too weak (SY-C-001 = E142-C-0644; E142-X-216). This is a derived argument (paper proof of this dossier, unreviewed; Mazzanti's 2002 paper not read), not kernel-checked; the original wording is kept]**
- **The ghost commit.** A commit hash under `github.com/google-deepmind/formal-conjectures/commit/…` can display fork-only content. A pin that "resolves" on the upstream URL is not proof that upstream contains it.
- **The convention witness is a theorem about nothing.** `conventions_disagree_at_one` is a kernel-checked fact that two libraries mean different things by "the same" r_1. Kernel certainty about definitional disagreement.
- **Oscillation is formally cheap.** A model sequence squeezed in the window [1/3, 1/2] has no θ (kernel-checked). Nothing known rules out r_3 doing this between 1/12 and 1/2.
- **Lean's log 0 = 0.** Without guards, "θ_k exists" is *true with θ = 0* for k ≤ 1 (r = N gives log(N/r) = 0 and log 0 = 0). Junk values can manufacture positive answers as easily as the answer slot does.

## Leads not followed

- **Formalizing the gluing lemma (A3).** Estimated 150–250 Lean lines; deferred for budget. It is the only `sorry` between FC's `erdos_3` statement and `variants.lower`.
- **Proving the seven known-result theorems in `FV142Variants.lean`.** The Behrend half of the windows and the power-law exclusion are reachable from Mathlib once `rothNumberNat N = maxCard 3 N` is written (translation `addRothNumber_Ico` plus `ThreeAPFree` ⇔ `IsAPOfLengthFree _ 3` on ℕ). The Kelley–Meka halves need KM in Lean (LeanAPAP `int` is still `sorry`).
- **Running anything in WSL or Docker** (`bwrap`, v4.35 Mathlib, OpenAI build): needs downloads and the user's approval (§6).
- **Opening the "openai-math-verify" and "erdos-142-frontier-dossier" workspaces** listed by elan: other agents' material; not inspected, not run.
- **Reading the sundai-erdos-3 conditional proof** of `erdos_3.variants.three` and the plby proofs: out of scope; their builds remain unchecked by this team.
- **Checking the ENT abstract of Bloom–Sisask directly** (msp.org) to re-confirm 1/12: relied on C1, note 21 and V_meaning-logic instead.
- **Re-fetching erdosproblems.com/3** to settle FV-X-007: disallowed for AI crawlers; a human should check the live page and the `/history/3` page.
- **Proving or refuting that the F35 grammar can express √(log N)**: noted as a conflict only. **[Update, Finalize pass 2026-11-30 PT: settled by SY-C-001 (E142-C-0644): the grammar expresses r_k itself, so the patched statement is vacuous.]**
- **Comparing with Astra's unpublished scratch bridge** (V_formal-ai V35): not available to us; the user could ask for it.
