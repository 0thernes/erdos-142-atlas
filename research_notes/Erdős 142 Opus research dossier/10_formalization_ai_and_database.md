# Scope 10: formalization (Lean / Mathlib / formal-conjectures), the erdosproblems database entry, and AI activity 2023–2026 relevant to Erdős Problem #142 and r_k(N)

Researcher: Claude Opus 5.5, scope-10 agent. Compiled 2026-11-29/30 (UTC).

Method and provenance:
- GitHub data was fetched live with the `gh` API and raw.githubusercontent.com: file contents, full commit diffs for every commit that touched `142.lean`, PR/issue bodies, tags, the teorth YAML/schema/README, and the teorth wiki (read from git objects).
- erdosproblems.com refuses WebFetch with HTTP 403, so its pages were read with Firecrawl: /142, /3, /forum/thread/142, /history/142, /forum/thread/blog:10. Other pages came through the Parallel and Firecrawl tools.
- **I did not compile any Lean code.** Every "the kernel accepted it" statement below is a third-party report unless I say otherwise.
- Licensing: the Lean and YAML excerpts are reproduced from Apache-2.0 repositories (google-deepmind/formal-conjectures, teorth/erdosproblems, leanprover-community/mathlib4, openai/math, plby/lean-proofs, YaelDillies/apap). Everything else (news, blogs, forum posts) is paraphrased. There is one short direct quote, from T. Bloom.
- Epistemic tags:
  - [PROVEN]: checked against a primary file or page, or a rigorous elementary argument given here.
  - [CONSENSUS]: the standard view in the field.
  - [HEURISTIC]: a reasoned expectation.
  - [SPECULATION]: a guess.
  - [UNVERIFIED]: reported but not checked by me.

---

## 1. What exactly is formalized for #142 in google-deepmind/formal-conjectures (and in the sibling files 3.lean, 139.lean and 140.lean)? Tags, sorry'd statements, variants, authorship, dates

### Takeaway

`FormalConjectures/ErdosProblems/142.lean` holds four sorry'd `research open` statements:
1. the asymptotic formula for every k (`~[atTop]`, a "value question");
2. `r_k(N) = o(N/log N)` for k > 1;
3. the order of magnitude (`=Θ`);
4. the asymptotic formula for k = 3.

Every value statement can be closed by a tautological answer (`answer k := r k`), and the maintainers have explicitly declared that out of scope. The file has a troubled history:
- From 2026-10-14 to 2026-11-23 the main theorem was **provably false**: its answer did not depend on k. A Claude-assisted audit flagged this.
- From 2025-08-27 to 2025-11-11 the `lower` variant was **false** for k = 0 and 1.
- Until 2026-09-12 one variant was **trivially provable** (the answer N works).
- The only immutable benchmark snapshot (bench-v1, 2026-05-06) froze the Θ version, which is too weak a relation.

The `[Er80]` question of whether r_k/r_{k+1} → 0 is **not** formalized anywhere.

### Cited Findings

**1a. Current file (HEAD, last commit c55b4a316a on 2026-11-23).** [PROVEN] The file is Apache-2.0, "Copyright 2025 The Formal Conjectures Authors", imports `FormalConjecturesUtil`, opens `Asymptotics Filter`, and uses `namespace Erdos142`. Excerpt:

```lean
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry

@[category research open, AMS 11]
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  sorry

def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry

@[category research open, question value, AMS 11]
theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by
  sorry

-- TODO(firsching): at known upper bounds for small k

def erdos_142.variants.three.answer : ℕ → ℝ := sorry

@[category research open, question value, AMS 11]
theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer
    := by
  sorry
```
Sources: [raw 142.lean](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/142.lean); [GitHub blob](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean).

- [PROVEN] The docstrings spell out the intent. The main theorem asks for f_k with r_k(N)/f_k(N) → 1, isTheta asks for r_k ≍_k f_k, and `three` asks for f with r_3(N)/f(N) → 1. Only the AMS tag 11 (number theory) is attached; there is no AMS 5 (combinatorics) tag. By contrast, 139.lean carries "AMS 5 11". — [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean); [139.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/139.lean)
- [PROVEN] `TODO(firsching): at known upper bounds for small k` has been in the file since the first commit (2025-08-27) and is still unresolved 15 months later. No upper or lower bound for any k appears as a variant in 142.lean; the known upper bounds sit in 3.lean instead. — [first commit diff #555](https://github.com/google-deepmind/formal-conjectures/pull/555)

**1b. The definition of r_k(N) used (FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean).** [PROVEN]
- `Set.IsAPOfLengthWith s l a d` is the conjunction `ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}`, read off the `.card` and `.eq` projections `h.1` and `h.2`.
- `Set.IsAPOfLength s l := ∃ a d, s.IsAPOfLengthWith l a d`.
- Then:
```lean
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

noncomputable def Set.IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

theorem Set.IsAPOfLengthFree.maxCard_zero (N : ℕ) : maxCard 0 N = N
theorem Set.IsAPOfLengthFree.maxCard_one (N : ℕ) : maxCard 1 N = N
```
- "Non-trivial" is encoded by the cardinality clause: a k-AP must have exactly k distinct elements, so d ≠ 0 when k ≥ 2.
- The same file also defines `Finset.maxAPFreeCard` (line 253), a second, generic maximal-AP-free-cardinality notion.

Source: [AP/Basic.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)

- [PROVEN] Consequences:
  - r_0(N) = r_1(N) = N.
  - r_2(N) = 1 for N ≥ 1, because every pair of distinct naturals is a 2-AP (`Nat.isAPOfLength_pair`).
  - The convention is {1,…,N} (`Finset.Icc 1 N`).
  - The commit that added `hk` to `lower` gives the k = 0, 1 behaviour as its reason: maxCard is N there, so asymptotic claims with a fixed right-hand side must exclude those k. The same commit left the `answer(sorry)` statements unrestricted.
  - Sources: [AP/Basic.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean); [commit bf0ea56fab / PR #1187](https://github.com/google-deepmind/formal-conjectures/pull/1187)

**1c. Full statement history of 142.lean, from per-commit diffs via the GitHub API.** [PROVEN] Source: [commit list for 142.lean](https://github.com/google-deepmind/formal-conjectures/commits/main/FormalConjectures/ErdosProblems/142.lean)

- 2025-07-15: issue #379 "Erdős Problem 142" is opened by mo271 (Moritz Firsching). — [issue #379](https://github.com/google-deepmind/formal-conjectures/issues/379)
- **2025-08-27, cd70885ba3, PR #555.** Moritz Firsching creates the file, co-authored by Salvatore Mercuri. It contained:
  - main `erdos_142 (k) : r k =Θ[atTop] (answer(sorry) : ℕ → ℝ)`, so the main question was posed as Θ rather than as an asymptotic formula;
  - `variants.lower (k : ℕ)` with **no `hk`**;
  - `variants.upper (k) : r k =O[atTop] answer(sorry)`;
  - `variants.three : r 3 =Θ answer(sorry)`.

  The file has used `private` since then. — [PR #555](https://github.com/google-deepmind/formal-conjectures/pull/555)
- 2025-10-09, dad14a4a10, PR #903 (Paul Lezeau): removes `private`.
- **2025-11-11, bf0ea56fab, PR #1187 (Mercuri):** adds `(hk : 1 < k)` to `lower`. Before this, `lower` was **false** at k = 0 and k = 1: r = N, and N is not o(N/log N). — [PR #1187](https://github.com/google-deepmind/formal-conjectures/pull/1187)
- 2025-11-27, 7ee1e6599e, PR #1275 (Firsching): docstring spacing fixes. The commit message says they were suggested by a call to Gemini, so AI-assisted edits were already present in 2025. — [PR #1275](https://github.com/google-deepmind/formal-conjectures/pull/1275)
- 2026-07-16, c252a41054, PR #4433 (Yaël Dillies): splits out the Util library.
- **2026-08-13, issue #4922** (KitaKen1, Kenta Kitamura): `variants.upper` admits the trivial linear answer `fun N ↦ N`, via r_k(N) ≤ N with constant 1. The report includes a Lean4Web proof. — [issue #4922](https://github.com/google-deepmind/formal-conjectures/issues/4922)
- **2026-09-11, issue #5628** (tadamcz): `erdos_142` and `three` ask only for Θ, which `2·r k` also satisfies, not for an asymptotic formula. The issue says it was found by a language-model audit of the repository at commit c90271f0fa, that it was not reviewed by a human, and that its title and description were also written by a language model. — [issue #5628](https://github.com/google-deepmind/formal-conjectures/issues/5628)
- **2026-09-12, 7f64240c3d, PR #5810 (Mercuri; opened 2026-09-11 21:20Z, merged 2026-09-12 16:54Z):**
  - main and `three` now use `~[atTop]`;
  - `upper` is replaced by `isTheta` (the order-of-magnitude question, attributed to [Er80] and [Va99]);
  - the reviewer note concedes that, as with every `answer(sorry) : ℕ → ℝ` statement, the tautological answer `r k` still closes these, and that CONTRIBUTING.md puts this out of scope.

  Fixes #5628 and #4922. — [PR #5810](https://github.com/google-deepmind/formal-conjectures/pull/5810)
- 2026-09-18, 6fbb54f24c, PR #4688 (Felix Pernegger): moves the file into the Lean module system.
- 2026-10-14, 84cf7f8adf, PR #7319 (Firsching): adds the `@[question value]` attribute to the three value questions. — [PR #7319](https://github.com/google-deepmind/formal-conjectures/pull/7319)
- **2026-10-14, 2c24ebe7eb, PR #7327 (Firsching):** replaces `answer(sorry)` with a top-level `def erdos_142.answer : ℕ → ℝ := sorry`. Because the def sits outside the theorem's `(k : ℕ)` binder, the answer **no longer depends on k**, and the same happened to `isTheta.answer`. — [PR #7327](https://github.com/google-deepmind/formal-conjectures/pull/7327)
- **2026-11-13, PR #7946 (Bolton Bailey)** fixes other parameterized-answer problems. It cites a Lean Zulip thread titled "Formal Conjecture AI Audits". — [PR #7946](https://github.com/google-deepmind/formal-conjectures/pull/7946)
- **2026-11-13, issue #7977 (Bolton Bailey):** after #7946, Bailey asked Claude for more cases. Claude's table lists `142.lean | erdos_142 | k`: one ℕ→ℝ function would have to be asymptotic to r k for every k, which is false since r 0 N = N while r 2 N = 1. It lists the same problem for `isTheta`, plus nine other files (319, 321, 361, 409×3, 450, 692, 975). — [issue #7977](https://github.com/google-deepmind/formal-conjectures/issues/7977)
- **2026-11-23, c55b4a316a, PR #7990 (Bailey):** `def erdos_142.answer (k : ℕ)` and `def erdos_142.variants.isTheta.answer (k : ℕ)`, so the answers again take k as a parameter. The PR describes this as removing a misformalization pattern found by a recent AI audit. — [PR #7990](https://github.com/google-deepmind/formal-conjectures/pull/7990)

**1d. Benchmark freeze.**
- [PROVEN] Exactly one benchmark tag exists among the repository's 23 tags: `bench-v1-lean4.27.0`, commit 7a41db3d, committed 2026-05-06.
- In that snapshot `erdos_142` is the **Θ version with `answer(sorry)`**, and `lower` has `hk`.
- In May 2026 the file also contained the trivially closable `variants.upper`, which existed from 2025-08-27 to 2026-09-12. That is inferred from the history above: [HEURISTIC], high confidence.
- The README says tags are immutable and that fixes to misformalizations go into the next benchmark version, never into an existing one.
- Sources: [tags API](https://api.github.com/repos/google-deepmind/formal-conjectures/tags); [bench-v1 142.lean](https://github.com/google-deepmind/formal-conjectures/blob/bench-v1-lean4.27.0/FormalConjectures/ErdosProblems/142.lean); [README](https://github.com/google-deepmind/formal-conjectures/blob/main/README.md)

**1e. Repository policies that matter for #142.** [PROVEN]
- AGENTS.md tells contributors to:
  - state the source faithfully;
  - check quantifier order and scope, bounds, hypotheses and all variants;
  - test empty and smallest inputs;
  - declare a value question's unknown as `<theorem>.answer := sorry`.

  It adds that a tautological value is not a mathematical solution. — [AGENTS.md](https://github.com/google-deepmind/formal-conjectures/blob/main/AGENTS.md)
- CONTRIBUTING.md:
  - proofs longer than about 25–50 lines are not included in the repository and must be linked with `@[formal_proof using lean4 at "…"]`;
  - for research problems that link must be a **Palomar** registry entry (palomar-registry.org);
  - the linter can be disabled per declaration with `set_option linter.style.formal_proof_palomar false in`.

  — [CONTRIBUTING.md](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md); [Palomar linter PR #7631](https://github.com/google-deepmind/formal-conjectures/pull/7631)
- README: formal statements can subtly miss the nuance of the original conjecture. The project relies on human review and plans to use AlphaProof periodically to find misformalizations. — [README](https://github.com/google-deepmind/formal-conjectures/blob/main/README.md)

**1f. Sibling files.** [PROVEN]

*3.lean* ([file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean)):
- `erdos_3` is tagged `research solved, question`. Its docstring says the answer is yes and that the proof is by an internal OpenAI model, September 2026.
- It carries a `formal_proof` link to `openai/math` at pinned commit `adc7f124…`, file `lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L38`, with the Palomar linter disabled.
- It defines the same `r := Set.IsAPOfLengthFree.maxCard`.
- Variants, all tagged `research solved`:
  - `kelley_meka`: ∃β, c > 0 with r_3(N) ≪ N·exp(−c (log N)^β). No formal proof is linked.
  - `three`: the Bloom–Sisask divergent-reciprocal case for 3-APs. It carries a **conditional** formal proof link to `wilsonwu-ai/sundai-erdos-3` that *assumes* `erdos_3.variants.kelley_meka`.
  - `green_tao`: r_4 ≪ N (log N)^{−c}. No link.
  - `gowers`: k ≥ 3, r_k ≪ N (log log N)^{−c}. No link.
  - `leng_sah_sawhney`: k ≥ 5, r_k ≪ N·exp(−(log log N)^c). No link.
- The [OAI26] reference names the OpenAI Math Release preprint.
- Commit history:
  - 2025-08-14, PR #556 (mo271): file created.
  - 2026-09-27, PR #6583, by a GitHub account named "AItoBit": variants added.
  - 2026-10-10, PR #6653 (Wilson Wu): conditional proof linked.
  - 2026-10-11, PR #6898 (mo271): marked solved, OpenAI proof linked.
  - 2026-10-29, PR #7631 (Lezeau): Palomar linter.
- Sources: [commit list for 3.lean](https://github.com/google-deepmind/formal-conjectures/commits/main/FormalConjectures/ErdosProblems/3.lean); [PR #6898](https://github.com/google-deepmind/formal-conjectures/pull/6898)

*139.lean* (Szemerédi, r_k(N) = o(N)):
- `erdos_139 (k) (hk : 1 < k) : Tendsto (fun N => r k N / N) atTop (𝓝 0)`, tagged `research solved`.
- Its formal proof link points to `plby/lean-proofs/…/Erdos139.lean#L36` (pinned commit 8822f7dd), with the Palomar linter disabled.
- The link was added 2026-09-18 by liudongdong (Konamiu) in PR #6068, which linked 27 statements at once.
- A comment `TODO(lezeau): add the various known bounds as variants` remains.
- Sources: [139.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/139.lean); [commit list for 139.lean](https://github.com/google-deepmind/formal-conjectures/commits/main/FormalConjectures/ErdosProblems/139.lean)

*140.lean*: **does not exist** (raw fetch returns 404). This agrees with the teorth DB's `formalized: no` for #140 (see §2). — [raw URL (404)](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/140.lean)

*141.lean*: about consecutive primes in arithmetic progression. It shares the AP predicate but is unrelated to r_k. — [141.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/141.lean)

### Inferences

- [PROVEN] **Tautology loophole.** Taking `erdos_142.answer k := fun N => (r k N : ℝ)` makes `erdos_142` follow from reflexivity of `IsEquivalent`. The same trick works for `three`, and for `isTheta` by reflexivity of Θ. The formal file therefore cannot tell "an asymptotic formula" apart from "a definition". Deciding whether a candidate counts as a formula is left to human judgement. The maintainers acknowledge this (PR #5810 reviewer note; AGENTS.md). Cross-link: scope 08a.
- [PROVEN] **The main statement was false from 2026-10-14 to 2026-11-23.** With a k-independent answer f, the k = 0 instance gives N ~ f and the k = 2 instance gives 1 ~ f (for N ≥ 1). Since ~ is an equivalence relation along atTop, that forces N ~ 1, which is false. A refactor introduced the falsity (#7327) and an AI-assisted audit found it (#7977).
- [PROVEN] **`variants.lower` was false from 2025-08-27 to 2025-11-11.** At k = 0, r = N, which is not o(N/log N).
- [PROVEN] **Where `variants.lower` comes from.** The erdosproblems.com/142 text says, in its prize remark, that Erdős elsewhere offered $5000 for *(essentially)* showing r_k(N) = o_k(N/log N), meaning #3. The formalization turned that context sentence into a "variant of #142". The current page does not pose it as a question. — [erdosproblems.com/142](https://www.erdosproblems.com/142)

  Two further problems with it:
  - The name is inverted: "lower" states an **upper** bound.
  - The bound o(N/log N) is *not* actually sufficient for #3. The #3 page itself says something like N/(log N (log log N)²) would suffice. By dyadic summation, #3 needs Σ_j r_k(2^j)/2^j < ∞, and o(1/j) terms need not be summable.
- [PROVEN] **The OpenAI Lean bound implies `variants.lower`, conditionally.** If OpenAI's Lean `QuantitativeDensityTheorem` holds (§3, §4), then for k ≥ 3:

  r_k(N)·log N/N ≤ C·exp(log log N − c (log log N)^{1+η}) → 0.

  For k = 2, r = 1 trivially. So `erdos_142.variants.lower` follows after a short bridge between definitions.

  The bridge: for k ≥ 2 and S ⊆ {1..N}, formal-conjectures' `IsAPOfLengthFree S k` is equivalent to OpenAI's `APFree S k`. A k-element AP set forces d ≠ 0; conversely, d > 0 gives an injective listing of k elements. So `extremalNumber k N = maxCard k N` for k ≥ 2.

  This bridge is written here informally and has **not** been formalized or submitted. As of 2026-11-29, `lower` is still tagged `research open`, it has no `formal_proof` link, and teorth lists #142 `formal_status: unformalized`.
- [HEURISTIC] **#142 is structurally immune to "a Lean proof closes it".** Because it is a `question value` problem, a kernel-checked proof of `erdos_142` is meaningless unless the answer is an accepted closed form, and that requires a human ruling. #3 is a yes/no `question` and could be closed by Comparator plus a kernel check. #142 cannot.
- [PROVEN] **Content missing from 142.lean:**
  - the [Er80] question of whether r_k(n)/r_{k+1}(n) → 0 for some k ≥ 3;
  - any known lower bound (Behrend, Rankin, Elsholtz–Hunter–Proske–Sauermann);
  - any upper bound (the TODO);
  - the order-of-magnitude question for k = 3 on its own;
  - a "subsequence" or liminf/limsup form, prompted by the forum comment in §2.
- [HEURISTIC] `isTheta` for k ≤ 2 is degenerate: r = N or 1, and answer := N or 1 works. The value question "for all k" therefore bundles trivial k with open k.

### Gaps

- I did not open the Lean Zulip "Formal Conjecture AI Audits" thread (it needs a login), nor tadamcz's audit page for #142 (https://tadamcz.com/fc-review-results/c90271f0fa/#/f/ErdosProblems/142). Its "2 misformalizations / 2 equivalent reformulations / trivial proof: bailed out" summary is known only from the issue text.
- I did not check whether #142 is in bench-v1's **scored** problem subset or only in the repository snapshot.
- I did not check whether any AI system was ever credited with "solving" the false versions of erdos_142 or `lower` during their false windows. I found no evidence that anyone did.
- I did not check who or what "AItoBit" is (PR #6583 on 3.lean), for example whether it is a bot or an AI agent.

---

## 2. The teorth/erdosproblems database entry for #142, and the live erdosproblems.com page (status, prize, tags, OEIS, formalized flag, comments)

### Takeaway

The teorth DB records #142 as:
- prize $10000;
- `informal_status: open` (last updated 2025-08-31);
- `formal_status: unformalized` (no formal proof);
- `formalized: yes` (a formal statement exists);
- OEIS A003002–A003005;
- 1 forum post;
- tags additive combinatorics and arithmetic progressions;
- no comments field.

Since 2026-10-06, erdosproblems.com itself no longer shows *any* status. It also froze problem comments and proof claims, because the large majority of submissions had become announcements of AI-generated proofs.

The #142 page itself:
- was last edited 2026-11-27;
- has 1 comment (jleng01, 2026-08-09, asking whether an asymptotic should exist at all), 0 proof claims and 0 expositions.

Bloom has said publicly that #142 is "basically impossible, for man or machine".

### Cited Findings

- [PROVEN] The teorth `data/problems.yaml` entry, verbatim (Apache-2.0):
```yaml
- number: "142"
  prize: "$10000"
  informal_status:
    state: "open"
    last_update: "2025-08-31"
  formal_status:
    state: "unformalized"
  status:
    state: "open"
    last_update: "2025-08-31"
  oeis: ["A003002", "A003003", "A003004", "A003005"]
  formalized:
    state: "yes"
    last_update: "2025-08-31"
  forum:
    posts: 1
  tags: ["additive combinatorics", "arithmetic progressions"]
```
  — [problems.yaml](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)
- [PROVEN] Schema enums:
  - `informal_status.state` ∈ {open, proved, disproved, solved, falsifiable, verifiable, decidable, not provable, not disprovable, independent};
  - `formal_status.state` ∈ {unformalized, Lean};
  - `formalized.state` ∈ {yes, no}.

  So `formal_status` records whether a formal proof exists, and `formalized` records whether a formal statement exists. — [problems.schema.json](https://github.com/teorth/erdosproblems/blob/main/schema/problems.schema.json)
- [PROVEN] The README row for #142 shows status "open" and links to:
  - the formal-conjectures 142.lean;
  - "view" on Mehmet Mars Seven's LLM-attempt tracker (`mehmetmars7.github.io/Erdosproblems-llm-hunter/problem.html?type=erdos&id=142`);
  - the four OEIS sequences;
  - the two tags.

  The repository was last pushed 2026-11-30. — [teorth README](https://github.com/teorth/erdosproblems/blob/main/README.md)
- [PROVEN] Neighbouring entries, for contrast:

  | # | Prize | Status | Formal status | `formalized` | OEIS | Tags | Other |
  |---|---|---|---|---|---|---|---|
  | 3 | $5000 | informal open; **"open (Lean)"** | Lean, 2026-10-16, URL = OpenAI Conclusions.lean#L38 | yes | A003002–5 | includes number theory | 2 forum posts |
  | 139 | $1000 | proved (Lean) | Lean, 2026-08-23 | yes | A003002–5 | additive combinatorics, arithmetic progressions | comment "Szemerédi's theorem" |
  | 140 | $500 | proved (Lean) | Lean, 2026-08-24 | **no** | only A003002 | additive combinatorics, arithmetic progressions | |

  The #3 entry carries a note: it is linked as the formal proof of erdos_3 in formal-conjectures (#6898), but no human reader has digested it yet, so the informal status stays open. — [problems.yaml](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)
- [PROVEN] The live erdosproblems.com/142 page, fetched 2026-11-29/30:
  - prize $10000;
  - the statement as given in the task constraints;
  - sources [Er80,p.92], [Er81,p.4], [Er97c], [Va99,1.27];
  - tags additive combinatorics and arithmetic progressions;
  - remarks: Erdős called it essentially unattackable. The $1000 offer in [Er97c] looks odd next to the $5000 for (essentially) o_k(N/log N) in #3. [Er81] offers $10000. For current upper bounds, the page points to #3. An asymptotic formula is far out of reach even for k = 3. [Er80] and [Va99] ask for the order of magnitude, and [Er80] notes that it is unknown whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3;
  - see also #3 and #139;
  - "Additional thanks to: Zach Hunter";
  - Proof expositions (0), Comments (1), Proof claims (0);
  - last edited 27 November 2026;
  - formalised statement: Yes (link to 142.lean);
  - **no open/solved status shown**.

  — [erdosproblems.com/142](https://www.erdosproblems.com/142)
- [PROVEN] Reactions on the #142 thread:
  - "Looks difficult": TerenceTao, msawhney, RaziqStark, satsun93, Terrez1000, Rafikzeraoulia2025, TFBloom, fefemath, jleng01.
  - "Looks tractable": Chadyyyy1234, RaziqStark, satsun93, umpolungfish. RaziqStark and satsun93 marked both.
  - "Currently working on": 11 users.
  - "Working on formalising": ATheo1, umpolungfish.
  - "Could be formalisable": jbbaehr22, umpolungfish.
  - The only comment is by **jleng01 (20:35, 09 Aug 2026)**. It asks whether there is a good reason to expect an asymptotic at all, rather than one along a subsequence of N. Its counters show 👍1 📝0 🤖0.
  - Posting is suspended.

  — [forum thread 142](https://www.erdosproblems.com/forum/thread/142)
- [PROVEN] **Revision history of /142:**
  - versions dated 2025-10-20, 2026-04-04 (two, at 15:52:47 and 15:53:42) and 2026-11-27 (two, at 15:46:41 and 15:46:56);
  - before 2026-11-27 the page named the best upper bounds: Kelley–Meka for k = 3, Green–Tao for k = 4, Leng–Sah–Sawhney for k ≥ 5;
  - the 2026-11-27 edits replaced that with the pointer "for the current upper bounds … see [3]" and changed "he asks" to "Erdős asked".

  — [history/142](https://www.erdosproblems.com/history/142)
- [PROVEN] **Site-wide changes, 6 October 2026.** Thomas Bloom's post "Changes" was cross-posted on Tao's blog; Tao's note says it was converted from another file format using AI. It announced four changes:
  1. a hiatus on new problem comments and proof claims (general threads and blog posts stay open);
  2. no problem statuses displayed, and no solved count or percentage;
  3. no credit or ownership language for future results;
  4. an emphasis on high-quality expositions.

  Further points:
  - The stated reason is that most public interaction had become announcements of AI-generated proofs, often unexplained and used as priority claims, and that moderating them was not sustainable.
  - Formalizations will be linked if verified on Palomar.
  - Removing statuses is meant to discourage glory-chasing and wrong conclusions from "solved-rate" figures.
  - Site statistics given in the post: launched 28 May 2023 with about 200 problems; a comment feature added in August 2025; now 1221 problems, more than 9000 comments, almost 2000 registered users, and 10,000–25,000 unique visitors a day.

  — [Tao blog / Bloom guest post](https://terrytao.wordpress.com/2026/10/06/changes-to-the-erdos-problems-web-site/); [forum blog:9](https://www.erdosproblems.com/forum/thread/blog:9)
- [PROVEN] **Forum AI rules**, as of the forum's rules text:
  - AI help with ideas or wording is allowed but must be disclosed, and a human must independently verify every mathematical claim;
  - do not post mathematics you do not understand;
  - post an AI-based solution only after understanding and verifying it yourself, or with a sorry-free, bug-free Lean formalization;
  - harder problems have a higher bar, and suspiciously short proofs of hard problems will likely be rejected.

  — [erdosproblems.com/forum](https://www.erdosproblems.com/forum)
- [PROVEN] **Bloom on #142 (17 Jul 2026, Miscellaneous thread).**
  - He judged #142 "basically impossible, for man or machine".
  - He sees no reason to expect such an asymptotic exists at all.
  - He suggests the order of magnitude is probably what Erdős had in mind, and that this is already much harder than #3.
  - He concludes that at least $10,000 will remain forever unclaimed.

  — [TFBloom posts](https://www.erdosproblems.com/forum/user/TFBloom?all_posts=1)
- [PROVEN] The wiki says Erdős's cash prizes are currently administered by Steve Butler. — [teorth wiki: What to do …](https://github.com/teorth/erdosproblems/wiki/What-to-do-when-I-think-I-managed-to-get-AI-to-solve-an-Erd%C5%91s-problem%3F)

### Inferences

- [PROVEN] The pair `formal_status: unformalized` + `formalized: yes` is not a contradiction. The field names are confusing, though, and could mislead an automated reader. The teorth DB is now the main public source still saying "open" for #142, because erdosproblems.com dropped statuses.
- [HEURISTIC] The 2026-11-27 rewording that drops named attributions for "best known upper bounds" is consistent with Bloom's no-credit-language policy. It also avoids saying which bounds are "best known" while OpenAI's k ≥ 4 claim is undigested. This is my reading; the edit has no stated rationale.
- [HEURISTIC] The teorth timestamps for #142 (all 2025-08-31) are stale relative to:
  - the 2026 site changes;
  - Raghavan's 2026 k = 3 upper bound (arXiv:2603.27045, verified real; §4);
  - the OpenAI claim.

  None of these changes #142's open status, but date-sensitive consumers should not read "last_update 2025-08-31" as "checked recently".
- [HEURISTIC] jleng01's comment is the only substantive discussion on the #142 page. It raises a well-posedness issue (no asymptotic may exist, or only along subsequences) that matches Bloom's later remark. Comments are now frozen, so the question will not be answered there. Cross-link: scope 08a.

### Gaps

- I did not read the erdosproblems.com FAQ page itself (only the forum rules and the "Changes" post).
- The semantics of the 🤖 counter on forum posts is unknown; it may be an "AI-generated" flag.
- I did not determine why Zach Hunter is thanked on #142. He co-authored arXiv:2406.12290 (the Behrend improvement), which is plausibly related but unconfirmed.
- I did not check the LLM-hunter page's content for #142, which may render client-side.

---

## 3. Lean and Mathlib: rothNumberNat, addRothNumber, ThreeAPFree, the Behrend file, LeanAPAP (Dillies–Mehta), and Szemerédi/Roth/corners formalizations in 2026

### Takeaway

**Mathlib** has:
- the Roth-number API (`addRothNumber`, `mulRothNumber`, `rothNumberNat` over `range n` = {0,…,n−1}, and `ThreeAPFree`);
- **Behrend's lower bound** with constant 4: N·exp(−4√log N) ≤ rothNumberNat N;
- **qualitative Roth** via triangle removal and the corners theorem (`roth_3ap_theorem_nat`, `rothNumberNat_isLittleO_id`).

It does **not** contain Kelley–Meka, Bloom–Sisask, Szemerédi or Rankin; no code-search hits.

**LeanAPAP**, now `YaelDillies/apap`, still has the **integer Kelley–Meka bound as `sorry`** (latest commit 2026-11-23).

**Szemerédi's theorem (#139)** and the **Kelley–Meka consequence for #140** were formalized by *OpenAI Codex + "GPT-5.6 Sol"* in Boris Alexeev's `plby/lean-proofs` (August 2026).

**OpenAI's library** (§4) formally states and proves r_k(N) ≤ C N exp(−c (log log N)^{1+η}) for all k ≥ 3, with only the Erdős #3 consequence exposed as a Comparator challenge.

### Cited Findings

**Mathlib** (`Mathlib/Combinatorics/Additive/AP/Three/Defs.lean`, `…/AP/Three/Behrend.lean`, `…/Corner/Roth.lean`, `…/Corner/Defs.lean`, master branch, fetched 2026-11-29):

- [PROVEN] `def rothNumberNat : ℕ →o ℕ := ⟨fun n => addRothNumber (range n), …⟩`. The file also has:
  - `rothNumberNat_def`, `rothNumberNat_le (N) : rothNumberNat N ≤ N`, `rothNumberNat_spec`, `ThreeAPFree.le_rothNumberNat`, `rothNumberNat_add_le`, `rothNumberNat_zero`;
  - `addRothNumber_Ico (a b) : addRothNumber (Ico a b) = rothNumberNat (b - a)` (translation invariance);
  - the multiplicative versions `mulRothNumber`, `mulRothNumber_le`, `mulRothNumber_union_le` and others.

  — [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Defs.lean)
- [PROVEN] The `rothNumberNat` docstring still cites, as its upper-bound reference point, Bloom and Sisask's refinement "announced in 2020" giving O(N/(log N)^{1+c}). That is stale: it predates Kelley–Meka (2023) and later work. — [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Defs.lean)
- [PROVEN] Behrend file contents:
  - `threeAPFree_frontier`, `threeAPFree_sphere`, `threeAPFree_image_sphere`;
  - `bound_aux' (n d) : (d^n / (n * d^2) : ℝ) ≤ rothNumberNat ((2*d - 1)^n)`;
  - `roth_lower_bound_explicit (hN : 4096 ≤ N) : (N : ℝ) * exp (-4 * √(log N)) < rothNumberNat N`;
  - **`roth_lower_bound : (N : ℝ) * exp (-4 * √(log N)) ≤ rothNumberNat N`** for all N;
  - `lower_bound_le_one`, which covers N ≤ 4096.

  — [Behrend.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean)
- [PROVEN] Corners and Roth:
  - `cornersTheoremBound (ε) := ⌊(triangleRemovalBound (ε / 9) * 27)⁻¹⌋₊ + 1`. The bound is tower-type because it goes through regularity and removal;
  - `corners_theorem`, `corners_theorem_nat`, `roth_3ap_theorem`;
  - `roth_3ap_theorem_nat (ε) (hε : 0 < ε) (hG : cornersTheoremBound (ε / 3) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n) (hAε : ε * n ≤ #A) : ¬ ThreeAPFree (A : Set ℕ)`;
  - `rothNumberNat_isLittleO_id` (line 189);
  - in Corner/Defs.lean, `IsCorner`, `IsCornerFree` and Freiman-hom transfer lemmas.

  — [Corner/Roth.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/Corner/Roth.lean); [Corner/Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/Corner/Defs.lean)
- [HEURISTIC] GitHub code search found 0 hits for `szemeredi_theorem` and `KelleyMeka` in mathlib4. Code search is incomplete, so "absent from Mathlib" is likely but not certain. — [GitHub code search via gh API](https://github.com/leanprover-community/mathlib4)

**LeanAPAP / apap** (repository `YaelDillies/apap`):
- [PROVEN] Repository facts:
  - description "Formalisation of the Kelley-Meka bound on Roth numbers";
  - created 2023-03-15;
  - last pushed 2026-11-23 (Mathlib bumps; "Use the Marcinkiewicz-Zygmund inequality from add-combi", 2026-11-13);
  - 32 stars;
  - blueprint at yaeldillies.github.io/apap.

  — [apap repo](https://github.com/YaelDillies/apap)
- [PROVEN] `APAP/Integer.lean` (12 lines) is still `sorry`:
```lean
theorem int :
    ∃ c > 0, ∃ C > 0, ∀ ⦃A : Finset ℕ⦄ ⦃N : ℕ⦄, A ⊆ range N → ThreeAPFree (α := ℕ) A →
      #A ≤ N / exp (c * log N ^ (12⁻¹ : ℝ)) := sorry
```
  Notes on this statement:
  - The quantified `C` is unused in the conclusion.
  - The exponent is 1/12, the Kelley–Meka exponent, while the README advertises an integer case with exponent 1/9 (Bloom–Sisask).
  - `APAP/FiniteField.lean` (645 lines) contains no `sorry` token on grep. I did not confirm its final statement or that it builds.
  - The README still calls the project "about 3k lines", which looks stale.
  - The README says the finite-field cap-set bound of Ellenberg–Gijswijt was formalized earlier by Dahmen, Hölzl and Lewis.

  — [Integer.lean](https://github.com/YaelDillies/apap/blob/master/APAP/Integer.lean); [FiniteField.lean](https://github.com/YaelDillies/apap/blob/master/APAP/FiniteField.lean); [README](https://github.com/YaelDillies/apap/blob/master/README.md)

**plby/lean-proofs** (Boris Alexeev; created 2025-11-23; last pushed 2026-11-12):
- [PROVEN] `src/latest/ErdosProblems/Erdos139.lean`:
  - header lists informal author Endre Szemerédi, statement authors "Formal Conjectures authors", and **formal authors "Codex" and "GPT-5.6 Sol"**;
  - copyright "Boris Alexeev"; "Authors: OpenAI Codex";
  - built on Lean and Mathlib v4.33.0;
  - `theorem erdos_139 … := SzemeredisTheorem.szemeredis_theorem k hk`, importing `Wikipedia.SzemeredisTheorem` (147-line top file). A Comparator challenge for it exists at `src/latest/ComparatorChallenges/Wikipedia/SzemeredisTheorem.{lean,json}`.

  — [Erdos139.lean](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos139.lean); [SzemeredisTheorem.lean](https://github.com/plby/lean-proofs/blob/main/src/latest/Wikipedia/SzemeredisTheorem.lean)
- [PROVEN] `Erdos140.lean`:
  - informal authors listed as **"Zachary Kelley"** and Raghu Meka; formal authors Codex and GPT-5.6 Sol;
  - **no "Statement authors" line**;
  - `theorem erdos_140 (C) (hC : 0 < C) : r3 =O[atTop] N/(log N)^C`, assembled from a split "rank-regular two-Bohr supply → ordered Kelley–Meka count" argument under `ErdosProblems/Erdos140/`.

  The first author of Kelley–Meka is **Zander** Kelley, as formal-conjectures' own 3.lean reference "Kelley, Zander and Meka, Raghu" shows. — [Erdos140.lean](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos140.lean); [3.lean references](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean)
- [UNVERIFIED] The repo README says its subprojects build as a whole and that builds may take hours. I did not build them or print their axioms. teorth records #139 as "proved (Lean)" from 2026-08-23 and #140 from 2026-08-24. — [plby README](https://github.com/plby/lean-proofs); [problems.yaml](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml)

**OpenAI library** (details in §4):
- [PROVEN] `lean/OAI/Combinatorics/Progressions/Model.lean` defines `HasAP A k := ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A`, `APFree`, and `extremalNumber k N`, the sup of card over APFree subsets of `Finset.Icc 1 N`. It then states:
```lean
def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
def QuantitativeDensityTheorem : Prop := ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k
def ReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k
```
  — [Model.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Model.lean)
- [PROVEN] `Results/Conclusions.lean` (45 lines, pinned commit adc7f124) proves `theorem manuscript_main_theorems : QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem` via `manuscript_targets_of_uniform_relative_lifting`, and projects `.1` and `.2`. — [Conclusions.lean @adc7f124](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean)
- [PROVEN] Size: by the GitHub contents API, the `Progressions/` directory alone has ≥ 4,213 Lean files. Per subdirectory:

  | Subdirectory | Files |
  |---|---|
  | Dynamics | 339 |
  | Estimates | ≥ 1000 (the API caps listings at 1000) |
  | FixedDensity | 39 |
  | Fourier | 180 |
  | Geometry | 534 |
  | Lattices | 478 |
  | Linear | 420 |
  | Nilpotent | 139 |
  | Polynomial | 407 |
  | Probability | 329 |
  | Results | 6 |
  | Sampling | 340 |

  Main.lean and Model.lean sit at the top level. Third parties report 4,774 files and about 1.12 million lines in the full proof cone. — [contents API](https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/Progressions); [Plectis Atlas family 159](https://wcook04.github.io/plectis-atlas/families/159.html)

### Inferences

- [PROVEN] **Convention table for "r_k(N)" across libraries.**

  | Definition | Range of N | Value at k = 0, 1 | Value at k = 2 | Equal to the others? |
  |---|---|---|---|---|
  | formal-conjectures `maxCard k N` | {1..N} | N | 1 (N ≥ 1) | — |
  | OpenAI `extremalNumber k N` | {1..N} | 0 (`HasAP A 0` holds for every A, and `HasAP A 1` iff A ≠ ∅) | | = `maxCard` for k ≥ 2 |
  | Mathlib `rothNumberNat N` | {0..N−1} | (k = 3 only) | | = `maxCard 3 N` by translation invariance (`addRothNumber_Ico`) |

  Statements and exact-value tables must be ported with care: offsets and degenerate k. Cross-link: scope 05 (OEIS A003002 offsets).
- [PROVEN] **What is formal for r_k(N), 2026-11-29.**

  | Area | Formalized | Status |
  |---|---|---|
  | Lower bounds | k = 3 Behrend with constant 4 | Mathlib |
  | Upper bounds, qualitative | Roth k = 3 | Mathlib |
  | | Szemerédi all k | plby, AI-written, compile not checked by me |
  | Upper bounds, quantitative | r_3 ≪ N/(log N)^C for every C | plby, AI-written |
  | | r_k ≤ C N exp(−c (log log N)^{1+η}) for all k ≥ 3 | OpenAI, AI-written; kernel acceptance only reported by third parties |

  **Not formal:**
  - Kelley–Meka's exp(−c(log N)^{1/12}) (apap `sorry`; formal-conjectures `kelley_meka` has no link);
  - Bloom–Sisask 1/9;
  - Raghavan's 1/6 (arXiv:2603.27045);
  - Green–Tao for k = 4;
  - Leng–Sah–Sawhney;
  - Rankin's k ≥ 4 lower bound (not checked);
  - the Elsholtz–Hunter–Proske–Sauermann Behrend improvement;
  - OpenAI's quasipolynomial headline;
  - anything about asymptotic formulas or r_k/r_{k+1}.
- [HEURISTIC] The most valuable formalization lever for #142 work is an exponential-type upper bound plus the Behrend/Rankin lower bound in Lean, so that "order-of-magnitude" candidates can be stated and tested formally. None of that exists for k ≥ 4 on the lower-bound side.

### Gaps

- I did not verify that plby's Szemerédi or #140 proofs compile, are axiom-clean, or pass their Comparator challenges. I also did not look up which proof route (regularity, ergodic, or other) the Szemerédi formalization uses.
- I did not inspect plby's `r3` definition for #140.
- I did not check Mathlib for Rankin-type k ≥ 4 constructions, or for Salem–Spencer- or Elkin-type refinements.
- Whether apap's finite-field theorem is complete is unconfirmed.
- I did not verify the Dahmen–Hölzl–Lewis cap-set formalization citation beyond apap's README.

---

## 4. AI and Erdős problems 2023–2026, and anything specific to #142 or r_k(N)

### Takeaway

The most important AI development for r_k(N) is **OpenAI's 6 October 2026 release**, family 159, "Quasipolynomial Bounds for Arithmetic Progressions". It is a 198-page machine-written paper dated 23 Sep 2026 that claims r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k}) for every k ≥ 3, and hence Erdős #3.
- Its Lean library formally proves only a **weaker** bound, exp(−c (log log N)^{1+η}), together with #3. That weaker bound is still new past the summability threshold for k ≥ 4.
- Third parties report kernel replays that use only the standard axioms.
- The headline quasipolynomial theorem remains paper-only and human-undigested. Bloom stresses that these are claims, not endorsements.
- **#142 itself is untouched.** It is not in Bloom's list of the 25 Erdős problems affected, it has 0 proof claims, and an AI-assisted attempt in July 2026 (Codex, Claude Opus 5, Fable 5, Grok) returned "honest declines".

The wider 2023–2026 story:
- FunSearch's cap sets (the F₃ⁿ analogue of r_3);
- the GPT-5 "literature rediscovery" episode (Oct 2025);
- Aristotle and GPT-5.x solutions (from #728 onwards);
- DeepMind's AlphaEvolve and Aletheia evaluations;
- Tao's AI-contributions wiki (538 entries, frozen 2026-06-30);
- the Lean "summer of soundness bugs" (2026).

### Cited Findings

**4a. OpenAI family 159.**
- [PROVEN] Repository facts:
  - `openai/math` was created 2026-10-06 and last pushed 2026-11-25.
  - Its README says the manuscripts were produced by an unnamed internal OpenAI model.
  - It holds 730 manuscripts in 375 families, about 42% of top-line results formalized, and some unformalized results may have issues.
  - It says the model was posed about 4,000 problems, using on average about 3 hours of ChatGPT Pro thinking compute per result.
  - Family 159 has an abridged reasoning trace (`reasoning_traces/quasipolynomial-arithmetic-progressions.pdf`).

  — [openai/math README](https://github.com/openai/math)
- [PROVEN] CONTENTS.md, family 159 ("Erdős's reciprocal-sum conjecture and quasipolynomial Szemerédi bounds"): for each fixed k ≥ 3, every subset of {1..N} without a nonconstant k-AP has size ≤ C_k N exp[−c_k (log N)^{ε_k}], with positive constants depending on k. It also claims Erdős's reciprocal-sum conjecture. — [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md)
- [PROVEN] `lean/docs/159.md` says the formalization proves the reciprocal-sum statement, and that the paper's quantitative upper bound lies **outside** the selected statement. The Comparator link is `ComparatorChallenges/ErdosReciprocal.lean`. — [docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md)
- [PROVEN] `ErdosReciprocal.json`:
  - challenge module `ComparatorChallenges.ErdosReciprocal`;
  - solution module `OAI.Combinatorics.Progressions.Main`;
  - theorem `OAI.Erdos3.manuscriptReciprocalProgressionTheorem`;
  - permitted axioms `propext`, `Quot.sound`, `Classical.choice`;
  - **`"enable_nanoda": false`**, meaning no second, independent kernel is used by default.

  — [ErdosReciprocal.json](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.json); [ErdosReciprocal.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.lean)
- [PROVEN] The paper PDF is 1,510,724 bytes. Its SHA-256 begins `481eaf7730dc4d58`, which matches the prefix "481eaf77…" an independent auditor recorded. I could not extract its text: no PDF tooling was available. — [paper.pdf](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf); [erdosproblemaday audit](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed)
- [PROVEN] **Bloom's 8 Oct 2026 post, "Erdős problems in the OpenAI proofs".**
  - The release bears on 25 Erdős problems: 3, 90, 120, 138, 148, 172, 174, 181, 184, 293, 304, 371, 416, 431, 508, 551, 604, 802, 821, 952, 968, 970, 986, 1083, 1150. **#142 is not among them.**
  - 12 of them are on the FrontierMath Erdős list; 21 of 25 are formalized in Lean; the PDFs total 1347 pages.
  - On #3: the PDF claims |A| ≤ exp(−(log N)^{c_k})·N for k ≥ 3, much more than #3 needs. A bound of that shape was already known for k = 3 (Kelley–Meka), and much weaker bounds held for k ≥ 4.
  - The Comparator file states only Erdős's conjecture. The Lean code *appears* to prove the weaker exp(−(log log N)^{1+c_k})·N bound (his paraphrase, which omits the constants).
  - The PDF is 198 pages and draws on density increment, almost-periodicity, Kelley–Meka ideas, Gowers inverse theory and the Leng–Sah–Sawhney inverse results.
  - Disclaimers: he had not looked at the proofs seriously, had not checked that the formalizations compile or match the problems, and the post is not an endorsement. There have been some accusations of plagiarism, and some proofs had appeared online earlier. None of these claims should be seen as closing the problems.

  — [forum blog:10](https://www.erdosproblems.com/forum/thread/blog:10)
- [PROVEN] erdosproblems.com/3 (last edited 16 Oct 2026):
  - links the formalized proof of the original conjecture (OpenAI ComparatorChallenges/ErdosReciprocal.lean);
  - says a companion PDF *claims* |A| ≤ exp(−(log N)^{c_k}) N;
  - notes that Erdős's stronger [Er81] conjecture r_k(N) ≪_C N/(log N)^C for every C is "now known for all k ≥ 3", referring to #140;
  - lists 0 proof claims and 2 comments.

  — [erdosproblems.com/3](https://www.erdosproblems.com/3)
- [PROVEN] **formal-conjectures PR #6898** (mo271; opened 2026-10-07, merged 2026-10-11) marked 29 theorems in 25 files solved, Erdős 3 among them. Its "Checked" list:
  - the formal-conjectures modules build;
  - proof links resolve to theorems at the pinned commit (by source inspection);
  - the OpenAI library contains no `sorry` (by grep);
  - the Comparator configs permit only the three standard axioms (by config inspection).

  The PR claims **no build of OpenAI's library**. Its reviewer notes list routine transports that the linked proofs do not contain for Borsuk, Green 42, Erdős 371/952/1150 and circulant Hadamard. Erdős 3 is not listed, even though formal-conjectures' `∃ᶠ k … IsAPOfLength` form differs syntactically from OpenAI's `∀ k, HasAP`. — [PR #6898](https://github.com/google-deepmind/formal-conjectures/pull/6898)
- [UNVERIFIED] Independent replays, all third-party reports:
  - erdosproblemaday.com, built by Patrick White *with Claude*, 12 Oct 2026, reports:
    - 13,697 jobs built from pinned sources in 14.3 hours;
    - `--trust=0` printing exactly `propext`, `Classical.choice` and `Quot.sound` for the reciprocal theorem, the quantitative bound and their conjunction;
    - statements identical under `pp.all`;
    - a `leanchecker --fresh` pass over the import closure exiting 0 after 3 h 08 min;
    - a source audit finding no sorry, axioms or escape hatches;
    - that "seven tool-equipped machine seats" refereeing the 198 pages found no gap;
    - that Remark D.8 of the paper says the Lean route (lifting with exp(−c(log log N)^{1+η})) is not the paper's route, and none of §§2–10, where the quasipolynomial exponent comes from, is formalized.
  - Plectis Atlas lists:
    - "MathVet": comparator-pass, 8 Oct;
    - "cert-machine": no verdict, 10 Oct;
    - Neal McBurnett: accepted, 10 Oct, 2472 s, 14.3 GiB peak.

  — [erdosproblemaday #3](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed); [Plectis Atlas 159](https://wcook04.github.io/plectis-atlas/families/159.html)
- [PROVEN] OpenAI's `history.md` records corrections across the corpus:
  - three manuscripts withdrawn (Oct 2026) after a sign error in "Algebraicity of Weil classes on split abelian eightfolds";
  - 14 manuscripts revised;
  - an Oct 29 fix to Comparator namespaces for the Hodge result;
  - Nov 23–24 additions ("VP and VNP are different", matrix-multiplication exponent 9/4, an exponential sunflower bound, strongly polynomial LP). These are all [UNVERIFIED] extraordinary claims, listed only to show the scale and error rate of the corpus.

  — [history.md](https://github.com/openai/math/blob/main/history.md)
- [PROVEN] Press and community reaction (paraphrased):
  - Nature news (Castelvecchi, 7 Oct 2026, updated 9 and 12 Oct): more than 700 AI-generated preprints, mathematicians "up in arms".
  - New Scientist (7 Oct 2026): Kevin Buzzard found about 30 number-theory papers, about 7 impressive and 1 Lean-verified.
  - The Verge (9 Oct 2026): it will take years to digest.
  - Scientific American (6 Oct 2026): OpenAI formed an advisory group of mathematicians on 21 Sep 2026; Andrew Sutherland urged treating single-agent claims as unverified until replicated.
  - Gil Kalai (7 Oct 2026): lists the AP result as item 9, under the caveat that even Lean verification may have issues.
  - Proofs and Prompts collected more than 100 reactions.

  — [Nature](https://www.nature.com/articles/d41586-026-03196-8); [New Scientist](https://www.newscientist.com/article/2592421-openai-announces-722-mathematical-discoveries-in-one-go/); [The Verge](https://www.theverge.com/ai-artificial-intelligence/1008726/openai-mathematics-solutions-chaos); [Scientific American](https://www.scientificamerican.com/article/openai-unleashes-hundreds-more-math-results-upon-a-field-already-in-shock); [Kalai](https://gilkalai.wordpress.com/2026/10/07/updates-sharing-ai-progress-on-mathematics-amazing-and-my-lecture-plans); [Proofs and Prompts](https://proofsandprompts.com/2026/10/08/100-reactions-to-100-solutions)
- [PROVEN] A third-party site, erdosproblems.ai (Plasma AI, launched October 2026 as a separate home for AI-results records), states that the OpenAI bound settles no instance of #142:
  - it gives no asymptotic formula and no order of magnitude;
  - it says nothing on r_k/r_{k+1};
  - but it would give r_k(N) = o(N/log N).

  — [erdosproblems.ai E0142](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0142); [Plasma AI](https://www.plasma.ai/research/erdos)

**4b. #142-specific AI activity.**
- [PROVEN] erdosproblemaday "#142: our white whale" (26 Jul 2026):
  - Codex, Claude Opus 5 and Fable 5, run independently and later with Grok, all declined honestly.
  - They surfaced two real recent results.
  - The models also asserted the following, which I have **not** verified [UNVERIFIED]:
    - Fekete's lemma is "provably useless" at the √(log N) scale;
    - there is an "exact formula" for r_k(N) when N is bounded in terms of k, which breaks into mod-2 and mod-6 casework;
    - Szekeres's 1936 conjectured formula was disproved six years later. This last matches standard history ([CONSENSUS]; Salem–Spencer 1942); cross-link scope 01.

  — [erdosproblemaday #142](https://erdosproblemaday.com/day/142-white-whale)
- [PROVEN] **Both cited papers exist (checked on arXiv):**
  - Rushil Raghavan, "Improved Bounds for 3-Progressions", arXiv:2603.27045 (27 Mar 2026; v3 15 May 2026): |A| ≤ exp(−c (log N)^{1/6} (log log N)^{−1}) N, via an iterated Kelley–Meka sifting argument and Bloom–Sisask bootstrapping;
  - Elsholtz, Hunter, Proske and Sauermann, "Improving Behrend's construction…", arXiv:2406.12290 (18 Jun 2024): the first quasipolynomial improvement of Behrend, plus (cp)ⁿ with c > 1/2 in F_pⁿ.

  Cross-links: scopes 02 and 03. — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045); [arXiv:2406.12290](https://arxiv.org/abs/2406.12290)
- [PROVEN] No proof claim on the #142 forum page; it shows 0. — [forum thread 142](https://www.erdosproblems.com/forum/thread/142)

**4c. Timeline of AI and Erdős problems, 2023–2026.**
- [PROVEN] **FunSearch** (Romera-Paredes et al., Nature 625, 468–475; published 14 Dec 2023):
  - a size-512 cap set in F₃⁸, beating the previous 496; only 4 of 140 runs succeeded;
  - cap-set capacity raised to ≥ 2.2202, from Tyrrell's 2.2180.

  This is the F₃ⁿ analogue of r_3. Later work:
  - teorth's optimization-constants page lists **2.2203 by "X-evolve" (2025)**;
  - MathWorld cites Holden (2026) with cap sets of size 1104 in dimension 9 and 5744 in dimension 11, with Codex assistance [UNVERIFIED primary].

  Cross-link: scope 06. — [Nature](https://www.nature.com/articles/s41586-023-06924-6); [DeepMind FunSearch notebook](https://github.com/google-deepmind/funsearch/blob/main/cap_set/cap_set.ipynb); [teorth constant 4a](https://teorth.github.io/optimizationproblems/constants/4a.html); [MathWorld](https://mathworld.wolfram.com/CapSet.html)
- [PROVEN] **The GPT-5 "solved Erdős problems" episode, Oct 17–19, 2025.**
  - Mark Sellke posted that thousands of GPT-5 queries had found solutions to 10 problems listed as open: 223, 339, 494, 515, 621, 822, 883 (part 2), 903, 1043, 1079. He also cited partial progress on 11 more.
  - Kevin Weil (since deleted) and Sébastien Bubeck amplified it as "solved".
  - Bloom replied that this was a dramatic misrepresentation: "open" only meant he personally was unaware of a solving paper, and GPT-5 had found existing references.
  - Hassabis called it embarrassing; Bubeck deleted his post and apologized; LeCun mocked it.
  - The later OpenAI paper, arXiv:2511.16072, describes the work as literature search. It found solutions for the 10, partial progress for 10, corrected a misprint in #1041, and gave a new idea for #848. It reports the database at 685 "open" of 1105 problems as of 31 Oct 2025.

  — [TechCrunch](https://techcrunch.com/2025/10/19/openais-embarrassing-math); [The Decoder](https://the-decoder.com/leading-openai-researcher-announced-a-gpt-5-math-breakthrough-that-never-happened); [GIGAZINE](https://gigazine.net/gsc_news/en/20251020-openai-researcher-announced-gpt-5-math-breakthrough); [MIT Tech Review](https://www.technologyreview.com/2025/12/23/1130393/how-social-media-encourages-the-worst-of-ai-boosterism); [arXiv:2511.16072](https://arxiv.org/abs/2511.16072)
- [PROVEN] **DeepMind:**
  - AlphaEvolve math paper (Georgiev, Gómez-Serrano, Tao, Wagner; arXiv:2511.02864, Nov 2025; published in PNAS 2026-09-30): 67 problems; best-known solutions mostly rediscovered, several improved; combined with Deep Think and AlphaProof.
  - "Semi-Autonomous Mathematics Discovery with Gemini: A Case Study on the Erdős Problems" (arXiv:2601.22401, Jan 2026): 700 "Open" problems screened; 13 addressed, 5 seemingly novel autonomous solutions (after #935 was reclassified as an independent rediscovery) and 8 already in the literature. It concludes "open" often reflected obscurity, not difficulty, and warns of "subconscious plagiarism".
  - Aletheia, built on an advanced Gemini Deep Think (arXiv:2602.10177, Feb 2026).
  - "Advancing Mathematics Research with AI-Driven Formal Proof Search" (arXiv:2605.22763, May 2026; co-authors include formal-conjectures maintainer Moritz Firsching): 9 of 353 open Erdős problems resolved autonomously in Lean, 44 of 492 OEIS conjectures proved.

  — [2511.02864](https://arxiv.org/abs/2511.02864); [PNAS](https://www.pnas.org/doi/10.1073/pnas.2536158123); [2601.22401](https://arxiv.org/abs/2601.22401); [2602.10177](https://arxiv.org/abs/2602.10177); [2605.22763](https://arxiv.org/abs/2605.22763)
- [PROVEN] **Harmonic's Aristotle and OpenAI:**
  - #728 is regarded as the first Erdős problem resolved autonomously by AI: GPT-5.2 Pro plus Aristotle, operated by Kevin Barreto, with an informal write-up by Nat Sothanaphan (arXiv:2601.07421, Jan 2026).
  - OpenAI-model "short proofs" papers: arXiv:2603.29961 (Mar 2026) and arXiv:2604.06609 (Apr 2026), by Alexeev, Putterman, Sawhney, Sellke and Valiant.
  - #90 (unit distances), May 2026: solved by the OpenAI internal model and also by "Claude Mythos", per the wiki.

  — [2601.07421](https://arxiv.org/abs/2601.07421); [2603.29961](https://arxiv.org/abs/2603.29961); [2604.06609](https://arxiv.org/abs/2604.06609); [teorth wiki: Notable cases](https://github.com/teorth/erdosproblems/wiki/Notable-cases-of-AI-contributions-to-Erd%C5%91s-problems)
- [PROVEN] **Tao's AI-contributions wiki** (teorth/erdosproblems wiki):
  - 538 table rows, colour-coded full / partial / incorrect / unverified;
  - categories: AI standalone, alongside literature, building on literature, collaborating with humans; plus literature search, formalization, rewriting, computation;
  - **frozen: "no longer updated; latest data as of Jun 30, 2026"**, so it predates the OpenAI release;
  - 11 disclaimers, including "not a benchmark", "open is provisional", selection bias, misstated problems, obscurity versus difficulty, and the risks of formalization exploits (unproved axioms, misformalized statements);
  - best practices: ask an AI to critique your proof, because current models tend toward sycophancy; Lean-verify and follow the "did you prove it" checklists; have the *statement* formalized by a human or third party, not by the AI that writes the proof; do not rush announcements;
  - external trackers: agentic-erdos.vercel.app (Chojecki), mehmetmars7 LLM-hunter, Neel Somani's page.

  No wiki row mentions #142, #139 or #140. — [AI contributions](https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems); [Disclaimers](https://github.com/teorth/erdosproblems/wiki/Disclaimers-and-caveats); [What to do](https://github.com/teorth/erdosproblems/wiki/What-to-do-when-I-think-I-managed-to-get-AI-to-solve-an-Erd%C5%91s-problem%3F); [AI companies page](https://github.com/teorth/erdosproblems/wiki/How-have-AI-companies-been-invested-in-Erd%C5%91s-problems%3F)
- [PROVEN] **Lean reliability, 2026.** A post on Tao's blog (9 Oct 2026) makes these points:
  - Lean proofs need a kernel check *and* a human statement-fidelity audit, and the Comparator tool helps with the latter.
  - Several Lean soundness bugs were found in July–August 2026, the "Summer of Soundness Bugs". One produced an illicit disproof of the Collatz conjecture and another a short illicit proof of the Kepler conjecture. Security researchers found them using frontier AI, among them Ramana Kumar and OpenAI's Dan Selsam. The bugs were fixed and Mathlib was rechecked.
  - About 25 alternative Lean kernels exist (the "Lean Kernel Arena"). The Nanoda kernel accepted the bad Collatz proof because of its own bug.
  - Con-Leche is a verified kernel whose code and proofs were generated by Claude.
  - No complete public relative-consistency proof of Lean's type theory existed as of October 2026.

  The post is first-person, mentions finding a HOL Light bug in 2003 and the Kepler formalization, which suggests a guest author (possibly Thomas Hales) [UNVERIFIED authorship]. — [Tao blog, 9 Oct 2026](https://terrytao.wordpress.com/2026/10/09/what-mathematicians-should-know-about-the-lean-theorem-proverquestions-of-reliability-and-ai/)
- [PROVEN] Boris Alexeev's Xena blog post "Formalization of Erdős problems" (5 Dec 2025) is listed by the wiki as an external resource. I did not read it. — [wiki external links](https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems)

### Inferences

- [PROVEN, elementary] The OpenAI Lean `QuantitativeDensityTheorem`, if sound, implies three things for every k ≥ 3:
  - (i) Erdős #3, through dyadic summability: Σ_j exp(−c (log(j log 2))^{1+η}) < ∞, since the terms eventually fall below every j^{−M};
  - (ii) r_k(N) ≪_C N/(log N)^C for every C, since exp(−c (log log N)^{1+η}) = (log N)^{−c (log log N)^η}. This explains the "now known for all k ≥ 3" on /3 [HEURISTIC as to Bloom's actual basis];
  - (iii) `erdos_142.variants.lower` (o(N/log N)).

  It does **not** imply anything about the *main* #142 question, the order of magnitude, or r_k/r_{k+1}. Lower bounds are N·exp(−C (log N)^{1/(k−1)})-type, which is Rankin's shape (cross-link scope 04). The upper bound is exp(−(log log N)^{1+η}) formally, or exp(−(log N)^{ε_k}) on paper. Even the exponent of log N is unknown (scope 13).
- [HEURISTIC] The epistemic status of the OpenAI AP work splits in three:
  - a kernel-checked corollary (#3 and the log-log bound), per third-party reports;
  - an unreadable formal object (≥ 4.2k files, a single squashed commit per the audit, machine-generated identifiers);
  - a 198-page headline theorem that no human has publicly verified.

  For #142, the relevant part, the quasipolynomial bound for k ≥ 4, is exactly the unverified one.
- [HEURISTIC] AI has so far contributed to #142's neighbourhood in four ways:
  - bounds (OpenAI);
  - formalization (Codex for #139 and #140; OpenAI for #3);
  - literature retrieval (models surfacing Raghavan and Elsholtz–Hunter–Proske–Sauermann);
  - audits of formal statements (the LLM audits and Claude's table).

  It has contributed nothing toward an asymptotic formula. This matches expert expectation: Bloom; "Looks difficult" from Tao, Sawhney and the forum user jleng01 (inferred name redacted 2026-11-30).

### Gaps

- I could not read the OpenAI paper's text (Theorem 1.1's exact form, whether ε_k is explicit, Remark D.8). I rely on CONTENTS.md, Bloom and the audit sites.
- I did not read the reasoning trace PDF for family 159.
- I did not read the OpenAI blog "Sharing AI progress in mathematics", the advisory-group page, or the Nature article, which is paywalled.
- I did not check AlphaEvolve's 67 problems for integer AP-free sets.
- I did not read the agentic-erdos, LLM-hunter or Somani trackers for #142.
- I did not locate the "plagiarism accusations" Bloom mentions, nor check whether any involve family 159.
- I do not know whether #142 is on the FrontierMath Erdős list.
- The identity of the "unnamed internal OpenAI model", and its relation to "GPT-5.6 Sol" used for #139/#140, is unknown.

---

## 5. Lessons and risks for a multi-model research effort on #142

### Takeaway

Every classical failure mode of AI mathematics is documented *on #142's own formal statement or its immediate neighbours*:
- weakening a relation (Θ for ~);
- trivially satisfiable variants;
- missing hypotheses making a statement false;
- a refactor silently dropping a parameter, so the statement becomes false;
- tautological answers;
- variants invented from a side remark, and misnamed;
- literature rediscovery sold as discovery;
- headline versus formal-scope mismatch;
- hallucinated metadata ("Zachary Kelley");
- AI auditing AI with no human review;
- frozen benchmarks carrying the bugs;
- kernel-soundness incidents;
- stale trackers.

A multi-model team should treat a formal statement as a **claim to be audited**, never as ground truth, and should treat "kernel-checked" as conditional on statement fidelity, the axiom set, and kernel soundness.

### Cited Findings (failure modes with documented instances)

- [PROVEN] **Misformalization taxonomy seen on 142.lean:**
  - Θ in place of ~ (#5628);
  - an `=O` with a free answer, closed by N (#4922);
  - a missing `1 < k` making `lower` false (#1187);
  - a k-independent answer making the main theorem false (#7977, #7990);
  - tautological answers left in place by design (#5810 note).

  — [#5628](https://github.com/google-deepmind/formal-conjectures/issues/5628); [#4922](https://github.com/google-deepmind/formal-conjectures/issues/4922); [#1187](https://github.com/google-deepmind/formal-conjectures/pull/1187); [#7977](https://github.com/google-deepmind/formal-conjectures/issues/7977); [#5810](https://github.com/google-deepmind/formal-conjectures/pull/5810)
- [PROVEN] **AI audits work but are unreviewed.** The language-model audit (#5628) carried a "not reviewed by a human" banner, and Claude's table (#7977) found 11+ real parameter bugs. — same sources.
- [PROVEN] **"Open" does not mean unsolved.** The GPT-5 literature episode, Aletheia's 8 of 13 hits being already in the literature, and the wiki's disclaimers 2 and 5 all show this. — [TechCrunch](https://techcrunch.com/2025/10/19/openais-embarrassing-math); [2601.22401](https://arxiv.org/abs/2601.22401); [Disclaimers](https://github.com/teorth/erdosproblems/wiki/Disclaimers-and-caveats)
- [PROVEN] **Headline versus formal scope.** OpenAI's quasipolynomial headline is outside the Lean statement (docs/159.md; Bloom). — [docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md); [blog:10](https://www.erdosproblems.com/forum/thread/blog:10)
- [PROVEN] **Metadata hallucination in AI-written formal files.** "Zachary Kelley" appears in plby Erdos140.lean. — [Erdos140.lean](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos140.lean)
- [PROVEN] **The statement author is the prover.** plby's #140 has no third-party statement: no formal-conjectures 140.lean exists, and the header has no "Statement authors" line. That is the risk the wiki's best practice warns about. — [Erdos140.lean](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos140.lean); [What to do](https://github.com/teorth/erdosproblems/wiki/What-to-do-when-I-think-I-managed-to-get-AI-to-solve-an-Erd%C5%91s-problem%3F)
- [PROVEN] **Kernel trust.** Soundness bugs were found in 2026; OpenAI's Comparator config disables Nanoda; formal-conjectures marked #3 solved on source inspection, without a build. — [Tao blog 9 Oct](https://terrytao.wordpress.com/2026/10/09/what-mathematicians-should-know-about-the-lean-theorem-proverquestions-of-reliability-and-ai/); [ErdosReciprocal.json](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.json); [PR #6898](https://github.com/google-deepmind/formal-conjectures/pull/6898)
- [PROVEN] **Hype and premature announcement** (the Oct 2025 episode), and the wiki's advice not to rush to announce. — [The Decoder](https://the-decoder.com/leading-openai-researcher-announced-a-gpt-5-math-breakthrough-that-never-happened); [What to do](https://github.com/teorth/erdosproblems/wiki/What-to-do-when-I-think-I-managed-to-get-AI-to-solve-an-Erd%C5%91s-problem%3F)
- [PROVEN] **Staleness:**
  - the wiki froze on 2026-06-30;
  - the Mathlib docstring predates 2023 results;
  - the apap README is outdated;
  - the erdosproblems.ai #142 page cites an "April 2026" last edit, superseded on 2026-11-27.

  — [wiki](https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems); [Defs.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Additive/AP/Three/Defs.lean); [apap README](https://github.com/YaelDillies/apap/blob/master/README.md); [erdosproblems.ai E0142](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0142); [history/142](https://www.erdosproblems.com/history/142)
- [PROVEN] **Ecosystem incentives.**
  - Bloom removed statuses to blunt the "OPEN→SOLVED dopamine" glory-seeking.
  - Immutable benchmark tags preserve old misformalizations.
  - The benchmark maintainer's own organization evaluates agents on open Erdős problems (2605.22763, with Firsching as co-author).

  — [Bloom "Changes"](https://terrytao.wordpress.com/2026/10/06/changes-to-the-erdos-problems-web-site/); [README tags](https://github.com/google-deepmind/formal-conjectures/blob/main/README.md); [2605.22763](https://arxiv.org/abs/2605.22763)

### Inferences (recommended protocol for this project)

1. [HEURISTIC] **Pin and quote.**
   - Always cite formal-conjectures by commit (current: c55b4a316a).
   - Copy the exact Lean statement into team notes; 142.lean changed 7 times semantically in 15 months.
   - Note that bench-v1 differs from HEAD.
2. [HEURISTIC] **Degenerate-input test battery** for any formal r_k claim:
   - k ∈ {0, 1, 2, 3};
   - N ∈ {0, 1, 2};
   - the offset convention ({1..N} versus {0..N−1});
   - whether the answer depends on every quantified parameter;
   - whether a trivial witness (N, r k, 0) closes the statement.
3. [HEURISTIC] **Acceptance criteria for "an asymptotic formula"** should be agreed in advance, before any model claims success. For example: a finite expression in elementary functions of N with explicit constants depending only on k, not defined through r_k, a sup, or a search. The formal `erdos_142` cannot enforce this. Cross-link: scope 08a.
4. [HEURISTIC] **Separate roles.** The statement should be written or approved by a different model or human than the one that writes the proof. Use Comparator with an explicit permitted-axiom list, `#print axioms`, a `leanchecker --fresh` or `--trust=0` replay, and ideally a second kernel. Register results on Palomar. Bloom will only link Palomar-verified formalizations.
5. [HEURISTIC] **Verify every citation at the primary source** (arXiv abs page or journal) before it enters shared notes. Agreement among models is not verification: the "four models, zero cross-talk" convergence on erdosproblemaday was only trustworthy after an arXiv check, which I repeated here. Models share training corpora, so their errors correlate.
6. [HEURISTIC] **Classify outputs** as one of: literature retrieval, AI-assisted, AI-standalone, formal-only. Keep "a formal proof of a *variant*" (such as `lower`) strictly separate from "a solution of #142". The `lower` variant is not a question #142 asks.
7. [HEURISTIC] **Communication channel.** erdosproblems.com problem comments and proof claims are frozen. Any genuine result would go to email or the exposition channel, Palomar, and arXiv. Bloom asks people to write up proofs themselves rather than having an AI generate the PDF.
8. [SPECULATION] Abliterated or "uncensored" models in the ensemble may be more prone to sycophantic or over-confident claims, since refusal training is partly what produces "honest decline" behaviour. I found no evidence either way; their outputs should get the same audit weight as any others.
9. [HEURISTIC] **Low-hanging formal deliverable.** If the team wants a verifiable contribution in this scope: formalize the bridge `extremalNumber = maxCard` for k ≥ 2 and derive `erdos_142.variants.lower` from OpenAI's `QuantitativeDensityTheorem`. Label it honestly as "a variant artefact, conditional on OpenAI's library", not progress on #142.

### Gaps

- I found no published, systematic error-rate study of AI-generated formal statements for additive combinatorics specifically.
- I did not read the autoformalization mistranslation paper arXiv:2610.08144 that a commenter cites on Tao's post.

---

## Gaps, holes and blindspots

- I compiled no Lean code: not OpenAI's (reported 14.3 h and 14.3 GiB), not plby's, not apap's, not formal-conjectures'. Every kernel-acceptance statement is a third-party report.
- I could not read the OpenAI paper's PDF text (no poppler or pypdf available). Theorem 1.1's exact quantifiers, whether ε_k is explicit, and the "Remark D.8" route statement are unverified by me.
- I did not read family 159's reasoning trace (reasoning_traces/quasipolynomial-arithmetic-progressions.pdf).
- I did not check whether the OpenAI library contains `sorry`, `axiom`, `implemented_by`, `extern` or `native_decide`. I rely on PR #6898's grep and the audit sites.
- No evidence of a non-reference-kernel check (Nanoda, Lean4Lean, Con-Leche) for the #3/AP proof. The Comparator config disables Nanoda.
- formal-conjectures' `erdos_3` statement and OpenAI's `ReciprocalProgressionTheorem` differ syntactically (∃ᶠ k with IsAPOfLength, versus ∀ k with HasAP and d > 0). No formal bridging lemma is cited in the link, and PR #6898 does not list Erdős 3 among the statements needing transport.
- `erdos_142.variants.lower` appears provable from OpenAI's library plus a short bridge, but nobody has done it. formal-conjectures still says `research open`, and teorth says `unformalized` for #142.
- Whether any bench tag's *scored subset* includes #142 is unknown. bench-v1 froze the Θ main statement and, per history, the trivially solvable `upper` variant.
- Palomar registry entries for #3, #139 and #140 were not checked (the site is a JS app). formal-conjectures disables the Palomar linter for exactly these links.
- I did not read the Lean Zulip "Formal Conjecture AI Audits" thread (login), nor tadamcz's audit page for #142.
- Unknown: who or what "AItoBit" is (3.lean PR #6583), and who operates "wilsonwu-ai/sundai-erdos-3".
- Unknown: why Zach Hunter is credited on #142, though a likely link is arXiv:2406.12290.
- Unknown: the semantics of the 🤖 counter on forum posts, and whether moderated-out AI proof claims for #142 existed before the freeze (the visible count is 0).
- Unknown: whether Erdős's $10000 for #142 would or could be paid for an AI-produced result. The prizes are administered by Steve Butler.
- Mathlib absence claims (Kelley–Meka, Szemerédi, Rankin) rest on incomplete GitHub code search.
- apap: the finite-field main theorem's statement and build status are unconfirmed.
- plby: the Szemerédi proof route, its axioms, its Comparator status, and the `r3` definition are uninspected.
- Tao's AI wiki is frozen at 2026-06-30, so no curated, human-maintained ledger covers July–November 2026 AI events for AP problems. I fell back on secondary and AI-assisted sites (erdosproblemaday, Plectis Atlas, erdosproblems.ai), whose claims are tagged [UNVERIFIED].
- The authorship of the 9 Oct 2026 Lean-reliability post on Tao's blog is uncertain; it is possibly a guest post.
- I did not verify the AI-generated side claims on erdosproblemaday #142: Fekete's lemma being "provably useless", and an exact formula in the regime where N is bounded by a function of k.
- I did not read the OpenAI blog "Sharing AI progress in mathematics" or the advisory-group announcement.
- The Nature article is paywalled; only its headline and update notes were read.
- Coverage of Chinese or other non-English AI-for-math activity on r_k(N) was not searched. This matters given the "Chinese models" in this project's ensemble.
- I did not search for AI-found exact values of r_3(N), r_4(N) and so on (SAT or LLM search) beyond cap sets; that is scope 05.
- AlphaEvolve's 67-problem list was not checked for AP-free-set problems.
- I did not measure how often the teorth DB is refreshed for #142, nor whether a "formal_status: Lean" entry would be triggered by a variant-only proof.
- Selection bias: this dossier mostly found *positive* AI reports. Failed AI attempts on #142 beyond erdosproblemaday are invisible.

## Contradictions / disputed points

- **teorth `formal_status: unformalized` versus `formalized: yes` for #142.** Not a logical contradiction, since they record a formal proof versus a formal statement, but the naming invites misreading.
- **The status of #3, four ways:**
  - formal-conjectures says `research solved` ("Yes … proved by an internal OpenAI model");
  - teorth says "open (Lean)", because no human has digested it;
  - erdosproblems.com/3 shows no status, links the formal proof, and calls the stronger bound a *claim*;
  - erdosproblemaday declares it "CLOSED … in the literature".

  The same object reads as solved, open, neutral, or closed depending on the venue.
- **OpenAI headline versus OpenAI Lean.** The paper claims exp(−c_k (log N)^{ε_k}); the Lean proves exp(−c (log log N)^{1+η}). Per the audit, the formal route is a different argument from the paper's main one. Bloom's paraphrase writes the Lean bound as exp(−(log log N)^{1+c_k})·N, dropping C and c; that is minor.
- **The "best known upper bounds" on /142** named Kelley–Meka, Green–Tao and Leng–Sah–Sawhney until 2026-11-27. They were then replaced by "see [3]". Meanwhile /3 says r_k ≪ N/(log N)^C is "now known for all k ≥ 3", but no non-AI result gives that for k ≥ 4. This is implicitly an acceptance of the AI Lean bound, or of the claim, without saying which.
- **apap:** the README advertises the integer case with exponent 1/9 (Bloom–Sisask), but the Lean `int` statement uses 1/12 (Kelley–Meka), is `sorry`, and quantifies an unused `C`.
- **Mathlib's rothNumberNat docstring** cites Bloom–Sisask 2020 as the state of the art. The real state of the art is Kelley–Meka 2023, Bloom–Sisask 1/9, and Raghavan 2026 at 1/6 up to a log log factor.
- **erdosproblems.ai** says /142 was last edited 4 Apr 2026, but the page now says 27 Nov 2026. This is staleness, not a real conflict.
- **plby Erdos140.lean** names "Zachary Kelley"; formal-conjectures 3.lean names "Kelley, Zander".
- **PR #6898** says links point to the Comparator-checked theorems and lists the "routine transport" exceptions, but omits Erdős 3, whose statements also need a transport.
- **Release counts:** 722 manuscripts in 372 families at release (Kalai, New Scientist); 730 in 375 now (README); "372 significant proof claims" (Bloom). These are consistent over time but often conflated.
- **Formal-conjectures' r_1(N)** is N (`maxCard_one`), while OpenAI's `extremalNumber 1 N` is 0. Two formalizations of "the same" r_k disagree at k ≤ 1.
- **Forum reactions:** two users marked #142 both "Looks difficult" and "Looks tractable".
- **Prize amount:** Erdős offered $1000 ([Er97c]) and $10000 ([Er81]). The site and teorth use $10000, and the page itself calls the $1000 figure odd.

## Weird, opposite and distorted angles in this scope

- **The $10,000 problem with a one-line "proof".** `def erdos_142.answer k := fun N => r k N` plus `IsEquivalent.refl` closes the formal theorem. The formalization is a placeholder for a judgement no kernel can make ("is this a *formula*?").
- **A formally false Erdős #142.** For 40 days (2026-10-14 to 2026-11-23) the main formal statement was disprovable. An AI prover could have produced a correct, kernel-checked "disproof of Erdős #142" in that window, which would have been both true and meaningless. In 2025, `lower` was false for 2.5 months.
- **The inverted name.** `variants.lower` asserts an upper bound. It also comes from a sentence about #3's prize, not from #142's question: a variant born from a footnote.
- **Mirror images.** #3 is "proved formally, open informally", the opposite of the classical "proved informally, never formalized". #142 is "formalized but unformalized" (`formalized: yes`, `formal_status: unformalized`).
- **A status-less world.** Since 2026-10-06 the canonical site shows no "open" label. #142's openness now lives only in derivative databases. The problem has become a "Schrödinger status" whose label depends on the observer.
- **Unreadable certainty versus readable uncertainty.** For the AP result, the kernel-checked object is about 1.1M lines of machine-named lemmas (e.g. `AllocatedExternalCandidateExponentialFreezingBudget`), with no human-readable development history. The human-readable 198 pages are not verified, and per one forum commenter they are mainly useful for *another AI* to explain to a human (paraphrase).
- **AI auditing AI auditing AI.**
  - A language-model audit and Claude found the #142 bugs.
  - An AI-assisted site ("built … with Claude") refereed OpenAI's paper with "seven tool-equipped machine seats".
  - Plectis Atlas posts "AI-drafted comparisons with no recorded human review".
  - Bloom's own "Changes" post was converted with AI.
  - This dossier is itself written by a Claude model and will be read by other models.

  That is a closed loop with real risk of correlated error and citation laundering.
- **Recursive self-awareness.** Claude-family models (Opus 5, Fable 5) already attempted #142 in July 2026 and honestly declined. The present effort, with Opus 5.5 and Fable 5.2 among the user's ensemble, is partly a re-run of a documented failure, which is useful as a negative-control baseline.
- **The degenerate-k paradox.** In formal-conjectures r_1(N) = N; in OpenAI's library it is 0. "The largest set with no 1-term AP" is either everything or nothing, depending on whether the empty set and singletons count as progressions.
- **An off-by-one universe.** Mathlib counts {0..N−1}, while formal-conjectures and OpenAI count {1..N}. This is harmless for r_3 by translation invariance, but it is the kind of offset that silently corrupts exact-value tables (OEIS) when models port data.
- **Opposite incentives.** AI companies treat Erdős problems as trophies (the wiki's AI-companies page; Allanach in New Scientist), while the site owner hid statuses to stop trophy-hunting. #142, with the largest prize, is the most attractive trophy and, per Bloom, the least claimable.
- **A frozen conversation.** The *only* human comment on #142 asks whether the object (an asymptotic formula) exists at all. It cannot now be answered on-site, because posting is suspended.
- **Benchmark fossils.** The immutable bench-v1 keeps the Θ version (too weak) and the trivially solvable `upper`. Any leaderboard using bench-v1 can award "progress on Erdős 142" for proving r_k(N) = O(N).
- **Lean's "summer of soundness bugs".** For a time Lean could prove Kepler in a few lines and disprove Collatz. A "kernel-checked #142" from that era would mean nothing without a re-check.
- **Name hallucination inside a proof certificate.** "Zachary Kelley" sits in the header of a formal proof of a Kelley–Meka consequence. The mathematics may be machine-checked while the human facts around it are not.
- **Maintainer–evaluator entanglement.** The organization maintaining the statements (formal-conjectures) also publishes agent results on open Erdős problems (2605.22763). OpenAI's results are linked into the same repository within days. The benchmark and its contestants are entangled.

## Leads not followed (and why)

- **Building or replaying the OpenAI library** (14+ hours, 14 GiB RAM): out of budget, and assigned to the computation agents. A replay with `--trust=0` and `#print axioms OAI.Erdos3.manuscript_main_theorems` would settle the "kernel accepted" question first-hand.
- **Formalizing the bridge to `erdos_142.variants.lower`:** not my scope (I write notes only). It is suggested as a small verifiable deliverable for the team.
- **Reading the OpenAI paper and reasoning trace:** no PDF text tooling in this environment, and I did not want to install packages from PyPI unasked.
- **Lean Zulip threads** ("Formal Conjecture AI Audits"): need a login.
- **tadamcz fc-review-results page for #142; Palomar registry entries:** JS-rendered or not attempted within the tool budget.
- **The Persiflage digest, Scott Aaronson's list, Gil Kalai's full post, the Proofs and Prompts reactions:** secondary; they do not concern #142 specifically.
- **The OpenAI blog and advisory-group pages; the full Nature article:** not reached (budget, paywall).
- **erdosproblems.com/139 and /140 pages, and the "AI Contributions 1/2/3" forum threads (632 + ~83 posts):** time budget. They may contain AI claims about r_3 or r_k.
- **The agentic-erdos, LLM-hunter and Neel Somani trackers for #142:** time budget, and likely client-side rendering.
- **Boris Alexeev's Xena blog post (Dec 2025) on formalizing Erdős problems:** time budget.
- **arXiv:2610.08144 (autoformalization mistranslations):** time budget. Relevant to lesson 4.
- **The X-evolve 2025 cap-set capacity paper and Holden 2026 cap sets:** belong to scope 06; flagged only.
- **AlphaProof's actual use for misformalization detection in formal-conjectures** (promised in the README): no evidence found, and not searched further.
