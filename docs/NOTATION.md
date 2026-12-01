# Notation and prose style

**Purpose.** One spine for the papers, the atlas and the registers. It fixes the
symbols and the claim language so a reader can move between files without re-learning
the notation. It is descriptive, not a gate.

## 1. Objects

| Object | Symbol | First-use gloss |
|---|---|---|
| extremal `k`-AP-free subset of `[N]` | `r_k(N)` | largest size of `A ⊆ {1,…,N}` with no nonconstant `k`-term AP |
| bounded-difference extremal function | `f_D(n)` | largest 3-AP-free subset of an `n`-interval with steps `1..D` |
| bounded-difference density | `β_3(D)` | `lim f_D(n)/n` (subadditive) |
| all `k`-AP-free subsets | `I_k(N)` | independence polynomial coefficients are `c_j` |
| cyclic Roth cap | `cap_k(Z_n)` | largest `k`-AP-free subset of `Z_n` |
| defect | `G_k(N)` | `log(N/r_k(N))` |
| first-round SA | `SA_R1` or `F(N)` | the full first lift |
| second-round linear SA | `SA_R2` or `U(N)` | degree-2 linear lift, no PSD |
| order-`d` Lasserre | `SoS_d` | degree-`d` Boolean moment relaxation |
| Heisenberg quotient | `H_m` | finite quotient used in the obstruction rung |

`r_3` and `r₃` are the same object. In LaTeX papers write `$r_3(N)$`; in Markdown
prose write `r₃(N)` or backticked `r_3(N)`, but do not mix the two inside one
paragraph. Same for `β_3` / `β₃`.

## 2. Operators and glyphs

- Prose: `≤`, `≥`, `→`, `≪`, `≫`, `≍`, `∈`, `⊆`, `⌊·⌋`, `⌈·⌉`.
- LaTeX: `\le`, `\ge`, `\to`, `\ll`, `\gg`, `\asymp`, `\in`, `\subseteq`, `\lfloor`,
  `\lceil`. Never `\<=`, `\>=`, `\<`, `\>` (the last two are spacing commands).
- ASCII `<=`, `>=`, `->` are allowed only inside code spans and code blocks.
- Use `Erdős` in prose. Keep `Erdos` only in URLs, file names, BibTeX keys and
  `erdosproblems.com`.
- `#` in prose is `\#` in LaTeX. `%` is `\%`. `$` is `\$` outside math.
- No smart-quote substitution inside code; no Unicode minus in code.

## 3. Claims and labels

- A row that says **first / new / novel / record / extends** must cite prior art
  (OEIS A-number, arXiv id, RZ 2009) or say **priority: unverified**. The novelty
  gate enforces this.
- Prefer **“new as far as we can tell”** to **“world record”** unless a search log is
  cited.
- A finite computation is not an asymptotic. Say **“finite”**, **“for `D ≤ 51`”**,
  or **“at `N = 17`”**; never let a finite range imply a limit.
- A relaxation bound is about the relaxation, not about `r_k(N)`. Name the object.
- Every erratum keeps the old text visible and adds the correction; never delete the
  old claim.

## 4. Fractions, decimals, tables

- Exact values are integers or reduced fractions. Do not decimalise an exact value
  in a table.
- Upper bounds may be given as decimals only if rounded **up** and the exact fraction
  is also present.
- A table caption names its source file and the number of independent
  implementations. A one-implementation row is marked.
- Large integers carry thousands separators in prose tables; code prints raw digits.

## 5. Theorem and register names

- Candidate truths: `T1`–`T5`. Conjectures: `D1`, `D2`, `O-C1`, `Q1`–`Q3`.
- Register ids are stable; never reuse an id. Correction rows use the writer’s own
  prefix and say `Corrects: ID`.
- “Theorem” is reserved for a proof in the paper or a kernel-checked statement;
  “Proposition” and “Lemma” follow the usual strength order; “Observation” is
  descriptive.

## 6. Open-item wording

Use `open`, `handed off`, `fixed`, `refuted`, `accepted`, or `unknown` exactly. An
open item names an owner and a next action. A gap with no owner is a blindspot, not
an open item.
