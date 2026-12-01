# Notation and prose style

This guide defines the prose, glyph and claim-language conventions used in the atlas. P1 and P3 include the same source for the mathematical symbols and their definitions. [Canonical symbol table](../papers/suite/common/notation.md)

## 1. Objects

Distinguish the unrestricted interval maximum, the fixed-cutoff maximum, the limiting fixed-cutoff density and the least size of an inclusion-maximal set. Each optimizes a different quantity. When a relaxation appears, identify both its level and its constraints. The symbol table distinguishes the first linear relaxation from its positive-semidefinite lift and from the logarithmic defect.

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

- Print an exact integer or reduced fraction. An accompanying decimal approximation to an exact value may be rounded to nearest.
- For a bound or interval, include the exact fraction and round the lower endpoint down and the upper endpoint up to the displayed precision. This preserves containment.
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

The finding register accepts five statuses: `open`, `fixed`, `accepted`, `refuted` and `unknown`. Record a handoff in the next-action field and retain the status supported by the evidence. [Register schema](../AGENTS.md)
