# Lane E audit: registers and syntheses, 1 December 2026

Erdős #142 remains open. Nothing in this lane improves a bound on $r_k(N)$; it checks what the atlas says about bounds and keeps the registers current.

**Scope.** The top-level registers (`FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv`, `CLAIMS.md`) and syntheses (`ATLAS.md`, `HYPOTHESES.md`, `PROGRAMS.md`, `MYTHS.md`, `SOURCES.md`, `MEGA_REPORT.md`, `INDEX.md`, `ROADMAP.md` and the rest of the top-level list), the dated evidence files (`ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`), `seats/` (append-only errata) and the dossier registers under `research_notes/` (append-only). Findings: [AUDIT_20261201_laneE.tsv](AUDIT_20261201_laneE.tsv), ids LE01–LE14, same header as `FINDINGS.tsv`.

## 1. New literature registered

Both preprints were read in full on 2026-12-01 through alphaXiv. Direct HTTPS to arxiv.org was refused by the build proxy, and Firecrawl had no credits; both failures are logged as nulls in the dossier's register 96.

**Elsholtz and Roth, arXiv:2611.40206v1** (submitted 30 November 2026). A tower of non-mid-point reducible sets $T_d\subseteq[0,1)^d$ has $(\operatorname{vol}T_d)^{1/d}\to r_\infty$ with $0.55499308\le r_\infty\le0.55499309$ (Thm 1.1(a)). Consequences:

| Row | Statement | Label |
|---|---|---|
| ERB02 | $r_3(N)\ge N\cdot2^{-(C+o(1))\sqrt{\log_2N}}$, $C=2\sqrt{\log_2 r_\infty^{-2}}<2.60685$ (Thm 1.2) | reported |
| ERB01 | the same in natural logarithms: $r_3(N)\ge N\exp(-(C'+o(1))\sqrt{\ln N})$, $C'=C\sqrt{\ln 2}<2.17035$ | reported |
| ERB03 | progression-free subsets of $(\mathbb Z/m\mathbb Z)^n$ of size $(cm)^{n-O(\log n)}$, $c=0.554993$; previously $\sqrt{7/24}\approx0.540062$ | reported |
| ERB04 | dimensions 2, 3, 4 give $C<2.65675,\ 2.62894,\ 2.62468$, i.e. $C'<2.21189,\ 2.18874,\ 2.18519$ | reported |

From the enclosure of $r_\infty$ the checker computes $2.60684988\le C_\infty\le2.60684992$ and $2.17034489\le C'_\infty\le2.17034492$, consistent with the printed bounds. The relation $C=2\sqrt{2\log_2(1/c)}$ also reproduces the EHPS value: $c=\sqrt{7/24}$ gives $2\sqrt{\log_2(24/7)}=2.666539$. Even the two-dimensional set (area $\approx0.294313>7/24$) gives $C'<2.21189$, below 555tery's $2.219010$.

**Tianchi Yang, arXiv:2611.39808v1** (submitted 29 November 2026), Thm 5.2, presented as an outlined application: for each fixed $k\ge3$, $a_k(n)=2^{(1+o(1))r_k(n)}$ as $n\to\infty$ through a set of logarithmic density one chosen independently of $k$. Registered as YAB01 (reported) and as evidence for HYPOTHESES E1.

**Supersession, not deletion.** B008, B009 (EHPS) and B050 (555tery) are kept; their `shape` cell now says "superseded as best by ERB01/ERB02". B050 remains the best *kernel-checked* constant. The Elsholtz–Roth paper does not cite 555tery (full-text search; conflict E142-X-570, gap E142-G-1767).

## 2. The checker

`docs/research/laneE_consistency.py` is read-only and always exits 0. Run `python -B docs/research/laneE_consistency.py [--json out.json] [--quick]`. It takes under a second. Families: **K** decimals within $2\cdot10^{-3}$ of a registered constant must be its rounding, truncation or ceiling at the printed precision; **B** base-2 coefficients in natural-log exponents and conversely; **S** stale frontier text (live 1/9; EHPS or 555tery called best/current without Elsholtz–Roth); **L** label and class vocabulary, `proof-checked` without a Lean or kernel reference; **I** duplicate and cross-register identifiers; **E** $r_k(N)$ by exhaustive branch and bound ($r_3$ to 40, $r_4$ to 30, $r_5$ to 26, $r_6$ to 24) against `lab/out/results.json` and every `r_k(N) = v` in the scanned files; **D** $\beta_3(D)$ for $D\le5$ by Karp's maximum mean cycle on the window graph, against the AGENTS ladder and `lab/out/beta3.csv`; **C** register sizes quoted in prose.

Counts with the final version of the checker:

| Tree | mismatch | stale | notes |
|---|---:|---:|---:|
| a1ba9af (before this lane) | 1 (B) | 1 (S: MYTHS M15) | 23 (6 S in dated findings, 7 E, 1 I, 9 C) |
| after this lane, rebased on ca28920 | 0 | 0 | 13 (2 S, 7 E, 1 I, 3 C) |

The earlier development versions of the checker produced 127 constant mismatches and 117 exact-value mismatches; all were checker bugs (a constant matched against the wrong neighbour; a branch-and-bound pruning bound that used $r(n)$ before it was known), fixed before any repository text was changed. The remaining notes are deliberate: the seven $r_3(100)=30$ hits quote an external error on the same line that corrects it; two stale hits are dated findings (MC17, GA23) whose "best" refers to their own searches or conventions; the C notes are dated snapshots; the I note is LE11. No $r_k(N)$ or $\beta_3(D)$ value checked disagrees with the repository (LE14).

## 3. What changed

- `scripts/gen_tables.py` (data only) → `BOUND_ZOO.csv` +ERB01–ERB04, YAB01; B008, B009, B050 marked superseded as best; `FINDINGS.tsv` B07, M18, GR43, GR47 gain dated updates. Regenerated: `CLAIMS.md`, `lab/out/dedupe.json`, `data/MANIFEST.sha256`, `LEAN_WILLS.md`, both top-level manifests; lint baseline for `CLAIMS.md` 194→198 ASCII operators (the generated rows' `>=`, `->`).
- Syntheses: ATLAS (§1.2, §5.1, §5.2 table and text, P12, signposts, sources, §16; Bloom–Sisask status, GR187), HYPOTHESES (T1, O-C1 and its falsifier, E1, the decision table), PROGRAMS P12 and P14, MYTHS M15, SOURCES S57–S58 and the velocity note, MEGA_REPORT, INDEX, ROADMAP.
- Dated evidence (`ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`): a dated "Current status / errata" block at the top; the bodies are untouched.
- `seats/astra-constant-replay.md`: an appended, attributed status note.
- Dossier: 93 +E142-C-1720..1722, 94 +E142-G-1765..1767, 95 +E142-X-570, 96 addendum LE-N-001..003, Markdown twins and the dossier manifest updated; no row changed or removed.

Tests: `python -B scripts/gen_tables.py` is deterministic and `python -B -m unittest discover -s lab/tests` passes (137 tests) before and after; `scripts/lint_math_prose.py --check` and `evals/citation_integrity.py --offline` pass.

## 4. Open items

LE04 (replay the Elsholtz–Roth computations), LE11 (FINDINGS C01–C08 versus `seats/CONFLICTS.tsv` C01–C08), LE13 (AGENTS.md frontier, below), GR187 for the white-paper drafts.

## 5. CHANGELOG lines (for the coordinator)

```
## December 1, 2026 · Lower-bound frontier and register audit

- Registered the Elsholtz–Roth preprint (arXiv:2611.40206v1, reported): r_3(N) ≥ N·2^{−(C+o(1))√log₂N} with C < 2.60685, i.e. C√ln 2 < 2.17035 in natural logarithms, and (Z/mZ)^n constant 0.554993 (BOUND_ZOO ERB01–ERB04). EHPS (B008, B009) and 555tery (B050) are kept and marked superseded as best; 555tery remains the best kernel-checked constant.
- Registered Yang's outlined counting theorem (arXiv:2611.39808v1, reported): a_k(n) = 2^{(1+o(1)) r_k(n)} along a set of logarithmic density one (YAB01).
- Brought ATLAS, HYPOTHESES, PROGRAMS, MYTHS, SOURCES, MEGA_REPORT, INDEX and ROADMAP up to date; dated reports gained errata headers only.
- Added a read-only consistency checker for constants, logarithm bases, stale frontier text, labels, identifiers, exact values and the β ladder (docs/research/laneE_consistency.py).
```

## 6. Recommended AGENTS.md / README frontier text

Replace the "Lower bound (r)" bullet of the AGENTS.md frontier with:

> - **Lower bound (r).** Elsholtz–Roth (arXiv:2611.40206v1, 30 Nov 2026; `reported`, unrefereed, not replayed) give `r_3(N) ≥ N·2^{−(C+o(1))√log₂ N}` with `C < 2.60685`, i.e. `r_3(N) ≥ N exp(−(C'+o(1))√ln N)` with `C' = C√ln 2 < 2.17035`. The best kernel-checked constant is 555tery's `2√ln(250/73) ≈ 2.219010` (locally replayed). EHPS gave `2√ln(24/7) ≈ 2.220039` (base 2: `2√log₂(24/7) ≈ 2.6665`). The exponent 1/2 is unchanged. [Registers: BOUND_ZOO ERB01–ERB04, B050, B008]

and add after the bounded-difference bullets:

> - **Counting.** Yang (arXiv:2611.39808v1; `reported`, outlined): the number of k-AP-free subsets of [n] is `2^{(1+o(1)) r_k(n)}` along a set of n of logarithmic density one (YAB01).

Keep everything else; in particular "#142 is open". For README, the same two sentences fit the frontier list; always print the logarithm base next to a constant (natural `2.17035`, base 2 `2.60685`).
