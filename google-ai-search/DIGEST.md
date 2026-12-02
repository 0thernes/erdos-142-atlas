# DIGEST — Google AI Search Ideas (one page)

**What it is.** A 59-block Google AI research session on Erdős #142 (368,978 chars, 30 URLs), supplied by the owner. It spans the statement, Behrend/KM, the Lean loophole, higher-order obstructions, Hardy fields, the integer-dimension ripple (refuted: GR97/98), mixed-radix grids, slice rank, reverse mathematics, statistical mechanics, ultraproducts, tropical geometry, optimal transport, topos/HoTT/ZFC, small-N computations, and 25 unorthodox variants.

**What it is worth.** Three things: (1) a correct map of the *formalization* problem; (2) three live leads — the variational-constant measure optimization, the digit-weight construction search (not EHPS's mechanism), and the Lasserre+window+shell hybrid; the ripple is refuted (GR97/98); (3) a cautionary list of stale numbers that the fidelity audit now blocks.

**What it gets wrong (keep as cautions).**
- `r_3(100)=30` → true value **27**.
- "Nobody knows `r_3(150)`" → true value **35** (OEIS to 211; Opus solver to 152).
- k=4 lower exponent 1/3 → the staircase is **1/2** for k=4.
- 1/12 as current → superseded by 1/9 (2023) and **1/6** up to log-log (Raghavan 2026).
- "Order of magnitude unknown" → only the *fine* log-power is open.
- ZFC independence / Gödelian uncomputability → speculation, no evidence.

**What it adds to the atlas.**
- `ATLAS.md` §2.5: the Fekete obstruction and the opposite regime (N bounded by k).
- `HYPOTHESES.md` Q2/Q3.
- The recovered findings run from GA01 through GA21. The first eleven came from the original OpenCode write, whose receipt reported eleven appended rows. GA12 through GA18 came from the JSON export at dc02c5f. GA19 through GA21 came from the later write whose receipt reported 390 rows after appending three. At 2cfc42c both the committed table and the paper still contained 387 findings. The source table preserves all eight original fields. [Original rows](FINDINGS.tsv) · [Historical export](https://github.com/0thernes/erdos-142-atlas/blob/dc02c5f/white-paper/ERDOS_142_ATLAS.json)
- A later MCode review independently reconstructed ten findings under overlapping identifiers. The canonical register uses MCGA01–MCGA10 for that wording. Its original GA01–GA10 labels correspond in order to those aliases. MC15 records the later absence from the register; the recovered write receipt establishes their earlier creation. To meet the canonical classification vocabulary, GA11 is a blindspot and GA12 is a problem. Their original class fields were “speculation” and “derived” respectively; both original evidence labels remain in place. [Canonical register](../FINDINGS.tsv)
- This folder: `INDEX.md` (59 blocks), `URLS.tsv`, `MARKERS.tsv` (367 idea lines), `FIDELITY.md` (26 claims), `IDEAS.md` (10 load-bearing leads, 25 variants, monster hybrid, new portals).
- White-paper Appendix I.

**The five first experiments.**
1. Ripple test (**refuted**, P1 Prop. 5.15 / `BehrendRounding.lean`): Behrend/annulus sizes for all integer `(d,M)` with `M^d ≤ N ≤ 10^9`; rounding the leading objective adds at most `0.1020149 / √(log N) → 0` (no persistent ripple).
2. Variational constant: finite-dimensional entropy maximization with fixed second moment; compare to 2.219010.
3. Gaussian/annulus digit search for `d ≤ 8`, `M ≤ 64` (finite-scale probe only; asymptotic constant is invisible at computational scales); compare to the uniform sphere.
4. Twin sets (#6): compute the new extremal pair for `N ≤ 30`.
5. Monster hybrid: level-2/3 Lasserre with sliding-window constraints for `N ≤ 20`.

**Outcomes (2026-11-30; updated with Dec 2026 errata).** The no-carry sphere scan gives effective `c ∈ [2.14, 2.46]` for `N≤10¹⁵`, non-monotone, crossing below 555tery’s coefficient 2.219010 (EHPS obtained 2.220039) — the asymptotic constant is invisible at computational scales. The mixed-radix search gives per-decade `c` 1.749 (10³) → 2.328 (10¹²), with the same crossing (2.193 at 10⁹, 2.236 at 10¹⁰) and no asymptotic improvement. Twin sets are trivial unless disjoint (disjoint `N=24`: 16 vs 20). The LP + local windows is not tight (gaps +0.67..+1.0); Lasserre is needed. The opposite regime (`N ≤ 2k`, P1 Prop. 5.16 / `OppositeRegime.lean`) satisfies `r_k(N)=N` for `N<k`, `N−1` for `k≤N≤2k−2` or `N=2k−1` with `k` odd, and `N−2` for `N=2k−1` with `k` even (e.g. `r_4(7)=5`, refuting the earlier unconditional `N−1` claim) or `N=2k`. Entropy is now exact to `N=60` (I₃(60)=14,052,658,778; `log₂I₃/r₃`=1.774, still no trend to 1); **the independence polynomial is not log-concave at N=58,59** (index 18), a concrete counterexample to a natural hope. `β₃(27)` is certified at `2/7` (Rust 8 GB allocation failed twice under load; independent prefix certificates settled `D=27..51`). Details: `lab/EXPERIMENTS_2026-11-30.md`.

**The one-line verdict.** The dump does not solve #142; it is a high-yield quarry of analogies, four of which are concrete enough to test, and six of which are wrong enough to teach.
