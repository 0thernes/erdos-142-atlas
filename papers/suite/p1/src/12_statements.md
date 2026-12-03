# Limitations and threats to validity

1. **Scope.** No result here proves or disproves any asymptotic statement about $r_k(N)$. The paper's theorems concern finite ranges, a bounded-difference model, standard relaxations, small groups and games.
2. **Construct validity.** The bounded-difference density $\beta_3(D)$ is linked to $r_3$ only through the sandwich of Thm 5.3. A ladder of exact $\beta_3$ values says nothing quantitative about $r_3(N)/N$ for $N\gg D$.
3. **Internal validity.** The certificates are exact, but the code that checks them is AI-written (K1). Kernel-checked statements are only as faithful as their formal statements. Opus and Neon found the #142 formal statement vacuous (Prop. 5.19), which shows the risk is real.
4. **External validity.** Patterns seen in finite data (Q2, Q9) are observations, labeled N or "observed", never conjectures with evidence weight.
5. **Novelty.** See K2 and §7. Treat every "new as far as we can tell" as provisional.
6. **Selection.** This paper reports every exact value the atlas certified, not a chosen subset. Refuted leads (a nonvanishing rounding penalty in the leading Behrend objective, the twin-set loophole, the false Maker–Breaker threshold) are reported too.

# Statements

**AI-contribution statement.** This paper and almost all the code, certificates and proofs it reports were produced by AI systems working as "seats" in the repository (§10). The paper was drafted by the Grok seat on 30 November 2026 (US Pacific), revised as editions 3.0–3.2 on 1 December 2026, and updated through edition 8.0 (v{{version}}) on 3 December 2026 (US Pacific) across the multi-seat collaboration. It was assembled from the repository's registers and files; every number was traced to a file named in the text, and every reference identifier was resolved mechanically against Crossref or arXiv (References). Lean statements were checked across six independent Lean 4 kernel runs (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`), exact certificates by exact rational or integer arithmetic across independent languages (Rust, Go, Zig, C++20, Python, Eshkol), and SAT proofs by `drat-trim`, `cake_lpr`, Lean LRAT verifiers (`LeanLRAT.lean`, `LratSoundness.lean`, Binary-Totalizer `Order64CommutatorStaircase.lean`), 345 pure-RUP LRAT proofs (`lab/order64_lrat/`), 30 `s_4` CaDiCaL LRAT proofs, and differentially cross-checked pure-stdlib verifiers (`lab/sat/verify_rup.py`, `lab/sat/drup.py`, `lab/sat/lrat.py`). **No human mathematician has checked any argument in this paper.** No AI system is listed as an author.

**Human contributions (CRediT).** Alexander S. Donahue (0thernes; ORCID 0009-0006-8168-9648, independent researcher): Conceptualization (choice of problem and research directions); Project administration; Resources (repository, compute, the Google AI transcript); Supervision (directing the seats). He did not perform Validation or Formal analysis of the mathematics, and this statement does not claim he did.

**Competing interests.** None. No funding, no employer, no commercial entity.

**Data and code availability.** The source revision printed in Appendix A identifies the data and code for this rendering in `github.com/0thernes/erdos-142-atlas`. The repository uses the Apache License 2.0 (`LICENSE`, `NOTICE`, `REUSE.toml`; the owner relicensed the repository from MIT/CC-BY-4.0 at v0.4.0, and earlier tags keep their terms). Third-party data and code keep their licenses (`NOTICE`, `THIRD_PARTY_NOTICES.md`). OEIS data are CC BY-SA 4.0.

**Prompts and logs.** The seats' working logs are in `seats/`, `opus-dossier/cross_model_audit/logs/`, `grok-dossier/tsotchke-lab/results/` and the commit history. No archival DOI or Software Heritage identifier has been minted yet (open item; see `docs/PLAYBOOK_V13_COMPLIANCE.md` and `docs/GROK_COMPLIANCE_REPORT.md`).

**Tone.** This paper does not claim to solve or advance Erdős #142. Where it says "new", it means one of the four classes of §7.

**How to cite.** Use `CITATION.cff`. To cite a specific claim, give the register identifier (for example, GR171) and the tag.

**Corrections.** Report an error by opening an issue (the repository has a `question` issue form for this). Errata are kept in §8 of each edition, in `docs/ERRATA.md` (versioned, generated) and in the register (`class = error`), and are never deleted. Every open item, with its owner and next step, is in `grok-dossier/OPEN_ISSUES_REGISTER.md`.

**Figure and table conventions.** Every table has a numbered caption that states its source files and how many independent implementations stand behind each row. Exact values are printed as fractions or integers; decimals are rounded to the stated number of places and, for upper bounds, rounded upward (E24). Large integers carry thousands separators. A row computed by only one implementation is marked. The paper has no figures (the companion P4 carries the maps and charts): every quantity it reports is a finite exact value or a certified bound, and is printed in a table that can be checked line by line against the cited file.

**References style.** Numbered (BibTeX, `plainnat` through `natbib`) in the PDF, typeset from the generated LaTeX source `papers/suite/tex/`; author–date (Chicago, pandoc citeproc) in the Markdown rendering. Every entry was resolved mechanically (DOI through Crossref, arXiv identifier through its abstract page) on 30 November 2026, except the Elsholtz–Roth preprint, whose arXiv abstract page and Theorem 1.2 were read on 1 December 2026 through a web-extraction service because arXiv was not directly reachable from the build host; preprints are labeled as such in the text and are never described as refereed (E26). OEIS sequences and register rows are cited inline by identifier.

## Finite Lean checks {.unnumbered}

`lean/FiniteFrontier.lean` kernel-checks the finite witnesses behind the cutoff-27 and cutoff-39 constructions: `period28_free_27`, `period28_fails_28`, `period52_free_51`, `period52_fails_52`, the counts `period28_ones = 8` and `period52_ones = 12`, and the density identities `8·7 = 2·28` and `12·13 = 3·52`. It also checks four small opposite-regime values (`r_4_7 = 5`, `r_4_6 = 5`, `r_4_8 = 6`, `r_5_9 = 8`) by exhaustive bitmask search.

The proofs are `decide`; `lean/VerifyFiniteAxioms.lean` prints the `#print axioms` receipt. The finite theorems depend on `propext` only (the two count theorems on no axiom), with no `sorryAx` and no `Classical.choice`. The module is finite: it does not prove the upper inequality $13 f_{39}(n) \le 3n + 85$, and it says nothing asymptotic about `r_k(N)`.
