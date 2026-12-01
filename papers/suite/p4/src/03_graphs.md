# Dependency and relationship graphs

## Theorems of the main white paper

Figure 5 is the dependency graph of the results in [P1, §5], read from their proofs and status lines (edge list `papers/suite/data/theorem_deps.tsv`, one row per dependency, with the place in [P1] that states it). Solid arrows are logical uses; dashed arrows are certificates; dotted arrows are formalizations or bracketing checks; bold arrows are refutations or corrections of earlier atlas claims. Grey nodes are external results or computations.

![Dependency graph of the theorems, lemmas and propositions of P1. Source: `papers/suite/data/theorem_deps.tsv`.](figures/fig_theorem_deps.pdf){width=100%}

Three observations follow from the graph. First, the only bridge from the bounded-difference model to $r_3$ is the sandwich (Thm 5.3), which rests on subadditivity (Lemma 5.1) alone. Second, every asymptotic statement (Thm 5.5, Prop. 5.8, Cor. 5.9) depends on external bounds, two of which are unrefereed preprints. Third, the relaxation results (Thms 5.10, 5.11, 5.13, Prop. 5.14) depend on certificates and on Lemma 5.12, and not on any of the bounded-difference results; the two programmes are logically independent.

## Cross-references in the findings register

A finding often names other register ids in its text, for example to correct them. Resolving every id-shaped token in the finding, evidence and next-step fields against the ids of all register files gives {{xref_edges}} directed edges, {{xref_corrects_edges}} of them inside an explicit "Corrects:" clause. Figure 6 aggregates them by owning lane; Table 7 lists the largest flows and Table 8 the most-named rows.

![Cross-reference flows between lanes (edges with weight at least 2). Source: `FINDINGS.tsv` text.](figures/fig_xref.pdf){width=85%}

<!-- include: generated/t_xref.md -->

<!-- include: generated/t_most_cited.md -->

The largest flow is from Grok rows to the original register: most Grok rows are corrections of, or additions to, base rows owned by the atlas owners, which they have not yet applied (sweep item OI22). Because ids are not unique across files (§2), a mention such as "C18" is resolved to the findings row of that name even when the author meant Neon's claim C18; the counts in Tables 7 and 8 inherit this ambiguity.

## Coverage

`lab/out/coverage.csv` counts deduplicated claims per zone and seat. Figure 7 shows it.

![Coverage of zones by seat. Source: `lab/out/coverage.csv`.](figures/fig_coverage.pdf){width=100%}
