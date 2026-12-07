\clearpage

# Dependency and relationship graphs

## Theorems of the main white paper

Figure 5 is the dependency graph of the results in [P1, §5], read from their proofs and status lines (edge list `papers/suite/data/theorem_deps.tsv`, one row per dependency, with the place in [P1] that states it). Solid arrows are logical uses; dashed arrows are certificates; dotted arrows are formalizations or bracketing checks; bold arrows are refutations or corrections of earlier atlas claims. Gray nodes are external results or computations.

![Dependency graph of the theorems, lemmas and propositions of P1. Source: `papers/suite/data/theorem_deps.tsv`.](figures/fig_theorem_deps.pdf){width=100%}

The sandwich in Theorem 5.3 connects the bounded-difference model to $r_3$. External upper and lower estimates enter Proposition 5.8 and its consequences. The index range $3\le j\le64$ uses Raghavan’s unrefereed preprint. Kelley–Meka and O’Bryant supply published inputs for the upper-density result with $3\le j\le4096$. The relaxation results have separate dependencies on certificates and subadditivity of the relaxation value (Lemma 5.12). [Analytic inputs and Lean theorem](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/fixed_index_density/README.md)

## Claims and the evidence that checks them

Figure 6 joins each numbered statement and mathematical erratum of [P1] to whatever checks it. It is generated from the Lean coverage table (`grok-dossier/lean-coverage/coverage.tsv`), which covers {{claim_evidence_claims}} formalizable rows. Fill color gives the Lean status: dark green for proved, light green for kernel-checked finite content, orange for partial, pale orange for statement only, red for open and gray for not formalizable now. Solid arrows go to the {{claim_evidence_lean_files}} tracked Lean files that hold the cited theorems; the names are resolved by `papers/suite/tools/suite_data.py` against `git ls-files`. Dashed arrows go to checks outside Lean: C++ certificate verifiers, exact-rational Python verifiers, SAT proofs replayed by the formally verified checker `cake_lpr`, floating-point solver output that has no certificate, and external analytic estimates (published or unrefereed).

![Claims of P1 and the evidence that checks them. Color: Lean status; solid arrows: Lean files; dashed arrows: checks outside Lean. Source: `grok-dossier/lean-coverage/coverage.tsv`.](figures/fig_claim_evidence.pdf){height=80%}

The finite errata and the opposite-regime calculations use kernel-checked computations. At four-term cutoff 22 the period-78 lower witness and the implication from the matching upper inequality to $\beta_4(22)=16/39$ are proved in Lean. An external native checker verifies the finite upper certificate. For four-term cutoffs 23–26, Lean verifies each prefix of the period-27 witness, the transfer from the cutoff-23 upper inequality to all four limits, and the sharpness of the additive constant 166. The upper inequality comes from an external checkpoint replay. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff23-26/README.md) The structural results in Lemma 5.1 and Theorem 5.3 use Mathlib proofs, while Theorems 5.10, 5.11, and 5.13 are now unconditionally proved in zero-Mathlib Lean 4.35.0 (`SheraliAdams1`, `PSDSeparation`, `SA2CertsKernel`, `SA2FullCerts`, `SA2ExactLimit`, `SA2ExactSixThirteenths`, and `RookFolnerSA`) alongside independent external dual verifiers. Other external-certificate-dependent results include Theorems 5.4 and 5.6 (for high cutoffs $D\ge 19$). Figure 6 also identifies which relaxation claims still rely on numerical output. [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-future/README.md)

## Cross-references in the findings register

A finding often names other register ids in its text, for example to correct them. Resolving every id-shaped token in the finding, evidence and next-step fields against the ids of all register files gives {{xref_edges}} directed edges, {{xref_corrects_edges}} of them inside an explicit "Corrects:" clause. Figure 7 aggregates them by owning lane; Table 7 lists the largest flows and Table 8 the most-named rows.

![Cross-reference flows between lanes (edges with weight at least 2). Source: `FINDINGS.tsv` text.](figures/fig_xref.pdf){width=85%}

<!-- include: generated/t_xref.md -->

<!-- include: generated/t_most_cited.md -->

The largest flow is from Grok rows to the original register: most Grok rows are corrections of, or additions to, base rows owned by the atlas owners, which they have not yet applied (sweep item OI22). Because ids are not unique across files (§2), a mention such as "C18" is resolved to the findings row of that name even when the author meant Neon's claim C18; the counts in Tables 7 and 8 inherit this ambiguity.

## Coverage

`lab/out/coverage.csv` counts deduplicated claims per zone and seat. Figure 8 shows it.

![Coverage of zones by seat. Source: `lab/out/coverage.csv`.](figures/fig_coverage.pdf){width=100%}
