# Risks

| id | risk | likelihood | impact | mitigation in place | residual |
|---|---|---|---|---|---|
| K1 | common-mode AI error in generators and verifiers | M | H | separately written verifiers, exact arithmetic, kernel checks ([P2, §5]) | no human has checked any argument |
| K2 | false novelty | H | M | logged searches; novelty gate | MathSciNet/zbMATH not searched; six past failures |
| K3 | unrefereed inputs | M | M | conditional statements; refereed fallback stated | Raghavan, Bloom–Sisask, Ergezer are preprints |
| K4 | social-media sources | L | L | cited only for public remarks | — |
| K5 | single implementations | M | M | marked in every table | LC rows 87–92, abelian controls, $D=18$ lab value |
| K6 | shared-repository hazards (concurrent edits, drift of generated files) | H | M | fixed-point CI; pathspec commits; handoffs | prose and secondary manifests are not fixed-point checked |
| K7 | timestamp drift across time zones | M | L | ordering by commit hash | mixed US Pacific / Manila headings |
| K8 | id collisions across registers | M | M | renamed Grok ledger ids (OI16) | C01–C08 and Neon C-ids collide (GR202) |
| K9 | uncommitted edits in the maintainer's working tree block fast-forward and can conflict with pushed fixes | H | L | agents never stash or commit another lane's files | owner lanes must commit (OI11) |
| K10 | no signed tags, no DOI or archival identifier | certain | M | build-provenance attestation of release checksums | owner actions AX01–AX04, AX09 |

Table: Risk register. Likelihood and impact are judgements (L = low, M = medium, H = high).

# What only the owner can do

<!-- include: generated/t_alex.md -->

# Conclusion

The mathematical agenda is short and honest: the questions that matter (Q1, Q11, Q7) are not computational, and the computational ones are context. The register is in better order than at v0.3.7: every conflict now has a decision or a handoff, every erratum has an owner, and the remaining open items are the owner's own actions (two sweep items and the owner-only list). What the atlas still lacks is outside scrutiny. Until a human mathematician reads [P1] and the certificates of [P2], every result in this series stands on machine checks and AI review alone, and should be cited that way.

# References {.unnumbered}

::: {#refs}
:::
