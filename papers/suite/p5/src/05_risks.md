# Risks

| id | risk | likelihood | impact | mitigation in place | residual |
|---|---|---|---|---|---|
| K1 | common-mode AI error in generators and verifiers | M | H | separately written verifiers, exact arithmetic, kernel checks ([P2, §5]) | no human has checked any argument |
| K2 | false novelty | H | M | logged searches; novelty gate | MathSciNet/zbMATH not searched; six past failures |
| K3 | unrefereed inputs | M | M | conditional statements; refereed fallback stated | Raghavan, Bloom–Sisask, Ergezer and Elsholtz–Roth (lower-bound constant, 30 November 2026) are preprints |
| K4 | social-media sources | L | L | cited only for public remarks | — |
| K5 | single implementations | M | M | marked in every table | $D=18$ lab value and isolated numeric SDP runs (LC rows $N=87\text{--}100$ are now triple-verified and all 11/11 order-64 abelian groups are Lean + 345-LRAT verified) |
| K6 | shared-repository hazards (concurrent edits, drift of generated files) | H | M | fixed-point CI; pathspec commits; handoffs | prose and secondary manifests are not fixed-point checked |
| K7 | timestamp drift across time zones | M | L | ordering by commit hash | mixed US Pacific / Manila headings |
| K8 | id collisions across registers | M | M | renamed Grok ledger ids (OI16) | C01–C08 and Neon C-ids collide (GR202) |
| K9 | uncommitted edits in the maintainer's working tree block fast-forward and can conflict with pushed fixes | H | L | agents never stash or commit another lane's files | owner lanes must commit (OI11) |
| K10 | no DOI or external archival identifier yet (unsigned tags are intentional per Build Standard R1 / Playbook v1.3 Finding 5) | certain | M | build-provenance attestation of release checksums + SHA-256 manifests | owner actions AX01–AX04, AX09 |

Table: Risk register. Likelihood and impact are judgments (L = low, M = medium, H = high).

# What only the owner can do

<!-- include: generated/t_alex.md -->

# Conclusion

The register tracks mathematical questions and project actions separately. The research findings include {{findings_by_status.open}} open rows. The workflow register lists {{register_sweep.open}} open sweep items, {{register_errata.open}} open errata and {{register_conflicts.open}} open conflicts. The owner-only register lists {{alex_only}} actions. Tables 2 and 3 give the denominators and the categories. The asymptotic problem, the existence of a defect-exponent limit and the asymptotic power of fixed-level Lasserre/SDP relaxations (beyond proved linear Sherali–Adams $\Omega_{k,t}(N)$ and $L_2(H_3(N))\ge N^{2/3}/2$) remain open. The primary mathematical claims in [P1] retain their individual proof and verification labels.

# References {.unnumbered}

::: {#refs}
:::
