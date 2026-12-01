# Threats to validity

1. **Construct validity.** The bounded-difference density, the relaxation values and the finite tables are proxies. They bound or illustrate $r_3$; none of them measures the asymptotic that Erdős asked for. [P1, Thm 5.3] is the only bridge from the $D$-flow to $r_3$, and it is qualitative.
2. **Internal validity (formal).** A kernel-checked theorem is only as good as its statement. The original formal statement of #142 was vacuous (the answer can be taken to be $r_k$ itself, [P1, Prop. 5.19]); the patched statement contains a false comment ([P1, Prop. 5.20]). Formal results are therefore cited with their exact Lean names.
3. **Internal validity (computational).** Every verifier was written by an AI seat. A bug shared by a generator and its verifier would pass. The mitigations are separately written verifiers (Table 4), exact arithmetic, and certificates simple enough to read.
4. **Common-mode AI error.** The seats may share misconceptions. The clearest example is a lead copied from an AI-generated search transcript into several atlas files (the integer-dimension ripple), refuted only by an explicit identity.
5. **External validity.** Patterns in finite data ($N\le92$, $D\le52$) are reported as observations and never as conjectures with evidential weight.
6. **Novelty and selection.** Priority is checked against arXiv, OEIS, Crossref and the registry, not against MathSciNet or zbMATH. Every certified value is reported, not a chosen subset, and refuted leads are reported too.
7. **Unrefereed inputs.** Raghavan's $1/6$ [@raghavan2026] and Bloom–Sisask's $1/9$ [@bloomsisask2023b] are preprints; results conditional on them say so, and the refereed baseline is Kelley–Meka [@kelleymeka2023].
8. **Process.** The registers are edited by several agents concurrently; a missing regeneration once broke CI (E17), and generated files can drift from their inputs (for example the data manifest, 17 of whose 24 digests were stale at v0.3.7, OI33). The fixed-point checks catch drift in the four main tables only.
9. **Shared machine.** The agents share one compute box; an out-of-memory kill once ended a job (GR179). Jobs now run under a memory limit (OI18).
