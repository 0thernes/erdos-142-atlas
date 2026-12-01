# Scope and vocabulary

## What this paper covers

[P1] reports results; this paper reports how they were obtained and checked. It covers every class of evidence the atlas uses, the tools that check each class, the people and systems that did the work, and the known ways the process can fail. It does not restate the mathematics; theorem numbers below refer to [P1, §5] and table numbers to [P1, §6].

## Evidential words, defined

The atlas uses one vocabulary everywhere. Two schemes coexist and are cross-walked in Table 1: the register labels of `AGENTS.md` (nine labels, used in `FINDINGS.tsv`, `BOUND_ZOO.csv` and `CLAIMS.md`) and the paper tags K/C/P/N/R/X of [P1] (taken from the maintainer's *Defensible Independent AI Research Playbook*, edition 1.3). A third scheme, the playbook's six-class taxonomy, conflicts with the register's ten classes; the repository decided that `AGENTS.md` governs inside the repository (conflict CP06, decided at v0.4.0; `grok-dossier/resolutions.tsv`).

Table 1: Evidential vocabulary. "Independent" means a different program, written separately, reading the same certificate or recomputing the same value.

| P1 tag | register label | meaning | what checks it |
|---|---|---|---|
| K | proof-checked | a Lean 4 proof accepted by the kernel; axioms limited to the standard three (`propext`, `Classical.choice`, `Quot.sound`) | Lean kernel; `scripts/lean_sorry_fence_audit.py`; CI job `lean 4.35.0 kernel audit` |
| C | computer-assisted | an exact certificate (rational dual, periodic witness, potential function, DRAT/DRUP proof) re-checked by an independent program in exact arithmetic | the verifier commands in Table 3 |
| P | derived | a paper proof written out in [P1] or in a cited source | a human reader (none yet) |
| R | reported | stated in an external source and not re-derived here | the source; the reference check |
| N | (observed) | a floating-point or exploratory computation, not a certificate | nothing; it carries no evidence weight |
| X | conjecture, speculation | open | — |
| — | verified | a fact checked against a primary source (a paper, OEIS, a registry page) by a seat | the cited source |
| — | paper-only, unverified | asserted in a source whose argument nobody here has checked | — |

**"Certified"** is used only for K and C. **"Verified"** in the register means "checked against its primary source", not "proved". **"Independent"** has the narrow meaning above; two AI seats agreeing is recorded as such and is weaker than it sounds (§8.2). **"Reviewed"** in this series always means review by another AI seat or by a proof checker; the atlas has had **no human peer review** (open item OI26, owner action AX06).

## Status of this paper

Like [P1], this paper was drafted by an AI seat and has not been read line by line by the maintainer. Every count it quotes is generated from the registers when the series is built, and the generator prints the source of each one (`papers/suite/generated/facts.json`).
