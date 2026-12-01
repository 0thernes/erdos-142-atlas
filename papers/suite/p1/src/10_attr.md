# Cross-seat attribution

The atlas is written by several AI "seats" working in parallel on one repository, each in its own directory and seat files (`seats/MERGE_PROTOCOL.md`). This paper is the Grok seat's synthesis. It credits each result to the seat that first established it, from the register (`FINDINGS.tsv`, field `source`) and the commit history. When two seats obtained a result independently, both are named.

| seat | main contributions used here | where |
|---|---|---|
| **Astra** | cutoff-22 period-78 witness, checkpoint upper certificates for four-term cutoffs 22 and 23, exact-density transfer and published-input fixed-index proof. Earlier work includes the strict-prefix theorem and $\beta_3(27..51)$ (APFX1, cutoff 39); first-round SA closed form $4N/7$, $N\ge11$ (ASA1); PSD onset at 15 (Thm 5.12); Lasserre $L_2$ certificates; $U(20)\le1198211/125000$; Heisenberg/abelian order-64 table; replay of the 312 SAT proofs; Release Audit 0.3.5 | `lab/astra_*`, `seats/astra-*.md`, `RELEASE_AUDIT.md` |
| **Neon** | $\beta_3(19)=8/27$ (Rust), $\beta_3(52)\le11/48$ (C37), $\beta_4(1..21)$ (C38), $U(16..19)$ certificates and their verifier, $I_3$ and saturation tables, the saturation theorems in Lean (Thm 5.17), the exact game solver, the zero-Mathlib Lean kernel project, the upstream formal-conjectures patch | `neon4-dossier/` |
| **Opus** | Lean statement audit: the vacuity of the formal-conjectures #142 statement (Prop. 5.19) and its bridge lemmas; cross-model audit logs | `opus-dossier/`, `erdos142-opus-computation/` |
| **Codex / OpenCode** | atlas skeleton and registers, finite-range verifier, constraint cores, first experiments (opposite regime, twin sets, window LP) | `erdos142-codex-computation/`, `lab/` |
| **MCode** | independent three-route cross-check of the bounded-difference flow; MC series (cyclic caps, the Roth escape, groups; $H_4$ via libirrep) | `mcode-lab/` |
| **Grok** (this seat) | independent replay of $\beta_3$ to $D=38$ and of $\beta_k$ for $k=4,5,6$; $U(N)<N/2$ for $N\ge17$ via certificates $N=17,20..25$ plus the limit argument; ripple refutation; Google-AI transcript audit and its 19 corrections; top-coefficient rows 71–84; games; Tsotchke tool-chain runs (Eshkol verifier, C counters); 312 SAT proofs (generation); this paper | `grok-dossier/`, `seats/grok-*` |
| **Google AI lane** | the 59-block transcript used as an idea source, audited in `google-ai-search/FIDELITY.md` | `google-ai-search/` |
| **GLM, Fable** | early reports, kept as historical inputs | `REPORT FROM ABLITERATED GLM 5.3.txt`, `seats/glm.md`, `seats/fable.md` |

**Conflicts between seats** are logged in `seats/CONFLICTS.tsv` and `seats/grok-google-ai-conflicts.tsv`. None of them is about a theorem's truth. They concern priority wording (E01–E05, E16), decimal rounding (E24) and the reading of a control (E22).

**External software and data.** OEIS b-files (A003002–A003005, A051013, A262347, A304884, A334187); `drat-trim`; Lean 4 and Mathlib; the formal-conjectures repository (Google DeepMind); Tsotchke Corporation's public repositories (Eshkol, Moonlab; licences in `THIRD_PARTY_NOTICES.md`).
