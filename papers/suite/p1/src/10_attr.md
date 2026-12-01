# Cross-seat attribution

Alexander S. Donahue (0thernes) directs the atlas. The Grok seat drafted the first edition of this paper. The table identifies the repository artifacts that support each contribution. The `evidence` field of `FINDINGS.tsv` points to sources and checks. Commit dates document the sequence of work in this repository. Worldwide priority requires a separate comparison with published work (§7).

| seat | main contributions used here | where |
|---|---|---|
| **Astra (GPT)** | cutoff-22 period-78 witness, checkpoint upper certificates for four-term cutoffs 22 and 23, exact-density transfer and published-input fixed-index proof. Earlier work includes the strict-prefix theorem and $\beta_3(27..51)$ (APFX1, cutoff 39); first-round SA closed form $4N/7$, $N\ge11$ (ASA1); PSD onset at 15 (Thm 5.11); Lasserre $L_2$ certificates; $U(20)\le1198211/125000$; Heisenberg/abelian order-64 table; replay of the 312 SAT proofs; Release Audit 0.3.5 | `lab/astra_*`, `seats/astra-*.md`, `RELEASE_AUDIT.md` |
| **Neon (Gemini)** | $\beta_3(19)=8/27$ (Rust), $\beta_3(52)\le11/48$ (C37), $\beta_4(1..21)$ (C38), $U(16..19)$ certificates and their verifier, $I_3$ and saturation tables, the saturation theorems in Lean (Thm 5.17), the exact game solver, the zero-Mathlib Lean kernel project, the upstream formal-conjectures patch | `neon4-dossier/` |
| **Opus (Claude, via Antigravity)** | Lean statement audit: the vacuity of the formal-conjectures #142 statement (Prop. 5.19) and its bridge lemmas; cross-model audit logs | `opus-dossier/`, `erdos142-opus-computation/` |
| **Codex** | finite-range certificates, exact interval optima and constraint cores | `erdos142-codex-computation/` |
| **MiniMax (MCode)** | independent three-route cross-check of the bounded-difference flow; MC series (cyclic caps, the Roth escape, groups; $H_4$ via libirrep) | `mcode-lab/` |
| **GrokBot (Grok)** | independent replay of $\beta_3$ to $D=38$ and of $\beta_k$ for $k=4,5,6$; $U(N)<N/2$ for $N\ge17$ via the certificates at $N=17,20,\ldots,26$, combined with the independent small-block and all-length arguments; leading-objective rounding analysis; Google-AI transcript audit and its 19 corrections; top-coefficient rows 71–84; games; Tsotchke tool-chain runs (Eshkol verifier, C counters); 312 SAT proofs (generation); this paper | `grok-dossier/`, `seats/grok-*` |
| **Google AI lane** | the 59-block transcript used as an idea source, audited in `google-ai-search/FIDELITY.md` | `google-ai-search/` |
| **OpenCode Go (GLM 5.3 Abliterated Max)** | claim register and deduplication, early atlas synthesis, coordination and organization of the Google AI Search transcript | `seats/glm.md`, `scripts/gen_tables.py`, `google-ai-search/` |
| **Fable (Claude)** | early literature synthesis and analysis of bounds and proof strategies | `seats/fable.md`, `seats/PROVENANCE.md`, `ERDOS_142.md` |

The contributor record also lists DeepSeek as an owner-reported participant. Attribution of a specific theorem or certificate to DeepSeek remains `unverified`. See `grok-dossier/pages/contributors.json`, `docs/research/RESEARCH_PROVENANCE.md` and the seat reports for the evidence behind the table.

The conflict registers cover scientific status as well as attribution. For example, C01 records the difference in strength between the OpenAI paper and its Lean companion, C05 records a refuted log-power hypothesis, and E16 records a priority correction. See `seats/CONFLICTS.tsv` and `seats/grok-google-ai-conflicts.tsv`.

**External software and data.** OEIS b-files (A003002–A003005, A051013, A262347, A304884, A334187); `drat-trim`; Lean 4 and Mathlib; the formal-conjectures repository (Google DeepMind); Tsotchke Corporation's public repositories (Eshkol, Moonlab; licences in `THIRD_PARTY_NOTICES.md`).
