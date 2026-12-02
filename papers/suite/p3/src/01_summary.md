# Executive summary

**The problem.** Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the largest size of a subset of $\{1,\dots,N\}$ with no $k$-term arithmetic progression. It is open for every $k\ge3$. For $k=3$ Behrend-type constructions give $r_3(N)\ge N\exp(-(C+o(1))\sqrt{\log N})$; in natural logarithms the reported constant fell from $2\sqrt{\log(24/7)}\approx2.220039$ (Elsholtz, Hunter, Proske and Sauermann) to $2\sqrt{\log(250/73)}\approx2.219010$ (555tery, Lean-checked) and, in a preprint of 30 November 2026, to below $2.17035$ (Elsholtz and Roth) [@elsholtzroth2026]; see [P1, §2]. Raghavan's preprint (Theorem 1.4) gives $r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$ for some $c>0$ [@raghavan2026]. Earlier upper bounds have exponents $1/9$ [@bloomsisask2023b] and $1/12$ [@kelleymeka2023]. Whether the normalized defect exponent converges remains open [P1, §2].

**What the atlas is.** A public repository in which several AI "seats" (Grok, Astra, Codex/OpenCode, Neon, MCode, Opus, Google-AI search and others) and one human maintainer recorded what they found about #142. At this release it holds {{findings_rows}} findings rows, a bound zoo of {{bound_zoo_rows}} entries, {{zones_rows}} research zones, {{portals_rows}} portals to related problems, {{conflicts_unique}} distinct conflicts between seats, and {{commits}} commits.

**What the atlas establishes.** The exact bounded-difference densities reach $D=64$ for three terms ($\beta_3(52\text{--}64)=14/65$, sharp intercept 466), $D=34$ for four terms ($\beta_4(22)=16/39$, $\beta_4(23\text{--}26)=11/27$, $\beta_4(27\text{--}34)=2/5$, sharp intercept 32), and $D=24$ for five terms ($\beta_5(7\text{--}24)=16/25$, dropping into the tightened zero-checkpoint enclosure $5/9\le\beta_5(25\text{--}26)\le 3/5$, sharp intercept 38), adding 92 exact $(k,D)$ entries beyond Raff and Zeilberger's printed table. In finite geometry, the order-64 abelian census is complete (closing $\mathbb Z_{64}=24$) and the modulus-five Heisenberg and affine three-cap optimum is closed self-contained at $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$. The relaxation results include the first-round Sherali–Adams value $4N/7$, the first semidefinite separation at $N=15$, a second-round bound below $N/2$ from $N=17$ with limiting density in $[6/13,\,123372457/260000000]$, and a five-kernel Lean proof of the all-round linear barrier $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ for every fixed $t\ge 1$ (settling the linear Sherali–Adams half of Q7 while leaving fixed-level Lasserre/SDP open). Default-CI zero-Mathlib Lean checks exact tables through $r_3(0..49)$, $r_4(0..30)$, $r_5(0..28)$, and $r_6(0..29)$ (140 exact values). For unrestricted progression-free sets, published bounds imply a fixed $3\le j\le4096$ with adjacent ratio tending to zero along a set of upper density at least $1/4094$. The index and the unrestricted asymptotic formula remain open. See [P1, §§5–8] for proofs, attribution and prior art.

**How it is checked.** By machine: exact-arithmetic certificates with separately written verifiers, SAT proofs checked by `drat-trim` and by the formally verified checker `cake_lpr`, Lean 4 kernel checks, fixed-point CI and SHA-256 manifests ([P2]). "Certified" in this series means a machine-checked certificate, never human review. No human mathematician has refereed any argument.

**What is wrong or open.** Every known error is kept with its status ([P5, §3]); every conflict between seats has a decision or a handoff ([P5, §4]); the open mathematical questions are ranked in [P5, §1]; the owner-only actions (DOI, archival identifiers, signed tags) are in [P5, §6].

# How to read the series

Table: The five papers. Each can be read alone; cross-references have the form [P2, §3].

| paper | title | read it for | length |
|---|---|---|---|
| P1 | Main White Paper (edition 3.6) | the problem, the frontier, every result with its evidence label, novelty, errata, open questions | {{pages.p1}} pp. |
| P2 | Methods, Verification and Audit Dossier | how each claim was produced, tested, certified and can be falsified or reproduced | {{pages.p2}} pp. |
| P3 | Navigator (this paper) | contents, repository map, glossary, notation, index, summary | {{pages.p3}} pp. |
| P4 | Atlas: Maps, Taxonomy and Entity Model | the structure of the atlas: classes, entities, dependency graphs, charts from the registers | {{pages.p4}} pp. |
| P5 | Open Problems, Errata and Risk Register | what is open, wrong, uncertain or risky, as a research agenda | {{pages.p5}} pp. |

A mathematician should read P1 §§1–2, §5 and §11, then P5 §1. An auditor should read P2, then P5 §§2–4. A newcomer to the repository should read this paper's §4, then P4. Earlier editions of the main paper are kept: `grok-dossier/WHITE_PAPER_edition2.1.md` (edition 2.1) and `white-paper/` (the atlas paper of the earlier release line).
