Table: Consolidated errata and their status. Source: `grok-dossier/errata_status.tsv`.

| id | recorded | status | owner | note |
|---|---|---|---|---|
| E01 | 0.3.5 | fixed | Atlas owners; MCode; Neon | priority for β₃(13..17), β₄(7..8), β₆(1..4) withdrawn; these are in Raff-Zeilberger 2009 (GR119) |
| E02 | 0.3.5 | fixed | Atlas owners; Neon | $I_3$ 'extended to 52' lies inside OEIS A051013 (to 80) (GR120) |
| E03 | 0.3.5 | fixed | MCode | cap₃(Z_n) values are in OEIS A304884 (GR121) |
| E04 | 0.3.5 | fixed | Atlas owners | A262347 reaches 140, not 108 (GR122) |
| E05 | 0.3.5 | fixed | Neon | Csajbók–Nagy theorem no longer labelled a new resolution; C18 relabelled and credited |
| E06 | 0.3.5 | fixed | Atlas owners | MYTHS M20 'order of magnitude unknown' now marked TRUE |
| E07 | 0.3.5 | fixed | Google-AI lane; Astra lane; Neon/Antigr… | fixed at v0.11.0: google-ai-search/IDEAS.md:135 and DIGEST.md:24 explicitly mark the ripple refuted by P5.15; BehrendRounding.lean (v0.11.0) kernel-proves the full Behre… |
| E08 | 0.3.5 | handed off | Astra lane | residual: white-paper/ERDOS_142_ATLAS.md Gaussian/annulus search disclaimer (regenerated on rebuild; IDEAS.md & DIGEST.md now carry finite-scale disclaimer) (OI04) |
| E09 | 0.3.5 | fixed | Google-AI lane | GA rows cited before they existed (0c0638d) |
| E10 | 0.3.5 | fixed | Codex/OpenCode lane; Neon/Antigravity l… | fixed at v0.11.0: lab/EXPERIMENTS_2026-11-30.md:75 corrected to 555tery 2.219010 (EHPS 2.220039) (OI05) |
| E11 | 0.3.5 | fixed | Google-AI lane; Neon/Antigravity lane | fixed at v0.11.0: google-ai-search/FIDELITY.md row 22 contradictory 'Not independently verified here' tail removed (OI04) |
| E12 | 0.3.5 | fixed | Atlas owners | BOUND_ZOO NTB11 now prints 27\^11 = 5,559,060,566,555,523 |
| E13 | 0.3.5 | fixed | Codex/OpenCode lane | twin sets: disjoint version now treated |
| E14 | 0.3.5 | fixed | Google-AI lane | FIDELITY row 14 gives the full list |
| E15 | 0.3.5 | fixed | Atlas owners | Salem-Spencer limit-point set [1, 2\^(log_3 2)] stated |
| E16 | 0.3.6 | fixed | Grok | top-coefficient data credited to OEIS A334187 (rows n ≤ 70) |
| E17 | 0.3.6 | fixed | Grok | seat table changed without regenerating FINDINGS.tsv broke the register fixed point; regenerated |
| E18 | 0.3.6 | fixed | Grok (shared script, minimal edit) | scripts/make_standard_docs.py reads VERSION |
| E19 | 0.3.6 | fixed | Codex/OpenCode lane; Neon/Antigravity l… | fixed at v0.11.0: lab/EXPERIMENTS_2026-11-30.md:9 and google-ai-search/DIGEST.md:30 both carry the corrected P5.16 opposite-regime theorem (kernel-proved in OppositeRegi… |
| E20 | 0.3.6 | not fixable | Grok | E12 erratum text quotes the same integer twice; the original wrong value is not recoverable; E12 is fixed regardless |
| E21 | 0.3.6 | fixed | Neon lane | fixed at f7ae8aa & v0.11.0: neon4-dossier/CLAIMS.md C18 states s₃(N) ≤ 2 sqrt(N), and GrokThm517.sat3_le_two_sqrt kernel-proves s₃(N) ≤ 2 sqrt(N) over R for all N ≥ 1 (O… |
| E22 | 0.3.6 | handed off | MCode lane | MC25 reading control-dependent at order 64; Z_64 control now closed at exact 24/64 with complete 11/11 abelian census in lab/z64_control/ and lean/Order64Abelian.lean (O… |
| E23 | 0.3.6 | fixed | Grok | grok-dossier/README.md 'nothing was pushed' line replaced |
| E24 | 0.3.6 | handed off | Grok; Astra lane | fixed in Grok files; Astra exports still print 0.47588195 (OI03, GR196) |
| E25 | 0.3.6 | fixed | Grok | guessed Kelley-Meka DOI caught before publication; Crossref DOI used |
| E26 | 0.3.6 | handed off | Atlas owners | ATLAS.md:17 and FRONTIER.md:23 treat Bloom-Sisask 1/9 as refereed (OI08) |
| E27 | 0.3.6 | handed off | Atlas owners | ATLAS.md:136 5/41 source is the 1/9 note's remark after Lemma 6 (OI08) |
| E28 | 0.3.7 | fixed | Atlas owners; Neon lane | fixed at v0.4.0 in AGENTS.md, README.md, INDEX.md, SECURITY.md and row C13; Neon paper line 43 residual fixed at f7ae8aa (CC BY-SA 4.0 throughout) (OI31, GR199) |
| E29 | 0.3.7 | fixed | Astra lane; Neon lane | fixed at f7ae8aa & v0.11.0: upper-bound decimals rounded upward and superseded by 123372457/260000000 = 0.47450945 (OI32, GR199) |
| E30 | 0.3.7 | fixed | Owner of scripts/audit_build_standard.py | fixed at v0.4.0: audit driver and repo.yaml declare A02, A21 and B02 done (OI02) |
| E31 | 0.3.7 | fixed | Owner of scripts/redact_akia_literal.py | fixed at v0.4.0: redaction script rewritten (repo root, regex, dry run by default) (OI28) |
| E32 | 0.3.7 | fixed | Neon lane | fixed at f7ae8aa: WAVE7 and neon4-dossier outputs aligned to exact gap-free N = 1..96 log-concavity census (70..92 + 93..96) (OI30) |
| E33 | 0.9.0 | fixed | Opus/Antigravity lane; Grok | GrokU.lean:51 restricts ap2Val to intra-AP pairs {u,v} ⊆ {a,b,c}, so GrokU.U N ≥ 4N/7 for all N and GrokU.U 17 < 17/2 is false; kernel-proved and repaired via GrokU.UFul… |
| E34 | 0.15.0 | fixed | Antigravity/Neon lane | lean/SA2DualSoundness.lean SA2Feasible omitted degree-3 pair-lifted ap2 inequalities, admitting (D=7, y1=4, y2=2, y3=0) for all N so CertifiedSA2Blocks SA2Upper → False… |
