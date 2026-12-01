# Third-party notices and attribution - Erdos #142 Atlas

This repository contains no vendored third-party source code. It cites third-party
results; the citations are reproduced below with the provenance and tier recorded in
SOURCES.md.

| Work | Role here | Provenance | Tier |
|---|---|---|---|
| Erdos, Some old and new problems in various branches of mathematics (1980) | the original statement and the order-of-magnitude question | primary | P |
| Erdos, Problems and results in additive number theory (1981) | the prize and the asymptotic formulation | primary | P |
| Szemeredi (1975) | the qualitative bound r_k(N) = o(N) | primary | P |
| Behrend (1946), Rankin (1961), O'Bryant (arXiv:0811.3057) | lower-bound constructions | primary | P |
| Kelley-Meka (arXiv:2302.05537), Bloom-Sisask (arXiv:2007.03528, arXiv:2309.02353) | upper bounds | primary | P |
| Leng-Sah-Sawhney (arXiv:2402.17995) | upper bounds for k >= 5 | primary | P |
| Elsholtz-Hunter-Proske-Sauermann (arXiv:2406.12290) | the improved Behrend constant | primary | P |
| Green-Tao (2017) | the k = 4 upper bound | primary | P |
| Raff-Zeilberger (arXiv:0907.2831) | the bounded-difference model | primary | P |
| Morris-Ortega-Rue | the counting function I_k(N) and the entropy bridge | primary | P |
| Campos-Samotij | hypergraph containers | primary | P |
| Sziklai, combinatorial lines | finite-field counterexamples | primary | P |
| OpenAI (2026 preprint) | a claimed quasipolynomial bound | **AI-generated** | paper-only |
| Pollard and OpenAI Codex (2026 manuscript) | the counting asymptotic | **AI-generated** | S |
| Kiral (2026, Zenodo 24643030) | a claimed removal of the log-log loss | **AI-generated, self-declared** | W |
| Salem-Spencer, Moser-de Bruijn, Erdos-Turan | historical constructions and the conjecture's name | primary | P |
| OEIS A003002-A003005 | exact value tables | primary | P |
| Ergezer (arXiv:2606.04016) | released DRAT/LRAT certificates | primary | P |
| teorth/erdosproblems, formal-conjectures | registry and Lean formalisations | primary | P |

## Attribution rules

- A result that appears here with tier reported or weaker has not been verified by this
  repository; it is quoted.
- Model-generated manuscripts are labelled as such wherever they are cited (FINDINGS
  GR35, CONFLICTS CP05).
- The AI disclosure in docs/ai.md lists every model seat and its budget.

## Licences of third-party material

The repository is Apache-2.0 (LICENSE, NOTICE; relicensed by the owner at v0.4.0). Third-party material keeps its own terms:

| Material | Path | Licence |
|---|---|---|
| OEIS b-files and quoted OEIS values | `erdos142-opus-computation/cross_model_audit/oeis_downloads/` | CC BY-SA 4.0 (OEIS End-User License Agreement); attribute the OEIS, keep share-alike |
| Build Standard v1.2.0 | `repo-checklist/BUILD_STANDARD.md` | CC BY 4.0 (its own header) |
| COMB-042 measurements from Alexander Stephen Donahue’s *Unsolved Problems Mega-Atlas* (2026) | `lab/comb042_replay/source_comb042.json` | CC BY 4.0. Unchanged data, with source and licence linked in `lab/comb042_replay/README.md`. |
| README snapshots of public repositories | `tsotchke/readmes/` | the licence of each source repository (`tsotchke/REPOS.tsv`) |
| Pollard and OpenAI Codex manuscript; source metadata records | `mcode-lab/notes/pollard_codex.pdf`, `opus-dossier/sources/`, `opus-dossier/round2/sources/` | their authors' terms; kept for provenance |

Machine-readable form: [`REUSE.toml`](REUSE.toml).
