# 00 · User playbook standards for the Erdős #142 dossier

Prepared for the user by Claude Opus 5.5 (model ID `claude-opus-5-5`, running as a Claude Code workflow subagent) on 2026-11-29 PT. "I" in this file is that model. These are AI-generated working notes, not a peer-reviewed publication.

**What this is.** The rules the #142 dossier must follow, extracted read-only from the user's own standards, with rule IDs to cite. It covers standards only: it does not judge the mathematics or any model's results. Personal details are left out on purpose. Lines marked *(derived)* are my inference for this dossier, not text from the user's documents. Lines marked *(live 2026-11-29)* come from pages I fetched today.

## Sources read and ID scheme

| Tag | File (read-only) | Version | SHA-256 |
|---|---|---|---|
| D | `<user's white-papers folder>/DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md` | v1.3 merged, 2026-11-24 PT | `3249b8873f17c4ee06be09040ace6f17e029ec074438945ed954c0f6a9b00254` |
| G | `<user's white-papers folder>/Gemini Verification Playbook/GEMINI_INDEPENDENT_SCIENTIST_VERIFICATION_PLAYBOOK.txt` | original plus added sections, 2026-11-24 PT | `71566e6b2a8a529cb927671b8b085f326eefbe0732cf06922d0e903011d13dac` |
| HL | `<user's white-papers folder>/HARDENING_LOG.md` | v1.3 | `926f2b039790df84070edd784e76007522c184f7b42a4890a86cd23787cbf49d` |
| WP-INDEX | `<user's white-papers folder>/INDEX.md` | v1.3 | `a3bdbad73f624ab3dddde4aae874bd507f6e6ed6cef401f07626ee5ba39f3906` |
| BS | `<user's repo-checklist folder>/build-standard/build-standard-prompt.md` | Build Standard 1.2.0, 2026-11-24 | `751b5db7da9570f56d0159466b92e7fa09f1a69c8e86093748188266eb79745a` |
| BS | `...\build-standard\build-standard.md` (items B03–B45, A22–A45 read) | 1.2.0 | `0596a0cdb31f9c33f84604ab48828a2a22d881188cdbfc6de36965747940f6df` |
| BS | `...\build-standard\README.md`, `...\build-standard\INDEX.md` | 1.2.0 | `4e19934e…c986`, `8adeaca3…a8f7` |

The four White Papers hashes match `<user's white-papers folder>/RELEASE_MANIFEST.sha256` (checked 2026-11-29 PT).

IDs used below:
- `D§n`: Defensible playbook section n. `DF-n`: its "Audit findings, classified" row n. `DC-n`: its Gold Standard Release Checklist item n (§8). `DP-n`: its review pass n (§9). `D-RT`: §7 red team. `D-SF`: "Statement-fidelity audit". `D-SRC`: "Source credibility" table.
- `G`: Gemini's original text, kept as a historical record with known defects; never copy its templates. `G-VN`: its added verification note.
- `HL-xx`: hardening-log finding (H.., F.., M..). Not the same as `DF-n`.
- `BS-Rn`: Build Standard hard rule n. `BS-Axx`, `BS-Bxx`: its items.

## 0. Ground rules for every dossier file

- [ ] Never fabricate. Anything not checked is labelled unverified. No invented citations, numbers, model names or runs [BS-R6].
- [ ] Give every finding exactly one of the ten classes [BS-R7]:
  - bug: code runs but does something other than its spec or intent
  - error: a wrong number, claim, doc, config, version, build or command
  - issue: works and is not wrong, but is unclear, inconsistent or fragile
  - problem: an external obstacle not caused by the project's own artifacts
  - concern: a risk that has not caused harm yet
  - dilemma: a trade-off between valid options that depends on the user's priorities
  - conflict: two requirements, sources or rules contradict each other
  - gap: something required or expected is missing, and nothing present is wrong
  - hole: a missing check or safeguard, so a defect could pass unnoticed
  - blindspot: outside current attention, so what is wrong there is unknown
- [ ] Never delete a finding. Close it by adding the fix and the date, and keep the row, as HL does with its struck-through "Fixed" item (Part B §5) *(derived)*.
- [ ] Checks report. They never gate a commit or a push [BS-R1, BS-R3; D§8 preamble].
- [ ] Count honestly: report the passes actually run, and stop when a pass finds nothing new. HL's model is "26 passes, not 200".
- [ ] Use PT dates, with the other zone in parentheses where it differs. No future dates [HL-M03, HL-F19, HL-F20].
- [ ] Put this banner on every deliverable: AI-assisted working document, not peer-reviewed [D export note].
- [ ] The author line says who wrote the file: "Prepared for the user by <model ID>". First person means the model [HL-F21]. Each model uses one name across all files [HL-F32].
- [ ] Cite public primary sources. Never cite private pages or chat transcripts as evidence [D export note].
- [ ] Nothing meant to be shared may contain the user's personal data, secrets or internal paths [HL-F22, HL Pass 9; BS-A24, BS-A45].
- [ ] When rules collide, the order is: the user's explicit instruction, then the BS hard rules, then the items, then ecosystem conventions [BS-R8].

## (a) Research dossier on an open problem

### Statement fidelity [D-SF; D§1; DC-8, DC-10, DC-12; DP-2]

- [ ] Anchor the statement to `https://www.erdosproblems.com/142`. Record the fetch date (PT) and the page's "last edited" date, and pin the text with the site's LaTeX source (`/latex/142`), its history (`/history/142`) or a commit of the external database `teorth/erdosproblems`. *(live 2026-11-29: last edited 27 Nov 2026; prize shown $10000.)*
- [ ] Cite the original Erdős sources the page lists ([Er80, p.92], [Er81, p.4], [Er97c], [Va99, 1.27]), as the site asks. Cite the site itself in its recommended format (author, problem number, URL, access date) *(live 2026-11-29)*.
- [ ] Paraphrase (mine, not a quote): r_k(N) is the largest size of a subset of {1,…,N} with no non-trivial k-term arithmetic progression, and the problem asks for an asymptotic formula for it. The same page says Erdős elsewhere asked only for the order of magnitude, and links #3 and #139. Keep these variants apart.
- [ ] Keep a fidelity table with one row per statement used (headline or quoted). Columns: declared or formal statement → informal claim → literature anchor → fidelity notes → status → **user sign-off: pending**. Status is one of `Match`, `Match (reviewer)`, `Match (X not formalized)`, `Certificate-only` or `Open` [D-SF; DC-10]. No model may fill in the sign-off.
- [ ] Formal anchor: the page links `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/142.lean` on `main`. `main` moves, so pin a commit and compare every variant in that file with the website text. `ERDOS_142.md` in this project cites commit `d0fda09…`; re-check it yourself. Cite versions, because such files change between versions [D, Gemini-claims row on Formal Conjectures].
- [ ] Check every restatement and every quoted bound for these #142 traps *(derived)*:
  - k fixed, or allowed to grow with N
  - "non-trivial" meaning a nonzero common difference
  - ground set {1,…,N}, or ℤ/Nℤ, [0,N) or 𝔽_q^n
  - an asymptotic formula (ratio → 1), an order of magnitude, or only upper and lower bounds
  - size r_k(N), or density r_k(N)/N
  - k = 3 only, or all k ≥ 3

  Never report a result on a variant as progress on #142 without naming the variant.
- [ ] Attack the definitions [D§1; DC-8; DC-12]:
  - exhibit a witness for every hypothesis bundle
  - test small cases (the page lists OEIS A003002–A003005)
  - test known counterexamples
  - try to prove a deliberately false variant; if it goes through, the definitions are wrong
- [ ] For any Lean in the dossier (`opus-dossier/lean/Opus142Vacuity.lean` exists), run the D§1 pipeline and record the toolchain and every kernel version [D§1; DC-2…DC-9]:
  - the forbidden-token grep
  - `#print axioms` within `propext`, `Classical.choice` and `Quot.sound`, with no `_native` axiom (Lean 4.29 and later)
  - `lake check --paranoid`
  - `lake comparator --paranoid` against a short Challenge
  - nanoda with the Nat and String extensions on
  - never `--inadvisably-no-sandbox` on untrusted code
- [ ] Paste the exact axiom output; never paraphrase it [DC-4]. Keep the trusted statement file short and Mathlib-only [D§1].

### Claim labelling [D§5.1; DC-1; DC-38; BS-B04; BS-B41; BS-B42]

- [ ] Keep a ledger, `CLAIMS.md`. Each claim gets exactly one D§5.1 tag: `kernel-checked`, `certificate-checked`, `paper proof`, `numerical` or `conjecture` [DC-1]. Each row also has the BS-B04 fields: id, exact text, where it appears, command, test, last value and date, and a status (`verified`, `unverified` or `retracted`).
- [ ] Add qualifiers *(derived)*:
  - `paper proof`: peer-reviewed, preprint (arXiv vN), this dossier (unreviewed) or another model's file (unreviewed)
  - `numerical`: `exact, exhaustive over <domain>`, or `numerical_approximation` for any float result [G red team "floating-point illusion"; D next-actions "Float illusion"]
  - `certificate-checked`: only when an independent or verified checker checked a certificate. Two programs that agree give `numerical`, not a certificate.
- [ ] Write one falsifier for each headline claim: the observation that would refute it, and how to look for it [BS-B42].
- [ ] Grade claims taken from elsewhere (other models' reports, the web, preprints) as `Verified`, `Partly`, `Unverified` or `False`. Give what the primary source actually says, with the link [D, "Gemini claims: verification" table format].
- [ ] Do not write "breakthrough", "solves" or "proves #142" unless the statement is fully kernel-checked and fidelity-audited. The title and abstract claim no more than the ledger supports [D§5.6; DC-38]. *(live 2026-11-29: the problem page still describes an asymptotic formula as far out of reach, even for k = 3.)*
- [ ] Novelty: assume each "new" observation is already known, then try to find it [DP-4]. Log the search, with dates, in arXiv, MathSciNet or zbMATH, Google Scholar and OEIS [DC-15]. Say "to our knowledge" until specialists confirm [G red team]. The lessons are Erdős #397 (a rediscovery) and AI "solutions" found in the literature (#897, #333, #481) [D-RT].
- [ ] The dossier records results; it does not stake priority claims. D-RT cites Bloom's Oct 2026 post on AI proofs used as priority claims.
- [ ] Include a limitations and threats-to-validity section [DC-36; BS-B41]. Report negative results as prominently as wins [D§2.5; DC-19].

### Sourcing [D-SRC; D§4; DC-16; DP-5; HL-F13]

- [ ] Give every source a tier: primary (the actor's own record), reputable secondary (an edited outlet) or weak (self-published, an aggregator or off-topic) [D-SRC].
- [ ] Record the fetch status, and separately whether the content supports the claim. A 200 only means the page loaded [WP-INDEX §4; D-SRC RAND row].
- [ ] Every reference must resolve (doi.org, arXiv ID or ISBN). Script the check, list every failure, and run a retraction check against Crossref's Retraction Watch data [D§4; DC-16].
- [ ] Read and quote-check every cited reference [DP-5]. A source you cannot fetch today is "Unverified (today)"; re-read it before citing it [HL-F13].
- [ ] Pin versions: arXiv vN, commit SHAs, and versioned documentation pages rather than `/latest/` [D§1 version drift].
- [ ] Files other models wrote in this project are leads, not sources: for example `ERDOS_142.md`, `FRONTIER.md`, `RESEARCH_ROUTES.md` and `REPORT FROM ABLITERATED GLM 5.3.txt`. Re-resolve and re-read every citation in them *(derived from D§4 and BS-R6)*.
- [ ] Never cite these items, which the user's own corpus already flags [G-VN; D-SRC]:
  - Gemini's "Shehu, 2026" for vacuous definitions (misattributed)
  - Gemini's claim that every attack vector caused retractions (unsourced)
  - Gemini's six-gate chart as an external standard (Gemini's own invention)
  - ZyvenPress and the Soamee blog (weak)
  - RAND RR-A4742-1 as a research-integrity source (off-topic)
  - any Gemini copy-paste template (defective)

### Falsifiability and rigor [D§2; DC-17…DC-22; BS-B05, BS-B06, BS-B32]

- [ ] Before any large search, freeze the hypotheses, search domain, primary metric and stopping rule in a SHA-256-sealed prereg file. Use OSF Registries only if the user chooses, since it needs an account [D§2.1; G "Preregister Before Big Searches"; DC-17].
- [ ] Keep an append-only `DEVIATIONS.md`, with a timestamp and a reason for every change after registration [D§2.4; DC-18].
- [ ] Every claim has a test that would fail if the claim were false; show once that it can fail [BS-B05]. Add negative tests: the AP checker must reject sets that contain a k-AP, and malformed input [BS-B06].
- [ ] The statistics items (paired tests, Holm, effect sizes, confidence intervals, blinding) apply only to empirical comparisons. Otherwise mark them not applicable, with a one-line reason [DC-20, DC-21; BS order of operations, step 2].

## (b) Computational evidence

- [ ] Each run-log entry records [BS-B40, BS-B02, BS-B03; DC-22, DC-23]:
  - date (PT), plus the script path and its SHA-256
  - the exact command, the interpreter (`py -3.12 --version`) and a lockfile (`py -3.12 -m pip freeze`)
  - seeds, OS, hardware and run time
  - captured stdout and the SHA-256 of every output
  - which model or human ran it

  Append entries; never rewrite one.
- [ ] Keep a `MANIFEST.sha256` of all artifacts, sorted and with relative paths. Use the D§3 command, or `Get-FileHash -Algorithm SHA256` on Windows [DC-25; BS-B37, BS-B39].
- [ ] Determinism: run twice and compare the output hashes. Two clean runs must be byte-identical [BS-B03; HL-F30]. Apply this now to the existing copies: `half_extension.json` (root), `opus-dossier/lab/half_extension_rerun*.json` and `mcode-lab/probe/half_extension.json`.
- [ ] Use exact arithmetic (Python int or Fraction) for anything certified. Label any float code `numerical_approximation` [G; D next-actions; DC-14; BS-B20].
- [ ] State the exact domain of every "exhaustive" claim: k, the N range and the constraints *(derived)*.
- [ ] Get an independent oracle: a second implementation written separately (by another model or a human), brute force on small N, and agreement with the OEIS b-files A003002–A003005. Record their URLs, retrieval dates and hashes [BS-B11, BS-B12; DC-14].
- [ ] A home-grown checker must not be the only trust base [D-RT; DF-6]. If SAT or ILP is used [DC-13, DC-14; G "SAT encoding gap"]:
  - check proofs with drat-trim → LRAT → cake_lpr
  - archive the CNF and proof hashes
  - test the encoder by brute-force equivalence on small cases and against a second encoder

  G's 150-line encoder rule is arbitrary [D next-actions].
- [ ] Never type a computed number into prose by hand. Generate it and assert it against the data [HL-F29].
- [ ] Byte-identical copies in different folders count as one piece of evidence, not two. Hash to detect them: `mcode-lab/probe/` and `erdos142-codex-computation/` hold files of equal size *(derived)*.
- [ ] Optional trusted timestamps (OpenTimestamps plus an RFC 3161 token for the manifest) only if the user chooses, since they send a hash to outside services. Verify an OTS proof only after Bitcoin confirmation [D§3; DC-26].
- [ ] Write a datasheet for any dataset the dossier publishes [D§2.7].

## (c) AI-use disclosure [D§4; DC-32, DC-33, DC-40; DF-2, DF-11, DF-19; HL-H48; BS-A40]

- [ ] Use the D§4 AI-CONTRIBUTION STATEMENT template. A model never fills in the user's personal details [D§4; DC-32]:
  - human roles in CRediT terms, only for acts the user actually performed
  - every AI tool, with model, version, provider and dates, and what it did
  - a "Not done by AI" line only if it is true
  - logs archived with a hash
  - the author takes full responsibility, and no AI is an author
- [ ] Record each model exactly as its tool reports it: model ID, provider, interface and date. This file was written by `claude-opus-5-5`. Never invent or guess a model name: G-VN found models invented in Gemini's formalization.yaml template, and D-SRC rated an aggregator weak partly for naming a model the primary sources did not name.
- [ ] For open-weight or modified models, such as abliterated variants run through OpenCode Go, record at run time: base model, modification, checkpoint revision or hash, quantization, runtime and sampling settings. "latest" is not a version [BS-A40, BS-B39] *(derived for this setup)*.
- [ ] Describe the AI's role the same way in the README, CITATION.cff, formalization.yaml and any deposit text. Never rewrite history to fit a venue's rule [HL-H48; DF-2].
- [ ] Match each venue's wording [DC-40]:
  - Zenodo: AI only as a tool, never the source of the research. Deposits must rest on research conducted by humans, and no AI may be a creator [DF-2; D§4].
  - JOSS: tools, versions, where they were used and the nature of the help, plus confirmation that humans reviewed everything and made the core design decisions. No AI in exchanges with editors or reviewers [DF-19].
  - Mathlib: the `LLM-generated` label, and no LLM-written GitHub or Zulip comments [DF-11].
  - arXiv: authors take full responsibility, and AI is not an author [D§4].
  - Nature: no undisclosed LLM-generated core reasoning [D§4].
  - Palomar *(live 2026-11-29)*: formalization.yaml must state the automation methods and the roles of AI and human review. The site says machines should not drive the form, and only a responsible author or maintainer may submit.
- [ ] The user writes every outreach message: Lean Zulip, emails to authors, and messages to erdosproblems.com moderators. Use the five-sentence protocol: cite their theorem; state the scoped result and what is not claimed; link the DOI (and the Palomar ID, if any); attach the fidelity table; ask one concrete question [G step 5 with the G-VN fix; DF-11].
- [ ] Archive prompts and transcripts with a hash, after removing secrets, tokens, private emails and other people's personal data. Keep the unredacted copy private, and be able to produce the logs [DC-33; D§4].

## (d) Multi-model verification [D§9; DC-41, DC-42; BS-B40, BS-B44, BS-B45; HL-F02, HL-M01]

- [ ] Each model writes only in its own folder, and never edits, moves or deletes another model's files. Re-list a folder just before writing to it [HL-F02 mitigation].
- [ ] Every model's output, this file included, is untrusted input until it is mechanically checked or matched to a primary source [G: AI-generated Lean code is untrusted input; BS-R6].
- [ ] Agreement between models is not independent confirmation. Models share training data and can share errors, much as lean4lean shared the kernel bug in #14576 [D§1; D Gemini cross-check] *(derived analogy)*. Only three things count as confirmation: a kernel or certificate check, an exact recomputation from pinned code, or a primary source you read.
- [ ] Settle disagreements by running the check or reading the source, never by vote. Record which side withdrew [HL-M01].
- [ ] Run the ten passes, each as a separate session with a fresh context, by an AI or a human. Classify the findings, and log the date, model ID and outcome of each pass [D§9; DC-42].
  - A model does not run P2 or P5 on its own output *(derived)*.
  - P10 needs a domain specialist, PREreview or Palomar. An AI pass can rehearse it but does not satisfy it [DP-10].

  | Pass | Lens | Kills |
  |---|---|---|
  | 1 | Claims ledger and scope: does each sentence match its tag? | Overclaiming |
  | 2 | Statement fidelity: adversarial reading of every definition | Weakened statements |
  | 3 | Formal trust base: axioms, kernels, pins, clean build | Hidden axioms, kernel bugs |
  | 4 | Novelty and literature: assume it is known, then find it | Rediscovery |
  | 5 | Citation integrity: resolve, read and quote-check every reference | Hallucinated or misread references |
  | 6 | Statistics and empirics: prereg compliance, deviations, power | p-hacking, outcome switching |
  | 7 | Reproduction: clean machine, a different person or agent, README only | Works-on-my-machine |
  | 8 | Provenance: hashes, DOIs, SWHIDs, timestamps | Tampering, priority disputes |
  | 9 | Ethics and legal: AI statement, licence, entity name, export control | Problems and conflicts |
  | 10 | Hostile expert: specialist, PREreview or Palomar, plus Aaronson's "eight signs" | Everything missed |

- [ ] Keep a merge log. Every finding from every model gets a decision row (adopted, not adopted with a reason, reverted, or open), as in HL Part A3. Originals stay unchanged, and added material is marked as added (the G convention).
- [ ] Independent replication: a fresh agent session in a clean environment, following only `REPLICATION.md`. Record the environment, outcome and differences, including failed replications [BS-B44; DC-41].
- [ ] Red team: a separate session told to attack, not to praise. Record its classified findings in `docs/reviews/` [BS-B45].
- [ ] Every run-log line names the agent and the model [BS-B40].
- [ ] Never put the user's personal information in prompts or requests to outside models or services [BS-A45; task rules].

## (e) Future packaging into the user's GitHub account (do not create or modify any repository now)

- [ ] Package only when the user asks. Then the BS hard rules apply:
  - push straight to main, with no PRs or feature branches [BS-R2]
  - nothing gates or slows a commit or push: no signing, no hooks, no required checks [BS-R1]
  - CI only reports [BS-R3]
  - the banned tools stay out [BS-R4], and the setup stays one-person lean [BS-R5]
- [ ] The destination is the user's call *(dilemma)*: the existing atlas repo `unsolved-mathematics`, which `ERDOS_142.md` says already tracks #142 (unverified here), or a new repo.
- [ ] Do the BS minimum core set: A01, A03, A06, A07, A08, A09, A10, A12, A24, A31, A32, B01, B02, B04, B05, B06, B07, B41, B43.
  - For this dossier, also do A22 (CITATION.cff), A39 (third-party licensing), B37–B40 (hashes, attestations, data checksums, audit trail), B42, B44 and B45, plus B22 if Lean is included.
  - Record every not-applicable item, with a reason, in `repo.yaml` (schema `repo-standard.schema.json`).
- [ ] Add the agent entry points [BS-A32]:
  - `AGENTS.md`, the canonical file
  - `CLAUDE.md` containing `@AGENTS.md`, and `GEMINI.md` containing `@./AGENTS.md`
  - `.cursor/rules/build-standard.mdc` (alwaysApply)
  - `llms.txt` and a generated `llms-full.txt`
  - never `.github/copilot-instructions.md`
- [ ] Start from the `repo-template/` files: CLAIMS.md, LIMITATIONS.md, REPLICATION.md, THIRD_PARTY_NOTICES.md, CITATION.cff, docs/verification.md, docs/run-log.md, docs/ai.md and docs/privacy.md. Audit with `scripts/audit-repo.sh` or `scripts/Audit-Repo.ps1`, which only report.
- [ ] Licence *(conflict)*: the template ships MIT as a placeholder to change deliberately [BS-A06]. The playbook recommends CC-BY-4.0 for text, Apache-2.0 for code and CC0 or CC-BY for data, with SPDX/REUSE headers [D§5.5; DC-35]. Copyright in AI output is a question for a lawyer [DF-3; D§10].
- [ ] No company or LLC may appear as author, affiliation or copyright holder, because no such entity exists [DF-1; D-RT; DC-31]. Setting the git identity is up to the user [BS-A23].
- [ ] Every piece of third-party material needs credit, a licence and the right to redistribute it [DC-24; BS-A39]. Here that means:
  - the OEIS b-files in `opus-dossier/data/`
  - the copied Lean files in `opus-dossier/sources/`
  - a preprint PDF and its full-text extraction, also in `opus-dossier/sources/`

  Link by DOI or arXiv ID instead of committing copies, unless the licence allows copies *(derived)*.
- [ ] Strip internal paths (drive letters, local folders) and secrets, and run a report-only secret scan [HL-F22; BS-A24].
- [ ] Release provenance:
  - a plain tag, never signed; the user's rule overrides G's GPG-signed tag [DF-5; DC-27]
  - `MANIFEST.sha256` [DC-25]
  - a GitHub artifact attestation, which needs a public repo [DC-28; BS-B38]
  - a Zenodo DOI only if its AI rule allows the deposit, otherwise OSF Preprints; HAL only with a real affiliation [DF-2, DF-18; DC-29]
  - a Software Heritage save and SWHIDs [DC-29]
  - a CITATION.cff that passes `cffconvert --validate` and carries the DOI and SWHID [DC-30; BS-A22]
  - ORCID updated by DOI [DC-31]
- [ ] Versioning [D§5.7; DC-39]:
  - the paper version matches the release tag and the DOI version
  - keep `ERRATA.md` and a `CHANGELOG`
  - cite the concept DOI for "latest" and the version DOI for a specific claim
  - note a withdrawal plan
- [ ] If Lean is packaged, Palomar's rules apply *(live 2026-11-29)*. Registration is a mechanical check, not peer review [D Palomar checklist step 5].
  - a public repo and the full 40-character SHA
  - exactly one lakefile, a pinned `lean-toolchain` and a committed `lake-manifest.json`
  - `Challenge.lean` at most 1,000 lines and 100 KiB (300 lines and 32 KiB preferred), importing only Lean core or the allowlisted Mathlib or Tau Ceti
  - `Solution.lean`, and `comparator.json` naming every compared declaration
  - every Lean file with a `module` header and at most 10,000 physical lines, generated certificates included; no `.lean` symlinks
  - Solution axioms limited to `propext`, `Classical.choice` and `Quot.sound`, so no `sorryAx`, `Lean.ofReduceBool` or custom axioms
  - conditional results stated as theorem hypotheses, not axioms
  - a `formalization.yaml` with authors, licence, maintainers, original or source-based, 1–2 arXiv categories, 1–8 MSC2020 codes, automation methods, review status, and an account of AI and human roles and of fidelity gaps
  - registration is permanent; cite a versioned Palomar ID
  - Palomar operators, GitHub and the model provider can read reviews, so put nothing sensitive in the notes
- [ ] Follow the release order [D§6; DC-43]: Zenodo DOI and Software Heritage → GitHub → blueprint → Palomar → Lean Zulip → OSF Preprints or a journal → ai.viXra.org last.
  - The blueprint, Palomar and Zulip steps apply only with a Lean formalization; otherwise record them as N/A.
  - arXiv needs a personal endorser in the category; never mass-request one [D§5.3; DF-14].
  - The ResearchGate mirror reuses the existing DOI.
  - ai.viXra.org comes last and is never the primary venue. It allows at most 4 replacements, and withdrawal does not remove the paper [D§6].
- [ ] Before any release, answer all 43 DC items with yes, or N/A with a reason. A "no" delays the release, never a commit [D§8].

## Conflicts and open items found during extraction

1. **conflict**: the taxonomies differ in count and in meaning. D uses six classes (bug, error, issue, problem, dilemma, conflict); BS-R7 uses ten. D calls the non-existent-entity name a "problem", while under BS-R7 that is an "error" (a wrong claim). Classify new findings with BS-R7, which also matches the user's wish to keep gaps, holes and blindspots. When quoting D, keep D's label.
2. **conflict**: the licence, MIT in the template [BS-A06] against Apache-2.0 and CC-BY-4.0 in D§5.5.
3. **conflict (open)**: Zenodo's AI rule against an AI-produced dossier [DF-2]. D notes that Palomar accepts AI-generated work.
4. **conflict (resolved by the user's rules)**: G recommends a GPG-signed tag and a blocking LeanParanoia gate. The user's rules forbid signing and gates, and LeanParanoia calls itself outdated. Use plain tags and a report-only `lake check --paranoid` [DF-5; G-VN; BS-R1].
5. **conflict**: according to D (Bloom's post of 6 Oct 2026), problem comments and proof claims are on hiatus and statuses are hidden. The live page on 2026-11-29 shows "Comments (1)" and "Proof claims (0)" links and a moderator route for proof expositions, and the fetched text has no status label. D's fact may be outdated; re-read the site FAQ before relying on either version.
6. **issue**: there are two "Opus dossier" locations, `opus-dossier/` at the project root and this folder. Say in this folder's index how they relate, without editing `opus-dossier/` *(derived)*.
7. **concern**: D§10 lists sharing with foreign models or collaborators as a question for counsel (EAR/ITAR), and DC-37 asks for an export-control self-screen. The content is pure mathematics; this file draws no legal conclusion.
8. **concern**: Palomar reviews are readable by its operators, GitHub and the model provider, and registration is permanent.
9. **dilemma**: release speed against the ten passes [DF-8; D-RT].
10. **dilemma**: which repository the dossier goes to (section e).
11. **gap**: the project-root listing of 2026-11-29 shows none of these: `CLAIMS.md`, a fidelity table with user sign-off, a prereg file, `DEVIATIONS.md`, a run log, or a project-wide `MANIFEST.sha256` (only `opus-dossier/MANIFEST.sha256` exists).
12. **hole**: D's 43-item checklist has no item on independence between models. Section (d) covers it *(derived)*.
13. **blindspot**: the exact identity of a modified open-weight model may be unrecoverable unless it was logged at run time.
14. **blindspot**: the user's standards are themselves AI-assisted working documents, not peer-reviewed [D export note]. They set the user's bar; they are not an outside authority.
15. **issue**: D's facts are dated 2026-11-22 to 2026-11-24, and venue and policy facts change. Re-check them before any release. Two were re-checked today (below).

## Freshness check (2026-11-29 PT)

- `https://www.erdosproblems.com/142` returned HTTP 200.
  - It shows the statement paraphrased above, last edited 27 Nov 2026, and a $10000 prize.
  - It links a formal statement (formal-conjectures, `main`) and OEIS A003002–A003005.
  - It shows "Comments (1)", "Proof claims (0)" and "Proof expositions (0)".
  - Its citation line printed "accessed 2026-11-30", the server's date, which is why the PT rule matters.
- `https://palomar-registry.org/how-to-submit` returned HTTP 200.
  - It confirms D's rules: the 40-character SHA, `module` headers, the 10,000-line cap, Challenge limits of 1,000 lines and 100 KiB, and the three standard axioms.
  - It adds rules: a preferred Challenge size of 300 lines and 32 KiB; generated certificates count toward the line cap; formalization.yaml needs arXiv categories, MSC2020 codes and an account of AI and human roles; conditional results are stated as hypotheses; machines should not drive the form; registration is permanent; cite versioned IDs.
