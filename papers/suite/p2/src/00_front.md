---
title: "Methods, Verification and Audit Dossier for the Erdős #142 Atlas: How Every Claim Was Produced, Checked, Cross-Reviewed, and Could Be Refuted"
subtitle: "Erdős #142 Atlas paper series, P2 (atlas release v{{version}})"
author:
  - "Alexander S. Donahue (0thernes), maintainer"
  - "Independent researcher (no institution); ORCID 0009-0006-8168-9648"
  - "Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas"
  - "Not peer-reviewed; no human mathematician has checked the arguments it describes"
  - "Licence: Apache-2.0 (repository); OEIS data CC BY-SA 4.0"
date: "30 November 2026 (US Pacific, UTC−8)"
abstract: |
  **In brief.** This paper explains how every result in the series was produced and checked: which programs computed it, which independent program or proof assistant re-checked it, what would refute it, and how a reader can reproduce or authenticate the files. It contains no new mathematics.

  This paper documents the process behind the Erdős #142 atlas (`0thernes/erdos-142-atlas`, release v{{version}}, build commit `{{commit}}`) so that a reader can decide how far to trust each result reported in the main white paper [P1] without trusting any of the AI systems that produced it. It defines the evidential vocabulary precisely; in particular, **"certified" means that a machine-checkable certificate exists in the repository and an independent program re-checks it in exact arithmetic, or that the Lean kernel accepts a proof. It never means human peer review, which no result in the atlas has had.** It then describes the research process (seats, registers, merge and deduplication), the test and continuous-integration ladder, the certificate formats and the exact commands that re-check them, the cross-model and independent-implementation reviews, a falsification table that states for every headline claim what observation would refute it, the reproducibility and authentication chain (file manifests, release tags, build-provenance attestation), the threats to validity, and a full disclosure of AI use. Counts quoted from the registers are generated from the repository at build time (`papers/suite/generated/facts.json`).

  **Keywords:** research integrity; verification; certificates; Lean 4; Sherali–Adams; reproducibility; provenance; AI-assisted mathematics; falsifiability.

  **MSC 2020:** 68V15 (primary); 11B25, 68V20, 90C05 (secondary).
---

\newpage
