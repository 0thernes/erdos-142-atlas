# MORQ71CountingBridge — Every-N Container-Counting Bridge & Bad-Scale Barriers (Dossier Point 37)

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)
- **ORCID:** `0009-0006-8168-9648` · **Email:** `0_0@0thernes.art` · **GitHub:** `https://github.com/0thernes`
- **Epistemic Status:** Preprint — not peer reviewed. Erdős Problem #142 and unconditional every-$N$ Morris–Ortega–Rué Question 7.1 remain open.
- **Lean Toolchain:** Zero-Mathlib Lean `v4.35.0` (`autoImplicit = false`, `-DwarningAsError=true`, `lake env leanchecker --fresh` PASS on `MORQ71CountingBridge`, `Solution`, `NonVacuity`; 25/25 audited declarations strictly within `[propext, Classical.choice, Quot.sound]`, 18/25 choice-free).
- **Independent Oracle:** `python verify_mor_q71.py --controls` (verifies $k=3, N=1..18$; $k=4, N=1..14$; dyadic telescoping; bad-scale product bound; rejects 3/3 adversarial false controls).
- **Preprint & arXiv Bundle:** `paper.pdf` (0 overfull hboxes) · `arxiv_submission.tar.gz`.
