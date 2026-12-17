# Eleven-term progression transversals

**Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)**

[Paper](Threshold11.pdf) · [LaTeX](Threshold11.tex) · [Main proof](Final11.lean) · [Extremal sizes](Exact11.lean) · [Replay](verify11.py)

The finite result concerns the instance p = 11 of Maran, Reddy, Sharma and Tripathi's [Conjecture 4.2](https://doi.org/10.1216/RMJ-2018-48-3-885). On [1,112] there is a 12-site transversal of the eleven-term arithmetic progressions. On [1,113] every transversal has at least 13 sites. The equivalent mixed threshold is w₂(11,13) = 113. The largest progression-free subset has size 100 for each length from 110 through 113.

The computational contribution is a compact Lean proof of this particular threshold. The [earlier computation](https://github.com/0thernes/erdos-142-atlas/tree/250907b64780d6dceaee4e4ff238b8126fae35b9/lab/prime_thresholds) already predicted the value. This package makes no claim about priority, any other prime or the general asymptotic in Erdős problem 142.

## Clean replay

Run in this directory with Git, Python 3.10 or later and Lean 4.35.0 available through elan. Use a clean MRST dependency checkout and build its library from source. Choose a fresh path for `MRST_ROOT`. The following example uses a sibling folder.

```sh
export MRST_ROOT="$(pwd)/../mrst-source"
git clone https://github.com/0thernes/erdos142-mrst-all-prime.git "$MRST_ROOT"
git -C "$MRST_ROOT" checkout --detach bc1decf57c303804575d6f3299f13d32f3135555
(cd "$MRST_ROOT" && lake build MRST.SmallPrimesCore)
python verify11.py
```

In PowerShell, set `$env:MRST_ROOT` to the absolute path of the same checkout. The replay script builds one file at a time, writes per-module logs and hashes, and rejects nonzero exits, warnings, missing axiom reports or reports containing a dependency outside `propext`, `Classical.choice` and `Quot.sound`. For an interrupted local run, `python verify11.py --resume` reuses unchanged artifacts. Use the default clean replay for independent validation. The proof terms are checked inside Lean. No third-party Python package or external solver is needed.

## What to inspect

- [Words11.lean](Words11.lean) proves that four adjacent singly occupied full blocks force a constant offset. It also verifies that the lists of admissible words cover every necessary local case.
- [Mask11.lean](Mask11.lean) packs progression incidences into natural numbers. If an option survives all mandatory progressions of the original checker, every required bit is set. Therefore a rejecting search recurses on every surviving option. Induction constructs an original `BlockCert` accepted by the pinned MRST checker.
- The eleven `MaskRow*.lean` modules contain the ordered parts. For every pair 0 ≤ x ≤ y ≤ 10, Lean checks both that the parts match the prescribed occupancies and that the search rejects. Their order is untrusted and can change search time.
- [Final11.lean](Final11.lean) uses all 66 cases and the imported soundness theorem. Its final statement quantifies over every Boolean indicator on the natural numbers, restricted by the progression and counting predicates to the finite interval.
- [Exact11.lean](Exact11.lean) derives the four lower bounds by adding endpoints and establishes equality using the canonical witnesses. The complements give the exact progression-free sizes.

The source and checker code are Apache-2.0. The paper is CC BY 4.0. This is an unrefereed, AI-assisted research package.
