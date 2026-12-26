# How much of the first Elsholtz–Roth floor must be removed?

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

## Reading copies

| Paper | Source and formal scope |
|---|---|
| [A four-site obstruction · 4 pages](FourSite.pdf) | [TeX](FourSite.tex) · [FourSite](FourSite.lean) covers the pointwise obstruction. |
| [The cost of thinning · 4 pages](Seam.pdf) | [TeX](Seam.tex) · [Seam](Seam.lean) gives the deletion lower bounds. [Hinge](Hinge.lean) gives the first-floor construction. The paper takes the infimum. |

For these reading copies, run `python -I -B scripts/render_lab_papers.py paper-output` from the Atlas root with Python 3.12, Tectonic 0.17.0 and a fresh output directory. The [renderer](../../scripts/render_lab_papers.py) checks the archived TeX digests, then adjusts the last page height in a temporary copy of Seam. It also renders the [progression papers](../erdos142_sa_suite/README.md). The original sources and their identifiers below are unchanged. The [repository inventory](../../MANIFEST.sha256) covers the PDFs. TeX distributions and fonts can affect the output bytes.

## What is proved

**FS67 · gap · proof-checked.** Neither exact domain in [Elsholtz and Roth, Remark 6.7](https://arxiv.org/html/2611.40206v1#S6) admits a real-valued pointwise potential. [FourSite.tex](FourSite.tex) and [FourSite.lean](FourSite.lean) treat the full parameter ranges, including the endpoints. The proof allows unbounded functions and uses the original convention that endpoints may coincide.

**Quantitative thinning · gap · proof-checked.** For $1/4\le\gamma\le1/2$, let $D_\gamma(M)$ be the infimum of the area removed from the first floor $E(\gamma)$ to admit a measurable potential with values in $[0,M]$. For $M\ge9/4$ the two estimates give

$$
\frac{1}{2048(6M+1)}\le D_\gamma(M)\le\frac{1}{8(M-5/4)}.
$$

[Seam.lean](Seam.lean) gives the lower bound for every $M\ge0$. It allows arbitrary deletions and uses only distinct endpoints, zero vertical carry and horizontal circle cost. The same lower bound holds on the two planar zones of $R_\beta$. Multiply it by $7/32$ for the high zone of the three-dimensional example. The proof uses outer measure.

[Hinge.lean](Hinge.lean) constructs a measurable potential for the full Euclidean law on a thinned first floor. Its bound grows linearly in inverse gap width, improving the quadratic dependence in Lemma 6.3(b). [Seam.tex](Seam.tex) deduces the uniform order $1/M$ by taking the infimum. The sharp constant, matching upper bounds for the larger examples and control across an increasing number of floors remain open here. These results leave the leading integer exponent constant unchanged and [Erdős #142](https://www.erdosproblems.com/142) open.

## Verification

The sources are independent of the dependency-free Lean core and import Mathlib. They were originally checked in Lean Web (`4.37.0-rc2`, unpinned) and have since been **independently replayed locally against a pinned Lean + Mathlib toolchain**:

- **Lean toolchain:** `leanprover/lean4:v4.37.0-rc1`
- **Mathlib commit:** `c47f9ad906c5ec32a953f99911b446cd26dcc123` (`https://github.com/leanprover-community/mathlib4`)
- **Replay result (14 December 2026):** `FourSite.lean`, `Seam.lean`, and `Hinge.lean` all compiled with exit code `0`, zero warnings/errors, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

In a Mathlib project pinned to the above commit (see `lean-toolchain` and `MATHLIB_PIN.txt`), run

```sh
lake env lean FourSite.lean
lake env lean Seam.lean
lake env lean Hinge.lean
```

| Namespace | Declarations checked by `#print axioms` |
| --- | --- |
| FourSite | `noE`, `noR`, `noTower` |
| Seam | `firstFloor`, `planar`, `tower` |
| Hinge | `full`, `range_bound`, `area`, `achieves` |

The dependency reports contain only `propext`, `Classical.choice` and `Quot.sound`. The manuscripts explain the identification of the source domains and the infimum corollary. Run pdfLaTeX twice on each manuscript. Both contain their bibliographies.

## Provenance

[Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25116121) · [All versions](https://doi.org/10.5281/zenodo.25116120)

[Source revision](https://github.com/0thernes/erdos-142-atlas/tree/e9980cffe3a20f61b65b420c5f532d7771f943a4/lab/remark67) · `swh:1:rev:e9980cffe3a20f61b65b420c5f532d7771f943a4`

The [Dossier v2.1.2 DOI](https://doi.org/10.5281/zenodo.24851292) identifies the earlier Dossier release. The five files below are a separate work. Intrinsic [SWHIDs](https://www.swhid.org/) identify the exact Git objects. An archive visit and date require separate evidence.

| File | Content SWHID |
| --- | --- |
| [FourSite.lean](FourSite.lean) | `swh:1:cnt:f9985871b1a89a38b6a9f4b1ae0018bc72692d31` |
| [FourSite.tex](FourSite.tex) | `swh:1:cnt:32702a18b5398f58d131d4826a65ece21cc6752b` |
| [Hinge.lean](Hinge.lean) | `swh:1:cnt:de3d0185aacd1603bb0be4387721a652a92cfaf6` |
| [Seam.lean](Seam.lean) | `swh:1:cnt:7a1a82e2c8e8f3e441df4045d7534060a1ac7b0c` |
| [Seam.tex](Seam.tex) | `swh:1:cnt:e36767f7480d093b0fe7064bb8ba1a50c2ff6433` |

SHA-256 of the five UTF-8 sources with LF line endings

```text
65e7e9a6a0fc7bc0f1e1d75f759efb9f5c9c3ddab9dd9b91a32b83a8bfa5acb6  FourSite.lean
87e437bf727289bfc496e70c94fc30424b5a5640e4b0d79d5be3a075fc2a2a9b  FourSite.tex
d5e9974512e82ddc9ee8eadea26409ca8a59dfa76a830042fdd1818eafe6ef5f  Hinge.lean
f3f12a9823da60b2cb9bbd083c2d0a33dff02a409ebbb461a20782857c5cead3  Seam.lean
9c853c0046d27591a33f749dc99bf7a0d1c369e9d8d1b03a8fc1b0f1c926ebda  Seam.tex
```

The manuscripts acknowledge AI assistance. No independent peer review or priority claim is implied. The Atlas license is Apache-2.0.
