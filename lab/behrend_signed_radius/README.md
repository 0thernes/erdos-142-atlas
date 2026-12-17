# Signed affine Behrend kernels

**17 December · Proof-checked extension.** The [unequal-weight study](https://github.com/0thernes/erdos-142-atlas/releases/tag/behrend-v1.1.0) gives the least low-mean coefficient 5/4 and then the least peak coefficient 5/12 at that mean. For signed products the upper prefactor falls from 7/2 to 8/3. The joint spectral radius remains 1/2. The study ZIP includes the standalone Lean source, both final axiom reports, the paper, and 6,305 rational cut checks. The original equal-weight result below is unchanged.

**BDL4 · proof-checked · gap** · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Three-page verification note](radius.pdf) · [LaTeX](radius.tex) · [Standalone Lean source](SignedRadius.lean) · [Verification log](verification.txt)

How much can changing the initial data affect a tower after many stages? For a signed difference of supremum norm at most one, the worst output over all allowed sequences of $n$ affine cuts lies between $2^{-n}$ and $(7/2)2^{-n}$ for every $n\ge1$. The exponential rate is exactly $1/2$. The low indicator forces the sharp common weight $5/4$ in the equal-weight family. The high indicator gives the lower product bound.

This extends the verification of Theorem 2.1 of [Uniform contraction and the depth limit of affine Behrend towers](https://doi.org/10.5281/zenodo.25120437). The [original archive](https://archive.softwareheritage.org/swh:1:dir:5101d9a75e8ce2205771a68d7677f40cbfd284d8/) preserves the preprint and its earlier verification. This companion has a separate source identifier, `swh:1:cnt:ed15fb700243bfdd88990c049da16d97038a2a59`. A content identifier can be calculated before archival ingestion.

## What the proof checks

| Lean declaration in namespace Tower | Mathematical content |
|---|---|
| `Data.Regular.smooth` | The two outputs are continuous after a single step on locally integrable representatives. |
| `signedSharp` | The common weight inequality holds for all signed inputs with essentially bounded low branch and integrable high branch exactly when the weight is at least $5/4$. |
| `signedUpper`, `signedLower` | Every cut sequence satisfies the upper bound on both branches, and one repeated cut on a specific unit input attains the lower bound. |
| `productSandwich`, `jointRadius` | The output supremum is over a nonempty bounded set at every positive length. The $n$th roots converge to $1/2$. |

The file uses real functions with almost-everywhere bounds and actual integrals. The note explains the change of variables and the identification with the usual quotient-space operator norm. The depth optimization in the [full paper](../behrend_depth_limit/joint.pdf) and transfer to integer sets are separate questions. This work does not give an asymptotic formula for [Erdős #142](https://www.erdosproblems.com/142) or establish numerical priority.

## Replay

Run `lean -j1 -DwarningAsError=true SignedRadius.lean` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` on LEAN_PATH. Only Mathlib imports are needed. The 54 named theorem declarations include 34 from the earlier source and 20 added here. The axiom report lists only propext, Classical.choice and Quot.sound. Build the PDF with `tectonic radius.tex`. This AI-assisted verification awaits independent review.
