# Density-adaptive iteration for an explicit integer four-term progression bound

Alexander S. Donahue (ORCID 0009-0006-8168-9648), with AI-assisted formalization. Private research note, 25 December 2026.

## Result
Write A for a nonempty subset of the integer interval [0,N), N >= 2, with no nontrivial four-term arithmetic progression. Define D=floor(N/|A|)+1 and L(N)=floor(log2(floor(log2 N))). The new Lean statements prove

* L(N) <= B(D), where B is an explicit recursive natural-number budget;
* L(N) <= 2^62785 D^10100 (floor(log2 D)+1);
* L(N) <= 2^62785 D^10101.

The preceding verified weighted proof gave L(N) <= 2^66822 D^10102. The pure-power exponent decreases by 1 and its prefactor by a factor 2^4037. The mixed logarithmic form is asymptotically stronger than the pure-power one. These are explicit improvements of our formal Gowers-type log-log proof; they do not improve Green–Tao's stronger integer log-scale asymptotic bound, determine r4, or solve Erdős #142. The balanced U3 input D-power remains 21. K=1, C=2 are open explicit all-N goals for this method, not claims of attainment.

## Derivation
Use the actual weighted density-increment theorem in WeightedR4. At density at least 1/D let i(D)=4*gowersKC(D+1), b(D)=log2(gowersLogThreshold(D+1))+5, s(D)=log2(2*gowersScaleDiv(D+1))+2, with integer floor logs. If N is too small for an increment, L(N)<=b(D). Otherwise the next genuine integer progression has log-log cost at most s(D), retains 4-AP-freeness, and gains at least 1/i(D) in density.

For every D=d+1>=2, set F(d)=floor(i(D)/(D*d))+1. Starting at density 1/D, after F(d) increments the density exceeds 1/d because F(d)/i(D)>1/(D*d). If an increment stops early, use the threshold bound. At d=1, a fully occupied integer interval avoiding four-term progressions has length <=3. Thus induction on D and on the number of increments establishes

B(1)=1; B(D)=B(D-1)+b(D)+F(D-1)*s(D).

No assumptions about a fractional density becoming exactly representable are needed: QRat compares exact cross products and the current witness can exceed the target.

The input bounds in the previous checked proof are gowersKC(t)<=2^56700 t^10101 and gowersScaleDiv(t)<=2^113140 t^20160. Since 2(D+1)<=3D for D>=2 and 3^10101<=2^16162 (from 3^5<=2^8), (D+1)^10101<=2^6061*D^10101. Hence i(D)<=2^62763 D^10101. The inequality D<=2d supplies F(d)<=2^62765 D^10099. Separate log estimates give b(D),s(D)<=2^18(log2 D+1). A uniform stage bound is 2^62784 D^10099(log2 D+1). All previous stages are bounded by the envelope at D, so B(D)<=2^62785 D^10100(log2 D+1), including the base cost. Finally log2 D+1<=D. These are the exact floor-log versions of the estimates, with no floating-point substitution.

## Certificate and limitations
AdaptiveR4.lean imports the hash-bound WeightedR4 construction and implements the all-N adaptive induction. AdaptiveBounds.lean proves the explicit cost envelopes. The sibling weighted certificate archive contains the source dependencies, prior audit and portable rebuild instructions. Rebuild instructions in this packet use that archive; no full clean-source rebuild of the earlier imported project is claimed for this pass. The independent replay tests stage arithmetic on D=2..128 and 5,000 exact rational transition fixtures, with two insufficient-fuel controls. This is not finite testing in place of the Lean proof.

Next: a qualitatively better integer recurrence (scale losses additive rather than multiplicative in log N) and stronger inverse-theorem parameters. The previous thinning obstruction shows uniform D-power <8 is impossible for the particular balanced U3 input bound, not for all possible strategies. The K=1, C=2 finite-density bands can be studied separately.

## Published packet replay
See [packet index](../README.md) for the normalized source bundle. Historical references to ZIPs, PDF, build logs and third-party snapshots refer to the original research receipt, not files distributed here. Original source hashes and normalized publication hashes are separate.
