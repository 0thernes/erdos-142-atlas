# A 20-site dual certificate and a uniform block bound for the linear round-two relaxation

**Subsequent result.** New rational duals at 22 and 23 close the 22–26 gap in this historical block argument. For n≤16 the integral optimum is at least n/2. Prefixes of the zero-based ternary-digit construction {0,1,3,4,9,10,12,13} suffice except at n=9, where {0,1,5,6,8} works. Integer feasible sets lift to feasible moments. Thus 17 is the first length below one half. The 23-site bound gives limiting density at most 109452849/230000000. [New certificates](../../grok-dossier/tsotchke-lab/README.md)

Let U(n) denote the atlas’s full linear round-two Sherali–Adams optimum for the three-term arithmetic progression hypergraph on n consecutive sites. We obtain **U(20) ≤ 1,198,211/125,000 = 9.585688**. Thus the limiting relaxation density is at most **0.4792844**, and **U(n) < n/2 for every n ≥ 27**. Individual certificates and a short averaging argument also establish strictness for n=17 through 21. This advances the atlas’s November 30 bounds of 0.48061206 and n≥57. These statements concern a specific linear relaxation. Unrestricted Erdős #142 remains open. Historical priority beyond the project has not been established. [Published relaxation, definitions and earlier certificates](https://github.com/0thernes/erdos-142-atlas/blob/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md)

The program uses Boolean moments of degree at most three, nonnegative three-variable atoms, zero moments on occupied progressions and the specified degree-three lifts of progression inequalities. Restricting feasible moments to any affine copy of a shorter interval preserves every constraint. In particular U(a+b) ≤ U(a)+U(b) by splitting an interval. U(1) ≤ 1 follows from the variable bound and U(3) ≤ 2 from its sole progression. These and the following rational block bounds suffice.

| Block length | Upper bound | Positive dual multipliers | Provenance |
|---:|---:|---:|---|
| 10 | 137/27 | 116 | Additional dual |
| 12 | 6,083,753/1,000,000 | 224 | Additional dual |
| 16 | 8,000,009/1,000,000 | 476 | Published dual |
| 17 | 20,715,833/2,500,000 | 508 | Published dual |
| 18 | 43,538,257/5,000,000 | 517 | Published dual |
| 19 | 22,829,073/2,500,000 | 585 | Published dual |
| 20 | 1,198,211/125,000 | 674 | Additional dual |

SciPy proposed nonnegative multipliers for the three additional certificates. The published verifier independently reconstructed the atom and progression inequalities, multiplied and added integer coefficients, and bounded residuals using the Boolean moment constraints. It verified the stated upper fractions exactly. The 20-site bound applies even when the relaxation optimum is fractional. [10-site dual](sa_N10.json) · [12-site dual](sa_N12.json) · [20-site dual](sa_N20.json) · [Published integer verifier](https://github.com/0thernes/erdos-142-atlas/blob/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/lab/verify_sa_round2_certs.py)

For each n from 27 to 43, minimize the sum of these block bounds over contiguous partitions, also allowing lengths 1 and 3. Set B(0)=0. For n>0 take the minimum of B(n−k)+u(k) over the allowed lengths k≤n. Subadditivity gives U(n) ≤ B(n). Every margin n/2−B(n) in the base interval is positive. The smallest is exactly 9,422,509/67,500,000 at n=27, realized by 10+17. At n=32 the lengths 12+20 give U(32) ≤ 15.669441. For n≥44, remove a block of length 17 and use induction on the remaining length n−17≥27. The strict 17-site upper bound completes the proof. Repeating 20-blocks and bounding the remainder by its length gives limsup U(n)/n ≤ U(20)/20 ≤ 1,198,211/2,500,000. Subadditivity ensures this limit exists.

The additional n=21 inequality follows by averaging five affine restrictions on sites 0,…,20. Take {0,10,20}, 0,…,9, 11,…,20, 0,…,19, and 1,…,20. Every site is counted three times. Hence 3U(21) ≤ 2 + 2(137/27) + 2(1,198,211/125,000), yielding U(21) ≤ 10.439842 after rounding upward. This note leaves the individual lengths 22 through 26 undecided.

### Reproduction

Use Python 3.9 or later. Keep the three additional dual files beside the replay script. The checkout supplies the published verifier and the four original dual files.

```sh
git clone https://github.com/0thernes/erdos-142-atlas.git atlas
git -C atlas checkout --detach 7282a08d687ebcd5d0a5a70c54d48717166b8102
python -B verify_sa_blocks.py atlas
```

The standard-library replay checks all seven duals, the 21-site covering multiplicities, the exact minimum margin and every base decomposition. The optional generator takes the published verifier file path, a block size and an output JSON path. Only the generator requires NumPy and SciPy. [Exact replay](verify_sa_blocks.py) · [Optional multiplier search](propose_sa_block.py)

