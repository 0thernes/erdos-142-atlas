# A subadditivity improvement for the linear degree-three relaxation of the three-term progression problem

The full linear round-two Sherali–Adams relaxation used by the atlas satisfies `SA_R2(n) < n/2` for **every integer n ≥ 33** and also for n = 27, 28, 29, 30 and 31. The atlas already exhibited rational upper certificates for n = 17, 18 and 19 and gave a sufficient threshold of 57. The argument below advances that sufficient threshold for this particular relaxation. Whether a comparable threshold appeared earlier in the literature is open in this review. [Original relaxation, definitions and public certificates](https://github.com/0thernes/erdos-142-atlas/blob/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md)

Let U(n) be the relaxation optimum on n consecutive sites. A feasible moment vector restricts to every subinterval. Splitting a word therefore gives U(a+b) ≤ U(a)+U(b). We have U(1) ≤ 1 from the variable bound and U(3) ≤ 2 from the single progression constraint. The six other block bounds used here have certificates in the same dual format.

| Block length | Upper bound | Positive certificate terms |
|---:|---:|---:|
| 10 | 137/27 | 116 |
| 12 | 6,083,753/1,000,000 | 224 |
| 16 | 8,000,009/1,000,000 | 476 |
| 17 | 20,715,833/2,500,000 | 508 |
| 18 | 43,538,257/5,000,000 | 517 |
| 19 | 22,829,073/2,500,000 | 585 |

The two new certificates use the published atom and progression-lift vocabulary and charge each residual coefficient using the Boolean moment bounds. SciPy proposed nonnegative multipliers. An independent invocation of the public verifier used Python integer arithmetic to check the resulting inequalities. In particular, the n=12 certificate gives an upper bound with positive slack. [10-site dual](sa_N10.json) · [12-site dual](sa_N12.json) · [Published integer verifier](https://github.com/0thernes/erdos-142-atlas/blob/7282a08d687ebcd5d0a5a70c54d48717166b8102/neon4-dossier/lab/verify_sa_round2_certs.py)

For each n from 33 to 49, minimize the sum of the table bounds over disjoint contiguous blocks, also allowing lengths 1 and 3. Write B(0)=0. For n>0 take the minimum of B(n−k)+u(k) over allowed lengths k≤n. Subadditivity gives U(n) ≤ B(n). Every margin n/2−B(n) in this base interval is strictly positive. The smallest is exactly 624,213/5,000,000 at n=42, realized by lengths 12+12+18. Once n≥50, removing a block of length 17 reduces to a smaller n≥33. The positive 17-block margin preserves strictness and completes the induction. The five individual lengths 27 through 31 use 10+17, 10+18, 10+19, 12+18 and 12+19. The block calculation at n=32 gives 16.000018, so this argument leaves that particular comparison undecided. This is a finite-relaxation improvement and the unrestricted asymptotic formula in Erdős #142 remains open.

With Python 3.9 or later, put the two extra dual files beside the replay script and run from that directory. The atlas checkout supplies the published verifier and the four larger-block duals.

```sh
git clone https://github.com/0thernes/erdos-142-atlas.git atlas
git -C atlas checkout --detach 7282a08d687ebcd5d0a5a70c54d48717166b8102
python -B verify_sa_blocks.py atlas
```

The replay checks the six duals, emits every base decomposition and asserts the exact smallest margin. The optional generator takes the published verifier file path, a block size and an output JSON path. Only the generator requires NumPy and SciPy. [Standard-library replay](verify_sa_blocks.py) · [Optional multiplier search](propose_sa_block.py)

