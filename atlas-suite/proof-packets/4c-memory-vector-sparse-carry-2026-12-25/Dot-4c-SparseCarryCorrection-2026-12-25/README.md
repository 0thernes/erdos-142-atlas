# Sparse one-sign carry correction with subexponential redundancy

Analytic constructive sufficient condition, not an achieved density-rate improvement. No Lean, no global no-go.

## Exact finite theorem

Let B≥2,d≥2 be integers and S a subset of the base-B digit words of length d (least-significant digit first), interpreted as integers in [0,B^d). A proper integer 3AP (x,y,z) has x+z=2y, x!=z. Write residuals delta_i=x_i+z_i-2y_i for i=0,...,d-1. There are uniquely determined signed carries c_0,...,c_d with c_0=c_d=0 and

 delta_i=B*c_(i+1)-c_i.

Indeed the partial base-B integer residual sum through i is divisible by B^(i+1) since the complete residual vanishes. Dividing gives c_(i+1). With c_0=0, induction gives |delta_i+c_i|≤2B-1<2B, so integral c_(i+1) is in {-1,0,1}. Conversely this recurrence and endpoints imply the exact integer midpoint identity by telescoping. Assume every proper integer AP in S has at most s negative internal carries. This does not forbid positive carries or require a digitwise product.

Take any prime q>d with q not dividing B-1. Keep a largest class of the digit-sum checksum sum_i x_i modulo q. For any AP in that class, sum delta_i=(B-1) sum_(i=1)^(d-1)c_i is zero modulo q. Since q>d and |sum c_i|≤d-1, sum c_i=0 as an integer. Thus each sign count is ≤s and support size ≤2s.

Let t=min(2s,d-1). Put M=sum_(k=1)^t 2^k binom(d-1,k), and Q a prime > M, with Q≥2. For any nonzero vector of internal signed carries of support ≤t, the associated residual vector delta(c) is nonzero modulo Q: if j is the largest index with nonzero c_j, then delta_j=-c_j=+-1. Choosing a_i independently uniform in F_Q, the dot product sum a_i delta_i vanishes with probability exactly 1/Q. By union bound the probability that at least one of the M carry vectors vanishes is ≤M/Q<1. Hence fixed weights a_i exist simultaneously detecting every vector. They may be found by finite search; no computational efficiency claim.

Keep a largest residue class of weighted digit sum sum a_i*x_i modulo Q inside the first class. For any AP now, the associated carry vector has support≤t, and its residual checksum vanishes. Detection forces c=0 and hence all coordinate residuals zero. Retain a largest exact square-score level sum_i x_i^2 among that class; at most d(B-1)^2+1 levels occur. Coordinatewise midpoint gives

 (sum x_i^2 + sum z_i^2)/2 - sum y_i^2 = sum ((x_i-z_i)/2)^2.

Equality of the three levels makes every digit equal and contradicts properness. So the retained set is genuinely integer 3AP-free, of size at least

 |S| / [ q Q (d(B-1)^2+1) ].

For s=0 the second checksum is unnecessary (Q replaced by 1): signed balance already forces zero carries. All class pigeonholing is sequential, not independence.

## Uniform redundancy estimate

For log B=O(d), choose k=ceil(2 sqrt(log2 B)+2). Bertrand's postulate yields distinct primes q_j in (2^j d,2^(j+1)d), j=0,...,k-1. Their product exceeds 2^(k(k-1)/2)>B-1, so at least one does not divide B-1. It is q>d with log2 q≤log2 d+k=o(d). The same proof applies log B=o(d^2) and d→infinity. Bertrand's postulate is classical and exact; no prime-gap assumption.

When s=o(d), t=o(d). For t≥1 with t<d/2,

 M ≤ t (2 e d/t)^t

by binomial estimate and monotonicity of k → (2 e d/k)^k for k≤t. Bertrand gives prime Q≤2(M+1); thus log2 Q=O(log d+t log(d/t))=o(d). The s=0 case is immediate. The two checksums cost only 2^{o(d)} multiplicative loss, while full square-score selection costs ≤d B²+1.

## Conditional all-scale bound

Suppose a uniform growing-base family S(B,d) has |S|≥B^d * lambda^d * 2^{-o(d)} with fixed 0<lambda<1 and s=o(d), at least for all B,d along log B comparable to d. Then the preceding explicit selection yields log2(B^d/|A|)≤d log2(1/lambda)+2 log2 B+o(d)+O(log d). For every large integer N choose d nearest sqrt(2 log2 N/log2(1/lambda)), and B=floor(N^(1/d)). Then B^d≤N and N/B^d≤ (1+1/B)^d=1+o(1); log2 B=(log2 N)/d+o(1). This gives C4c≤sqrt(8 log2(1/lambda)), the same leading coefficient as a completely carry-free box of the same volume rate.

In particular a genuinely uniform sparse-one-sign family with lambda>1/sqrt(2) would suffice for sub-2. This packet proves only the correction and conditional bridge: no such improved family is supplied. A selected arbitrary fixed-base example or individual finite N does not meet the hypotheses.

## Controls and scope

verify.py checks actual exact integer midpoint triples, the recurrence and sign balancing, detection weights on sample sparse vectors, and the full checksum-square extraction. The reassuring finite case is deliberately not a rate claim. Product of independent blocks carrying a proper AP with a negative internal carry will replicate its negative carries at positive linear rate by concatenation of that AP, with zero boundary carry between blocks. Thus the sought sparse-one-sign property must come from a truly correlated constraint (or already zero negative carry), rather than unrestricted repetition of a dirty block. This is not a theorem against arbitrary partial subfibers or optimal constructions.

Source: Bertrand's postulate (elementary classical prime existence theorem); all other arguments are explicit finite arithmetic, counting and pigeonhole.
