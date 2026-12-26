# Parity-code small-ball construction and packing obstruction

Independent mathematical research, 26 December 2026 UTC. No unrestricted 4c lower bound, no publication.

## Exact digit theorem

Let B≥2 be even, n≥1, and digit word X=(x_0,...,x_{n-1})∈{0,...,B−1}^n encoded least significant first. Let a common center m∈R^n, squared radius Q, and C⊂{0,1}^n be a binary code. Form S from all words of parity label in C with ||X−m||²=Q. Define R=√Q/(B−1). An ordinary integer AP X,Y,Z has unique integer carries

  X_i+Z_i−2Y_i = B c_{i+1}−c_i, c_0=c_n=0, c_i∈{−1,0,1}.

Taking parity at i gives x_i xor z_i = c_i mod2 (since B even). Consequently endpoint labels agree iff all carries vanish. Any coordinatewise midpoint among vectors with common squared radius has equal endpoints by the parallelogram identity.

Otherwise let k=# {i:c_i!=0}, precisely endpoint Hamming distance. The reverse triangle inequality on the two shifted n-vectors of carries gives ||X+Z−2Y|| ≥ (B−1)√k, while equal radius and the triangle inequality give ≤4√Q. Thus all surviving proper APs have endpoint parity Hamming distance at most 16R². If the minimum code distance is strictly greater than 16R², no proper AP survives. For a single parity label the distance condition is vacuous.

The same construction works for subsets of a centered radius ball followed by an exact squared norm layer, with the same uniform upper bound on Q. This is a real proper AP-free construction, not a claim that every dense code label choice works.

## Exact continuous packing ceiling for this guarantee

Normalize digits by B−1. Fix the centrally centered unit cube [-1/2,1/2]^n and K = cube ∩ {v:||v||≤R}. For binary code C with minimum distance >16 R², put one translated 2K at every c∈C in the torus R^n/(2Z)^n. Each 2K lies in [-1,1]^n and is injective mod2 up to boundary measure zero. If two different code labels' translates meet, then their label difference modulo2 is represented by a vector w=a−b with a,b∈2K. On every coordinate with distinct code bits, w_i is an odd integer, so ||w||² ≥ Hamming distance >16R². But ||a−b||≤4R, contradiction. Thus the translated domains are disjoint (up to boundaries); counting Haar volume gives

  |C| * 2^n vol(K) ≤ 2^n,
  (|C|/2^n) vol(K) ≤ 2^(−n).

In particular, increasing code-label entropy forces shrinkage of the normalized ball, and cannot improve the leading per-digit density above half using this sufficient certificate. This is stronger than a Hamming sphere-packing estimate and does not presume the best code size.

## Growing-base discrete bound (uniform in n)

The preceding continuous argument alone cannot be used to claim an asymptotic discrete density without an explicit error bound. Here is a direct bound by disjoint digit cells, including centers not exactly represented.

Use the natural normalized spacing 2/(B−1) of individual parity digits. For a fixed parity pattern, attach to each normalized digit point in the radius ball the centered cube of side 2/(B−1). Their interiors are disjoint. These small cubes lie in an enlarged coordinate cube [-1/2−1/(B−1),1/2+1/(B−1)]^n and radius ball R+√n/(B−1) (assume common center at the digit cube center; shifted centers with the same packing condition require separate endpoint analysis). Write t=1+2/(B−1), K' = (1/t) times this enlarged set; K' lies in unit cube and radius R'=(R+√n/(B−1))/t. The volume expansion costs at most t^n, but the strict code separation for R does NOT automatically hold for R'. Therefore the simple continuous-to-discrete comparison is rigorous only if the input certificate includes the extra slack min dist >16 R'²; such slack is automatic for a fixed positive relative distance margin and B→∞, not in the vanishing-gap case.

Under that slack, for each parity pattern the number of points in ball is ≤ ((B−1)/2)^n t^n vol(K'). Sum over C, apply the packing ceiling, and divide by B^n:

  ball density ≤ ((B+1)/B)^n 2^(−n).

For B exponential in n this is 2^(−n+o(1)). This bounds the parent-ball density guarantee, not the cardinality of the largest selected norm level directly by an additional B^−2 factor. In particular it excludes any improved claim based solely on gaining parent digit density in this proof architecture. It does NOT exclude a more concentrated norm distribution, an alternative score, an engineered partial-fibre selection, label-dependent shapes, or a construction which directly proves a sharper AP exclusion without the radius-distance sufficient condition.

For comparison a single parity label and unconstrained full support has parent density 2^−n. Integer centered norm shell pigeonhole loses at most n(B−1)^2+1, giving an all-N leading coefficient 2√2 on the usual d~√(2 log2 N), even radix floor schedule. Thus no rate improvement over this classical control has been identified.

This proposal deliberately limits itself to the radius-distance code separation gate. A nonlocal score allowing the AP midpoints to occupy different selectively trimmed parity strata is an actual remaining problem.
## Stronger exact discrete packing in bases B congruent 2 mod4

The continuous-to-discrete slack issue can be avoided completely for B=2M, M odd. Let T be ANY set of digits obeying common ball ||X−m||²≤Q, arbitrary center m∈R^n, and parity code C. For each X with label c define u_i=(x_i−c_i)/2∈{0,...,M−1}; set

  J(X)_i = u_i+((M+1)/2)c_i mod M.

If J(X)=J(Y) and c=d, then u=v so X=Y. If c≠d, subtract the equalities: x_i−y_i ≡ −M(c_i−d_i) (mod 2M). Every differing label coordinate therefore has |x_i−y_i|≥M. Hence ||X−Y||²≥M² dist(c,d). Both points in the ball imply ||X−Y||²≤4Q. The original strict AP-code separation dist>16Q/(B−1)^2 implies dist>4Q/M²=16Q/B², contradiction. Thus J is injective, and even without any uniform slack or centered cube assumption:

  |T| ≤ M^n=(B/2)^n.

For B divisible by4, M even, the shift M/2 yields |x_i−y_i|≥M−1 in differing-label coordinates, so a slightly stronger code separation dist>4Q/(M−1)²=16Q/(B−2)² ensures the same conclusion. No selected-bin cardinality penalty is inferred from this parent bound alone.
## Selected complete norm-bin bound, rather than parent-ball density only

Now the packing route also controls score concentration. Work with B=2M, M odd and set L=M; the B divisible by4 variant works with L=M−1 and its stronger separation assumption. Assume d_min(C)>4Q/L². This is implied by the original radius-distance certificate when M odd. For a fixed image prefix under J of length n−4, any two representatives X,Y of different labels satisfy

  ||X−Y||² ≥ L² (dist(c,d)−4) > 4Q−4L².

This follows from the same modular digit comparison in each prefix coordinate; at most four label disagreements were discarded. Suppose Q≥4L². If there were three distinct labels in one image prefix, choose one full word from each. Their three pairwise squared distances would each be >3Q. But for x,y,z all in the radius-√Q ball about m, the elementary identity

  ||x−y||²+||y−z||²+||z−x||²
  =3[||x−m||²+||y−m||²+||z−m||²]−||x+y+z−3m||²
  ≤9Q

is a contradiction. Thus at most two distinct labels occur per J prefix. Once a label is fixed, the image prefix gives each original digit in the prefix uniquely. For n≥4 we may therefore count full selected norm bins by at most 2 M^(n−4) original prefixes with a specified label.

### Uniform four-coordinate sphere count

For any real centers in four coordinates, an exact sphere intersects [0,B−1]^4 in at most B^(2+o(1)) points as B→∞, uniformly in the centers and sphere radius. Fix the first two coordinates in B² ways. The remaining two lie on one Euclidean circle; any circle with at most two lattice points is harmless. Otherwise choose three distinct lattice points (automatically noncollinear unless radius zero, already handled). Solving the two integer linear equations obtained by subtracting squared-distance identities gives a rational center (A/D,C/D) with positive integer D=O(B²), A,C=O(B³) by Cramer's rule. Multiply both remaining coordinates by D and subtract A,C. This maps the lattice points injectively to integer representations of a fixed nonnegative integer H=O(B^6) as sum of two squares. If H=0 there is one point; otherwise the classical r2(H)≤4 τ(H) bound (equivalently Jacobi's two-square theorem) and elementary divisor bound τ(H)=O_epsilon(H^epsilon) for every epsilon>0 give B^o(1) points. The divisor bound follows directly by splitting primes into a finite small set and p≥2^(1/epsilon), using a+1≤2^a≤p^(epsilon*a) for large p and bounded sup (a+1)/p^(epsilon*a) at each small p. No dependence on original real center or norm value is assumed. For n<4, fixing all but one coordinate gives at most 2B^(n−1) points on any sphere.

Combining the prefix bound with the uniform four-coordinate count yields, for Q≥4L² and n≥4,

  |S| ≤ 2 M^(n−4) B^(2+o(1)).

Hence log2(B^n/|S|) ≥ n+2 log2 B−o(log B)−O(1). In fact this argument applies to any proper subset of the given exact sphere satisfying the code condition; no full fibre assumption is needed.

### Small-radius case and the all-aspect rate

For Q<4L²≤B², integer words fit into a radius B ball, regardless of center. Attaching unit cubes to lattice sites gives count ≤ V_n (B+√n/2)^n with V_n volume of unit Euclidean ball, V_n ≤ (2πe/n)^(n/2) (integrate exp(−n||x||²/2) on all R^n and bound its value from below on the unit ball). If log B is comparable to n as both grow, this gives normalized loss ≥(n log2 n/2−O(n))/√(n log2 B)→∞. So small radius cannot give any bounded leading Behrend coefficient in the comparable regime.

For all other aspect ratios, the exact parent injection gives log2(B^n/|S|)≥n; generic four-coordinate sphere count, without code restrictions, gives ≥(2−o(1)) log2 B for n≥4. For n≤3 use the generic one-coordinate bound ≥log2 B−1. Thus if n/log B→∞ or log B/n→∞, normalized loss tends to infinity, including fixed radix or fixed length cases where applicable. Every subsequence with bounded normalized loss must have both n and log B tending to infinity and mutually comparable; the above large-radius estimate and AM–GM then give

  liminf log2(B^n/|S|)/√(n log2 B) ≥ 2√2.

Single parity class and the usual largest full squared norm bin achieves 2√2 asymptotically (and by even B near N^(1/n), all-N) in this class: for n~√(2log2 N), choosing B congruent 2 mod4 within 4 of N^(1/n) makes N/B^n=1+o(1). For a single parity label separation is vacuous, and all carries vanish. Thus this distance-ball certificate is unable to beat classical even with a high-entropy binary code and an arbitrary real-centered single norm shell. It does NOT exclude a multi-score, non-spherical, or score-aware carry criterion not implied by the distance-ball separation; in B divisible4 the sharper version proved uses stronger separation than the original sufficient gate. Arbitrary selected subsets may evade the distance requirement entirely. This is a specific architecture obstruction, not unrestricted 4c.
## Restore the original radius-distance condition for ALL even radix sequences

A further list-packing argument removes the stronger separation requirement asymptotically for B divisible by4. Suppose M even and M≥10. Use J shift M/2, L=M−1, and the original d_min>16Q/(2M−1)². Define r_M=(M−1)²/(M−1/2)²≥7/8 (verify at M=10 and monotonicity, or expand the integer polynomial). For any two distinct labels sharing a full J image,

  ||X−Y||² ≥ L² dist(c,d) > 4Q r_M ≥ (7/2)Q >3Q

when Q>0. The three-point identity above gives at most two labels per full image. If Q=0 there is only one word. Thus |T|≤2 M^n without additional slack. Similarly sharing an n−4 prefix gives

  ||X−Y||² > 4Qr_M−4L² ≥ (7/2)Q−4L² ≥3Q

provided Q≥8L². Again there are at most two labels, and the exact same suffix count proves |S|≤2M^(n−4)B^(2+o(1)). If Q<8L², the radius is <sqrt(2)B, and the small-ball argument works with this constant. Hence every even growing radix sequence has the classical floor under the original distance condition.

For completeness bounded even radix cannot evade the asymptotic floor by using large n. If |C|=1, the single parity label has density exactly 2^−n before the score. Otherwise d_min≤n, so Q/(B−1)²<n/16. Choose independently uniform digits X_i and replace each center coordinate by its closest point of [0,B−1] (distance to all digits only decreases). The independent W_i=(X_i−m'_i)²/(B−1)² lie in [0,1] and E W_i≥Var(X_i)/(B−1)²=(B+1)/(12(B−1))≥1/12. Any word in the original ball has sum W_i≤n/16. Hoeffding's inequality gives its entire cube density at most exp(−2n(1/12−1/16)²)=exp(−n/1152). Thus normalized loss diverges for fixed bounded B and n→∞; indeed for n/log B→∞ this simple bound suffices even without packing. The original distance certificate therefore gives no route below 2sqrt2 over ANY sequence of even bases B and lengths n with B^n→∞. This does not exclude other criteria for selecting parity patterns or actual subsets with nontrivial AP suppression.
