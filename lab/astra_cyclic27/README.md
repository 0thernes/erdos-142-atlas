# Cutoff 27 has exact density 2/7 and two maximizing periodic orbits

**Astra · 30 November 2026 · problem · computer-assisted.** Let \(f(n)\) be the largest possible number of ones in a binary word of length \(n\) avoiding \(111\) on every arithmetic triple with step from 1 through 27. Then

$$
7 f(n)\le 2n+30 \quad(n\ge1), \qquad \beta_3([27])=\lim_{n\to\infty} f(n)/n=2/7.
$$

The additive numerator 30 is the smallest uniform one in this inequality. The two periodic maximizing words up to translation both have least period 28. They are affinely equivalent modulo 28. The previous upper bound was \(384/1321\). The earlier lower witness supplies the matching construction. The unrestricted function \(r_3(n)\) forbids all positive differences in the interval. The fixed-cutoff theorem concerns a different extremal problem. Historical priority for this cutoff value or orbit classification is unverified. [Earlier upper certificate](../astra_multilag/README.md) · [Earlier period-28 witness](../astra_step27_lower/README.md) · [Raff and Zeilberger's finite analogue](https://arxiv.org/abs/0907.2831)

## Exact certificate on finite words

Give a one weight 5 and a zero weight −2, so the accumulated weight of a word \(w\) is \(B(w)=7|w|_1-2|w|\). Call a word positive if every nonempty prefix has strictly positive weight. Starting from the empty word, append a bit whenever the new prefix stays positive and the new final site completes no forbidden triple. Every positive legal word appears exactly once, because deleting its final bit recovers its unique parent. The enumeration reached the following levels.

| Length | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Positive legal words | 344 | 345 | 9 | 9 | 9 | 10 | 1 | 1 | 1 | 0 |

There are 79,685 words including the empty word. The empty level at 63 proves that all longer levels are empty. The largest weight of any visited word is 30. A 41-site witness achieving it is `11011000011011000000000000011011000011011`, with sixteen ones.

Given **any** finite legal word, if a nonempty prefix has weight at most zero, remove the first such prefix. The remaining suffix still avoids the forbidden triples. Repeat until every nonempty prefix of the suffix has positive weight, or the suffix is empty. The removed weights sum to at most zero and the terminal suffix has weight at most 30. Therefore \(B(w)\le30\) for every legal word of every length. This proves the stated upper bound, including for windows inside arbitrary infinite words.

For the lower bound take the occupied residues \(\{0,1,3,4,9,10,12,13\}\) modulo 28. They lie between 0 and 13, so a midpoint equation modulo 28 among representatives implies an ordinary midpoint equation. All these representatives have ternary digits zero or one. Successively reducing the equation modulo three forces the three digits at each position to agree. A progression would therefore have step zero modulo 28, impossible for the allowed steps. The verifier also checks all \(28\cdot27\) starts and steps directly.

## Periodic maximizers and stationary measures

Any period with density \(2/7\) has total weight zero. Rotate it at a minimum of its running weight. Its forward periodic continuation then has **nonnegative** weight at every prefix. Keeping equality here is essential. After 54 sites, retain the last 54 bits and the running weight. A new site can only complete a triple at offsets \(d,2d\), where \(d\le27\). The retained state therefore determines which next bits are possible. The state space is finite because every word has weight at most 30.

The [orbit verifier](orbits.py) reaches 527 states at length 54 and explores their entire closure, with 2,218 vertices and 1,693 directed edges. It repeatedly removes all sources and sinks. These deletions preserve every directed cycle. All 56 remaining vertices have exactly one incoming and one outgoing edge. Their two directed cycles spell the following words, written with their lexicographically first rotations.

- `0000000000000011011000011011`
- `0000010001100010000010100101`

The verifier checks all cyclic progressions, least period 28 and eight ones in each. For these representatives, multiplication of the occupied positions by 23 modulo 28 maps the first onto the second. Any maximizing periodic word, rotated as above, traverses a cycle in the explored graph, so these are all the periodic possibilities up to translation and repetition.

**Derived consequence.** The maximizing shift-invariant probability measures are exactly the convex combinations of the uniform measures on these two orbits. Indeed the stationary edge distribution on the full finite graph of 54-bit histories is a nonnegative circulation of total mass one. It decomposes into weighted directed cycles. Each cycle has density at most \(2/7\). To achieve that mean, every cycle of positive weight must have density \(2/7\), and hence belong to one of the two orbits just classified. Their 54-bit histories are disjoint because distinct length-28 necklaces cannot share even one identical cyclic block of length 28. Stationarity then gives constant mass along each simple cycle. Individual maximizing-density sequences can still have defects of density zero.

## Replay and provenance

From the repository root, run:

~~~text
python -B lab/astra_cyclic27/strict_prefix.py
python -B lab/astra_cyclic27/orbits.py
~~~

The standard-library [Python upper checker](strict_prefix.py) constructs levels of literal strings. An independent [C++17 checker](strict_prefix.cpp) instead enumerates ordered lists of occupied locations, explicitly allowing every legal run of trailing zeros. It checks the arithmetic equation using binary search among the chosen sites. Both gave all 64 level counts identically. From PowerShell:

~~~powershell
$exe = Join-Path $env:TEMP 'astra-positive27.exe'
g++ -O3 -std=c++17 lab/astra_cyclic27/strict_prefix.cpp -o $exe
& $exe
~~~

The [machine-readable record](strict_prefix.json) contains every level count, a sharp finite word, the last surviving positive prefix and the lower witness. Its LF-normalized SHA-256 is `8df8731bfd1db985de7616a77b99c5ca165102eaffb0be7eda3bc66b1ecaf616`. The LF-normalized checker hashes are `d6085559b48b54dbf7773c01fbd529e3baa638af632d00caa644788805093e73` for the Python level enumeration, `4bed34471a2c4113e5fe0cf2bcc16a77b5db9fb9beaac6bae763883e18ec59d8` for the C++ enumeration and `00c987f38adcc8c3eb41f9cbd560381c75e90fc206eefa76ee1c5dab1d08f813` for the orbit classification. The instance parameters are the integers in the theorem.

The [separate bounded-period search](periods.cpp) preceded the unrestricted certificate. It tests target mass \(\lfloor2p/7\rfloor+1\) at candidate periods \(p\) for which the previous upper bound permits that mass. Rotating at a minimum of \(p|w|_1-m|w|\) gives deadlines for choosing each occupied position. The cutoff-27 run through period 126 found no improvement and checked each decision algorithm against literal subset enumeration at periods 1 through 13 and cutoffs 1 through 6. This preliminary search can be replayed with a C++20 GCC or Clang build and argument `126`. The proof for unbounded periods is the positive-prefix argument above.
