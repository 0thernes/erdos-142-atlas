# Selected full-profile cube partition (nonlinear parity code extension)

For the parent and conventions of the preceding exact nonlinear parity cube,
assume B=8k≥256, n≥96, r=floor(n/48), and 9nB²/32 ≤ t ≤ nB²/3
(integer). Every one of the 2^(12r) binary prefix parity strings w has
a canonical full profile pi(w) as follows: append a zero, then j copies
of (1,0) where j≡t−number of odd bits in w (mod4), 0≤j≤3, then zeros
to length n. Every such profile is realized by a parent word of square
score t. These profiles are distinct.

**Theorem.** A selected AP-free union of complete full parity profiles
within the square-score t shell can contain at most 4080^r canonical
profiles pi(w), i.e. fraction ≤(255/256)^r of this explicit family.
The result concerns a canonical family of parity profiles, not its
relative *mass* in the full shell, and not arbitrary proper subfibers.

## Local pair equivalence

Write P=(0,0,1,0), Q=(0,1,0,0). A 12-bit block is active if its first
four bits are P or Q when previous state even, or bitwise complements
of P or Q when previous state odd, and its remaining eight bits are
four adjacent *equal-bit pairs*. In an active block identify the two
choices of first four bits, retaining the eight tail bits. Other
blocks are singleton classes. All equivalence classes preserve their
final parity bit and total odd-bit count.

For fixed incoming state, there are 4096 possible blocks, with 16
disjoint pairs of active alternatives (one for each paired tail).
Hence exactly 4080 classes. Because outgoing state is fixed in each
class, prefix words partition into exactly 4080^r product-like
classes, each a Boolean cube on its active block choices.

For incoming even, construct actual AP for two alternatives using
the original (Delta=2) four-digit gadget or its two-coordinate +1
shift for orientation P→Q or Q→P. Use the same four-square
compensators, except the two compensation midpoints for pair i both
equal 2M+e_i, e_i the desired common parity bit. Endpoint deviations
±2g_i and ∓2g_i then cancel their linear sum and dot cross term and
contribute equal 8g_i² square excess. All digits in compensation rows
lie in [M,3M−1] for M=B/4≥64, valid irrespective of the previous
digit's parity. The local first four digits retain the previous
exact AP relation and square-score difference. Both endpoint digit
sums equal midpoint digit sum: the two ordinary first-four differences
sum zero, common coordinate shifts preserve this, and each compensation
pair has zero difference sum.

For incoming odd, complement every local digit x→B−1−x, and feed the
complements of the desired tail bits into the even-start gadget.
Complement exchanges the low and high intervals and all parity
states. It preserves the AP equation and equal square scores because
all three local digit sums were equal. It also preserves properness.
The midpoint and one endpoint have the designated first pattern,
the remaining endpoint the alternative. The local AP has zero
boundary carry, and all three final parity bits agree.

For identical blocks (whether active or singleton), select a common
word with digits 2M+e according to the prescribed parity bits; all
digits belong to both row intervals. Boundary states are therefore
consistent when concatenating any pair of prefix profiles in one
class. For distinct profiles at least one local block is proper,
hence the full concatenation is proper by uniqueness of expansion.

## Common padding and fixed target

For prefixes from a single class, let s be the common square score
of the three constructed words, s≤12r(B−1)^2≤nB²/4. Let k be
the number of odd bits in the prefix (class-invariant).
Append common digit M (even, in both intervals), then j pairs
(1,M) with j≡t−k (mod4), 0≤j≤3. Their combined square score p
is ≤4M²+3<B², and p≡j mod4. Thus R=t−s−p≥0, divisible by4:
t−s≥nB²/32≥3B². Let K=(3M−2)/2; divide R/4=hK²+e, 0≤e<K².
Append h copies of 2K and four twice-square-root digits from
Lagrange's representation of e, then zero pads. As before,
h≤5n/8, total suffix length before zeros ≤11+5n/8≤3n/4≤n−12r.
All three score t; all padding after the initial j odd pairs is even.
Its parity exactly equals the canonical suffix independent of actual
choices or their s. This also realizes any profile by pairing it
with itself.

Any two distinct canonical profiles in one class thus lie in a proper
AP supported by those two profiles alone (two entries have one profile,
one has the other). Hence an AP-free selection of complete profiles
can retain at most one per class. The fraction bound follows.

## Scope and limitations

The explicit loss exponent −log₂(255/256) r is a counting loss among
canonical profiles only. It cannot be plugged into the 4c density
coefficient without a separate uniform multiplicity and full-tail
coverage theorem. Complete profiles with other suffixes, or selected
proper sets of digit values within a profile, are not ruled out.
The earlier all-label exponential complexity lower bound remains valid.
No global 4c claim; no Lean claim. Lagrange four-square theorem is the
only external mathematical dependency; finite Python certifies support,
exact score and integer AP relationships, all local quotient profile
counts and representative padded pairs.
