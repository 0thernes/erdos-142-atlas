# A strict upper bound at the next cutoff

For binary words without six ones in arithmetic progression of step 1 to 12,
write n for length and m for the number of ones. Then

    237m ≤ 154n + 1272.

The intercept is sharp at (n,m) = (81,58). In particular
β₆(12) ≤ 154/237 = 13/20 − 1/4740. This gives an upper bound only.
Priority is unverified.

## Proof (computer-assisted)

Use s = 20m − 13n and x = 237m − 154n = (237s + n)/20.
Both scores add under concatenation. Search from the empty word, extending
by a legal letter as long as s remains nonnegative. Count the first negative
prefixes separately as exits. A zero always gives a legal extension, and a
one is legal precisely when none of the twelve sets of five predecessor
bits is full. The two 30-bit limbs store exactly the previous 60 letters
with zero padding on the left. Every possible new progression ends at the
new letter.

At checkpoints divisible by 20 and at least 60, compare that suffix with
each earlier such checkpoint on the same branch. Stop if the suffix
repeats with smaller s. There are only two such leaves, from 80 to 140
and from 80 to 180, each losing 20 units of s. Deleting the intervening
block preserves the legality of every continuation since both contexts
agree in the last 60 letters. Each deleted block has negative x. A
zero-loss repetition or an unresolved branch at depth 299 fails the check.

The replay visits 133,043,444 nonnegative nodes including the root.
The greatest depth is 244. The maximum x there is 1272. Among the
60,970,602 exits the largest ratio of prefix length to s-loss is 237,
attained at length 237 with one unit of loss. Thus every exit prefix
has x ≤ 0. This ratio is sharp for these leaves, without any claim
that it is the unrestricted optimum.

Suppose a shortest admissible counterexample to x ≤ 1272 exists.
If it reaches a repeated-suffix leaf, delete the indicated block.
If it reaches an exit, drop that whole prefix. In either case the
remaining word is admissible, shorter and still a counterexample.
Otherwise the word is a visited node. All three alternatives are
impossible. The replay directly checks all positions and steps in
the 81-letter sharpness example and the 237-letter exit example.

## Reproduction

Run `node verify12.mjs` and compare stdout with `receipt12.json`.
The witness at length 237 is an interval word. Tiling it is not
justified by this check.
