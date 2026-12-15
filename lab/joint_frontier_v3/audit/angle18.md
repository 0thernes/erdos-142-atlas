# Twelve deletions around a 43-site seed

This is a bounded computational test of angle 18. It does not determine the existence of an unrestricted 44-site three-term progression-free set in [1,212]. The original 43-site set S is credited to Mehmet Ergezer in the [Atlas witness file](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lab/witness211/N212_K43_witness.json). See [Ergezer’s preprint](https://arxiv.org/abs/2606.04016) and [archived witnesses](https://zenodo.org/records/20463334).

## One computation covers eight images

Write T = S+1. The eight sets B in [1,212] are T−i and 213−(T−i) for i=0,1,2,3. The second expression denotes reflection of every site. These are all possible translates and reflected translates since min(T)=4 and max(T)=212. For any candidate A, reflect A when necessary and add i to every coordinate. This embeds A in [1,215], takes B to T and preserves both the size of the intersection and the absence of three-term progressions. Therefore an exclusion for T in [1,215] suffices for all eight images. An unrestricted search in the larger interval need not determine the extremum in the smaller interval.

For a 44-set A, keeping at least 31 of T is equivalent to deleting at most 12 of its 43 sites. After exactly d deletions, the required number of outside sites is d+1.

## Exact cardinality before testing freeness

Use the image order just given, interleaving each translate with its reflection and numbering from zero. Let N(B) be the family of 44-subsets in [1,212] with at least 31 sites in B. The size of one such family is

    sum from d=0 to 12 of binom(43,d) binom(169,d+1)
    = 145236663337723139373039612426.

An element of N(B)∩N(C) requires |B∩C| ≥ 2·31−44 = 18. The image overlap is at most 18, with equality only for the unordered index pairs (0,5), (1,4), (2,3). Equality forces all 18 common points to be chosen, with exactly 13 chosen from each of the two exclusive parts of size 25. Thus each nonempty intersection has binom(25,13)² = 27043120090000 elements. The three pairs share no vertex, so no triple intersection is possible. Inclusion–exclusion gives

    8 · 145236663337723139373039612426 − 3 · 27043120090000
    = 1161893306701785033854956629408.

The number counts distinct candidate supports in [1,212]. It is independent of either program’s node counts. [overlaps.py](overlaps.py) reads all three source representations of S and checks the image matrix and formula. [Twelve.lean](../Twelve.lean) proves the image and transfer statements, with the normalized exclusion as a hypothesis.

## Two search trees

**Retain or delete seed sites.** [angle18.cpp](angle18.cpp) fixes a seed order. At a partial assignment retain exactly the already fixed points K and delete d sites. Maintain every outside point that completes no progression with two points of K. At least d+1 outsiders must remain. Join two outside points when they form a progression with a retained site. Each clique in this graph contributes at most one chosen point, so a partition into fewer than d+1 cliques permits pruning. The greedy test only needs to find a valid partition, and may stop early without pruning. Once d reaches the budget, all remaining seed points must be retained. At each surviving fully assigned leaf the code enumerates increasing outside choices. Adding a point forbids its completions with retained sites and with earlier outsiders. This accounts for every triple.

**Choose outsiders and cover seed pairs.** [independent18.cpp](independent18.cpp) chooses outside points in a fixed order. Each selected point requires deleting at least one endpoint of every seed pair making a progression with it. For an uncovered pair u,v the disjoint branches are to delete u or to retain u and delete v. Retained endpoints force deletion of the other one. A pair of selected outsiders forces every seed point completing their triple to be deleted, and triples among selected outsiders are forbidden. A matching of uncovered seed pairs bounds the number of further deletions required from below. After r outside choices and d forced deletions, at least d+1−r more outside points are needed if r≤d. At r>d, all undeleted sites and any d+1 chosen outsiders give a witness. A hypothetical solution can follow its ordered outside points and its own membership decisions on every branch until a witness is found. Further optional deletions are unnecessary for this search.

Both variants extend the second edition. The outsider-first implementation uses 14-element arrays to accommodate indices 0 through 13 for the larger budget. The two programs have separate traversal logic and pruning tests. Their shared coordinate convention and target are checked by the Python script.

## Reproduction

Run in this directory using C++20 and Python 3.9 or later.

~~~sh
g++ -O3 -std=c++20 -march=native -static angle18.cpp -o angle18
g++ -O3 -std=c++20 -march=native -static independent18.cpp -o independent18
./angle18 12
./independent18 12
python overlaps.py
~~~

The local build used GCC 16.1.0, MinGW-w64 x86-64. Compare standard output with [angle18.txt](angle18.txt), [independent18.txt](independent18.txt) and [overlaps.txt](overlaps.txt), allowing platform line endings. The second program writes progress to standard error. The C++ programs return 7 and print a witness upon success, or return 0 upon exhaustion.

In separate scratch copies, removing 212 from T, setting the seed size to 42, requesting a 43-set and allowing no deletions produced T in both programs. Both returned 7 as required for a witness. The programs in this directory retain the original 43-site seed.

Both programs returned 0 after exhaustive search at budget 12. The retained-seed implementation processed 3925002617 nodes and 41887816 extension branches. The outsider-first implementation processed 1444153612 partial cover nodes and 23906566836 candidate tests. These counters measure different operations. Both runs rule out a free 44-set retaining at least 31 sites of T in [1,215], subject to the correctness of the implementations. Consequently a hypothetical free 44-set in [1,212] must omit at least 13 sites and use at least 14 outsiders relative to each image.
