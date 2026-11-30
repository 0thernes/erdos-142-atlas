"""Count group progression descriptors and distinct forbidden supports, independently."""
from itertools import product

def count_heisenberg(modulus):
    elements = list(product(range(modulus),repeat=3))
    def multiply(a,b):
        return ((a[0]+b[0]) % modulus, (a[1]+b[1]) % modulus,
                (a[2]+b[2]+a[0]*b[1]) % modulus)
    directed = set()
    supports = set()
    unoriented = set()
    for start,step in product(elements, repeat=2):
        second = multiply(start,step)
        third = multiply(second,step)
        line = (start,second,third,multiply(third,step))
        support = frozenset(line)
        if len(support) == 4:
            directed.add(line)
            unoriented.add(min(line, line[::-1]))
            supports.add(support)
    if modulus==4:
        # Lexicographic indices of the published COMB-041 witness, at bbf11780.
        indices = [0, 4, 5, 6, 9, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 26, 33, 35, 36, 37, 38, 40, 44, 45, 46, 48, 50, 56, 58, 60, 61, 62]
        witness = {elements[i] for i in indices}
        assert len(witness)==32 and not any(q<=witness for q in supports)
    return len(directed), len(unoriented), len(supports)

if __name__ == "__main__":
    for modulus,expected in [(3,(0,0,0)),(4,(3584,1792,832)),(5,(15500,7750,3875))]:
        actual=count_heisenberg(modulus)
        assert actual==expected
        print(f"m={modulus}: directed={actual[0]}, reversal classes={actual[1]}, supports={actual[2]}")

    normal = (0,1,3,6,7,4,5,2)
    vertices = list(product(range(4),repeat=3))
    encode = lambda bits: sum(bit << i for i,bit in enumerate(bits))
    def included(x):
        a = encode(v % 2 for v in x)
        b = encode(v // 2 for v in x)
        return (normal[a] & b).bit_count() % 2 == 0
    abelian_witness = {x for x in vertices if included(x)}
    supports=set()
    for a,g in product(vertices,repeat=2):
        q=frozenset(tuple((a[i] + k*g[i]) % 4 for i in range(3)) for k in range(4))
        if len(q)==4: supports.add(q)
    assert len(supports)==448 and len(abelian_witness)==36
    assert not any(q<=abelian_witness for q in supports)
    print("additive (Z/4)^3: 36 sites, zero of 448 supports")


from collections import Counter
from itertools import combinations, product

MATRICES = ['10101024214010324122314004133122403041412243', '01100112344001122330011344112334400112240234', '00011111111000000001111111222222233333334444', '00000000000111111111111111111111111111111111', '10101024210101322014340142323142041234231203', '01100112340011234122334401122440223344001133', '00011111110000000111111122222223333333444444', '00000000001111111111111111111111111111111111']

def normalize(point):
    first = next(x for x in point if x)
    factor = pow(first, -1, 5)
    return tuple((factor*x) % 5 for x in point)

def incident(point, form):
    return sum(x*y for x,y in zip(point, form)) % 5 == 0

def line(a,b):
    # The q+1 homogeneous points spanned by the two independent vectors.
    return frozenset([b]+[normalize(tuple((u+t*v)%5 for u,v in zip(a,b))) for t in range(5)])

def check_projective_examples():
    points={normalize(x) for x in product(range(5),repeat=4) if any(x)}
    lines={line(a,b) for a,b in combinations(points,2)}
    assert len(points)==156 and len(lines)==806
    print("PG(3,5) points=156 planes=156 lines=806")
    expected=[
        {2:8,4:8,7:14,8:12,9:40,10:52,11:22},
        {2:6,3:5,4:2,5:4,6:5,7:6,8:12,9:36,10:63,11:17},
    ]
    for i in range(2):
        rows=MATRICES[4*i:4*i+4]
        cap={normalize(tuple(map(int,p))) for p in zip(*rows)}
        assert len(cap)==44 and max(len(cap & l) for l in lines)==3
        intersections={f:sum(incident(x,f) for x in cap) for f in points}
        spectrum=Counter(intersections.values())
        assert spectrum==expected[i]
        print(f"cap={i+1} size=44 largest_line=3 spectrum=" +
              ",".join(f"{k}:{spectrum[k]}" for k in sorted(spectrum)))
        tight=[f for f,n in intersections.items() if n==2]
        assert len(tight)==expected[i][2]
        for f in tight:
            chart={p for p in points if not incident(p,f)}
            subset=cap & chart
            trisecants=[l for l in lines if len(l & subset)==3]
            projective_additions={p for p in points-subset if all(p not in l for l in trisecants)}
            assert len(chart)==125 and len(subset)==42 and not projective_additions & chart
            assert (cap-subset)<=projective_additions
        print(f"cap={i+1} best_affine_sections={len(tight)} size=42 "
              "affine_extensions=0 both_deleted_points_restore_projectively=true")

    atlas_indices = {0,1,4,7,9,15,16,18,22,25,26,29,31,36,37,39,48,55,56,
                    59,60,63,64,67,68,69,78,79,81,82,83,85,91,92,94,100,101,103,
                    109,110,111,117}
    atlas = {normalize((1,i//25,(i//5)%5,i%5)) for i in atlas_indices}
    tight = [l for l in lines if len(l&atlas)==3]
    assert len(atlas)==42 and len(points-atlas)==114
    assert max(len(l&atlas) for l in lines)==3
    assert all(any(p in l for l in tight) for p in points-atlas)
    print("atlas_size=42 barred_projective_additions=114")

if __name__=="__main__":
    check_projective_examples()
