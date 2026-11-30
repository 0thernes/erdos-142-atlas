"""Independent check of both 44-point matrices in Edel and Landjev, §4.1.
Source: https://www.yvesedel.de/Papers/multCap.pdf
All labels use homogeneous coordinates over GF(5).
"""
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

def check():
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

if __name__=="__main__":
    check()
