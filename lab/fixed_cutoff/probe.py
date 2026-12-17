"""Independent enumeration of periodic words. No external packages."""
import itertools
import math
import json

def legal(k, D, m, holes):
    # Reject a missed AP even if residues repeat.
    return all(len({(x - j*d) % m for x in holes for j in range(k)}) == m
               for d in range(1, D+1))

def run():
    checked = eligible = rigid = 0
    for m in range(1, 16):
        for z in range(1, m+1):
            for rest in itertools.combinations(range(1, m), z-1):
                holes = (0, *rest)
                gaps = [y-x for x,y in zip(holes, (*rest,m))]
                for D in range(1, 7):
                    # Maximal consecutive occupied run along every step.
                    longest = 0
                    mask = sum(1<<h for h in holes)
                    full = (1<<m)-1
                    for d in range(1,D+1):
                        cur = full ^ mask
                        steps = 0
                        while cur and steps <= m:
                            s=d%m
                            cur &= (cur>>s)|(cur<<(m-s))
                            steps += 1
                        if cur:
                            longest = 99
                            break
                        longest=max(steps,longest)
                    if longest == 99:
                        break
                    for k in range(max(3,longest+1), 23):
                        checked += 1
                        q,r = params[k,D]
                        t=k//(r+2)-(k-q)
                        if t<0:
                            continue
                        eligible+=1
                        assert m + t * sum(g>q for g in gaps) <= z*q, (m,k,D,holes)
                        if t and m == z*q:
                            assert set(gaps)=={q}
                            rigid+=1
    assert legal(10,3,23,(6,13,20))
    assert not legal(10,4,23,(6,13,20))
    assert params[10,3][0]==7 and 23>7*3
    assert legal(15,12,13,(0,)) and not legal(15,13,13,(0,))
    print(json.dumps(dict(periods=[1,15],k=[3,22],cutoffs=[1,6],
        anchored_legal=checked,covered=eligible,rigid_equalities=rigid,
        outside_range_counterexample=[10,3,23,[6,13,20]]),indent=2))

def qr(k,D):
    r=1
    for g in range(k,0,-1):
        d=next((d for d in range(2,D+1) if g%d==0),None)
        if d is None:
            return g,r
        r=max(r,d)
    raise AssertionError

params={(k,D):qr(k,D) for k in range(3,23) for D in range(1,7)}
if __name__=='__main__':
    run()
