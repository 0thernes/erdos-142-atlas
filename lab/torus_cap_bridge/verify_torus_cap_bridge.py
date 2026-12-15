#!/usr/bin/env python3
"""Independent brute-force & structural verifier for TorusCapBridge (with adversarial negative controls)."""
import itertools
import sys

if not __debug__:
    raise RuntimeError("Refusing to run under -O / PYTHONOPTIMIZE.")

def add3(a, b, d):
    out, p = 0, 1
    for _ in range(d):
        out += ((a % 3 + b % 3) % 3) * p
        a //= 3; b //= 3; p *= 3
    return out

def third3(a, b, d):
    out, p = 0, 1
    for _ in range(d):
        out += ((3 - (a % 3 + b % 3) % 3) % 3) * p
        a //= 3; b //= 3; p *= 3
    return out

def is_cap(S, d):
    S = set(S)
    for a, b in itertools.combinations(S, 2):
        if third3(a, b, d) in S:
            return False
    return True

def is_reducible(S, d):
    rem = set(S)
    while rem:
        free = None
        for p in rem:
            ok = True
            for x in rem:
                if x != p:
                    y = third3(x, p, d)  # wait: x + y = 2p mod 3 <=> x + y + p = 0 mod 3 <=> y = third3(x, p)!
                    if y != x and y in rem:
                        ok = False
                        break
            if ok:
                free = p
                break
        if free is None:
            return False
        rem.remove(free)
    return True

def main():
    controls = "--controls" in sys.argv
    # 1. Exhaustive verification of Reducible <=> CapSet on all 2^9 = 512 subsets of F_3^2
    max2 = 0
    for m in range(512):
        S = {i for i in range(9) if (m >> i) & 1}
        c, r = is_cap(S, 2), is_reducible(S, 2)
        assert c == r, f"Mismatch on F_3^2 subset {S}"
        if c:
            max2 = max(max2, len(S))
    assert max2 == 4
    print("[PASS] Exhaustive F_3^2: all 512 subsets satisfy Reducible <=> CapSet; M(3,2) = r_3(F_3^2) = 4")

    # 2. Verify Q9 in F_3^3 and pel20 in F_3^4
    Q9 = [0, 10, 11, 12, 15, 22, 23, 25, 26]
    assert len(Q9) == 9 and is_cap(Q9, 3) and is_reducible(Q9, 3)
    print("[PASS] Q9 is a valid 9-cap and midpoint-reducible set in F_3^3")

    pel20 = [1, 5, 7, 8, 13, 22, 23, 24, 26, 27, 29, 30, 31, 40, 45, 46, 48, 52, 60, 74]
    assert len(set(pel20)) == 20 and is_cap(pel20, 4) and is_reducible(pel20, 4)
    print("[PASS] pel20 is a valid 20-cap and midpoint-reducible set in F_3^4")

    # 3. Verify paraboloid exclusions (9,9,3) and (9,8,4) independently
    forb = {q: {third3(q, p, 3) for p in Q9} for q in range(27)}
    all27 = set(range(27))
    cnt993 = 0
    for q2 in range(1, 27):
        for q3 in range(q2 + 1, 27):
            if third3(0, q2, 3) == q3:
                continue
            cnt993 += 1
            avail = all27 - forb[0] - forb[q2] - forb[q3]
            assert len(avail) < 9 or (len(avail) == 9 and not is_cap(avail, 3))
    cnt984 = 0
    for q2 in range(1, 27):
        for q3 in range(q2 + 1, 27):
            if third3(0, q2, 3) == q3:
                continue
            for q4 in range(q3 + 1, 27):
                if q4 in (third3(0, q2, 3), third3(0, q3, 3), third3(q2, q3, 3)):
                    continue
                cnt984 += 1
                avail = all27 - forb[0] - forb[q2] - forb[q3] - forb[q4]
                assert len(avail) < 8
    print(f"[PASS] Independent paraboloid exclusion: {cnt993} (9,9,3) pairs and {cnt984} (9,8,4) triples all excluded")

    if controls:
        # Adversarial negative controls:
        # Control 1: Extending pel20 by ANY 21st point in F_3^4 must fail is_cap AND is_reducible!
        for extra in range(81):
            if extra in pel20:
                continue
            S21 = pel20 + [extra]
            assert not is_cap(S21, 4) and not is_reducible(S21, 4)
        print("[CONTROL PASS] Negative control 1: all 61 extensions of pel20 to 21 points fail cap & reducibility")

        # Control 2: Extending Q9 by ANY 10th point in F_3^3 must fail is_cap AND is_reducible!
        for extra in range(27):
            if extra in Q9:
                continue
            S10 = Q9 + [extra]
            assert not is_cap(S10, 3) and not is_reducible(S10, 3)
        print("[CONTROL PASS] Negative control 2: all 18 extensions of Q9 to 10 points fail cap & reducibility")

    print("ALL TORUS_CAP_BRIDGE CHECKS PASSED.")

if __name__ == "__main__":
    main()
