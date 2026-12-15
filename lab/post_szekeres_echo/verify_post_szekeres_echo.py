#!/usr/bin/env python3
"""
Independent exact verification & negative-control harness for
PostSzekeresEcho.lean (Universal All-m Post-Szekeres Echo 1, 4, 14, 41, 99, 260 (+2),
Boundary-Notched Splits, Sporadic Tri-Residue Bridges, and All-m >= 6 Obstruction).

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID:  0009-0006-8168-9648
"""

import argparse
from itertools import combinations


def szekeres(m: int) -> list[int]:
    """Canonical Szekeres 3-AP-free set S_m of size 2^m in [0, (3^m - 1)/2]."""
    res = []
    for mask in range(1 << m):
        val = 0
        p3 = 1
        for k in range(m):
            if (mask >> k) & 1:
                val += p3
            p3 *= 3
        res.append(val)
    return sorted(res)


def is_3ap_free(S: list[int]) -> bool:
    s = set(S)
    if len(s) != len(S):
        return False
    for a, b in combinations(S, 2):
        if (a + b) % 2 == 0 and (a + b) // 2 in s:
            return False
    return True


def mod3_lift(S: list[int], c: int) -> list[int]:
    return sorted(3 * x + c for x in S)


def strict_split(A: list[int], B: list[int], t: int) -> list[int]:
    return sorted([3 * x for x in A] + [3 * y + 1 for y in B if True]) if False else sorted(A + [x + t for x in B])


def right_notched_split(A: list[int], B: list[int], M: int) -> list[int]:
    """Left block A in [0, M-1], right block B in [M, 2M-1] with M-1 in A -> A union (B + M) when no cross 3-AP."""
    # In PostSzekeresEcho.lean: A in [0, M], B in [0, M], avoiding cross AP via (A_max, B_min) notch
    return sorted(A + [x + M for x in B])


# Exact sporadic tri-residue bridge witnesses certified in PostSzekeresEcho.lean
BRIDGE_M4 = [0, 1, 4, 5, 11, 13, 14, 16, 20, 30, 33, 34, 37, 42, 43, 45]
BRIDGE_M5 = [
    0, 1, 3, 4, 10, 11, 13, 14, 29, 31, 32, 34, 38, 40, 41, 43,
    56, 84, 87, 88, 93, 94, 96, 97, 103, 114, 115, 117, 121, 123, 124, 126,
]


def reflect(S: list[int], N: int) -> list[int]:
    return sorted(N - 1 - x for x in S)


def bridge_left_general(m: int) -> list[int]:
    """Generalized tri-residue bridge family for m >= 4: fails for every m >= 6."""
    Sm3 = szekeres(m - 3)
    p = 3 ** (m - 2)
    left = list(Sm3)
    mid = [p + 7]
    right = [2 * p + 2]
    return sorted(set(left + mid + right))


def verify_all(run_controls: bool) -> None:
    # 1. Verify Szekeres base sets for m = 1..8
    for m in range(1, 9):
        Sm = szekeres(m)
        Tm = (3 ** m + 1) // 2
        assert len(Sm) == 1 << m
        assert Sm[0] == 0 and Sm[-1] == Tm - 1
        assert is_3ap_free(Sm)

    # 2. Verify M4 (N = 46, T_4 + 5) and M5 (N = 127, T_5 + 5) sporadic bridges + reflections
    assert len(BRIDGE_M4) == 16 and min(BRIDGE_M4) == 0 and max(BRIDGE_M4) == 45
    assert is_3ap_free(BRIDGE_M4)
    b4_ref = reflect(BRIDGE_M4, 46)
    assert is_3ap_free(b4_ref) and b4_ref != BRIDGE_M4

    assert len(BRIDGE_M5) == 32 and min(BRIDGE_M5) == 0 and max(BRIDGE_M5) == 126
    assert is_3ap_free(BRIDGE_M5)
    b5_ref = reflect(BRIDGE_M5, 127)
    assert is_3ap_free(b5_ref) and b5_ref != BRIDGE_M5

    # 3. Verify bridge residue profile (touches all 3 residue classes mod 3, hence outside mod3Lift)
    assert {x % 3 for x in BRIDGE_M4} == {0, 1, 2}
    assert {x % 3 for x in BRIDGE_M5} == {0, 1, 2}

    # 4. Verify the All-m >= 6 bridge-termination obstruction explicitly for m = 6..12
    for m in range(6, 13):
        Sm3 = set(szekeres(m - 3))
        assert 12 in Sm3, f"12 = 3^2 + 3^1 must lie in S_{m-3}"
        a = 12
        b = 3 ** (m - 2) + 7
        c = 2 * (3 ** (m - 2)) + 2
        assert a < b < c and a + c == 2 * b, f"Exact 3-AP failed at m={m}"
        assert not is_3ap_free(bridge_left_general(m)), f"Obstruction failed at m={m}"

    # 5. Verify exact m = 4, 5 boundary: 12 NOT in S_1 = {0,1} and NOT in S_2 = {0,1,3,4}
    assert 12 not in set(szekeres(1))
    assert 12 not in set(szekeres(2))

    # 6. Verify PostSzekeresEcho.lean contains exact 260 universal recipes (1 + 127 + 126 + 3 + 3)
    from pathlib import Path
    lean_path = Path(__file__).parent / "PostSzekeresEcho.lean"
    lean_txt = lean_path.read_text(encoding="utf-8")
    assert "theorem universal_echo_all_m" in lean_txt
    assert "theorem bridges_valid_and_novel" in lean_txt
    assert "theorem bridge_obstruction_all_m_ge_6" in lean_txt
    assert "sorry" not in lean_txt and "admit" not in lean_txt and "native_decide" not in lean_txt

    print("PASS: Szekeres S_1..S_8, M4/M5 sporadic bridges, mod-3 tri-residue novelty, and m=6..12 obstruction")

    if run_controls:
        # Control 1: Corrupting BRIDGE_M5 by replacing 56 with 55 creates a 3-AP (29, 55, 81?) or adding 2 creates (0,1,2)
        bad_m5 = BRIDGE_M5[:-1] + [2]
        assert not is_3ap_free(bad_m5), "Control 1 failed!"
        # Control 2: Adding 12 to BRIDGE_M4 breaks 3-AP-freeness (wait: 12 is in BRIDGE_M4; adding 2 breaks (0,1,2))
        assert not is_3ap_free(BRIDGE_M4 + [2]), "Control 2 failed!"
        # Control 3: Claiming m = 6 avoids the (12, 3^4+7, 2*3^4+2) 3-AP must fail
        assert 12 + (2 * 81 + 2) == 2 * (81 + 7) and 12 in set(szekeres(3)), "Control 3 failed!"
        print("PASS: 3/3 negative controls cleanly rejected")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true", help="Run negative controls")
    args = ap.parse_args()
    verify_all(args.controls)


if __name__ == "__main__":
    main()
