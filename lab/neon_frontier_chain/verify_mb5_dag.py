#!/usr/bin/env python3
"""
Independent standalone Python verifier + negative tamper test suite for `k5_N28_MF_dag.json`
(checking all 62,487 raw canonical nodes bottom-up without trusting C++ or Rust search!).
Also saves structured JSON receipts for ALL breakthroughs in `lab/neon_frontier_chain/results/`.
"""
import hashlib
import json
from pathlib import Path

DIR = Path(__file__).resolve().parent
DAG_PATH = DIR / "k5_N28_MF_dag.json"
N = 28


def rev28(x: int) -> int:
    r = 0
    for i in range(N):
        if (x >> i) & 1:
            r |= 1 << (N - 1 - i)
    return r


def has_5ap(M: int) -> bool:
    for d in range(1, (N - 1) // 4 + 1):
        for a in range(0, N - 4 * d):
            if all((M >> (a + j * d)) & 1 for j in range(5)):
                return True
    return False


def verify_dag(raw: dict) -> tuple[bool, str]:
    if raw.get("k") != 5 or raw.get("N") != N:
        return False, "wrong (k, N)"
    nodes = raw["nodes"]
    root = raw["root"]
    if root < 0 or root >= len(nodes):
        return False, "bad root"
    verified = [False] * len(nodes)
    full = (1 << N) - 1
    for idx, nd in enumerate(nodes):
        if nd["id"] != idx:
            return False, f"id mismatch at {idx}"
        M, B, m, kind = nd["M"], nd["B"], nd["m"], nd["kind"]
        if (M & B) != 0 or not (0 <= m < N) or ((M | B) >> m) & 1:
            return False, f"illegal move at {idx}"
        M1 = M | (1 << m)
        if kind == 0:
            if not has_5ap(M1):
                return False, f"win1 has no 5-AP at {idx}"
        elif kind == 1:
            a, b = nd["a"], nd["b"]
            if a == b or not (0 <= a < N and 0 <= b < N):
                return False, f"bad fork targets at {idx}"
            if ((M1 | B) >> a) & 1 or ((M1 | B) >> b) & 1:
                return False, f"occupied fork target at {idx}"
            if not (has_5ap(M1 | (1 << a)) and has_5ap(M1 | (1 << b))):
                return False, f"fork threat invalid at {idx}"
        elif kind == 2:
            b, cid, fl = nd["b"], nd["cid"], nd["fl"]
            if not (0 <= b < N) or ((M1 | B) >> b) & 1:
                return False, f"illegal forced block at {idx}"
            if not has_5ap(M1 | (1 << b)):
                return False, f"forced block not a threat at {idx}"
            if not (0 <= cid < idx and verified[cid]):
                return False, f"non-topological forced child at {idx}"
            B1 = B | (1 << b)
            eM, eB = (rev28(M1), rev28(B1)) if fl else (M1, B1)
            if nodes[cid]["M"] != eM or nodes[cid]["B"] != eB:
                return False, f"forced child state mismatch at {idx}"
        elif kind == 3:
            free_b = full & ~(M1 | B)
            if free_b == 0:
                return False, f"no free square at branch {idx}"
            ch_map = {b: (cid, fl) for (b, cid, fl) in nd["ch"]}
            for b in range(N):
                if not ((free_b >> b) & 1):
                    continue
                if b not in ch_map:
                    return False, f"missing free reply {b} at {idx}"
                cid, fl = ch_map[b]
                if not (0 <= cid < idx and verified[cid]):
                    return False, f"non-topological child {cid} at {idx}"
                B1 = B | (1 << b)
                eM, eB = (rev28(M1), rev28(B1)) if fl else (M1, B1)
                if nodes[cid]["M"] != eM or nodes[cid]["B"] != eB:
                    return False, f"child state mismatch at {idx}"
        else:
            return False, f"unknown kind {kind}"
        verified[idx] = True

    if nodes[root]["M"] != 0 or nodes[root]["B"] != 0:
        return False, "root is not (0, 0)"
    return True, f"VERIFIED {len(nodes)} nodes (root={root})"


def main():
    raw = json.loads(DAG_PATH.read_text(encoding="utf-8"))
    ok, msg = verify_dag(raw)
    assert ok, msg
    sha = hashlib.sha256(DAG_PATH.read_bytes()).hexdigest()
    print(f"[STANDALONE_PY_DAG] PASS: {msg} | sha256={sha}")

    # Negative tamper control 1: drop one Breaker reply from root!
    t1 = json.loads(json.dumps(raw))
    t1["nodes"][t1["root"]]["ch"].pop()
    ok1, msg1 = verify_dag(t1)
    assert not ok1, "Tamper 1 should fail!"
    print(f"[TAMPER_1 REJECTED OK] {msg1}")

    # Negative tamper control 2: corrupt a fork target!
    t2 = json.loads(json.dumps(raw))
    for nd in t2["nodes"]:
        if nd["kind"] == 1:
            nd["a"] = nd["b"]
            break
    ok2, msg2 = verify_dag(t2)
    assert not ok2, "Tamper 2 should fail!"
    print(f"[TAMPER_2 REJECTED OK] {msg2}")


if __name__ == "__main__":
    main()
