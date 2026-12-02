# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader lab-other), 2026-12-01 PT.
# Own code; pure standard library; no code of any other team is run. Paths are project-relative (root = parents[2]).
import os
# d2lo_prefix_merged.py - label propagation over merged histories (my own implementation, claude-sonnet-5-5, 2026-12-01 PT)
# history = last (k-1)*D bits (age 0 = last); label = largest surplus q*ones - p*len seen with every nonempty prefix > 0.
import sys, json, time


def run(k, D, p, q):
    W = (k - 1) * D
    wmask = (1 << W) - 1
    masks = []
    for d in range(1, D + 1):
        m = 0
        for i in range(1, k):
            m |= 1 << (i * d - 1)
        masks.append(m)

    def succ(h, s):
        out = []
        s0 = s - p
        if s0 > 0:
            out.append(((h << 1) & wmask, s0))
        s1 = s + q - p
        if s1 > 0 and all((h & m) != m for m in masks):
            out.append((((h << 1) | 1) & wmask, s1))
        return out

    label = {0: 0}
    work = [0]
    while work:
        h = work.pop()
        s = label[h]
        for h2, s2 in succ(h, s):
            if s2 > label.get(h2, -10**9):
                label[h2] = s2
                work.append(h2)
    # closure check (every allowed transition from final labels lands on a history with label >= new surplus)
    edges = 0
    ok = True
    for h, s in label.items():
        for h2, s2 in succ(h, s):
            edges += 1
            if label.get(h2, -10**9) < s2:
                ok = False
    return {"k": k, "D": D, "p": p, "q": q, "histories_incl_initial": len(label), "edges": edges,
            "max_label": max(label.values()), "closed": ok}


if __name__ == "__main__":
    k, D, p, q = map(int, sys.argv[1:5])
    t = time.time()
    r = run(k, D, p, q)
    r["seconds"] = round(time.time() - t, 1)
    print(json.dumps(r))
