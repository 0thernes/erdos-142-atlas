# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader lab-other), 2026-12-01 PT.
# Own code; pure standard library; no code of any other team is run. Paths are project-relative (root = parents[2]).
import os
# d2lo_prefix_enum.py - my own independent strict-positive-prefix enumeration (claude-sonnet-5-5, 2026-12-01 PT).
# Counts every admissible binary word all of whose non-empty prefixes have surplus q*ones - p*len > 0, level by level,
# with NO merging of histories. Admissibility: no k-term progression of positive step <= D among occupied sites.
# usage: py d2lo_prefix_enum.py k D p q
import sys, json, time


def run(k, D, p, q, maxlen=400):
    masks = []
    for d in range(1, D + 1):
        m = 0
        for i in range(1, k):
            m |= 1 << (i * d - 1)          # age (distance-1) of the i-th earlier term
        masks.append(m)
    # state: (occ, surplus); occ bit a = site of age a (age 0 = last appended site)
    level = [(0, 0)]
    total = 1
    maxs = 0
    counts = [1]
    L = 0
    while level and L < maxlen:
        nxt = []
        for occ, s in level:
            # append zero
            s0 = s - p
            if s0 > 0:
                nxt.append((occ << 1, s0))
            # append one
            s1 = s + q - p
            if s1 > 0:
                ok = True
                for m in masks:
                    if occ & m == m:
                        ok = False
                        break
                if ok:
                    nxt.append(((occ << 1) | 1, s1))
        L += 1
        level = nxt
        counts.append(len(nxt))
        total += len(nxt)
        for _, s in nxt:
            if s > maxs:
                maxs = s
    first_empty = L if not level else None
    return {"k": k, "D": D, "p": p, "q": q, "total_words_incl_empty": total, "max_surplus": maxs,
            "first_empty_level": first_empty, "last_nonempty_level": max(i for i, c in enumerate(counts) if c),
            "level_counts_head": counts[:12]}


if __name__ == "__main__":
    k, D, p, q = map(int, sys.argv[1:5])
    t = time.time()
    r = run(k, D, p, q)
    r["seconds"] = round(time.time() - t, 1)
    print(json.dumps(r))
