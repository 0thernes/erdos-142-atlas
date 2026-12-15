"""Generate tiny exact B&B proof trees for r_3(3)<=2, r_3(8)<=4, r_3(9)<=5, r_3(18)<=8."""

def is_conflict(u, v, w):
    return (u != w and v != w and u != v) and (u + w == 2 * v or v + w == 2 * u or u + v == 2 * w)

def build_tree(n, lim):
    def rec(chosen, avail):
        if len(chosen) + len(avail) <= lim:
            return "L"
        # Pick v in avail maximizing conflicts with chosen, tie-break closest to center
        best_v = None
        best_score = -10**9
        for v in avail:
            kills = sum(1 for w in avail if w != v and any(is_conflict(u, v, w) for u in chosen))
            score = kills * 100 - abs(2 * v - (n - 1))
            if score > best_score:
                best_score = score
                best_v = v
        avail_inc = [w for w in avail if w != best_v and not any(is_conflict(u, best_v, w) for u in chosen)]
        avail_exc = [w for w in avail if w != best_v]
        t_inc = rec(chosen + [best_v], avail_inc)
        t_exc = rec(chosen, avail_exc)
        return f"(B {best_v} {t_inc} {t_exc})"

    return rec([], list(range(n)))

for n, lim in [(3, 2), (8, 4), (9, 5), (18, 8)]:
    t = build_tree(n, lim)
    print(f"n={n:2d}, lim={lim}: tree_len={len(t)} chars, leaves={t.count('L')}")
    with open(f"L:/Erdos 142/04_Research_Campaigns/10_Dec14_Omni_Breakthroughs/02_sharp_uniform_doubling_barrier_104_89/tree_{n}_{lim}.txt", "w") as f:
        f.write(t)
