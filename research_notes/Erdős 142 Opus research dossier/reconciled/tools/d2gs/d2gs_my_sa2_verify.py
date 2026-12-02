# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
# Own independent exact verifier for Grok seat round-2 Sherali-Adams dual certificates (3-AP hypergraph of [0,N)).
# Written from the definition of the relaxation; does not import or run any other team's code.
import json, sys, itertools
from fractions import Fraction
from pathlib import Path

def lit_poly(v, pos):
    # literal as multilinear poly {mask: coeff}
    return {1 << v: 1} if pos else {0: 1, 1 << v: -1}

def mul(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = m1 | m2
            out[m] = out.get(m, 0) + c1 * c2
    return out

def check(path):
    c = json.loads(Path(path).read_text(encoding='utf-8'))
    n, den = c['n'], c['denominator']
    col = {}   # mask -> accumulated coefficient (so that sum col[m] y_m <= rhs)
    rhs = 0
    kinds = {0: (1, 1), 1: (1, 0), 2: (0, 1), 3: (0, 0)}
    for t in c['terms']:
        w = t['w']
        assert type(w) is int and w > 0
        tag = t['tag']
        if tag[0] == 'atom':
            T, m = tag[1], tag[2]
            a, b, cc = T
            assert 0 <= a < b < cc < n and 0 <= m <= 7
            p = {0: 1}
            for bit, v in enumerate(T):
                p = mul(p, lit_poly(v, (m >> bit) & 1))
        elif tag[0] == 'ap2':
            (a, b, cc), (u, v), kd = tag[1], tag[2], tag[3]
            assert 0 <= a and b - a == cc - b > 0 and cc < n and 0 <= u < v < n and kd in kinds
            ap = {0: 2, 1 << a: -1, 1 << b: -1, 1 << cc: -1}
            pu, pv = kinds[kd]
            p = mul(ap, mul(lit_poly(u, pu), lit_poly(v, pv)))
        elif tag[0] == 'ap0':
            a, b, cc = tag[1]
            assert b - a == cc - b > 0 and cc < n
            p = {0: 2, 1 << a: -1, 1 << b: -1, 1 << cc: -1}
        else:
            raise ValueError(tag)
        for m, co in p.items():
            if m == 0:
                rhs += w * co
            else:
                col[m] = col.get(m, 0) - w * co
    # monomial classes
    def is_ap_mask(m):
        idx = [i for i in range(n) if m >> i & 1]
        if len(idx) != 3: return False
        return idx[1] - idx[0] == idx[2] - idx[1]
    high = sum(1 for m, v in col.items() if bin(m).count('1') > 3 and v != 0)
    slack = 0
    # singletons target den, pairs target 0, non-AP triples target 0, AP triples free
    for i in range(n):
        slack += max(den - col.get(1 << i, 0), 0)
    for i, j in itertools.combinations(range(n), 2):
        slack += max(0 - col.get((1 << i) | (1 << j), 0), 0)
    for i, j, k in itertools.combinations(range(n), 3):
        m = (1 << i) | (1 << j) | (1 << k)
        if not is_ap_mask(m):
            slack += max(0 - col.get(m, 0), 0)
    upper = Fraction(rhs + slack, den)
    rec = Fraction(c['upper_numerator'], c['upper_denominator'])
    return dict(n=n, terms=len(c['terms']), rhs=rhs, slack=slack, high=high, upper=upper,
                rec_rhs=c['rhs_numerator'], rec_slack=c['slack_numerator'], rec_upper=rec,
                match=(rhs == c['rhs_numerator'] and slack == c['slack_numerator'] and upper == rec),
                per_site=upper / n, below_half=(upper / n < Fraction(1, 2)))

if __name__ == '__main__':
    base = Path(sys.argv[1])
    out = []
    for n in (17, 20, 21, 22, 23, 24, 25, 26):
        r = check(base / f'sa_round2_cert_grok_N{n}.json')
        print(n, r['terms'], r['rhs'], r['slack'], r['high'], r['upper'], float(r['per_site']), r['match'], r['below_half'])
        out.append({k: (str(v) if isinstance(v, Fraction) else v) for k, v in r.items()})
    # subadditivity closure for 24..26 using U(1)<=1,U(3)<=2 and certified 22,23
    U = {int(o['n']): Fraction(o['upper']) for o in out}
    print('U24<=U23+1', U[23] + 1, U[23] + 1 < 12)
    print('U25<=U22+U3', U[22] + 2, U[22] + 2 < Fraction(25, 2))
    print('U26<=U23+U3', U[23] + 2, U[23] + 2 < 13)
    best = min(U[n] / n for n in U)
    print('best per-site', best, float(best), 'N=', [n for n in U if U[n]/n == best])
    print('0.47478931 bound for N=25 claim:', Fraction(118697327, 250000000) < Fraction(47478931, 10**8))
    json.dump(out, open(sys.argv[2], 'w'), indent=1)
