"""Parse Tables A, B, C of C2_cross_model_audit.md and compare every cell with the
verifier's own recomputation (v_density.json, v_half.json, v_sandwich.json,
v_orbits.json) and with the C2 auditor's stored JSON. Run: py -3.12 -I -B v_notes_check.py"""
import json
import os
import re
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
AUDIT = os.path.dirname(HERE)
NOTES = os.path.join(os.path.dirname(os.path.dirname(AUDIT)), 'research_notes',
                     'Erdős 142 Opus research dossier', 'C2_cross_model_audit.md')


def table_after(lines, header_start):
    i = next(j for j, l in enumerate(lines) if l.startswith(header_start))
    rows = []
    for l in lines[i + 2:]:
        if not l.startswith('|'):
            break
        rows.append([c.strip().replace('**', '') for c in l.strip().strip('|').split('|')])
    return rows


def frac(s):
    return Fraction(s.split()[0])


def at(s):
    m = re.search(r'\((\d+)\)', s)
    return int(m.group(1)) if m else None


def hist(s):
    return {a.strip(): int(b) for a, b in (x.split(':') for x in s.split(','))}


lines = open(NOTES, encoding='utf-8').read().splitlines()
dens = {(r['k'], r['D']): r for r in json.load(open(os.path.join(HERE, 'v_density.json'), encoding='utf-8'))}
half = {(r['k'], r['m']): r for r in json.load(open(os.path.join(HERE, 'v_half.json'), encoding='utf-8'))['rows']}
sand = {(r['k'], r['D']): r for r in json.load(open(os.path.join(HERE, 'v_sandwich.json'), encoding='utf-8'))['rows']}
orb = json.load(open(os.path.join(HERE, 'v_orbits.json'), encoding='utf-8'))
c2id = {(r['k'], r['D']): r for r in json.load(open(os.path.join(AUDIT, 'results_independent_density.json'), encoding='utf-8'))}
probs = []

# ---- Table A
A = table_after(lines, '| k | D | Codex δ')
for c in A:
    k, D = int(c[0]), int(c[1])
    d = dens[(k, D)]
    delta = Fraction(d['delta'])
    checks = {
        'Codex δ': frac(c[2]) == delta and c[2] == d['delta'],
        'R–Z value': frac(c[3]) == delta,
        'R–Z denominator = quasi-period': int(c[3].split('/')[1]) == d['quasi_period'],
        'Howard': frac(c[4]) == delta,
        'Karp': c[5] in ('–', '-') or frac(c[5]) == delta,
        'periodic': c[6] in ('–', '-') or frac(c[6]) == delta,
        'V': int(c[7]) == d['V'], 'E': int(c[8]) == d['E'],
        'C codex': int(c[9]) == d['Cstar'], 'C*': int(c[10]) == d['Cstar'],
        'quasi-period': int(c[11]) == d['quasi_period'], 'n0': int(c[12]) == d['n0'],
    }
    key = f'{k},{D}'
    if key in orb:
        o = orb[key]
        if o['branching_sccs']:
            checks['orbits'] = c[13].startswith('infinitely many')
        else:
            n = int(c[13].split()[0])
            lens = sorted(set(int(x) for x in re.findall(r'\d+', c[13].split('(')[1])))
            checks['orbits'] = n == o['n_orbits'] and lens == sorted(set(o['orbit_lengths']))
    # Karp / periodic columns present exactly where C2 ran them
    r2 = c2id[(k, D)]
    checks['Karp column present iff C2 ran Karp'] = (c[5] not in ('–', '-')) == (r2.get('density_karp') is not None)
    checks['periodic column present iff C2 ran it'] = (c[6] not in ('–', '-')) == (r2.get('periodic_search_best_density') is not None)
    bad = [x for x, ok in checks.items() if not ok]
    if bad:
        probs.append(('A', k, D, bad, c))
print('Table A rows parsed:', len(A))

# ---- Table B
B = table_after(lines, '| k | m | r(m) | r(2m)')
for c in B:
    k, m = int(c[0]), int(c[1])
    h = half[(k, m)]
    checks = {
        'r(m)': int(c[2]) == h['r_m'], 'r(2m)': int(c[3]) == h['r_2m'], 'Δ': int(c[4]) == h['Delta'],
        'optimal halves': int(c[5]) == h['optimal_left_count'],
        'histogram': hist(c[6]) == h['completion_histogram'], 'PoC': int(c[7]) == h['PoC'],
        'worst': int(c[8]) == h['worst_loss'], 'global optima': int(c[9]) == h['global_optima'],
        'left sizes': hist(c[10]) == h['left_sizes'], 'codex match yes': c[11] == 'yes' and h['codex_match'],
    }
    bad = [x for x, ok in checks.items() if not ok]
    if bad:
        probs.append(('B', k, m, bad, c))
print('Table B rows parsed:', len(B))

# ---- Table C
C = table_after(lines, '| k | D | L | δ | U1')
for c in C:
    k, D = int(c[0]), int(c[1])
    s = sand[(k, D)]
    checks = {
        'L': int(c[2]) == s['L'], 'δ': frac(c[3]) == Fraction(s['delta']), 'U1': frac(c[4]) == Fraction(s['U1']),
        'U2': frac(c[5]) == Fraction(s['U2']), 'U2 at (smallest n)': at(c[5]) == min(s['U2_at']),
        'Lpad': frac(c[6]) == Fraction(s['Lpad']), 'Lpad at (largest m)': at(c[6]) == max(s['Lpad_at']),
        'Lcyc (N<=D convention)': frac(c[7]) == Fraction(s['Lcyc_N_le_D']),
        'Lcyc at (largest N, N<=D)': at(c[7]) == max(s['Lcyc_N_le_D_at']),
        'Lcyc as stated in Theorem A (N<=D+1)': frac(c[7]) == Fraction(s['Lcyc_N_le_Dplus1']),
        'ratio': Fraction(c[8]) == Fraction(s['ratio']),
    }
    bad = [x for x, ok in checks.items() if not ok]
    if bad:
        probs.append(('C', k, D, bad, c))
print('Table C rows parsed:', len(C))

# ---- C2 stored R_first_terms vs verifier R
sp = json.load(open(os.path.join(AUDIT, 'results_sandwich_prefix.json'), encoding='utf-8'))
rmis = []
for r in sp['rows']:
    mine = dens[(r['k'], r['D'])]
    seq = r['R_first_terms']
    # verifier stored only first 30 terms; recompute lengths compared
    n = min(len(seq), len(mine['R_first']))
    if seq[:n] != mine['R_first'][:n]:
        rmis.append((r['k'], r['D']))
bf_range = {(r['k'], r['D']): min(len(r['R_first_terms']) - 1, 34) for r in sp['rows'] if (r['k'] - 1) * r['D'] <= 16}
claimed = {(k, D): min(34, (k - 1) * D + 1 + 24) for (k, D) in bf_range}
summary = dict(
    problems=probs,
    R_first_terms_mismatch=rmis,
    bruteforce_values_actual=sum(bf_range.values()),
    bruteforce_values_if_range_were_min34_Lplus24=sum(claimed.values()),
    bruteforce_cases_with_shorter_range_than_claimed=[(k, D, bf_range[(k, D)], claimed[(k, D)]) for (k, D) in bf_range if bf_range[(k, D)] < claimed[(k, D)]],
    howard_max_iterations=max(r['howard_iterations'] for r in c2id.values()),
    strongly_connected_all=all(r['reachable_from_zero'] == r['vertices'] == r['coreachable_to_zero'] for r in c2id.values()),
    karp_cases=sum(1 for r in c2id.values() if r.get('density_karp') is not None),
    periodic_cases=sum(1 for r in c2id.values() if r.get('periodic_search_best_density') is not None),
)
with open(os.path.join(HERE, 'v_notes_check.json'), 'w', encoding='utf-8') as f:
    json.dump(summary, f, indent=1, default=str)
print(json.dumps(summary, indent=1, default=str))
