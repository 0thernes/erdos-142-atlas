"""Verify finite-search controls and aggregate all disjoint shards. Use python -I."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit('Assertions must be enabled')
base = Path(__file__).resolve().parent
src = hashlib.sha256((base / 'fast.cpp').read_bytes()).hexdigest()

def run(name, *args):
    exe = base / (name + ('.exe' if os.name == 'nt' else ''))
    return subprocess.check_output([str(exe), *map(str, args)], text=True, cwd=base)

def free(s):
    return all(2*b-a not in s for a,b in combinations(sorted(s), 2))

def check_witness(s, n, goal, a):
    assert len(s) == len(set(s)) == goal and min(s) >= 0 and max(s) < n
    assert a in [sum(x%3 == r for x in s) for r in range(3)] and free(set(s))

def decision(n, goal, a, expected):
    log = run('fast', n, goal, a, a)
    found = 'WITNESS' in log
    assert found == expected and log.endswith('FOUND\n' if found else 'EXHAUSTED\n'), log
    if found:
        s = list(map(int, re.search(r'WITNESS .+? : (.+)', log)[1].split()))
        check_witness(s, n, goal, a)
        return sorted(s)
    if n == 212:
        assert re.search(r'class 0 size 21 visited 4 cpu [0-9.]+ hits 0',log)
        assert 'depth 0 8 ' in log

def controls():
    total = hits = 0
    for n in (6, 7, 8, 13, 14, 15, 16):
        triples = [(1<<i)|(1<<(i+d))|(1<<(i+2*d))
                   for i in range(n) for d in range(1,n) if i+2*d<n]
        possible = {(m.bit_count(), sum((m>>i)&1 for i in range(r,n,3)))
                    for m in range(1<<n) if all(m&t != t for t in triples)
                    for r in range(3)}
        for a in range(1,(n+2)//3+1):
            for goal in range(a+1,n+1):
                yes = (goal, a) in possible
                decision(n, goal, a, yes)
                total += 1
                hits += int(yes)
    print('Small decisions checked', total, 'positive', hits, flush=True)
    full = decision(212,42,21,True)
    for goal in (43,44):
        decision(212,goal,21,False)
    print('42-point control and two 21-row exclusions passed', flush=True)
    # Ergezer, arXiv:2606.04016. Subtract 1 to use zero-based indexing.
    known = [i-1 for i in (3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,
             75,76,91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,202,
             204,205,207,211)]
    check_witness(known,212,43,19)
    for n, a, expected in [(71,21,4),(71,20,3122),(70,20,1046)]:
        last = run('enumerate',n,a).splitlines()[-1].split()
        assert list(map(int,last[:3])) == [n,a,expected], last
        print('Second census',n,a,expected,flush=True)
    return {'source_sha256':src,'small_decisions':total,'positive_decisions':hits,
            'full_row_witness_zero_based':full,'known_43_zero_based':known}

def aggregate():
    depth = [[0,0,0] for _ in range(13)]
    logs = base / 'proof20'
    tasks = 0
    ranks = set()
    for a,n in [(0,3122),(2,1046)]:
        for start in range(1,n+1,125):
            end = min(start+124,n)
            path = logs / f'{a}_{start}_{end}.log'
            assert path.with_suffix('.source').read_text() == src
            log = path.read_text()
            assert log.startswith(f'range {start} {end} class {a} n 212 goal 44 interval 20 20\n')
            assert log.endswith('EXHAUSTED\n') and 'WITNESS' not in log and log.count('visited')==1
            assert re.search(fr'class {a} size 20 visited {n} cpu [0-9.]+ hits 0',log)
            ranks.add(tuple(map(int, log.splitlines()[1].split()[1:])))
            rows = [list(map(int, line.split()[1:])) for line in log.splitlines() if line.startswith('depth ')]
            assert len(rows)==13 and rows[0][1] == 2*(end-start+1) and rows[-1][2]==0
            for j,(d,entered,children,checked) in enumerate(rows):
                assert j==d and (j==0 or entered==rows[j-1][2]) and 0<=checked<=entered
                for p,v in enumerate((entered,children,checked)):
                    depth[j][p]+=v
            tasks+=1
    assert tasks==34 and depth[0][0]==8336 and len(ranks)==1
    rank, = ranks
    assert len(rank)==71 and rank[-2:]==(20,21)
    return {'shards':tasks,'cores':depth[0][0]//2,'interval_ranks':rank,
            'by_depth_entered_children_checked':depth,
            'profiles_still_to_test':[s for s in combinations_with_replacement(range(6,20),3) if sum(s)==44]}

if __name__=='__main__':
    control_file = base / 'controls.json'
    if '--aggregate' not in sys.argv:
        results = controls()
        control_file.write_text(json.dumps(results,indent=2)+'\n')
    if '--controls' not in sys.argv:
        results = json.loads(control_file.read_text())
        assert results['source_sha256']==src
        results.update(aggregate())
        print('Checked',results['shards'],'shards and',results['cores'],'cores.')
        print('Remaining sorted profiles',len(results['profiles_still_to_test']))
        (base/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
