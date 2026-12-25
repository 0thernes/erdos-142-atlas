from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
import json,sys,hashlib
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent
cover=json.loads((p/'cover.json').read_text(encoding='utf8')); summary=json.loads((p/'event-summary.json').read_text(encoding='utf8')); dictionary=json.loads((p/'guard-dictionary.json').read_text(encoding='utf8'))
chambers={(c['left_z'],c['right_z']):c for c in cover['chambers']}
assert len(chambers)==len(cover['chambers'])==summary['certified_chambers']==61
pieces=sorted((Q(c['left_z']),Q(c['right_z'])) for c in chambers.values())
assert all(a<b for a,b in pieces) and all(a[1]<b[0] for a,b in zip(pieces,pieces[1:]))
measure=sum((b-a for a,b in pieces),Q(0));assert measure==Q(summary['exact_certified_fraction'])==Q(cover['certified_length_fraction'])
gaps=[(Q(0),pieces[0][0])]+[(a[1],b[0]) for a,b in zip(pieces,pieces[1:])]+[(pieces[-1][1],Q(1))]
assert all(a<b for a,b in gaps)
assert len(gaps)==summary['disjoint_complement_components']==cover['unresolved_gap_count']==62
assert gaps==[tuple(map(Q,v)) for v in cover['remaining_gaps']]
assert Q(summary['exact_unresolved_fraction'])==1-measure
seen=set();rational=irrational=0;slivers=set()
for r in summary['selected_event_receipts']:
    side=r['side'];key=(r['chamber_left_z'],r['chamber_right_z'])
    assert key in chambers and (key,side) not in seen;seen.add((key,side))
    c=chambers[key];endpoint=Q(r['selected_endpoint_z']);assert endpoint==Q(c[side+'_z'])
    lo,hi=map(Q,r['isolator'])
    e=[x for x in c['events'] if x['side']==side and x['strict']==r['strict'] and tuple(map(Q,x['isolator']))==(lo,hi)]
    assert len(e)==1
    a=list(map(Q,e[0]['power'])); ev=lambda z:sum(v*z**i for i,v in enumerate(a))
    assert 0<=lo<=hi<=1 and (endpoint==hi if side=='left' else endpoint==lo)
    assert any(a==list(map(Q,dictionary[k])) for k,strict,calls in c['guard_refs'] if strict==e[0]['strict'])
    if lo==hi:
        assert ev(lo)==0 and r['type']=='exact rational event';rational+=1
    else:
        assert len(a)==3 and r['type']=='irrational quadratic root isolator'
        disc=a[1]**2-4*a[2]*a[0]
        assert disc>0 and not(isqrt(disc.numerator)**2==disc.numerator and isqrt(disc.denominator)**2==disc.denominator)
        assert ev(lo)*ev(hi)<0
        # Derivative affine, with sign constant and nonzero throughout isolator.
        assert (a[1]+2*a[2]*lo)*(a[1]+2*a[2]*hi)>0
        assert any(g<=lo<=hi<=h for g,h in gaps)
        slivers.add((lo,hi));irrational+=1
assert len(seen)==summary['event_boundaries']==122 and rational==summary['rational_event_boundaries']==30 and irrational==summary['irrational_quadratic_event_boundaries']==92
assert slivers=={tuple(map(Q,x)) for x in summary['unresolved_selected_isolator_slivers']}
sliver_len=sum((b-a for a,b in slivers),Q(0));assert sliver_len==Q(summary['exact_selected_isolator_sliver_fraction'])
assert len(slivers)==summary['unresolved_selected_isolator_sliver_count']==92
assert all(a[1]<=b[0] for a,b in zip(sorted(slivers),sorted(slivers)[1:]))
assert summary['raw_guard_polynomial_calls']==sum(calls for c in cover['chambers'] for _,_,calls in c['guard_refs'])
assert len(dictionary)==summary['unique_normalized_guard_polynomials']==2153
assert len(cover['failures'])==summary['failure_count']==0
print(json.dumps({'charts':len(pieces),'gaps':len(gaps),'rational_events':rational,'irrational_quadratic_isolators':irrational,'guard_dictionary_members':len(dictionary),'selected_sliver_length_verified':True,'all_boundary_polynomials_bound_to_chart_guard_refs':True}))
