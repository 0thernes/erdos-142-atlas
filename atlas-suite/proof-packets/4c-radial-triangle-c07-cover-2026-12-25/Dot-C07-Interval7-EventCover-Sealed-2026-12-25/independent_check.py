
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,math,sys
P=Path(__file__).parent
cover=json.loads((P/"cover.json").read_text(encoding="utf8"))
dictionary=json.loads((P/"guard-dictionary.json").read_text(encoding="utf8"))
def evalp(a,x):
    v=Q(0)
    for k in reversed(a):v=v*x+k
    return v
# Independent Horner-degree-elevation conversion, not producer's
# affine monomial substitution + power-to-Bernstein conversion.
def bernstein(a,l,h):
    b=[a[-1]]
    for constant in reversed(a[:-1]):
        n=len(b)
        b=[constant+(Q(n-i,n)*l*b[i] if i<n else 0)+(Q(i,n)*h*b[i-1] if i else 0) for i in range(n+1)]
    return b
powers={}
for key,a in dictionary.items():
    assert hashlib.sha256(json.dumps(a,separators=(",",":")).encode()).hexdigest()==key
    powers[key]=list(map(Q,a))
intervals=[];guard_refs=0;coeff_count=0;stricts=0;weak=0;source_points=0;values={}
for c in cover["chambers"]:
    l,h,m=map(Q,[c["left_z"],c["right_z"],c["sample_z"]])
    assert 0<=l<m<h<=1
    intervals.append((l,h))
    for id,strict,calls in c["guard_refs"]:
        assert id in powers and calls>0
        b=bernstein(powers[id],l,h)
        coeff_count+=len(b);guard_refs+=1
        assert (min(b)>0) if strict else (min(b)>=0 and max(b)>0)
        stricts+=bool(strict);weak+=not strict and min(b)==0
    a=list(map(Q,c["power_numerator"]));d=list(map(Q,c["power_denominator"]))
    n=bernstein(a,l,h);de=bernstein(d,l,h)
    if max(n)<0 and max(de)<0:n=[-x for x in n];de=[-x for x in de]
    assert n==list(map(Q,c["bernstein_numerator"])) and de==list(map(Q,c["bernstein_denominator"]))
    coeff_count+=len(n)+len(de)
    assert min(n)>0 and min(de)>0
    lower=min(n)/max(de)+Q(c["threshold"])
    assert lower==Q(c["exact_uniform_lower"])>Q(c["threshold"])
    for z,v in zip([l,m,h],c["residual_values"]):
        actual=evalp(a,z)/evalp(d,z)+Q(c["threshold"])
        assert actual==Q(v);source_points+=1
        if z in values:assert actual==values[z]
        values[z]=actual
# Merge overlapping or adjacent closed intervals exactly.
union=[]
for l,h in sorted(intervals):
    if union and l<=union[-1][1]:union[-1]=(union[-1][0],max(h,union[-1][1]))
    else:union.append((l,h))
measure=sum((h-l for l,h in union),Q(0))
assert measure==Q(cover["certified_length_fraction"])
gaps=[];pos=Q(0)
for l,h in union:
    if l>pos:gaps.append((pos,l))
    pos=h
if pos<1:gaps.append((pos,Q(1)))
assert sum((h-l for l,h in gaps),Q(0))+measure==1
# Negative test: wrong sign coefficient must be rejected.
assert min(bernstein([-Q(1)],Q(0),Q(1)))<0
out={"status":"PASS","chambers":len(intervals),"disjoint_union_pieces":len(union),"exact_certified_fraction":str(measure),"exact_unresolved_fraction":str(1-measure),"unresolved_components":len(gaps),"unresolved_gaps":[list(map(str,x)) for x in gaps],"distinct_normalized_guard_polynomials":len(powers),"guard_references_checked":guard_refs,"strict_guard_references":stricts,"weak_with_boundary_zero":weak,"bernstein_coefficient_checks":coeff_count,"source_values_polynomial_crosschecks":source_points,"shared_source_values_checked":source_points-len(values),"uniform_lower_min":str(min(Q(c["exact_uniform_lower"]) for c in cover["chambers"]))}
(P/"independent-replay.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print("PASS",len(intervals),float(measure),len(union),len(gaps),guard_refs,coeff_count,source_points,stricts,weak)
