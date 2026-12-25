from collections import Counter,defaultdict
from itertools import product,combinations
from pathlib import Path
import json

def check(cond,why):
    if not cond:raise AssertionError(why)
def ternary(x,n):
    d=[]
    for _ in range(n):
        x,r=divmod(x,3);d.append(str(r))
    return ''.join(reversed(d))
def key(w):
    return (w[:2],w[-2:],tuple(sorted(Counter(w[i:i+3] for i in range(len(w)-2)).items())))
def refkey(w):
    counts=[0]*27
    for a,b,c in zip(w,w[1:],w[2:]):counts[9*int(a)+3*int(b)+int(c)]+=1
    return (w[:2],w[-2:],tuple(counts))
def decode_key(k):
    ep0,ep1,counts=k
    return (ep0,ep1,tuple((ternary(i,3),n) for i,n in enumerate(counts) if n))
def modular_bad(a,B):
    S=set(a);return any((2*y-x)%B in S for x in a for y in a if x!=y)
def exact_aps(a):
    S=set(a);return {(x,(x+z)//2,z) for x,z in combinations(a,2) if (x+z)%2==0 and (x+z)//2 in S}
rows=[];largest=[];dirty=[]
for n in range(3,13):
    # Primary generation extends the language without enumerating forbidden words.
    w=['']
    for _ in range(n):w=[s+c for s in w for c in '012' if not s or c=='0' or s[-1]!=c]
    groups=defaultdict(list)
    for s in w:groups[key(s)].append(int(s,3))
    # Independent oracle: enumerate all ternary integers, filter forbidden
    # adjacency via strings, encode trigram vector by arithmetic indices.
    ref=defaultdict(list)
    for digits in product('012',repeat=n):
        s=''.join(digits)
        if '11' not in s and '22' not in s:ref[refkey(s)].append(int(s,3))
    check(dict(groups)=={decode_key(k):a for k,a in ref.items()},"independent group mismatch")
    # Binary unrestricted-language comparator uses all 0/1 words, not the
    # ternary rule: this gives the stronger/fairer binary profile comparator.
    bg=Counter(key(format(x,f'0{n}b')) for x in range(1<<n))
    b=max(bg.values());B=3**n;clean=[];bad=[];aps=0
    for k,a in groups.items():
        has=exact_aps(a)
        mod=modular_bad(a,B)
        check(bool(has)==mod,("cyclic/ordinary mismatch",n,k))
        if has:
            bad.append((a,has));aps+=len(has)
        else:clean.append(a)
    good=max(clean,key=lambda a:(len(a),tuple(-x for x in a)))
    rows.append(dict(length=n,language_size=len(w),fiber_count=len(groups),
                     maximum_profile_size=max(map(len,groups.values())),
                     maximum_clean_profile_size=len(good),binary_maximum_profile_size=b,
                     dirty_fibers=len(bad),nontrivial_aps=aps))
    if n==12:largest=good;dirty=bad
check(len(largest)==30 and len(dirty)==1,"n=12 profile result")
bad,triples=dirty[0];check(len(bad)==8 and len(triples)==1,"unique dirty-fiber AP")
triple=next(iter(triples));repair=sorted(set(bad)-{triple[1]})
check(len(repair)==7 and not modular_bad(repair,3**12),"repair failed")
# Explicit product construction: two 12-digit blocks, concatenated.
B=3**12;C=sorted(x*B+y for x in largest for y in largest)
check(len(C)==len(set(C))==900,"product injectivity")
check(not modular_bad(C,B*B),"product cyclic AP")
check(len({key(ternary(x,24)) for x in C})==1,"product profile changed")
check(all('11' not in ternary(x,24) and '22' not in ternary(x,24) for x in C),"concatenation rule")
# Negative controls: reinserting removed midpoint; one-digit unrestricted
# bits are cyclic AP-free but adding any ternary word with digit 2 creates AP
# from binary words by choosing coordinatewise endpoints (no carries).
check(modular_bad(bad,B) and tuple(triple) in exact_aps(bad),"dirty control")
maximality_controls=0
for digits in product(range(3),repeat=6):
    if 2 not in digits:continue
    x=int(''.join(str(v if v<2 else 0) for v in digits),3)
    y=int(''.join(str(v if v<2 else 1) for v in digits),3)
    z=int(''.join(map(str,digits)),3)
    check(x<y<z and x+z==2*y,"binary maximality control")
    maximality_controls+=1
# Analytic sparse carry theorem: fix initial 0, require two zeros between
# nonzero digits, then equal digit sum and squared sum imply cyclic AP-free.
sparse=[]
for n in range(3,15):
    ws=["0"]
    for _ in range(n-1):
        ws=[w+c for w in ws for c in "012" if c=="0" or all(v=="0" for v in w[-2:])]
    G=defaultdict(list)
    for w in ws:
        digits=list(map(int,w));G[(sum(digits),sum(v*v for v in digits))].append(int(w,3))
    check(all(not modular_bad(a,3**n) for a in G.values()),"sparse carry theorem")
    sparse.append({"length":n,"words":len(ws),"score_fibers":len(G),"max":max(map(len,G.values())),
                   "ordered_pair_checks":sum(len(a)*(len(a)-1) for a in G.values())})
# Explicit one-1 one-2 count and common-end profile, larger lengths.
explicit=[]
for n in range(8,25):
    A=[]
    for i in range(2,n-2):
        for j in range(2,n-2):
            if abs(i-j)<3:continue
            w=["0"]*n;w[i]="1";w[j]="2";A.append("".join(w))
    check(len(A)==(n-7)*(n-6) and len(set(A))==len(A),"explicit cardinality")
    check(len({key(w) for w in A})==1 and not modular_bad([int(w,3) for w in A],3**n),"explicit profile/cyclic")
    explicit.append({"length":n,"size":len(A)})
out={"sparse_fiber_checks":sparse,"explicit_family_checks":explicit,"scope":"Exact finite selected trigram-profile fibers; not a new 4c bound",
     "rows":rows,"n12_maximum_clean_fiber":largest,
     "n12_maximum_clean_words":[ternary(x,12) for x in largest],
     "n12_maximum_clean_profile":key(ternary(largest[0],12)),
     "n12_dirty_fiber":bad,"n12_unique_ap":triple,"n12_repair":repair,
     "two_block_product_size":len(C),"two_block_product_modulus":B**2,
     "two_block_product_ordered_pair_checks":len(C)*(len(C)-1),
     "binary_maximality_n6_controls":maximality_controls}
Path(__file__).with_name("result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({"lengths":len(rows),"language_words":sum(r["language_size"] for r in rows),"profile_fibers":sum(r["fiber_count"] for r in rows),"max":len(largest),"binary_max":rows[-1]["binary_maximum_profile_size"],"repaired":len(repair),"product":len(C),"controls":maximality_controls}))