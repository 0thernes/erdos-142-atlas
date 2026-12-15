"""Independent count of twelve-deletion neighborhoods. Run from any directory."""
from itertools import combinations
from math import comb
from pathlib import Path
import re

def check(condition, message):
    if not condition:
        raise ValueError(message)

def get_list(path, pattern):
    entry = re.search(pattern, path.read_text(encoding="utf-8"), re.S)
    check(entry, str(path))
    return [int(x) for x in entry[1].split(',')]

root=Path(__file__).resolve().parent
s=get_list(root/"angle18.cpp", r"seed=\{([\d,\s]+)\}")
s2=get_list(root/"independent18.cpp", r"S\[L\]=\{([\d,\s]+)\}")
s3=get_list(root.parent/"Twelve.lean", r"def seed : List Nat :=\s*\[([\d,\s]+)\]")
check(s == s2 == s3 and len(s) == len(set(s)) == 43, "seed drift")
def ap_free(S):
    return not any(a+c==2*b for a,b,c in combinations(sorted(S),3))

T={x+1 for x in s}
check(min(T)==4 and max(T)==212 and ap_free(T), "normalized seed")
images=[{213-(x-i) if reflect else x-i for x in T} for i in range(4) for reflect in [False,True]]
check(len({frozenset(b) for b in images})==8, "image count")
check(all(1<=min(b) and max(b)<=212 and ap_free(b) for b in images), "images")
print("Images in Lean order, zero-based indices")
for a in images:
    print(*(len(a&b) for b in images))
cut=31
pairs=[]
for i,j in combinations(range(8),2):
    m=len(images[i]&images[j])
    check(m<=18,"overlap exceeds 18")
    if m >= 2*cut-44:
        pairs.append((i,j))
check(pairs==[(0,5),(1,4),(2,3)], "pairs")
check(len({i for pair in pairs for i in pair})==2*len(pairs),"possible triple overlap")
print("Intersecting neighborhood indices",pairs)
one=sum(comb(43,d)*comb(169,d+1) for d in range(13))
two=comb(25,13)**2
union=8*one-len(pairs)*two
print("One neighborhood",one)
print("Each nonempty pair intersection",two)
print("Union",union)
check(union==1161893306701785033854956629408, "union")
print("This count does not check the progressions of all candidate sets.")
