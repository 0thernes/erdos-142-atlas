import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import mcode_alpha as M

steps=(5,6,7,8)
st,p1,p2,b = M.build_graph(3, steps)
r = M.max_cycle_mean(st,p1,p2,b)
h = M.potential(st,p1,p2,b,r)
w = M.tight_cycle_word(st,p1,p2,b,h,r)
print("len(word) =", len(w))
print("count1    =", w.count("1"))
print("density   =", Fraction(w.count("1"), len(w)))
print("alpha     =", r)
print("equal     =", Fraction(w.count("1"), len(w)) == r)
print("word      =", w)
print("avoids    =", M.word_avoids(w,3,steps), M.long_segment_avoids(w,3,steps))
# independently: is the word's first AP of difference d>=1 exactly what we expect?
p=len(w)
for d in range(1, p+1):
    for stt in range(p):
        if all(w[(stt+j*d)%p]=="1" for j in range(3)):
            print("first 3-AP at d=",d,"start",stt); break
    else:
        continue
    break
