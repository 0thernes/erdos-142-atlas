import sys, json
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import mcode_alpha as M

for steps in [(1,2,3,4),(8,),(1,2,3,5,6,7),(1,2,4,5,6),(1,2,3),(1,2,3,4,5,6,7,8),(5,6,7,8)]:
    st,p1,p2,b = M.build_graph(3, steps)
    r = M.max_cycle_mean(st,p1,p2,b)
    h = M.potential(st,p1,p2,b,r)
    w = M.tight_cycle_word(st,p1,p2,b,h,r)
    print(f"F={steps!s:26s} V={len(st):6d} alpha={str(r):>8s} cert={M.certificate_holds(st,p1,p2,b,h,r)} wit={M.word_avoids(w,3,steps)} word={w[:60]}")
