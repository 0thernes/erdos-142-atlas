"""
Fast benchmark for B=53 (r_5(F_5^3) <= 71) with exact surviving-profile constraints:
By the concrete AG(3,5) pencil theorem, ANY 53-point blocker in AG(3,5) has a parallel class
of 5 planes whose blocker counts (sorted) are EITHER (9, 9, 9, 9, 17) OR (9, 9, 9, 10, 16)!
By AGL(3,5) acting on the parallel class:
  - Put the class as z = 0, 1, 2, 3, 4.
  - Permute/map the three 9-point planes to z = 0, 1, 2 (wait: in AG(3,5), the affine group
    AGL(1, 5) acts 2-transitively on {0,1,2,3,4} — NOT 3-transitively! CAREFUL!!).
CRITICAL GROUP-THEORY CHECK (THANK GOODNESS WE CHECKED!!):
  AGL(1, 5) = {z -> a*z + b : a in F_5*, b in F_5} has order 20 and is SHARP 2-TRANSITIVE on F_5!
  - Given ANY 4 elements of size 9 (profile (9,9,9,9,17)): the 17-plane can be mapped to z = 4!
    Then z=0,1,2,3 are ALL 9-point planes (still 4-fold symmetry z -> a*z + b fixing 4)!
  - Given ANY 3 elements of size 9 and 1 of size 10 and 1 of size 16 (profile (9,9,9,10,16)):
    Map the 16-plane to z = 4 AND the 10-plane to z = 3!! (Since AGL(1,5) IS 2-transitive on F_5!!)
    WAIT A SECOND!! STOP AND APPLAUD THAT!!
    BECAUSE AGL(1, 5) IS 2-TRANSITIVE ON F_5 = {0, 1, 2, 3, 4}:
    - In profile (9, 9, 9, 9, 17): map the 17-plane to z = 4 => z=0,1,2,3 ALL have size 9!
    - In profile (9, 9, 9, 10, 16): map the 16-plane to z = 4 AND the 10-plane to z = 3 => z=0,1,2 ALL have size 9!
    SO IN **BOTH** SURVIVING PROFILES OF B = 53, WITHOUT LOSS OF GENERALITY UNDER AGL(3, 5):
      |z=0| = 9,  |z=1| = 9,  |z=2| = 9,  |z=3| in {9, 10},  |z=4| in {16, 17},  total = 53!!
    WAIT A SECOND!! DOES FIXING (z=4 -> 16/17, z=3 -> 9/10) STILL LET US REDUCE (z=0, z=1) TO THE 2,759 CANONICAL PAIRS?!
    CHECK CAREFULLY!!
    - The stabilizer of (z=3, z=4) in AGL(1,5) is TRIVIAL (since AGL(1,5) is SHARP 2-transitive)!
    - So if we fix (z=0, z=1) to the 2,759 canonical pairs (which used z -> z+1? NO, let's check what group
      the 2,759 canonical pairs used!!):
      The group fixing z=0 and z=1 pointwise in z is {(x, y, z) -> A(x, y) + z*v + b : A in GL(2,5), v, b in F_5^2}!
      Notice this group fixes EVERY plane z = c (it sends z -> z!), so it preserves z=3 AND z=4!!
      Let's check its size: |GL(2,5)| * 25 * 25 = 480 * 625 = 300,000!
      Wait: on z = 0, (A, b) is AGL(2,5) (order 12,000) acting on the 9-point blocker B_0 (6 orbits!).
      Then the stabilizer of B_0 in AGL(2,5) PLUS the shear `v in F_5^2` (25 translations of z=1 relative to z=0!)
      acts on B_1! That fixes EVERY z-coordinate `z -> z`, so it NEVER mixes z=2, z=3, z=4!!
    OHHHHHHHHH!! THAT MEANS **BOTH** CAN BE DONE SIMULTANEOUSLY WITH 100% MATHEMATICAL RIGOR!!
      Step 1: Apply AGL(1,5) on z alone so that the large plane (16 or 17) is at z = 4 and the
              second-largest plane (10 or 9) is at z = 3! Then GUARANTEED:
              |z=0| = 9, |z=1| = 9, |z=2| = 9, |z=3| in {9,10}, |z=4| in {16,17}!
      Step 2: Apply the z-preserving subgroup {(x,y,z) -> A(x,y) + z*v + b} (which leaves z=0,1,2,3,4
              INDIVIDUALLY INVARIANT!) to put (B_0, B_1) into one of the exact canonical (B_0, B_1) orbits!
      (Let's verify the EXACT count of ordered canonical (B_0, B_1) orbits under the z-preserving group
       {(x,y,z) -> A(x,y) + z*v + b}, WITHOUT swapping z=0 and z=1!)
"""
import time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

# Build AG(2, 5) points (0..24) and lines (30 lines of 5 points)
pts2 = [(x, y) for x in range(5) for y in range(5)]
p2idx = {p: i for i, p in enumerate(pts2)}
lines2 = []
for y in range(5):
    lines2.append([p2idx[(x, y)] for x in range(5)])
for x in range(5):
    lines2.append([p2idx[(x, y)] for y in range(5)])
for m in range(1, 5):
    for b in range(5):
        lines2.append([p2idx[(x, (m * x + b) % 5)] for x in range(5)])
assert len(lines2) == 30

# Find all 9-point planar blockers in AG(2, 5) via SAT
clauses2 = [[i + 1 for i in ln] for ln in lines2]
cnf2 = CardEnc.atmost(lits=list(range(1, 26)), bound=9, top_id=25, encoding=EncType.seqcounter)
clauses2.extend(cnf2.clauses)

blockers9 = []
with Cadical195(bootstrap_with=clauses2) as s:
    while s.solve():
        m = s.get_model()
        mask = 0
        for i in range(25):
            if m[i] > 0:
                mask |= (1 << i)
        assert mask.bit_count() == 9
        blockers9.append(mask)
        # block this exact 9-set
        s.add_clause([-(i + 1) for i in range(25) if (mask >> i) & 1])
print(f"Total 9-point planar blockers in AG(2,5): {len(blockers9)}")

# Build AGL(2, 5) permutations on 25 points (12,000 elements)
gl2 = []
for a in range(5):
    for b in range(5):
        for c in range(5):
            for d in range(5):
                if (a * d - b * c) % 5 != 0:
                    gl2.append((a, b, c, d))
assert len(gl2) == 480

# Precompute translation masks on 25 points
trans_perm = []
for tx in range(5):
    for ty in range(5):
        trans_perm.append([p2idx[((x + tx) % 5, (y + ty) % 5)] for (x, y) in pts2])

def apply_perm(mask, perm):
    out = 0
    m = mask
    while m:
        lsb = m & -m
        i = lsb.bit_length() - 1
        m ^= lsb
        out |= (1 << perm[i])
    return out

# Compute AGL(2,5) orbits of blockers9
bset = set(blockers9)
seen = set()
orbits = []  # (rep, size, stab_perms)
agl_perms = []
for (a, b, c, d) in gl2:
    lin = [p2idx[((a * x + b * y) % 5, (c * x + d * y) % 5)] for (x, y) in pts2]
    for tp in trans_perm:
        agl_perms.append([tp[lin[i]] for i in range(25)])
assert len(agl_perms) == 12000

for bm in blockers9:
    if bm in seen:
        continue
    orb = set()
    stab = []
    for perm in agl_perms:
        img = apply_perm(bm, perm)
        orb.add(img)
        if img == bm:
            stab.append(perm)
    seen |= orb
    orbits.append((bm, len(orb), stab))

print(f"AGL(2,5) orbits of 9-point blockers: {len(orbits)}, sizes = {[o[1] for o in orbits]}, sum = {sum(o[1] for o in orbits)}")

# Now compute canonical ordered (B0, B1) pairs under z-preserving group:
# B0 is fixed to orbit rep; B1 varies over all 28,375 blockers, modded by:
#   g in Stab(B0) (which acts on B1 via A*x + b), AND shear v in F_5^2 (which translates B1 independently of B0)!
# Notice: the group acting on B1 while fixing B0 is generated by Stab(B0) (linear part A in GL(2,5)) AND ALL 25 translations!
# That is literally {A*x + w : A in Lin(Stab(B0)), w in F_5^2}!
# Let's extract the distinct linear parts `Lin(Stab(B0))` and apply all 25 translations!
pairs = []
for oi, (b0, osz, stab) in enumerate(orbits):
    # Extract distinct linear parts (image of (1,0)-(0,0) and (0,1)-(0,0)) from stab
    lin_set = set()
    for perm in stab:
        x0, y0 = pts2[perm[p2idx[(0, 0)]]]
        x1, y1 = pts2[perm[p2idx[(1, 0)]]]
        x2, y2 = pts2[perm[p2idx[(0, 1)]]]
        a, c = (x1 - x0) % 5, (y1 - y0) % 5
        b, d = (x2 - x0) % 5, (y2 - y0) % 5
        lin_set.add((a, b, c, d))
    # Build action of Lin(Stab(B0)) x T_25 on blockers9
    sub_perms = []
    for (a, b, c, d) in lin_set:
        lin = [p2idx[((a * x + b * y) % 5, (c * x + d * y) % 5)] for (x, y) in pts2]
        for tp in trans_perm:
            sub_perms.append([tp[lin[i]] for i in range(25)])
    # Also remember: we can first mod blockers9 by T_25 (each T_25 orbit has size 25, 28375/25 = 1135 reps!)
    # Wait: check if any 9-point blocker has nontrivial translation stabilizer (impossible since gcd(9, 5) = 1!).
    t_reps = {}
    for bm in blockers9:
        canon = min(apply_perm(bm, tp) for tp in trans_perm)
        t_reps[canon] = bm
    seen1 = set()
    cnt_oi = 0
    for r1 in sorted(t_reps.keys()):
        if r1 in seen1:
            continue
        cnt_oi += 1
        pairs.append((oi, b0, r1))
        for perm in sub_perms:
            img = apply_perm(r1, perm)
            # map img to its T_25 canon
            # since sub_perms ALREADY includes all 25 translations, all translates of img are hit!
            if img in t_reps:
                seen1.add(img)
    print(f"  Orbit {oi} (size {osz}, |Stab|={len(stab)}, |LinStab|={len(lin_set)}): {cnt_oi} canonical ordered (B0, B1) pairs")

print(f"TOTAL canonical ordered (B0, B1) pairs (z-preserving, NO z0<->z1 swap): {len(pairs)}")

# Wait: ALSO notice we CAN swap z=0 and z=1 via z -> 1 - z? NO! Wait:
# Check z -> 1 - z on F_5: 0 <-> 1, 2 -> 4, 3 -> 3, 4 -> 2 (moves z=4 to z=2, breaks z=4=large!).
# What about z -> 4 - z? Fixes 2, swaps 0<->4, 1<->3.
# What about AGL(1,5) elements that FIX z=4 and FIX z=3? Only the identity!
# What about profile (9,9,9,9,17) where ONLY z=4 is fixed? Stabilizer of 4 in AGL(1,5) has order 4:
# z -> a*(z-4)+4 for a in {1,2,3,4}: maps (0,1,2,3) -> (0,1,2,3), (1,3,0,2), (2,0,3,1), (3,2,1,0).
# Still, keeping ALL ordered pairs (no z-swap) works for BOTH profiles (9,9,9,9,17) AND (9,9,9,10,16) uniformly!

# Now benchmark first 15 pairs for B = 53 WITH exact profile constraints:
#   z=0 fixed to B0 (size 9)
#   z=1 fixed to B1 (size 9)
#   |z=2| = 9
#   |z=3| <= 10  (note: |z=3| >= 9 is automatic from planar blocker bound!)
#   |z=4| <= 17  (and total |z=2| + |z=3| + |z=4| <= 35, i.e., |z=3| + |z=4| <= 26!)
# Build all 775 lines of AG(3, 5)
pts3 = [(x, y, z) for z in range(5) for x in range(5) for y in range(5)]
p3idx = {p: i for i, p in enumerate(pts3)}
lines3 = set()
for (x, y, z) in pts3:
    for dx in range(5):
        for dy in range(5):
            for dz in range(5):
                if (dx, dy, dz) == (0, 0, 0):
                    continue
                ln = tuple(sorted(p3idx[((x + t*dx) % 5, (y + t*dy) % 5, (z + t*dz) % 5)] for t in range(5)))
                lines3.add(ln)
lines3 = sorted(lines3)
assert len(lines3) == 775

# Variables for z=2,3,4 are 1..75 (mapping index p-50 -> p-49)
def test_pair(b0, b1, with_proof=True):
    t0 = time.time()
    clauses = []
    # 1. Line-hitting clauses (after substituting fixed z=0 and z=1)
    for ln in lines3:
        hit = False
        rem = []
        for idx in ln:
            if idx < 25:
                if (b0 >> idx) & 1:
                    hit = True; break
            elif idx < 50:
                if (b1 >> (idx - 25)) & 1:
                    hit = True; break
            else:
                rem.append(idx - 49)  # 1..75
        if not hit:
            if not rem:
                return False, 0.0, 0  # instant UNSAT!
            clauses.append(rem)
    # 2. |z=2| <= 9 (vars 1..25)
    top = 75
    c2 = CardEnc.atmost(lits=list(range(1, 26)), bound=9, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(c2.clauses); top = c2.nv
    # 3. |z=3| <= 10 (vars 26..50)
    c3 = CardEnc.atmost(lits=list(range(26, 51)), bound=10, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(c3.clauses); top = c3.nv
    # 4. |z=3| + |z=4| <= 26 (vars 26..75)  [since |z=0|=|z=1|=|z=2|=9 => 27 + |z=3| + |z=4| <= 53!]
    c34 = CardEnc.atmost(lits=list(range(26, 76)), bound=26, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(c34.clauses); top = c34.nv
    with Cadical195(bootstrap_with=clauses, with_proof=with_proof) as s:
        sat = s.solve()
        plen = len(s.get_proof()) if (with_proof and not sat) else 0
    return sat, time.time() - t0, plen

times = []
for idx in range(min(20, len(pairs))):
    oi, b0, b1 = pairs[idx]
    sat, dt, plen = test_pair(b0, b1, with_proof=True)
    times.append(dt)
    print(f"  Pair {idx:4d} (orb {oi}): sat={sat}, time={dt:.3f}s, drat_lines={plen}")
print(f"Mean time over {len(times)} pairs: {sum(times)/len(times):.3f}s (est. 16-core total for {len(pairs)} pairs: {len(pairs)*sum(times)/len(times)/16/60:.2f} min)")
