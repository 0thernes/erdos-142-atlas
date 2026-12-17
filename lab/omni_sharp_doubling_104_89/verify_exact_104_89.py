from fractions import Fraction

# Check exact integer knot values for 104/89, 48/41, 32/27 scaled so F(d, x) = A*x + extra(d, x % (2*d))!
# Wait: for 104/89:
# Original normalization had F(54) = 1, F(108) = 104/89, alpha = 26 / 2403 = 26 / (27 * 89).
# Let's rescale F by 27 * 89 = 2403 (or 54 * 89 = 4806?):
# Wait: if we rescale F by 89 * 54 = 4806, then at u = x (with d = 54):
#   alpha_new = 4806 * 26 / 2403 = 52!
#   F(d, x) = 52*x + extra(d, x % (2*d))!
#   At x = d (= 54): F(54, 54) = 89 * 54 = 4806, so extra(54, 54) = (89 - 52)*54 = 37*54!
#   At x = 2d (= 108): F(54, 108) = 104 * 54 = 5616, so extra(54, 0) = 0!
# Let's verify EVERY knot of 104/89 from extract_knots.py when multiplied by 4806 (= 54 * 89)!
# And check exact slopes on every segment (no rounding error — pure exact Fractions!).

knots_104_89 = [
    (0,   Fraction(0, 1)),
    (1,   Fraction(55, 2403)),
    (9,   Fraction(40, 267)),
    (12,  Fraction(130, 801)),
    (13,  Fraction(418, 2403)),
    (14,  Fraction(473, 2403)),
    (15,  Fraction(167, 801)),
    (18,  Fraction(59, 267)),
    (24,  Fraction(161, 801)),
    (26,  Fraction(485, 2403)),
    (28,  Fraction(514, 2403)),
    (30,  Fraction(172, 801)),
    (36,  Fraction(52, 267)),
    (39,  Fraction(166, 801)),
    (40,  Fraction(526, 2403)),
    (41,  Fraction(581, 2403)),
    (42,  Fraction(203, 801)),
    (45,  Fraction(71, 267)),
    (53,  Fraction(944, 2403)),
    (54,  Fraction(37, 89)),
    (108, Fraction(0, 1)),
]

# Scale by 4806 = 54 * 89:
print("104/89 scaled by 4806 (so d = 54, F(d, x) = 52*x + extra(d, x % 2d)):")
pts = [(i, g * 4806) for i, g in knots_104_89]
for idx in range(len(pts) - 1):
    x0, y0 = pts[idx]
    x1, y1 = pts[idx + 1]
    slope = Fraction(y1 - y0, x1 - x0)
    # y(u) = y0 + slope * (u - x0) = slope * u + (y0 - slope * x0)
    # In terms of general d (where 54 -> d, so x0 -> x0*d/54, y0 -> y0*d/54):
    # y(d, u) = slope * u + ((y0 - slope * x0) / 54) * d!
    c_d = Fraction(y0 - slope * x0, 54)
    print(f"  [{x0:3d}..{x1:3d}]/54: extra(u) = ({slope})*u + ({c_d})*d   |  F-slope = {52 + slope}")

# Wait: check exact inequalities (mono, sub, glue, AND Stanley lifts a=1..7) on EXACT rationals for ALL vertices!
def eval_extra_exact(u):
    u = u % 108
    for idx in range(len(pts) - 1):
        x0, y0 = pts[idx]
        x1, y1 = pts[idx + 1]
        if x0 <= u <= x1:
            return Fraction(y0) + Fraction(y1 - y0, x1 - x0) * (u - x0)
    raise ValueError(u)

def eval_F_exact(x):
    return Fraction(52) * x + eval_extra_exact(x)

# 1. Mono
mono_ok = all(eval_F_exact(Fraction(i + 1)) >= eval_F_exact(Fraction(i)) for i in range(108))
# 2. Sub
sub_ok = all(eval_extra_exact(Fraction(i + j)) <= eval_extra_exact(Fraction(i)) + eval_extra_exact(Fraction(j))
             for i in range(108) for j in range(108))
# 3. Glue (all integer, half-integer x, third-integer diagonal!)
glue_ok = True
for i in range(108):
    for j in range(108):
        for u in [Fraction(i), Fraction(i) + Fraction(1, 2)]:
            v = Fraction(j)
            x_eff = u if u >= v else u + 108
            if eval_F_exact(x_eff) + eval_F_exact(v) > eval_F_exact(2 * x_eff + v):
                glue_ok = False
    for f in [Fraction(1, 3), Fraction(2, 3)]:
        u = Fraction(i) + f
        if 2 * eval_F_exact(u) > eval_F_exact(3 * u):
            glue_ok = False

# 4. Max ratio F(x) / (52*x)
max_rat = max(eval_F_exact(Fraction(i)) / (52 * i) for i in range(1, 108))
# 5. Exact Stanley lifts r_3(a) * F(x) <= F((2a-1)*x) for a = 1..7 on ALL breakpoints of x and (2a-1)*x!
#    For fixed a, b = r_3(a), q = 2*a - 1:
#    b * F(x) - F(q * x) = (52*(b - q)) * x + b * extra(x % 108) - extra((q*x) % 108)
#    Since q > b, (b - q) < 0, so it's strictly decreasing in the period index floor(x / 108)!
#    Thus worst case is x in [0, 108]!
#    Breakpoints of b*extra(x) - extra((q*x)%108) on [0, 108] are:
#      (i) x in {0..108} (knots of extra(x))
#      (ii) q*x in {0..108*q} (knots of extra(q*x % 108), i.e. x = m / q for m = 0..108*q)!
stanley_checks = {}
for a, b in [(2, 2), (3, 2), (4, 3), (5, 4), (6, 4), (7, 4)]:
    q = 2 * a - 1
    worst = Fraction(-10**9)
    for m in range(0, 108 * q + 1):
        x = Fraction(m, q)
        diff = b * eval_F_exact(x) - eval_F_exact(q * x)
        if diff > worst:
            worst = diff
    stanley_checks[(a, b, q)] = worst

print(f"\nEXACT RATIONAL AUDIT of 104/89:")
print(f"  mono_ok = {mono_ok}")
print(f"  sub_ok  = {sub_ok}")
print(f"  glue_ok = {glue_ok}")
print(f"  max F(x)/(52x) = {max_rat} = {float(max_rat):.8f}")
for (a, b, q), w in stanley_checks.items():
    print(f"  Stanley a={a} ({b}*F(x) <= F({q}*x)): max_violation = {w} ({'PASS' if w <= 0 else 'FAIL'})")

if not (mono_ok and sub_ok and glue_ok and max_rat == Fraction(81, 26) and all(w <= 0 for w in stanley_checks.values())):
    raise SystemExit("Exact profile test failed")
