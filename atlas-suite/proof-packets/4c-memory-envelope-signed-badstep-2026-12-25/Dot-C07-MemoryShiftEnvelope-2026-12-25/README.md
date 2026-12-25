# C07 arbitrary-memory ordinary lower-envelope proof (analytic, exact numeric hypothesis check)

The previously certified ordinary scalar inequality at h=0 alone is insufficient for physical states with arbitrary incoming memory. This packet derives the full quantified ordinary low-selector memory shift inequality for the actual source test function, checks all its numerical assumptions independently on the pinned PWA profile, and gives global positivity/upper-bound estimates. It is an analytic proof component, not end-to-end Lean formalization of the full physical operator.

## Statement and exact geometry

Let s∈[-1/2,x_pre,1), |h|≤κ, λ=0.580518527690, A_s=gs-1/3, β=B-g, d=βs, r=1/(2β). In an ordinary parent with low selector Bs<z1, source physical accepted-angle change of variables gives

G(s,h) = (1/2)∫[A_h,U_h] O(u,-κs) du + (1/4)∫[E_h,D_h] O(u,2κs) du,

where O is the Stage-1 ordinary memory profile, A_h=A_s+max(h,d-1/2), U_h=A_h+1+min(0,d-h), D_h=-2A_h, E_h=D_h-2min(1/2,max(0,d-h)). This follows from p=max(h/2,min(u-1/4,(T-gs)/2)), z_eff=Bs and the two source Jacobians 1/2,1/4. We prove G(s,h)-G(s,0)≥λ(O(s,h)-W_ord(s)) for all such s,h.

As h varies there are three continuous regimes:
- h≤d-1/2: all limits constant;
- d-1/2<h<d: A_h changes at speed 1, U_h at speed 1, D_h at speed -2, E_h constant;
- h≥d: A_h changes at speed 1, U_h constant, D_h=E_h (empty high interval).

In the middle regime |h|≤κ forces -κ/β<s<r+κ/β. The four exact plateau margins in numeric-receipt.json prove both moving U_h and D_h stay strictly above (1/2+T)/B and below the domain upper boundary. The Stage-1 child function is exactly 1 there for either memory sign. Consequently their weighted changes cancel (1/2-2/4=0). Bounded integrands give absolutely continuous endpoint primitives even across profile jumps. Integrating the piecewise derivative yields the exact signed identity for all h:

G(s,h)-G(s,0) = -(1/2)∫[A_s+max(0,d-1/2), A_s+max(h,d-1/2)] O(u,-κs) du.

This is a quantified identity, not a finite-state sample.

## Main integral: all four signed cases

Write a=A_s, m=-κs, Qpoly(u), m3(u), m4(u), m5 for the actual source coefficients, and P(u)=S_proxy(u). On the interval [a-κ,a+κ] the child profile is on the ordinary low segment, without a chi strip:
O(u,m)=W_ord(u)-mS(u)-R(u,m)-E(u,m),
R=Qpoly m²+m3 m³+m4 m⁴+m5 m⁵, E=eps_sign κ|u||m| + 1_{m<0} c_cub κ²u²|m|.

1. Actual profile cells verify 0≤W'≤M cubic up to endpoints, with M increasing over the entire checked cell interval. Twice integrating the cubic envelope gives, for either orientation h,
-(1/2)∫[a,a+h] W ≥ -h W(a)/2 - M(a)h²/4 - M'(a)h³/12 - M''(a)h⁴/48 - M'''h⁵/240.
For h<0 use W(a-v)≥W(a)-∫[0,v]M(a-u)du; reversal restores the displayed alternating powers. This is the actual profile slope certificate, not an assumption of smooth W.

2. The exact quadratic proxy integral is hP(a)+h²P'(a)/2+eta2 h³/3. Since |S-P|≤rho on the full interval, the m/2 contribution differs by at most κ|s|rho|h|/2. The linear terms combine exactly to -λh S(s) by the source definition of S(s). The quadratic term -κs P'(a)h²/4 is nonnegative for s≥0 and may be dropped; for s<0 it is exactly the extra Qpoly(s) contribution. The remaining cubic term sign is favorable for (h>0,s<0) and (h<0,s≥0); unfavorable for (h>0,s≥0) and (h<0,s<0), with loss at most κ|s||h| eta2 κ²/6. The verified eps+ coefficient pays this bound.

3. For positive h, R(u,m)≥0 by the checked Qmin margins: if m≤0, use s≤r+κ/β, m3 positive, m4 negative, m5 negative; if m≥0, use |s|≤|L| and drop the favorable m3 term. E≥0. Both integrals therefore contribute nonnegatively.

4. For negative h, orientation reverses. If s≥0 (child m≤0), R≤κ²s²(Qmax+κ³r³|m5|). If s<0 (child m≥0), R≤κ²s²(Qmax+κ m3max/2). Both are ≤2λ c_cub κ²s² by exact numeric tests. Thus the reversed R integral contributes at least -λ c_cub κ²s²|h|. Also E≤κ|s|[epsmax κ|A_lo|+c_cub κ² A_lo²]. Combining with the worst proxy loss gives the verified eps- coefficient.

This proves the main source memory polynomial inequality simultaneously for all four sign combinations, with the appropriate signed quadratic, cubic/quartic/quintic and eps/c_cub corrections exactly as in O(s,h).

## Truncated integral and chi strips

For h≥0 and s≤r the identity uses the full interval [a,a+h]; for h<0 and s<r it uses the full reversed integral except when h<βs-1/2. For h>0 and s=r+v>r, the difference is zero if h≤βv, otherwise it is the negative integral over length h-βv in [A_r+Bv,A_r+gv+h], with A_r=gr-1/3. On this interval W(u)≤W(A_r)+Mplus(u-A_r), and child O(u,-κs)≤W(u)+κ(r+κ/β)S_chi_max because R,E≥0. The average distance from A_r is (h+(B+g)v)/2, so the integral loss divided by λ is bounded by
[c0plus+c1plus(h+(B+g)v)](h-βv),
exactly the source positive chi envelope by the independent c0/c1 tests.

For h=-t<0 and s=r-v<r with t>βv, the shortened interval loses the positive integral over [A_r-gv-t,A_r-Bv], length t-βv. On this interval W(u)≤W(A_r)-Mminus(A_r-u), and O(u,-κs)≤W(u)+κr S_chi_max. The average distance below A_r is (t+(B+g)v)/2. Hence loss divided by λ is ≤
[c0minus-c1minus(t+(B+g)v)](t-βv),
the negative chi envelope, using the verified lower-slope and coefficient inequalities. Its coefficient is positive throughout its support. The boundary s=r,h<0 has zero loss and zero profile correction because the negative strip is open and the main indicator strict; s=r,h≥0 uses the full positive-main case; outside the two strips and main support both sides are zero. These calculations exhaust the actual geometry regimes, including both endpoint signs and h=0.

Combining with the separately certified h=0 ordinary scalar residual proves G(s,h)≥λ O(s,h) on the entire ordinary low selector domain.

## Quantified constants and global profile safety

Independent exact checks reconstruct the 15,977 slope-envelope cells; 2,717 actual child S-proxy pieces via cubic Bernstein bounds without source sag interpolation, 14,515 full S pieces and 250 chi pieces. They certify rho≤4.983580679783549e-7, eps+ needed≤5.652064913037966e-7 <6e-7, eps- needed≤3.6262261014275914e-6 <3.7e-6. Actual Q/M3/M4/M5 sign and concavity bounds, both R positivity margins, both c_cub inequalities, both signed chi coefficient pairs and all four plateau margins pass exactly. Source geometry() exact physical legality checks replayed as a separate original-source check.

A direct uniform absolute correction bound uses |S|≤1/2,Q≤1,|m3|,|m4|,|m5|,c_cub<1, |h|≤κ, |s|≤1/2 and chi coefficient <1. Actual W_ord∈[79/500,1], P/H∈[4/5,1]. This yields Stage-1 O≥0.1467993413 and O≤1.0112006587, hence source Stage-2 low selector profile (one ordinary integral divided by λ) is nonnegative and ≤(3/4)O_upper/λ≈1.3064191027<2, using accepted head measure≤3/4; high profiles ≤1. Exact root profile W_ord(0)=0.6666206667721911...>0. These are analytic safety bounds for the source test function; measurability/physical correspondence and volume/upper normalization in Lean remain distinct.

## Provenance and remaining boundary

Primary source main.tex 98fc98548185f391bccb8c0db36ca92de371645b lines 1056–1193 sets out the original memory proposition; this packet gives an independently reconstructed quantified geometry/truncation and four-sign integral derivation and independently tighter numeric Bernstein checks. Exact verify.py SHA 84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b, local profile SHA 911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b. The source profile and analytical lower-envelope link must still be instantiated into the concrete Lean stagedBase/volume operator. Nonordinary low-selector states have exact equality at old λ, so higher μ requires explicit propagated bonuses/height corrections, not merely positive scalar margins elsewhere. No new global coefficient or end-to-end Lean C07 claim from this packet.

Portable replay: python -X utf8 -B verify_memory.py path/to/base_profile.json with the exact publicly referenced profile at [v65 data/base_profile.json](https://github.com/0thernes/erdos-142-battlespace-campaign-v65/blob/67b940d126e6a5996c187634c2cc902e290dd00e/data/base_profile.json), Git blob 1e703edc44277d737a8cc444c5102e7552b23551. Upstream verify.py is fetched only from the exact immutable source pin and its SHA-256 checked before import. This packaging pass independently repeats numerical assumptions and source geometry replay, not a full physical operator proof. No raw profile or upstream paper/source redistributed.
