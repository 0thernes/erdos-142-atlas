# Independent review: fixed lacunary potential, moving step annuli

Analytical PASS. Primary SHA prefix c66dac6f; exact full seal and five contents recorded in result.json. 100 original rational exponent/phase controls independently replayed and additional complete signed coordinate phase-grid controls (including zero and negative components, dimension1–4). No Lean.

For all real gamma in (0,2), both exponents gamma and 2-gamma positive, so integer B can meet both finite thresholds. The uniformly convergent cosine series has norm ≤d/(B^gamma-1); its second differences commute with the uniform sum. The frequency-m cosine is ≤-1/2 on K_m in every coordinate, and |pi B^m h_i|≤2pi/t<pi/2; sine chord bound contributes ≥8 B^{(2-gamma)m} sum_i h_i² |h|^-gamma. The Euclidean norm identity gives exactly ≥8 t^{gamma-2}. Low-frequency absolute error 4pi² B^{(2-gamma)m}|h|^{2-gamma}/(B^{2-gamma}-1) uses valid increasing geometric tail majorant (empty for m=1); upper step endpoint gives <16pi² t^{gamma-2}/denom≤2 t^{gamma-2} because pi²<16. High error ≤4d B^-gamma*m |h|^-gamma/(B^gamma-1)≤2t^{gamma-2}, using lower step endpoint and explicit threshold 2dt². Thus at least 4 t^{gamma-2} normalized signed defect pointwise throughout K_m; no cancellation assumption.

Phase step |B^m h_i|≤1/12 prevents wrap contamination of the arc [1/3,2/3]. Erosion length exactly 1/3-2|B^m h_i|≥1/6 in each coordinate. Torus covering x→B^m x preserves Haar because B^m integer, hence product supported measure ≥(1/6)^d. K_m measure=(1/3)^d.

Global normalized difference bound: choose integer J≥0 with B^J|h|≤1<B^{J+1}|h| for |h|≤1. Low series ≤4pi² |h|² B^{(2-gamma)J}/(1-B^{-(2-gamma)})≤4pi² |h|^gamma/(1-B^{-(2-gamma)}). Empty J=0 valid. High sum ≤4d B^{-gamma(J+1)}/(1-B^-gamma)<4d |h|^gamma/(1-B^-gamma). Sum gives a constant independent of h and all directions; global boundedness entails UI.

Sharpness not claimed in fixed-potential model. Quantitative domain cost in d=1 actual P=2B^m; in d dimensions it is exactly 2d B^m 3^{-(d-1)} (product boxes with shared boundaries of codimension ≥2). Translating K_m by 1/(6B^m) in one coordinate gives L1 indicator change exactly 3^-d for every m. Thus the domains are not relatively compact in L1, consistent with the previous UI no-go. The construction supplies entire directional annuli at geometric steps and one fixed potential, not all sufficiently small steps on one fixed K; gaps between annuli remain. No integer 3AP exclusion, transfer theorem, global 4c bound or priority claim.

Replay py -3.12 -B verify.py. Original source unchanged.
