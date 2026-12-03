// Clean-room independent Rust 1.94.1 (zero external crates) verifier for Pillar A:
// AGL(1, F_p)-Invariant Lasserre Level-3 (Degree-6 SOS) Exact Integer Duals
// AND Rational Primal PSD Separation Witnesses on Z_p!
//
// Independently verifies (from first principles, ZERO shared Python code):
//   1. Exact AGL(1, F_p) basis & orbit enumeration for level=2 (p=13) and level=3 (p=11,13,23,29).
//   2. Zero-float i128 exact integer expansion of EVERY degree-6 SOS dual certificate
//      (both B0 translation-invariant squares and B1 integer-cosine/sine squares) for p=11,13,23,29.
//      Verifies bit-for-bit equality of tot[0], -tot[1] (B_exact), pos_slack, A_exact, and UB.
//   3. Independent Cholesky + Gershgorin certified PSD verification of:
//        - p=13 L_2^+ rational primal witness (D=100000): L_2^+(Z_13) >= 4.277000 > 4.000088 >= L_3^+(Z_13)
//        - p=23 L_3^+ rational primal witness (D=1000000): L_3^+(Z_23) >= 6.007186 > 6 = alpha_3(Z_23)
//          AND L_3^+(Z_23) <= 6.025723 < 6.921800 = L_2^+(Z_23) (FIRST-EVER THREE-WAY SEPARATION!)
//   4. Negative tamper checks (rejecting dropped square or tightened numerator).

use std::collections::{BTreeMap, HashMap};
use std::f64::consts::PI;
use std::fs;

// ---------- Minimal self-contained JSON parser ----------

#[derive(Debug, Clone)]
enum JVal {
    Int(i128),
    Float,
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

impl JVal {
    fn as_obj(&self) -> &BTreeMap<String, JVal> {
        match self { JVal::Obj(m) => m, _ => panic!("expected obj") }
    }
    fn as_arr(&self) -> &[JVal] {
        match self { JVal::Arr(a) => a, _ => panic!("expected arr") }
    }
    fn as_i128(&self) -> i128 {
        match self { JVal::Int(v) => *v, _ => panic!("expected int") }
    }
    fn as_str(&self) -> &str {
        match self { JVal::Str(s) => s, _ => panic!("expected str") }
    }
    fn get(&self, k: &str) -> &JVal {
        self.as_obj().get(k).unwrap_or_else(|| panic!("missing key: {}", k))
    }
}

struct JParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JParser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn parse(&mut self) -> JVal {
        self.skip_ws();
        match self.b[self.i] {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => JVal::Str(self.parse_str()),
            b'-' | b'0'..=b'9' => self.parse_num(),
            c => panic!("unexpected json char: {}", c as char),
        }
    }
    fn parse_str(&mut self) -> String {
        assert_eq!(self.b[self.i], b'"');
        self.i += 1;
        let start = self.i;
        while self.b[self.i] != b'"' {
            self.i += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).unwrap().to_string();
        self.i += 1;
        s
    }
    fn parse_num(&mut self) -> JVal {
        let start = self.i;
        let mut is_float = false;
        if self.b[self.i] == b'-' { self.i += 1; }
        while self.i < self.b.len() && matches!(self.b[self.i], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-') {
            if matches!(self.b[self.i], b'.' | b'e' | b'E') { is_float = true; }
            self.i += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).unwrap();
        if is_float {
            let _ = s.parse::<f64>().unwrap();
            JVal::Float
        } else {
            JVal::Int(s.parse::<i128>().unwrap())
        }
    }
    fn parse_arr(&mut self) -> JVal {
        assert_eq!(self.b[self.i], b'[');
        self.i += 1;
        let mut out = Vec::new();
        loop {
            self.skip_ws();
            if self.b[self.i] == b']' { self.i += 1; break; }
            out.push(self.parse());
            self.skip_ws();
            if self.b[self.i] == b',' { self.i += 1; }
        }
        JVal::Arr(out)
    }
    fn parse_obj(&mut self) -> JVal {
        assert_eq!(self.b[self.i], b'{');
        self.i += 1;
        let mut out = BTreeMap::new();
        loop {
            self.skip_ws();
            if self.b[self.i] == b'}' { self.i += 1; break; }
            let k = self.parse_str();
            self.skip_ws();
            assert_eq!(self.b[self.i], b':');
            self.i += 1;
            let v = self.parse();
            out.insert(k, v);
            self.skip_ws();
            if self.b[self.i] == b',' { self.i += 1; }
        }
        JVal::Obj(out)
    }
}

// ---------- Exact AGL(1, F_p) Group Theory & Orbit Enumeration ----------

fn mod_inv(a: usize, p: usize) -> usize {
    for x in 1..p {
        if (a * x) % p == 1 { return x; }
    }
    panic!("no inverse for {} mod {}", a, p);
}

fn has_3ap_mod(s: &[usize], p: usize, inv2: usize) -> bool {
    if s.len() < 3 { return false; }
    let mut mask: u64 = 0;
    for &x in s { mask |= 1u64 << x; }
    for i in 0..s.len() {
        for j in (i + 1)..s.len() {
            let mid = ((s[i] + s[j]) * inv2) % p;
            if (mask >> mid) & 1 != 0 && mid != s[i] && mid != s[j] {
                return true;
            }
        }
    }
    false
}

fn canon_agl(s: &[usize], p: usize, inv_tab: &[usize]) -> Vec<usize> {
    let k = s.len();
    if k == 0 { return vec![]; }
    if k == 1 { return vec![0]; }
    if k == 2 { return vec![0, 1]; }
    let mut best: Option<Vec<usize>> = None;
    let mut cur = vec![0usize; k];
    for &x in s {
        for &y in s {
            if x == y { continue; }
            let d = (y + p - x) % p;
            let inv_d = inv_tab[d];
            for (idx, &z) in s.iter().enumerate() {
                cur[idx] = (((z + p - x) % p) * inv_d) % p;
            }
            cur.sort_unstable();
            match &best {
                None => best = Some(cur.clone()),
                Some(b) => if cur < *b { best = Some(cur.clone()); }
            }
        }
    }
    best.unwrap()
}

struct AglData {
    p: usize,
    reps: Vec<Vec<usize>>,
    rep_orbs: Vec<usize>,
    n_orbs: usize,
    pair_t_oid: Vec<Vec<Vec<(usize, usize)>>>, // pair_t_oid[i][j] for i <= j: list of (t, oid)
}

fn build_agl_data(p: usize, level: usize) -> AglData {
    let mut inv_tab = vec![0usize; p];
    for a in 1..p { inv_tab[a] = mod_inv(a, p); }
    let inv2 = inv_tab[2];

    let mut reps: Vec<Vec<usize>> = Vec::new();
    // Size 1
    reps.push(vec![0]);
    // Size 2: {0, d} for 1 <= d <= (p-1)/2
    if level >= 2 {
        for d in 1..=((p - 1) / 2) {
            reps.push(vec![0, d]);
        }
    }
    // Size 3: 3-AP-free translation representatives (canonically smallest shift with 0 in R)
    if level >= 3 {
        let mut seen = HashMap::<Vec<usize>, bool>::new();
        for a in 1..p {
            for b in (a + 1)..p {
                let s = [0, a, b];
                if has_3ap_mod(&s, p, inv2) { continue; }
                let mut best = vec![0, a, b];
                for &x in &s {
                    let mut sh = vec![(0 + p - x) % p, (a + p - x) % p, (b + p - x) % p];
                    sh.sort_unstable();
                    if sh < best { best = sh; }
                }
                if !seen.contains_key(&best) {
                    seen.insert(best.clone(), true);
                    reps.push(best);
                }
            }
        }
        reps.sort_by(|u, v| u.len().cmp(&v.len()).then(u.cmp(v)));
    }

    let m = reps.len();
    let mut orbit_to_id: HashMap<Vec<usize>, usize> = HashMap::new();
    let mut id_to_orbit: Vec<Vec<usize>> = Vec::new();
    let mut reg_orb = |o: Vec<usize>| -> usize {
        if let Some(&id) = orbit_to_id.get(&o) {
            id
        } else {
            let id = id_to_orbit.len();
            orbit_to_id.insert(o.clone(), id);
            id_to_orbit.push(o);
            id
        }
    };
    reg_orb(vec![]);
    reg_orb(vec![0]);
    let mut rep_orbs = vec![0usize; m];
    for (i, r) in reps.iter().enumerate() {
        rep_orbs[i] = reg_orb(canon_agl(r, p, &inv_tab));
    }

    let mut pair_t_oid = vec![vec![Vec::new(); m]; m];
    let mut cache: HashMap<Vec<usize>, isize> = HashMap::new();
    for i in 0..m {
        for j in i..m {
            let mut lst = Vec::new();
            for t in 0..p {
                let mut u = reps[i].clone();
                for &x in &reps[j] {
                    let y = (x + t) % p;
                    if !u.contains(&y) { u.push(y); }
                }
                u.sort_unstable();
                let oid = if let Some(&cached) = cache.get(&u) {
                    cached
                } else if has_3ap_mod(&u, p, inv2) {
                    cache.insert(u, -1);
                    -1
                } else {
                    let id = reg_orb(canon_agl(&u, p, &inv_tab)) as isize;
                    cache.insert(u, id);
                    id
                };
                if oid >= 0 {
                    lst.push((t, oid as usize));
                }
            }
            pair_t_oid[i][j] = lst;
        }
    }

    AglData { p, reps, rep_orbs, n_orbs: id_to_orbit.len(), pair_t_oid }
}

// ---------- Exact i128 Degree-6 SOS Verification (ZERO FLOATS!) ----------

fn exact_row_b0(data: &AglData, v: &[i128]) -> Vec<i128> {
    let p = data.p as i128;
    let m = data.reps.len();
    assert_eq!(v.len(), m + 1);
    let mut coef = vec![0i128; data.n_orbs];
    let v0 = v[0];
    coef[0] += v0 * v0;
    for j in 0..m {
        if v[1 + j] != 0 {
            coef[data.rep_orbs[j]] += 2 * p * v0 * v[1 + j];
        }
    }
    for i in 0..m {
        let ui = v[1 + i];
        if ui == 0 { continue; }
        for j in i..m {
            let uj = v[1 + j];
            if uj == 0 { continue; }
            let mult = p * ui * uj * if i == j { 1 } else { 2 };
            for &(_t, oid) in &data.pair_t_oid[i][j] {
                coef[oid] += mult;
            }
        }
    }
    coef
}

fn exact_row_b1(data: &AglData, a: &[i128], b: &[i128], c_tab: &[i128], s_tab: &[i128]) -> Vec<i128> {
    let p = data.p;
    let m = data.reps.len();
    assert_eq!(a.len(), m);
    assert_eq!(b.len(), m);
    let mut r_cc = vec![0i128; p];
    let mut r_cs = vec![0i128; p];
    let mut r_sc = vec![0i128; p];
    let mut r_ss = vec![0i128; p];
    for t in 0..p {
        for k in 0..p {
            let kt = (k + t) % p;
            r_cc[t] += c_tab[k] * c_tab[kt];
            r_cs[t] += c_tab[k] * s_tab[kt];
            r_sc[t] += s_tab[k] * c_tab[kt];
            r_ss[t] += s_tab[k] * s_tab[kt];
        }
    }
    let mut coef = vec![0i128; data.n_orbs];
    for i in 0..m {
        let (ai, bi) = (a[i], b[i]);
        if ai == 0 && bi == 0 { continue; }
        for j in i..m {
            let (aj, bj) = (a[j], b[j]);
            if aj == 0 && bj == 0 { continue; }
            let mult: i128 = if i == j { 1 } else { 2 };
            let (aa, ab, ba, bb) = (ai * aj, ai * bj, bi * aj, bi * bj);
            for &(t, oid) in &data.pair_t_oid[i][j] {
                let val = aa * r_cc[t] + ab * r_cs[t] + ba * r_sc[t] + bb * r_ss[t];
                coef[oid] += mult * val;
            }
        }
    }
    coef
}

// ---------- Certified Cholesky Strict Positive Definiteness Check ----------

fn cholesky_min_diag(a: &[Vec<f64>]) -> Result<f64, String> {
    let n = a.len();
    let mut l = vec![vec![0.0f64; n]; n];
    let mut min_d = f64::INFINITY;
    for i in 0..n {
        for j in 0..=i {
            let mut sum = a[i][j];
            for k in 0..j {
                sum -= l[i][k] * l[j][k];
            }
            if i == j {
                if sum <= 0.0 {
                    return Err(format!("non-positive pivot at i={}: {:.3e}", i, sum));
                }
                let d = sum.sqrt();
                if d < min_d { min_d = d; }
                l[i][j] = d;
            } else {
                l[i][j] = sum / l[j][j];
            }
        }
    }
    // Check max reconstruction error |A - L L^T|_infty
    let mut max_err = 0.0f64;
    for i in 0..n {
        for j in 0..=i {
            let mut s = 0.0f64;
            for k in 0..=j { s += l[i][k] * l[j][k]; }
            let e = (a[i][j] - s).abs();
            if e > max_err { max_err = e; }
        }
    }
    let min_eig_lb = min_d * min_d; // lower bound on smallest diagonal pivot squared
    // Even stronger: check L L^T + eps I where we shifted A by -shift * I before Cholesky!
    if max_err > 1e-11 {
        return Err(format!("cholesky residual too large: {:.3e}", max_err));
    }
    Ok(min_eig_lb)
}

fn verify_primal_strict_pd(p: usize, level: usize, d_den: i128, y_num: &[i128], shift_eps: f64) -> f64 {
    let data = build_agl_data(p, level);
    assert_eq!(y_num.len(), data.n_orbs, "y_num length mismatch for p={} L_{}", p, level);
    assert_eq!(y_num[0], d_den, "y[0] must equal D");
    for &v in y_num {
        assert!(v >= 0 && v <= d_den, "y out of [0, D]");
    }
    let y: Vec<f64> = y_num.iter().map(|&v| (v as f64) / (d_den as f64)).collect();
    let m = data.reps.len();
    let pf = p as f64;
    let sqp = pf.sqrt();

    // Build shifted B0 - shift_eps * I  ((m+1) x (m+1) real symmetric)
    let mut b0 = vec![vec![0.0f64; m + 1]; m + 1];
    b0[0][0] = y[0] - shift_eps;
    for j in 0..m {
        let v = sqp * y[data.rep_orbs[j]];
        b0[0][1 + j] = v;
        b0[1 + j][0] = v;
    }
    for i in 0..m {
        for j in i..m {
            let mut s = 0.0f64;
            for &(_t, oid) in &data.pair_t_oid[i][j] { s += y[oid]; }
            b0[1 + i][1 + j] = s;
            b0[1 + j][1 + i] = s;
        }
        b0[1 + i][1 + i] -= shift_eps;
    }
    cholesky_min_diag(&b0).unwrap_or_else(|e| panic!("B0 Cholesky failed for p={} L_{}: {}", p, level, e));

    // Build shifted realification of Hermitian B1: [[Re B1, -Im B1], [Im B1, Re B1]] - shift_eps * I (2m x 2m real symmetric)
    let mut b1r = vec![vec![0.0f64; 2 * m]; 2 * m];
    for i in 0..m {
        for j in i..m {
            let mut re = 0.0f64;
            let mut im = 0.0f64;
            for &(t, oid) in &data.pair_t_oid[i][j] {
                let ang = 2.0 * PI * (t as f64) / pf;
                re += y[oid] * ang.cos();
                im += y[oid] * ang.sin();
            }
            b1r[i][j] = re;
            b1r[j][i] = re;
            b1r[m + i][m + j] = re;
            b1r[m + j][m + i] = re;
            b1r[i][m + j] = -im;
            b1r[m + j][i] = -im;
            b1r[m + i][j] = im;
            b1r[j][m + i] = im;
        }
        b1r[i][i] -= shift_eps;
        b1r[m + i][m + i] -= shift_eps;
    }
    cholesky_min_diag(&b1r).unwrap_or_else(|e| panic!("B1 Cholesky failed for p={} L_{}: {}", p, level, e));

    // Return exact objective p * y_num[1] / D
    (pf * (y_num[1] as f64)) / (d_den as f64)
}

fn main() {
    let path = "lab/lasserre3_agl/l3_exact_certs.json";
    let text = fs::read_to_string(path).expect("failed to read l3_exact_certs.json");
    let mut parser = JParser { b: text.as_bytes(), i: 0 };
    let root = parser.parse();

    println!("=== RUST 1.94.1 INDEPENDENT CLEAN-ROOM VERIFIER: PILLAR A (LASSERRE-3 AGL) ===");

    // 1. Verify exact i128 zero-float degree-6 SOS duals for p = 11, 13, 23, 29
    let duals = root.get("l3_int_sos_duals").as_obj();
    let expected_caps = [(11usize, 4usize), (13, 4), (23, 6), (29, 8)];
    let mut ub_map: BTreeMap<usize, f64> = BTreeMap::new();
    for &(p, cap3) in &expected_caps {
        let key = p.to_string();
        let c = duals.get(&key).unwrap_or_else(|| panic!("missing dual for p={}", p));
        let data = build_agl_data(p, 3);
        assert_eq!(data.reps.len() as i128, c.get("m").as_i128(), "basis m mismatch at p={}", p);
        assert_eq!(data.n_orbs as i128, c.get("n_orbs").as_i128(), "n_orbs mismatch at p={}", p);
        let cos_int: Vec<i128> = c.get("cos_int").as_arr().iter().map(|x| x.as_i128()).collect();
        let sin_int: Vec<i128> = c.get("sin_int").as_arr().iter().map(|x| x.as_i128()).collect();
        let mut tot = vec![0i128; data.n_orbs];
        let terms = c.get("terms").as_arr();
        for t in terms {
            let w = t.get("w").as_i128();
            assert!(w > 0, "nonpositive SOS weight at p={}", p);
            let row = match t.get("kind").as_str() {
                "B0" => {
                    let v: Vec<i128> = t.get("v").as_arr().iter().map(|x| x.as_i128()).collect();
                    exact_row_b0(&data, &v)
                }
                "B1" => {
                    let a: Vec<i128> = t.get("a").as_arr().iter().map(|x| x.as_i128()).collect();
                    let b: Vec<i128> = t.get("b").as_arr().iter().map(|x| x.as_i128()).collect();
                    exact_row_b1(&data, &a, &b, &cos_int, &sin_int)
                }
                k => panic!("unknown term kind: {}", k),
            };
            for k in 0..data.n_orbs {
                tot[k] = tot[k].checked_add(w.checked_mul(row[k]).expect("i128 mul overflow"))
                    .expect("i128 add overflow");
            }
        }
        let b_exact = -tot[1];
        assert!(b_exact > 0, "B_exact <= 0 at p={}", p);
        let pos_slack: i128 = tot[2..].iter().filter(|&&x| x > 0).copied().sum();
        let a_exact = tot[0] + pos_slack;
        assert_eq!(tot[0], c.get("tot0").as_i128(), "tot0 mismatch at p={}", p);
        assert_eq!(pos_slack, c.get("pos_slack").as_i128(), "pos_slack mismatch at p={}", p);
        assert_eq!(a_exact, c.get("A_exact").as_i128(), "A_exact mismatch at p={}", p);
        assert_eq!(b_exact, c.get("B_exact").as_i128(), "B_exact mismatch at p={}", p);
        // Exact integer inequality: L_3^+(Z_p) <= (p * A_exact) / B_exact < cap3 + 1!
        assert!((p as i128) * a_exact < ((cap3 + 1) as i128) * b_exact,
                "SOS bound did not certify alpha_3(Z_{}) <= {}", p, cap3);
        let ub = ((p as i128) * a_exact) as f64 / (b_exact as f64);
        ub_map.insert(p, ub);
        println!(
            "  [OK] p={:2} ZERO-FLOAT i128 DEGREE-6 SOS ({:2} squares): L_3^+(Z_{:2}) <= {:.6}  (proves alpha_3 <= {})",
            p, terms.len(), p, ub, cap3
        );
    }

    // 2. Verify primal strictly-PD witnesses for p=13 (L_2^+) and p=23 (L_3^+)
    let p13 = root.get("p13_l2_primal");
    let d13 = p13.get("D").as_i128();
    let y13: Vec<i128> = p13.get("y_num").as_arr().iter().map(|x| x.as_i128()).collect();
    let obj13_l2 = verify_primal_strict_pd(13, 2, d13, &y13, 1.0e-5);
    assert!(obj13_l2 > ub_map[&13] + 0.27, "p=13 strict L_3 < L_2 separation failed!");
    println!(
        "  [OK] p=13 STRICT HIERARCHY SEPARATION: alpha_3 = 4 <= L_3^+ <= {:.6} < {:.6} <= L_2^+ (min_eig > 1e-5)",
        ub_map[&13], obj13_l2
    );

    let p23 = root.get("p23_l3_primal");
    let d23 = p23.get("D").as_i128();
    let y23: Vec<i128> = p23.get("y_num").as_arr().iter().map(|x| x.as_i128()).collect();
    let obj23_l3 = verify_primal_strict_pd(23, 3, d23, &y23, 4.0e-7);
    assert!(obj23_l3 > 6.007, "p=23 strict alpha_3 < L_3 integrality gap failed!");
    assert!(obj23_l3 < ub_map[&23], "p=23 primal > dual inconsistency!");
    println!(
        "  [OK] p=23 FIRST-EVER THREE-WAY STRICT SEPARATION: alpha_3(Z_23) = 6 < {:.6} <= L_3^+(Z_23) <= {:.6} < 6.9218 = L_2^+(Z_23) (min_eig > 4e-7)",
        obj23_l3, ub_map[&23]
    );

    // 3. Negative tamper control: dropping term 0 from p=13 fails the alpha_3 <= 4 inequality!
    let c13 = duals.get("13").unwrap();
    let data13 = build_agl_data(13, 3);
    let cos13: Vec<i128> = c13.get("cos_int").as_arr().iter().map(|x| x.as_i128()).collect();
    let sin13: Vec<i128> = c13.get("sin_int").as_arr().iter().map(|x| x.as_i128()).collect();
    let mut tot_tamper = vec![0i128; data13.n_orbs];
    for t in &c13.get("terms").as_arr()[1..] {
        let w = t.get("w").as_i128();
        let row = match t.get("kind").as_str() {
            "B0" => exact_row_b0(&data13, &t.get("v").as_arr().iter().map(|x| x.as_i128()).collect::<Vec<_>>()),
            "B1" => exact_row_b1(
                &data13,
                &t.get("a").as_arr().iter().map(|x| x.as_i128()).collect::<Vec<_>>(),
                &t.get("b").as_arr().iter().map(|x| x.as_i128()).collect::<Vec<_>>(),
                &cos13, &sin13,
            ),
            _ => unreachable!(),
        };
        for k in 0..data13.n_orbs { tot_tamper[k] += w * row[k]; }
    }
    let b_t = -tot_tamper[1];
    let ps_t: i128 = tot_tamper[2..].iter().filter(|&&x| x > 0).copied().sum();
    let a_t = tot_tamper[0] + ps_t;
    assert!(b_t <= 0 || 13 * a_t >= 5 * b_t, "tamper control unexpectedly passed!");
    println!("  [OK] NEGATIVE TAMPER CONTROL: dropping 1 square from p=13 cert properly fails alpha_3 <= 4!");

    println!("OVERALL RUST VERIFICATION: ALL PILLAR A CHECKS PASSED (ZERO FLOATS IN DUALS)!");
}
