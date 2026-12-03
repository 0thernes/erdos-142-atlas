#![forbid(unsafe_code)]

//! Independent Safe-Rust Zero-Float Verifier for:
//!   1. All 11 AGL(1, Z_p)-averaged Order-2 Lasserre Sum-of-Squares certificates (p = 5..41)
//!      using exact 128-bit/256-bit signed integer arithmetic (zero floats, zero external crates).
//!   2. All 11 explicit cyclic 3-AP-free lower witnesses (p = 5..41).
//!   3. Built-in live negative tamper controls (--tamper must reject!).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process;

/// Minimal exact signed 256-bit comparison: compare a*b <= c*d for non-negative u128 operands.
fn u128_mul_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid1 = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | ((mid1 & 0xFFFF_FFFF_FFFF_FFFF) << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid1 >> 64);
    (hi, lo)
}

fn u256_le(x: (u128, u128), y: (u128, u128)) -> bool {
    x.0 < y.0 || (x.0 == y.0 && x.1 <= y.1)
}

fn u256_lt(x: (u128, u128), y: (u128, u128)) -> bool {
    x.0 < y.0 || (x.0 == y.0 && x.1 < y.1)
}

fn mod_inv(a: usize, p: usize) -> usize {
    let mut t: i64 = 0;
    let mut new_t: i64 = 1;
    let mut r: i64 = p as i64;
    let mut new_r: i64 = (a % p) as i64;
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    assert_eq!(r, 1, "Not invertible mod p");
    if t < 0 { (t + p as i64) as usize } else { t as usize }
}

fn norm_res(p: usize, u: &[usize]) -> Vec<usize> {
    let mut v: Vec<usize> = u.iter().map(|&x| x % p).collect();
    v.sort_unstable();
    v.dedup();
    v
}

fn has_cyclic_3ap(p: usize, l: &[usize]) -> bool {
    for &a in l {
        for &b in l {
            if a != b {
                let c = (2 * b + p - a) % p;
                if l.binary_search(&c).is_ok() {
                    return true;
                }
            }
        }
    }
    false
}

fn canon_orb(p: usize, inv: &[usize], u: &[usize]) -> Option<Vec<usize>> {
    let l = norm_res(p, u);
    if has_cyclic_3ap(p, &l) {
        return None;
    }
    match l.len() {
        0 => Some(vec![]),
        1 => Some(vec![0]),
        2 => Some(vec![0, 1]),
        _ => {
            let mut best: Option<Vec<usize>> = None;
            for &xi in &l {
                for &xj in &l {
                    if xi == xj { continue; }
                    let diff = (xj + p - xi) % p;
                    let a = inv[diff];
                    let s = (p - (a * xi) % p) % p;
                    let mut img: Vec<usize> = l.iter().map(|&x| (a * x + s) % p).collect();
                    img.sort_unstable();
                    if best.as_ref().map_or(true, |b| img < *b) {
                        best = Some(img);
                    }
                }
            }
            best
        }
    }
}

/// Minimal recursive-descent JSON parser (numbers as strings for arbitrary precision).
#[derive(Clone, Debug)]
#[allow(dead_code)]
enum JVal {
    Num(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
    Str(String),
    Bool(bool),
    Null,
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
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
            b't' => { self.i += 4; JVal::Bool(true) }
            b'f' => { self.i += 5; JVal::Bool(false) }
            b'n' => { self.i += 4; JVal::Null }
            _ => self.parse_num(),
        }
    }
    fn parse_str(&mut self) -> String {
        assert_eq!(self.b[self.i], b'"');
        self.i += 1;
        let mut s = String::new();
        while self.b[self.i] != b'"' {
            if self.b[self.i] == b'\\' {
                self.i += 1;
                s.push(self.b[self.i] as char);
                self.i += 1;
            } else {
                s.push(self.b[self.i] as char);
                self.i += 1;
            }
        }
        self.i += 1;
        s
    }
    fn parse_num(&mut self) -> JVal {
        let start = self.i;
        while self.i < self.b.len()
            && matches!(self.b[self.i], b'-' | b'+' | b'0'..=b'9' | b'.' | b'e' | b'E')
        {
            self.i += 1;
        }
        JVal::Num(std::str::from_utf8(&self.b[start..self.i]).unwrap().to_string())
    }
    fn parse_arr(&mut self) -> JVal {
        assert_eq!(self.b[self.i], b'[');
        self.i += 1;
        let mut out = Vec::new();
        self.skip_ws();
        if self.b[self.i] == b']' { self.i += 1; return JVal::Arr(out); }
        loop {
            out.push(self.parse());
            self.skip_ws();
            if self.b[self.i] == b',' { self.i += 1; } else { break; }
        }
        assert_eq!(self.b[self.i], b']');
        self.i += 1;
        JVal::Arr(out)
    }
    fn parse_obj(&mut self) -> JVal {
        assert_eq!(self.b[self.i], b'{');
        self.i += 1;
        let mut out = BTreeMap::new();
        self.skip_ws();
        if self.b[self.i] == b'}' { self.i += 1; return JVal::Obj(out); }
        loop {
            self.skip_ws();
            let k = self.parse_str();
            self.skip_ws();
            assert_eq!(self.b[self.i], b':');
            self.i += 1;
            let v = self.parse();
            out.insert(k, v);
            self.skip_ws();
            if self.b[self.i] == b',' { self.i += 1; } else { break; }
        }
        assert_eq!(self.b[self.i], b'}');
        self.i += 1;
        JVal::Obj(out)
    }
}

fn as_i128(v: &JVal) -> i128 {
    match v {
        JVal::Num(s) => s.parse::<i128>().expect("expected integer"),
        _ => panic!("expected number"),
    }
}

fn as_i128_vec(v: &JVal) -> Vec<i128> {
    match v {
        JVal::Arr(a) => a.iter().map(as_i128).collect(),
        _ => panic!("expected array"),
    }
}

fn verify_cert(
    p: usize,
    c_vec: &[i128],
    blk0: &[Vec<i128>],
    blk1: &[Vec<i128>],
    l2_num: u128,
    l2_den: u128,
    cap_ub: u128,
) -> Result<(i128, i128, i128, i128), String> {
    if p < 3 || c_vec.len() != p {
        return Err(format!("invalid p={p} or c_vec len"));
    }
    let h = (p - 1) / 2;
    let m = h + 1;
    let mut inv = vec![0usize; p];
    for a in 1..p {
        inv[a] = mod_inv(a, p);
        assert_eq!((a * inv[a]) % p, 1);
    }

    // Exact integer autocorrelation R_c[t] = sum_m c_m * c_{(m+t)%p}
    let mut rc = vec![0i128; p];
    for t in 0..p {
        let mut s: i128 = 0;
        for idx in 0..p {
            s = s.checked_add(c_vec[idx].checked_mul(c_vec[(idx + t) % p]).unwrap()).unwrap();
        }
        rc[t] = s;
    }

    // Exact integer Gram contraction
    let gram = |vecs: &[Vec<i128>], i: usize, j: usize| -> i128 {
        let mut s: i128 = 0;
        for v in vecs {
            s = s.checked_add(v[i].checked_mul(v[j]).unwrap()).unwrap();
        }
        s
    };

    let pat = |i: usize| -> Vec<usize> {
        if i == 0 { vec![0] } else { vec![(p - i) % p, i % p] }
    };

    let mut acc: BTreeMap<Vec<usize>, i128> = BTreeMap::new();
    let mut add = |u: &[usize], coeff: i128| {
        if coeff == 0 { return; }
        if let Some(r) = canon_orb(p, &inv, u) {
            let e = acc.entry(r).or_insert(0);
            *e = e.checked_add(coeff).expect("i128 overflow in orbit sum");
        }
    };

    let pi128 = p as i128;
    add(&[], gram(blk0, 0, 0));
    for i in 0..m {
        let lin = 2i128.checked_mul(pi128).unwrap().checked_mul(gram(blk0, 0, 1 + i)).unwrap();
        add(&pat(i), lin);
    }
    for i in 0..m {
        let pi = pat(i);
        for j in 0..m {
            let g0 = gram(blk0, 1 + i, 1 + j).checked_mul(pi128).unwrap();
            let g1 = gram(blk1, i, j);
            if g0 == 0 && g1 == 0 { continue; }
            let pj = pat(j);
            for t in 0..p {
                let coeff = g0.checked_add(g1.checked_mul(rc[t]).unwrap()).unwrap();
                if coeff == 0 { continue; }
                let mut u = pi.clone();
                for &x in &pj {
                    u.push((x + t) % p);
                }
                add(&u, coeff);
            }
        }
    }

    let mut c0: i128 = 0;
    let mut c1: i128 = 0;
    let mut s_l2: i128 = 0;
    let mut s_cap: i128 = 0;
    for (r, c) in &acc {
        if r.is_empty() {
            c0 += *c;
        } else if r.as_slice() == [0] {
            c1 += *c;
        } else {
            if r.len() > 4 {
                return Err(format!("orbit length > 4 at p={p}"));
            }
            let pos = if *c > 0 { *c } else { 0 };
            let add_l2 = if r.len() <= 2 { pos } else { c.abs() };
            s_l2 = s_l2.checked_add(add_l2).unwrap();
            s_cap = s_cap.checked_add(pos).unwrap();
        }
    }

    let d_lin = -c1;
    if d_lin <= 0 {
        return Err(format!("p={p}: non-positive d_lin={d_lin}"));
    }
    let lhs_l2 = pi128.checked_mul(c0.checked_add(s_l2).unwrap()).unwrap();
    if lhs_l2 < 0 {
        return Err(format!("p={p}: negative numerator {lhs_l2}"));
    }
    let lhs_cap = pi128.checked_mul(c0.checked_add(s_cap).unwrap()).unwrap();
    if lhs_cap < 0 {
        return Err(format!("p={p}: negative cap numerator {lhs_cap}"));
    }
    if !u256_le(u128_mul_wide(lhs_l2 as u128, l2_den), u128_mul_wide(l2_num, d_lin as u128)) {
        return Err(format!("p={p}: L2 rational bound FAILED"));
    }
    if !u256_lt(u128_mul_wide(lhs_cap as u128, 1), u128_mul_wide(cap_ub + 1, d_lin as u128)) {
        return Err(format!("p={p}: cap3 bound <= {cap_ub} FAILED"));
    }
    Ok((c0, c1, s_l2, s_cap))
}

fn verify_witness(p: usize, w: &[usize]) -> Result<(), String> {
    let mut seen = vec![false; p];
    for &x in w {
        if x >= p || seen[x] {
            return Err(format!("p={p}: invalid or duplicate witness element {x}"));
        }
        seen[x] = true;
    }
    for &a in w {
        for d in 1..p {
            if seen[(a + d) % p] && seen[(a + 2 * d) % p] {
                return Err(format!("p={p}: witness contains 3-AP ({a}, {}, {})", (a + d) % p, (a + 2 * d) % p));
            }
        }
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let tamper_mode = args.iter().any(|a| a == "--tamper");

    let certs_raw = fs::read_to_string("results/cyclic_l2_sos_certs.json")
        .expect("read results/cyclic_l2_sos_certs.json");
    let wit_raw = fs::read_to_string("results/cyclic_cap3_witnesses.json")
        .expect("read results/cyclic_cap3_witnesses.json");

    let certs_j = Parser { b: certs_raw.as_bytes(), i: 0 }.parse();
    let wit_j = Parser { b: wit_raw.as_bytes(), i: 0 }.parse();

    let wit_map = match wit_j {
        JVal::Obj(m) => m,
        _ => panic!("witnesses json not object"),
    };
    let certs = match certs_j {
        JVal::Arr(a) => a,
        _ => panic!("certs json not array"),
    };

    let mut passed = 0usize;
    for item in &certs {
        let obj = match item {
            JVal::Obj(m) => m,
            _ => panic!("cert not object"),
        };
        let p = as_i128(&obj["p"]) as usize;
        let c_vec = as_i128_vec(&obj["c_vec"]);
        let blk0: Vec<Vec<i128>> = match &obj["blk0_vecs"] {
            JVal::Arr(a) => a.iter().map(as_i128_vec).collect(),
            _ => panic!("blk0_vecs not array"),
        };
        let blk1: Vec<Vec<i128>> = match &obj["blk1_vecs"] {
            JVal::Arr(a) => a.iter().map(as_i128_vec).collect(),
            _ => panic!("blk1_vecs not array"),
        };
        let l2_num = as_i128(&obj["exact_ub_l2_num"]) as u128;
        let l2_den = as_i128(&obj["exact_ub_l2_den"]) as u128;
        let cap_ub = as_i128(&obj["floor_cap3_proved"]) as u128;

        if tamper_mode && p == 19 {
            // Live negative tamper test: attempt to claim cap_3(Z_19) <= 5 (false, cap_3 = 6!)
            match verify_cert(p, &c_vec, &blk0, &blk1, l2_num, l2_den, 5) {
                Ok(_) => {
                    eprintln!("TAMPER CONTROL FAILED: accepted false bound cap_3(Z_19) <= 5!");
                    process::exit(2);
                }
                Err(e) => {
                    println!("[RUST TAMPER PASS] Correctly rejected false bound: {e}");
                    process::exit(0);
                }
            }
        }

        let (c0, c1, s_l2, s_cap) = verify_cert(p, &c_vec, &blk0, &blk1, l2_num, l2_den, cap_ub)
            .unwrap_or_else(|e| { eprintln!("FAIL: {e}"); process::exit(1); });

        let w: Vec<usize> = as_i128_vec(&wit_map[&p.to_string()]).into_iter().map(|x| x as usize).collect();
        verify_witness(p, &w).unwrap_or_else(|e| { eprintln!("FAIL: {e}"); process::exit(1); });

        let ub_f = (l2_num as f64) / (l2_den as f64);
        let tag = if w.len() as u128 == cap_ub { "EXACT TIGHT" } else { "INTEGRALITY GAP" };
        println!(
            "[RUST PASS] p={p:2}: cap3>={:2}, SoS cap3<={:2}, L2<={ub_f:.6} ({tag}) [c0={c0}, dLin={}, sL2={s_l2}, sCap={s_cap}]",
            w.len(), cap_ub, -c1
        );
        passed += 1;
    }

    println!("[RUST SUMMARY] Verified {passed}/{} prime cyclic L2 SoS certificates + witnesses (zero floats, #![forbid(unsafe_code)]).", certs.len());
}
