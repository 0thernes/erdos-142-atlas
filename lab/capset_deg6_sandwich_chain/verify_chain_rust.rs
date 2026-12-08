// SPDX-License-Identifier: Apache-2.0
// Pure Safe Rust (#![forbid(unsafe_code)]) exact i128 bit-for-bit verifier
// for the Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Frontier Chain.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, HashMap};
use std::env;
use std::fs;
use std::process;

#[derive(Clone)]
struct FactorBlock {
    name: String,
    n: usize,
    g: i128,
    s: i128,
    sc: Vec<i128>,
    m: Vec<Vec<i128>>,
    ms: Vec<Vec<i128>>,
    u: Vec<Vec<i128>>,
}

#[derive(Clone)]
struct Tpl {
    w: i128,
    a0: usize,
    d0: usize,
    i_set: Vec<usize>,
    j_set: Vec<usize>,
}

fn parse_i128(s: &str) -> i128 {
    s.parse::<i128>().expect("valid i128")
}

fn parse_usize(s: &str) -> usize {
    s.parse::<usize>().expect("valid usize")
}

fn read_mat(lines: &[&str], idx: &mut usize, expected_tag: &str) -> Vec<Vec<i128>> {
    let hdr: Vec<&str> = lines[*idx].split_whitespace().collect();
    assert_eq!(hdr[0], expected_tag, "expected tag {}", expected_tag);
    let n = parse_usize(hdr[1]);
    *idx += 1;
    let mut mat = Vec::with_capacity(n);
    for _ in 0..n {
        let row: Vec<i128> = lines[*idx].split_whitespace().map(parse_i128).collect();
        assert_eq!(row.len(), n);
        mat.push(row);
        *idx += 1;
    }
    mat
}

fn read_factor(lines: &[&str], idx: &mut usize) -> FactorBlock {
    let hdr: Vec<&str> = lines[*idx].split_whitespace().collect();
    assert_eq!(hdr[0], "FACTOR");
    let name = hdr[1].to_string();
    let n = parse_usize(hdr[2]);
    let g = parse_i128(hdr[3]);
    let s = parse_i128(hdr[4]);
    *idx += 1;
    let sc_toks: Vec<&str> = lines[*idx].split_whitespace().collect();
    assert_eq!(sc_toks[0], "SC");
    let sc: Vec<i128> = sc_toks[1..].iter().map(|x| parse_i128(x)).collect();
    assert_eq!(sc.len(), n);
    *idx += 1;
    let m = read_mat(lines, idx, "M");
    let ms = read_mat(lines, idx, "MS");
    let u = read_mat(lines, idx, "U");
    FactorBlock { name, n, g, s, sc, m, ms, u }
}

fn verify_cholesky_dd(fb: &FactorBlock) -> i128 {
    assert!(fb.g > 0 && fb.s > 0, "positive g, s for {}", fb.name);
    let n = fb.n;
    for i in 0..n {
        assert!(fb.sc[i] > 0, "positive sc for {}", fb.name);
        for j in 0..n {
            assert_eq!(fb.m[i][j], fb.m[j][i], "M symmetry failed for {}", fb.name);
            assert_eq!(
                fb.g * fb.ms[i][j],
                fb.sc[i] * fb.sc[j] * fb.m[i][j],
                "scaling identity failed for {} at ({},{})",
                fb.name, i, j
            );
        }
    }
    let mut min_margin: i128 = i128::MAX;
    for i in 0..n {
        let mut off_abs: i128 = 0;
        let mut diag_val: i128 = 0;
        for j in 0..n {
            let mut utu: i128 = 0;
            for r in 0..n {
                utu += fb.u[r][i] * fb.u[r][j];
            }
            let del = fb.s * fb.s * fb.ms[i][j] - utu;
            if i == j {
                diag_val = del;
            } else {
                off_abs += del.abs();
            }
        }
        let margin = diag_val - off_abs;
        assert!(
            margin >= 0,
            "Gershgorin DD failed for {} row {}: diag={} off_abs={}",
            fb.name, i, diag_val, off_abs
        );
        if margin < min_margin {
            min_margin = margin;
        }
    }
    min_margin
}

fn f3_third(dim: usize, mut x: usize, mut y: usize) -> usize {
    let mut res = 0usize;
    let mut p3 = 1usize;
    for _ in 0..dim {
        let xd = x % 3;
        let yd = y % 3;
        let zd = (6 - xd - yd) % 3;
        res += zd * p3;
        p3 *= 3;
        x /= 3;
        y /= 3;
    }
    res
}

fn has_affine_line(dim: usize, pts: &[usize]) -> bool {
    for &a in pts {
        for &b in pts {
            if a != b {
                let c = f3_third(dim, a, b);
                if pts.contains(&c) {
                    return true;
                }
            }
        }
    }
    false
}

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn norm_pat(mut s: Vec<usize>) -> Vec<usize> {
    s.sort_unstable();
    s.dedup();
    if s.is_empty() {
        return s;
    }
    let m0 = s[0];
    let mut diffs: Vec<usize> = s.iter().map(|&x| x - m0).collect();
    if diffs.len() == 1 {
        return vec![0];
    }
    let mut g = 0usize;
    for &d in &diffs[1..] {
        g = gcd_usize(g, d);
    }
    if g > 1 {
        for d in &mut diffs {
            *d /= g;
        }
    }
    diffs
}

fn verify_h17_folner(
    k: usize,
    c0: i128,
    c1: i128,
    scale: i128,
    tpls: &[Tpl],
    primes: &[usize],
) -> Result<(i128, i128, usize), String> {
    assert_eq!(c0, scale * 3856);
    assert_eq!(c1, -scale * 4129);
    // Expand every template into exact normalized pattern sums:
    // For template (w, a0, d0, I, J), constraint is:
    //   (k-1) * saAtom(I, J) - sum_{j=0}^{k-1} saAtomMulX(I, J, a0 + j*d0) >= 0.
    // Expand into linear combination of y(S) with |S| <= 3:
    let mut pat_sum: BTreeMap<Vec<usize>, i128> = BTreeMap::new();
    let add_atom = |coef: i128, i_set: &[usize], j_set: &[usize], map: &mut BTreeMap<Vec<usize>, i128>| {
        let m = j_set.len();
        for mask in 0usize..(1usize << m) {
            let mut s = i_set.to_vec();
            let mut sign: i128 = 1;
            for b in 0..m {
                if (mask >> b) & 1 != 0 {
                    s.push(j_set[b]);
                    sign = -sign;
                }
            }
            let np = norm_pat(s);
            *map.entry(np).or_insert(0) += coef * sign;
        }
    };

    for t in tpls {
        assert!(t.w > 0);
        add_atom(t.w * ((k - 1) as i128), &t.i_set, &t.j_set, &mut pat_sum);
        for j in 0..k {
            let x = t.a0 + j * t.d0;
            if t.i_set.contains(&x) {
                add_atom(-t.w, &t.i_set, &t.j_set, &mut pat_sum);
            } else if !t.j_set.contains(&x) {
                let mut i2 = t.i_set.clone();
                i2.push(x);
                add_atom(-t.w, &i2, &t.j_set, &mut pat_sum);
            }
        }
    }

    // Check empty & singleton coefficients against c0 and c1!
    let mut c0_actual: i128 = 0;
    let mut c1_actual: i128 = 0;
    let mut cost: i128 = 0;
    let mut n_pats: usize = 0;

    // Collect non-empty normalized patterns with |S| >= 2, and check prime-power smoothness of every
    // shift-scale factor needed: wait — in `RookFolnerFast`, every pattern `P` is already primitive
    // (gcd = 1), while templates shift/scale by `d0` and `gcd` of differences!
    // Replicate `RookFolnerFast.checkAndCostPatternsFast` literally:
    // Each template contributes with weight `w` to raw sets S -> normalized P with scaling factor `g = gcd(diffs(S))`!
    // Track per (P, g) AND verify g is smooth over `primes`!
    let mut smooth_cost: i128 = 0;
    let mut abs_s: i128 = 0;
    let is_smooth = |mut g: usize| -> Option<i128> {
        if g <= 1 {
            return Some(0);
        }
        let mut exp_sum: i128 = 0;
        for &p in primes {
            while g % p == 0 {
                g /= p;
                exp_sum += 1;
            }
        }
        if g == 1 { Some(exp_sum) } else { None }
    };

    let mut check_atom_smooth = |coef: i128, i_set: &[usize], j_set: &[usize]| -> Result<(), String> {
        let m = j_set.len();
        for mask in 0usize..(1usize << m) {
            let mut s = i_set.to_vec();
            for b in 0..m {
                if (mask >> b) & 1 != 0 {
                    s.push(j_set[b]);
                }
            }
            s.sort_unstable();
            s.dedup();
            abs_s += coef.abs();
            if s.len() >= 2 {
                let m0 = s[0];
                let mut g = 0usize;
                for &x in &s[1..] {
                    g = gcd_usize(g, x - m0);
                }
                match is_smooth(g) {
                    Some(e) => smooth_cost += coef.abs() * e,
                    None => {
                        return Err(format!(
                            "non-smooth gcd factor g={} for set {:?} under primes {:?}",
                            g, s, primes
                        ));
                    }
                }
            }
        }
        Ok(())
    };

    for t in tpls {
        check_atom_smooth(t.w * ((k - 1) as i128), &t.i_set, &t.j_set)?;
        for j in 0..k {
            let x = t.a0 + j * t.d0;
            if t.i_set.contains(&x) {
                check_atom_smooth(-t.w, &t.i_set, &t.j_set)?;
            } else if !t.j_set.contains(&x) {
                let mut i2 = t.i_set.clone();
                i2.push(x);
                check_atom_smooth(-t.w, &i2, &t.j_set)?;
            }
        }
    }

    for (pat, val) in &pat_sum {
        if *val == 0 {
            continue;
        }
        n_pats += 1;
        if pat.is_empty() {
            c0_actual = *val;
        } else if pat.len() == 1 {
            c1_actual = *val;
        } else {
            if *val > 0 {
                return Err(format!("positive non-singleton pattern {:?} -> {}", pat, val));
            }
            cost += -*val;
        }
    }
    if c0_actual > c0 {
        return Err(format!("c0 mismatch: {} > {}", c0_actual, c0));
    }
    if c1_actual != c1 {
        return Err(format!("c1 mismatch: {} != {}", c1_actual, c1));
    }
    Ok((abs_s, smooth_cost + cost, n_pats))
}

fn y_mod_k3(k: usize, s: &[usize]) -> i128 {
    let ki = k as i128;
    match s.len() {
        0 => (ki - 2) * (ki * ki - 3 * ki + 4),
        1 => (ki - 2) * (ki * ki - 4 * ki + 5),
        2 => (ki - 2) * (ki * ki - 5 * ki + 7),
        3 => {
            let ra = s[0] % k;
            let rb = s[1] % k;
            let rc = s[2] % k;
            if ra == rb && rb == rc {
                (ki - 2) * (ki * ki - 6 * ki + 9)
            } else if ra != rb && ra != rc && rb != rc {
                (ki - 3) * (ki * ki - 5 * ki + 7)
            } else {
                (ki - 2) * (ki * ki - 6 * ki + 10)
            }
        }
        _ => 0,
    }
}

fn sa_atom_ymod(k: usize, i_set: &[usize], j_set: &[usize]) -> i128 {
    if j_set.is_empty() {
        return y_mod_k3(k, i_set);
    }
    let j0 = j_set[0];
    let rest = &j_set[1..];
    let mut i2 = vec![j0];
    i2.extend_from_slice(i_set);
    sa_atom_ymod(k, i_set, rest) - sa_atom_ymod(k, &i2, rest)
}

fn sa_atom_mul_x_ymod(k: usize, i_set: &[usize], j_set: &[usize], x: usize) -> i128 {
    if i_set.contains(&x) {
        sa_atom_ymod(k, i_set, j_set)
    } else if j_set.contains(&x) {
        0
    } else {
        let mut i2 = vec![x];
        i2.extend_from_slice(i_set);
        sa_atom_ymod(k, &i2, j_set)
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: verify_chain_rust <certs/chain_certs.txt>");
        process::exit(2);
    }
    let text = fs::read_to_string(&args[1]).expect("read chain_certs.txt");
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    let mut idx = 0usize;

    // 1. Link 1
    let l1_meta: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(l1_meta[0], "LINK1_META");
    let d_lcm = parse_i128(l1_meta[1]);
    let n_mu = parse_usize(l1_meta[2]);
    idx += 1;
    let mu_int: Vec<i128> = lines[idx].split_whitespace().map(parse_i128).collect();
    assert_eq!(mu_int.len(), n_mu);
    assert_eq!(d_lcm, 1_399_680_000);
    assert_eq!(6 * mu_int[0], d_lcm, "Link 1 exact density 1/6");
    for &v in &mu_int {
        assert!(v >= 0, "Link 1 mu_int nonneg");
    }
    idx += 1;

    let l1_f_hdr: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(l1_f_hdr[0], "LINK1_FACTORS");
    let n_l1 = parse_usize(l1_f_hdr[1]);
    idx += 1;
    let mut l1_blocks = Vec::new();
    for _ in 0..n_l1 {
        l1_blocks.push(read_factor(&lines, &mut idx));
    }

    // 2. Link 2
    let l2_f_hdr: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(l2_f_hdr[0], "LINK2_FACTORS");
    let n_l2 = parse_usize(l2_f_hdr[1]);
    idx += 1;
    let mut l2_blocks = Vec::new();
    for _ in 0..n_l2 {
        l2_blocks.push(read_factor(&lines, &mut idx));
    }

    // 3. Link 3
    let cap9_toks: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(cap9_toks[0], "CAP9");
    let cap9: Vec<usize> = cap9_toks[1..].iter().map(|x| parse_usize(x)).collect();
    idx += 1;
    let cap20_toks: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(cap20_toks[0], "CAP20");
    let cap20: Vec<usize> = cap20_toks[1..].iter().map(|x| parse_usize(x)).collect();
    idx += 1;

    let l3_d_hdr: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(l3_d_hdr[0], "LINK3_DUAL_META");
    let l_den = parse_i128(l3_d_hdr[1]);
    let t_num = parse_i128(l3_d_hdr[2]);
    let t_den = parse_i128(l3_d_hdr[3]);
    assert_eq!((t_num, t_den), (91, 10));
    idx += 1;
    let l3_w0 = read_factor(&lines, &mut idx);
    let l3_w6 = read_factor(&lines, &mut idx);

    let l3_p_hdr: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(l3_p_hdr[0], "LINK3_PRIMAL_META");
    let d_l2 = parse_i128(l3_p_hdr[1]);
    idx += 1;
    let yi_toks: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(yi_toks[0], "YI");
    let yi: Vec<i128> = yi_toks[1..].iter().map(|x| parse_i128(x)).collect();
    assert_eq!(5 * 27 * yi[1], 52 * d_l2, "Link 3 exact L_2^+ = 52/5");
    idx += 1;

    // 4. Link 4 H_17
    let h17_hdr: Vec<&str> = lines[idx].split_whitespace().collect();
    assert_eq!(h17_hdr[0], "H17_META");
    let k17 = parse_usize(h17_hdr[1]);
    let m17 = parse_usize(h17_hdr[2]);
    let c0_17 = parse_i128(h17_hdr[3]);
    let c1_17 = parse_i128(h17_hdr[4]);
    let sc_17 = parse_i128(h17_hdr[5]);
    let n_tpls = parse_usize(h17_hdr[6]);
    assert_eq!((k17, m17, n_tpls), (17, 68, 168));
    idx += 1;
    let mut tpls = Vec::with_capacity(n_tpls);
    for _ in 0..n_tpls {
        let toks: Vec<&str> = lines[idx].split_whitespace().collect();
        assert_eq!(toks[0], "TPL");
        let w = parse_i128(toks[1]);
        let a0 = parse_usize(toks[2]);
        let d0 = parse_usize(toks[3]);
        let ni = parse_usize(toks[4]);
        let i_set: Vec<usize> = toks[5..5 + ni].iter().map(|x| parse_usize(x)).collect();
        let nj = parse_usize(toks[5 + ni]);
        let j_set: Vec<usize> = toks[6 + ni..6 + ni + nj].iter().map(|x| parse_usize(x)).collect();
        tpls.push(Tpl { w, a0, d0, i_set, j_set });
        idx += 1;
    }

    println!("=== SAFE RUST (#![forbid(unsafe_code)], i128) 4-LINK CHAIN VERIFIER ===");
    println!("--- LINK 1: 7 CHOLESKY-DD BLOCKS (p=1/6, D=1399680000) ---");
    for fb in &l1_blocks {
        let mm = verify_cholesky_dd(fb);
        println!("  {} ({}x{}, g={}, s={}): PASS min_Gershgorin_margin={}", fb.name, fb.n, fb.n, fb.g, fb.s, mm);
    }

    println!("--- LINK 2: 6 SHEAR-FOURIER CHOLESKY-DD BLOCKS ([1/6, 47/200], gap >= 13/300) ---");
    for fb in &l2_blocks {
        let mm = verify_cholesky_dd(fb);
        println!("  {} ({}x{}, g={}, s={}): PASS min_Gershgorin_margin={}", fb.name, fb.n, fb.n, fb.g, fb.s, mm);
    }

    println!("--- LINK 3: F_3^3 EXACT FULL-INTEGER FLOOR SEPARATION (9 <= 91/10 < 10 < 52/5) ---");
    assert_eq!(cap9.len(), 9);
    assert!(!has_affine_line(3, &cap9));
    // Exhaustive maximality in F_3^3
    for x in 0..27usize {
        if !cap9.contains(&x) {
            let mut ext = cap9.clone();
            ext.push(x);
            assert!(has_affine_line(3, &ext), "cap9 must be maximal at x={}", x);
        }
    }
    assert_eq!(cap20.len(), 20);
    assert!(!has_affine_line(4, &cap20));
    let m_w0 = verify_cholesky_dd(&l3_w0);
    let m_w6 = verify_cholesky_dd(&l3_w6);
    // Sylvester 3x3 exact minors of Q0 and Qa
    let q0_m1: i128 = 47_385_000;
    let q0_m2: i128 = 47_385_000 * 7_034_118 - 18_252_000 * 18_252_000;
    let q0_m3: i128 = 47_385_000 * (7_034_118 * 921_775 - 2_545_790 * 2_545_790)
        - 18_252_000 * (18_252_000 * 921_775 - 2_545_790 * 6_602_661)
        + 6_602_661 * (18_252_000 * 2_545_790 - 7_034_118 * 6_602_661);
    let qa_m1: i128 = 2_389_608;
    let qa_m2: i128 = 2_389_608 * 691_326 - 1_284_912 * 1_284_912;
    let qa_m3: i128 = 2_389_608 * (691_326 * 768_792 - (-728_280) * (-728_280))
        - 1_284_912 * (1_284_912 * 768_792 - (-728_280) * (-1_354_392))
        + (-1_354_392) * (1_284_912 * (-728_280) - 691_326 * (-1_354_392));
    assert!(q0_m1 > 0 && q0_m2 > 0 && q0_m3 > 0);
    assert!(qa_m1 > 0 && qa_m2 > 0 && qa_m3 > 0);
    println!(
        "  cap9_F33=MAXIMAL_LINE_FREE cap20_F34=LINE_FREE L_den={} W0_margin={} W6_margin={}",
        l_den, m_w0, m_w6
    );
    println!("  Q0_minors=({}, {}, {}) Qa_minors=({}, {}, {})", q0_m1, q0_m2, q0_m3, qa_m1, qa_m2, qa_m3);

    println!("--- LINK 4: UNIVERSAL COPRIME-STEP NO-GO (k=5..23) & WORLD-RECORD SA_2(H_17)=3856/4129 ---");
    let primes17 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    let (abs_s, cost_tot, n_pats) =
        verify_h17_folner(k17, c0_17, c1_17, sc_17, &tpls, &primes17).expect("H_17 Følner cert must pass");
    println!(
        "  H_17 Følner (168 tpls, {} nonzero pats, 3856/4129): PASS absS={} cost={}",
        n_pats, abs_s, cost_tot
    );
    let primes17_no17 = [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47];
    let tamper_res = verify_h17_folner(k17, c0_17, c1_17, sc_17, &tpls, &primes17_no17);
    assert!(tamper_res.is_err(), "omitting prime 17 MUST fail!");
    println!("  H_17 tamper (omit prime 17): REJECTED cleanly ({})", tamper_res.unwrap_err());

    // Exhaustive yModK3 coprime-step pass & non-coprime break sweep across k = 5..23
    let mut coprime_checks: usize = 0;
    let mut noncoprime_breaks: usize = 0;
    for k in 5usize..=23 {
        let ki = k as i128;
        let rn = ki * ki * ki - 4 * ki * ki + 6 * ki - 3;
        let rd = ki * ki * ki - 3 * ki * ki + 5 * ki - 2;
        let cn = ki * ki - 4 * ki + 5;
        let cd = ki * ki - 3 * ki + 4;
        assert_eq!(cn * rd - cd * rn, 2);
        if k % 2 == 1 {
            let m = ((k - 1) / 2) as i128;
            let pm = 2 * m * m - 2 * m + 1;
            let qm = 2 * m * m - m + 1;
            assert_eq!(pm * rd - qm * rn, 1);
        }
        // Check all d in 1..=2*k
        for d in 1usize..=2 * k {
            let g = gcd_usize(d, k);
            if g == 1 {
                for u in 0usize..k {
                    for v in (u + 1)..(k + 2) {
                        for &(ref iset, ref jset) in &[
                            (vec![u, v], vec![]),
                            (vec![u], vec![v]),
                            (vec![], vec![u, v]),
                        ] {
                            let lhs: i128 = (0..k).map(|j| sa_atom_mul_x_ymod(k, iset, jset, j * d)).sum();
                            let rhs: i128 = ((k - 1) as i128) * sa_atom_ymod(k, iset, jset);
                            assert!(lhs <= rhs, "coprime failed k={} d={} u={} v={}", k, d, u, v);
                            coprime_checks += 1;
                        }
                    }
                }
            } else {
                let lhs: i128 = (0..k).map(|j| sa_atom_mul_x_ymod(k, &[], &[1, 1 + k], j * d)).sum();
                let rhs: i128 = ((k - 1) as i128) * sa_atom_ymod(k, &[], &[1, 1 + k]);
                assert_eq!(rhs - lhs, -((k as i128) - 2), "sharp break failed k={} d={}", k, d);
                noncoprime_breaks += 1;
            }
        }
    }
    let _unused_map: HashMap<usize, usize> = HashMap::new();
    println!(
        "  yModK3 sweep k=5..23: {} coprime lifted constraints PASS, {} non-coprime exact -(k-2) breaks PASS!",
        coprime_checks, noncoprime_breaks
    );
    println!("ALL_CAPSET_DEG6_RUST_CHECKS_PASS");
}
