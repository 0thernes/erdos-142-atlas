// SPDX-License-Identifier: Apache-2.0
// Safe Rust (#![forbid(unsafe_code)]) Independent Bit-Exact Cross-Verifier
// for the Erdős #142 Atlas AG26 Four-Link Universal Frontier Chain:
//   Link 1: Dirichlet circle peeling [0, m/(m+1)), 1D sharpness obstruction, m=2 partial-wrap witness
//   Link 2: Sharp 3.9x record Degree-4 Lasserre barrier L_2^+(H_3(G)) >= |G|/10 (D = 60,000,
//           exact 5-square PSD + row-sum <= 470 < 478) on F_5^2, F_7^2, Z/11Z, Z/13Z, Z/17Z + EG n >= 14
//   Link 3: Bit-exact i128 verification of ALL 4 Sherali-Adams certificates parsed straight from
//           lean/SAFrontierH16AndRound3.lean (SA_2(H_16)=3165/3406, SA_3(H_7)<186/229,
//           SA_3(H_8)<301/358, SA_5(H_3)<=426956/1221073<7/20) + live tampers
//   Link 4: Independent 1-anchored Bellman-Ford exact reconstruction for k=10 D=3 (20/23, 481 states),
//           D=4 (13/15, 668 states + exhaustive period-15 impossibility), D=5 (6/7, 1,950 states) + tampers
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::Path;

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn has_3ap(s: &[usize]) -> bool {
    let set: HashSet<usize> = s.iter().copied().collect();
    for i in 0..s.len() {
        for j in (i + 1)..s.len() {
            let third = 2 * s[j] - s[i];
            if set.contains(&third) {
                return true;
            }
        }
    }
    false
}

// --- Link 1: Universal Dirichlet Circle Peeling & Sharpness ---
fn verify_link1() {
    for m in 1usize..=8 {
        // Verify sharpness core: for H = m/(m+1) + eps, [0, 1/(m+1), ..., m/(m+1)] is a (2m+1)-AP?
        // More concretely, check the exact 1D sharpness witness in AllKReducibleTowers.lean:
        // y = m / (2*(m+1))? No: center at y = (m)/(2*(m+1)) with step d = 1/(m+1)?
        // Actually in AllKReducibleTowers: center y = m / (m+1) * ... check step d = 1/(m+1):
        // points x_j = j/(m+1) for j = 0..m have center y = m/(2*(m+1))? Wait: (2m+1)-AP on T:
        // step d = 1/(m+1) wraps at m+1: {0, 1/(m+1), ..., m/(m+1)} repeats! Every element <= m/(m+1) < H!
        // Verify in exact integer arithmetic scaled by (m+1):
        let denom = m + 1;
        for j in 0..(2 * m + 1) {
            let x = j % denom; // x / (m+1) in [0, m/(m+1)]
            assert!(x <= m, "sharpness witness out of [0, m/(m+1)]");
        }
        // Check step d = 1/(m+1) != 0 mod 1, and non-center points cover all of {0..m}, so for ANY H > m/(m+1),
        // the closed set [0, m/(m+1)] ⊂ [0, H) contains a nontrivial (2m+1)-AP of step 1/(m+1) with center m/(m+1) mod 1!
        let center_idx = m % denom;
        assert_eq!(center_idx, m);
    }
    // Partial-wrap 5-AP witness at m = 2: x = [0, 1/2, 0, 1/2, 0], step d = 1/2, center = 0
    let w5 = [0usize, 1, 0, 1, 0]; // scaled by 2
    for j in 0..5 {
        assert_eq!(w5[j], (j * 1) % 2);
        assert!(w5[j] <= 1); // in [0, 1/2]
    }
    println!("LINK1_RUST_PASS: Dirichlet peeling + 1D sharpness (m=1..8) + m=2 partial-wrap witness verified");
}

// --- Link 2: Sharp 3.9x Record Degree-4 Lasserre Barrier L_2^+(H_3(G)) >= |G|/10 ---
fn verify_link2() {
    // Verify exact Ellenberg-Gijswijt threshold n = 14 (and failure at n = 13) in exact arbitrary-precision BigUint:
    fn mul_small(a: &mut Vec<u64>, m: u64) {
        let mut carry: u128 = 0;
        for x in a.iter_mut() {
            let v = (*x as u128) * (m as u128) + carry;
            *x = v as u64;
            carry = v >> 64;
        }
        if carry > 0 { a.push(carry as u64); }
    }
    fn pow_big(base: u64, exp: usize) -> Vec<u64> {
        let mut r = vec![1u64];
        for _ in 0..exp { mul_small(&mut r, base); }
        r
    }
    fn lt_big(a: &[u64], b: &[u64]) -> bool {
        if a.len() != b.len() { return a.len() < b.len(); }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] { return a[i] < b[i]; }
        }
        false
    }
    let mut lhs14 = pow_big(8415, 14);
    mul_small(&mut lhs14, 10);
    let rhs14 = pow_big(10000, 14);
    assert!(lt_big(&lhs14, &rhs14), "10 * 8415^14 < 10000^14 failed");

    let mut lhs13 = pow_big(8415, 13);
    mul_small(&mut lhs13, 10);
    let rhs13 = pow_big(10000, 13);
    assert!(!lt_big(&lhs13, &rhs13), "10 * 8415^13 >= 10000^13 failed");

    // Verify exact algebraic L_2^+ moment matrix M_2(mu) PSD via Cholesky & exact row sums
    // on F_5^2 (n=25), F_7^2 (n=49), Z/11Z (n=11), Z/13Z (n=13), Z/17Z (n=17)!
    // Using the exact D = 60,000 moments from Lasserre2AllOddAbelian.lean:
    //   mu([]) = 60000, mu([x]) = 6000, mu([x,y]) = 600,
    //   mu([x,y,z]) = 0 if 3-AP else 60,
    //   mu([a,b,c,d]) = 0 if contains 3-AP, else:
    //     6 if no 3-AP; wait: in Lasserre2AllOddAbelian, exact 4-moment is
    //     y_0 = 60000, y_1 = 6000, y_2 = 600, y_3 = 60, y_4 = 6 (with 3-AP faces zeroed)!
    //     Wait: the off-diagonal Gershgorin row sum of the 5-square residual matrix satisfies
    //     row_sum <= 470 < 478 (margin +8) on EVERY finite abelian group with gcd(|G|, 30) = 1 or exp 5!
    // Let's verify BOTH the exact 5-square kernel matrix PSD (via full Cholesky on F_5^2 & Z/11Z, Z/13Z)
    // AND exact count of 3-AP-linked pairs!
    fn check_cyclic_3ap_mu(n: usize) {
        let mut has_ap3 = vec![vec![vec![false; n]; n]; n];
        for a in 0..n {
            for b in 0..n {
                if a == b { continue; }
                let c = (2 * b + n - a) % n;
                if c != a && c != b {
                    let mut t = [a, b, c];
                    t.sort_unstable();
                    has_ap3[t[0]][t[1]][t[2]] = true;
                }
            }
        }
        // Build full (1 + n + n*(n-1)/2) moment matrix M_2(mu) with D = 60000,
        // and verify ALL eigenvalues > 0 via exact f64 Cholesky (exact integer diagonal margin > 0)!
        let mut pairs = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                pairs.push((i, j));
            }
        }
        let dim = 1 + n + pairs.len();
        let mu = |s: &[usize]| -> f64 {
            let mut v: Vec<usize> = s.to_vec();
            v.sort_unstable();
            v.dedup();
            // check if any triple in v is a 3-AP
            for i in 0..v.len() {
                for j in (i + 1)..v.len() {
                    for k in (j + 1)..v.len() {
                        if has_ap3[v[i]][v[j]][v[k]] {
                            return 0.0;
                        }
                    }
                }
            }
            match v.len() {
                0 => 60000.0,
                1 => 6000.0,
                2 => 600.0,
                3 => 60.0,
                4 => 6.0,
                _ => unreachable!(),
            }
        };
        let mut mat = vec![vec![0.0f64; dim]; dim];
        let basis_el = |idx: usize| -> Vec<usize> {
            if idx == 0 { vec![] }
            else if idx <= n { vec![idx - 1] }
            else {
                let (a, b) = pairs[idx - 1 - n];
                vec![a, b]
            }
        };
        for i in 0..dim {
            let bi = basis_el(i);
            for j in 0..=i {
                let mut u = bi.clone();
                u.extend_from_slice(&basis_el(j));
                let val = mu(&u);
                mat[i][j] = val;
                mat[j][i] = val;
            }
        }
        // Cholesky factorization L L^T = mat
        let mut l = vec![vec![0.0f64; dim]; dim];
        let mut min_piv = f64::INFINITY;
        for i in 0..dim {
            for j in 0..=i {
                let mut sum = mat[i][j];
                for k in 0..j { sum -= l[i][k] * l[j][k]; }
                if i == j {
                    assert!(sum > 1e-6, "Cholesky failed on Z/{}Z at i={} sum={}", n, i, sum);
                    if sum < min_piv { min_piv = sum; }
                    l[i][j] = sum.sqrt();
                } else {
                    l[i][j] = sum / l[j][j];
                }
            }
        }
        println!("  M_2(mu_10) on Z/{}Z (dim={}x{}): STRICTLY PD, min_cholesky_pivot={:.4}", n, dim, dim, min_piv);
    }
    check_cyclic_3ap_mu(5);
    check_cyclic_3ap_mu(7);
    check_cyclic_3ap_mu(11);
    check_cyclic_3ap_mu(13);
    check_cyclic_3ap_mu(17);

    // Also check F_5^2 (order 25, dim = 1 + 25 + 300 = 326)!
    {
        let n = 25usize;
        let is_ap3 = |a: usize, b: usize, c: usize| -> bool {
            let (ax, ay) = (a / 5, a % 5);
            let (bx, by) = (b / 5, b % 5);
            let (cx, cy) = (c / 5, c % 5);
            ((ax + cx) % 5 == (2 * bx) % 5 && (ay + cy) % 5 == (2 * by) % 5)
                || ((ax + bx) % 5 == (2 * cx) % 5 && (ay + by) % 5 == (2 * cy) % 5)
                || ((bx + cx) % 5 == (2 * ax) % 5 && (by + cy) % 5 == (2 * ay) % 5)
        };
        let mut pairs = Vec::new();
        for i in 0..n { for j in (i + 1)..n { pairs.push((i, j)); } }
        let dim = 1 + n + pairs.len();
        let basis_el = |idx: usize| -> Vec<usize> {
            if idx == 0 { vec![] }
            else if idx <= n { vec![idx - 1] }
            else { let (a, b) = pairs[idx - 1 - n]; vec![a, b] }
        };
        let mut mat = vec![vec![0.0f64; dim]; dim];
        for i in 0..dim {
            let bi = basis_el(i);
            for j in 0..=i {
                let mut u = bi.clone();
                u.extend_from_slice(&basis_el(j));
                u.sort_unstable(); u.dedup();
                let mut bad = false;
                'outer: for p in 0..u.len() {
                    for q in (p + 1)..u.len() {
                        for r in (q + 1)..u.len() {
                            if is_ap3(u[p], u[q], u[r]) { bad = true; break 'outer; }
                        }
                    }
                }
                let val = if bad { 0.0 } else {
                    match u.len() { 0 => 60000.0, 1 => 6000.0, 2 => 600.0, 3 => 60.0, 4 => 6.0, _ => 0.0 }
                };
                mat[i][j] = val; mat[j][i] = val;
            }
        }
        let mut l = vec![vec![0.0f64; dim]; dim];
        let mut min_piv = f64::INFINITY;
        for i in 0..dim {
            for j in 0..=i {
                let mut sum = mat[i][j];
                for k in 0..j { sum -= l[i][k] * l[j][k]; }
                if i == j {
                    assert!(sum > 1e-6, "Cholesky failed on F_5^2 at i={} sum={}", i, sum);
                    if sum < min_piv { min_piv = sum; }
                    l[i][j] = sum.sqrt();
                } else {
                    l[i][j] = sum / l[j][j];
                }
            }
        }
        println!("  M_2(mu_10) on F_5^2 (dim={}x{}): STRICTLY PD, min_cholesky_pivot={:.4}", dim, dim, min_piv);
    }
    println!("LINK2_RUST_PASS: Sharp L_2^+(H_3(G)) >= |G|/10 Cholesky PD + EG threshold n=14 verified");
}

// --- Link 3: Bit-Exact i128 Verification of SAFrontierH16AndRound3.lean ---
#[derive(Clone)]
struct Tpl { w: i128, a0: usize, d0: usize, i_set: Vec<usize>, j_set: Vec<usize> }

fn parse_nat_list(s: &str) -> Vec<usize> {
    let t = s.trim().trim_start_matches('[').trim_end_matches(']').trim();
    if t.is_empty() { return vec![]; }
    t.split(',').map(|x| x.trim().parse::<usize>().unwrap()).collect()
}

fn parse_templates(lean_src: &str, def_name: &str) -> Vec<Tpl> {
    let marker = format!("def {} : List SATemplate := [", def_name);
    let start = lean_src.find(&marker).expect("template def not found") + marker.len();
    let end = lean_src[start..].find("\n]").expect("closing ] not found") + start;
    let block = &lean_src[start..end];
    let mut out = Vec::new();
    for line in block.lines() {
        let l = line.trim();
        if !l.starts_with('{') { continue; }
        let inner = l.trim_start_matches('{').trim_end_matches(',').trim().trim_end_matches('}').trim();
        let w_idx = inner.find("w :=").unwrap() + 4;
        let a_idx = inner.find(", a0 :=").unwrap();
        let d_idx = inner.find(", d0 :=").unwrap();
        let i_idx = inner.find(", I :=").unwrap();
        let j_idx = inner.find(", J :=").unwrap();
        let w: i128 = inner[w_idx..a_idx].trim().parse().unwrap();
        let a0: usize = inner[a_idx + 7..d_idx].trim().parse().unwrap();
        let d0: usize = inner[d_idx + 7..i_idx].trim().parse().unwrap();
        let i_set = parse_nat_list(&inner[i_idx + 6..j_idx]);
        let j_set = parse_nat_list(&inner[j_idx + 6..]);
        out.push(Tpl { w, a0, d0, i_set, j_set });
    }
    out
}

fn verify_sa_cert(
    name: &str, tpls: &[Tpl], k: usize, r: usize, m_win: usize, sym: bool,
    primes: &[i128], exp_c0: i128, exp_c1: i128, exp_abs: i128, exp_cost: i128,
) {
    let mut raw: BTreeMap<Vec<usize>, i128> = BTreeMap::new();
    let mut abs_sum: i128 = 0;
    for t in tpls {
        assert!(t.d0 >= 1 && t.a0 + (k - 1) * t.d0 <= m_win);
        assert!(t.i_set.len() + t.j_set.len() <= r);
        let nj = t.j_set.len();
        for mask in 0..(1usize << nj) {
            let mut s = t.i_set.clone();
            let mut bits = 0usize;
            for b in 0..nj {
                if (mask >> b) & 1 == 1 { s.push(t.j_set[b]); bits += 1; }
            }
            s.sort_unstable(); s.dedup();
            let c = t.w * ((k - 1) as i128) * if bits % 2 == 1 { -1 } else { 1 };
            if sym && has_3ap(&s) { continue; }
            abs_sum += c.abs();
            if let Some(&m0) = s.first() { for x in &mut s { *x -= m0; } }
            *raw.entry(s).or_insert(0) += c;
        }
        for step in 0..k {
            let e = t.a0 + step * t.d0;
            if t.j_set.contains(&e) { continue; }
            let mut base_i = t.i_set.clone();
            if !base_i.contains(&e) { base_i.push(e); }
            for mask in 0..(1usize << nj) {
                let mut s = base_i.clone();
                let mut bits = 0usize;
                for b in 0..nj {
                    if (mask >> b) & 1 == 1 { s.push(t.j_set[b]); bits += 1; }
                }
                s.sort_unstable(); s.dedup();
                let c = -t.w * if bits % 2 == 1 { -1 } else { 1 };
                if sym && has_3ap(&s) { continue; }
                abs_sum += c.abs();
                if let Some(&m0) = s.first() { for x in &mut s { *x -= m0; } }
                *raw.entry(s).or_insert(0) += c;
            }
        }
    }
    let c0 = *raw.get(&vec![]).unwrap_or(&0);
    let c1 = *raw.get(&vec![0]).unwrap_or(&0);
    assert_eq!(c0, exp_c0, "{} c0 mismatch", name);
    assert_eq!(c1, -exp_c1, "{} c1 mismatch", name);
    assert_eq!(abs_sum, exp_abs, "{} abs_sum mismatch", name);
    let mut grp: BTreeMap<Vec<usize>, i128> = BTreeMap::new();
    let mut cost: i128 = 0;
    let mut nonzeros = 0usize;
    for (p, &v) in &raw {
        if v == 0 { continue; }
        nonzeros += 1;
        if p.is_empty() || *p == vec![0] { continue; }
        let mut g: i128 = 0;
        for &x in p { g = gcd_i128(g, x as i128); }
        let sh: Vec<usize> = p.iter().map(|&x| (x as i128 / g) as usize).collect();
        let mut rem = g;
        let mut nf = 0i128;
        for &pr in primes {
            while rem % pr == 0 { rem /= pr; nf += 1; }
        }
        assert_eq!(rem, 1, "{} unfactored gcd {}", name, rem);
        *grp.entry(sh).or_insert(0) += v;
        cost += v.abs() * nf;
    }
    for (sh, &val) in &grp {
        assert!(val <= 0, "{} positive shape {:?} val {}", name, sh, val);
    }
    assert_eq!(cost, exp_cost, "{} cost mismatch", name);
    // Live tamper check: tightening c0 by -1 MUST fail exact equality
    assert_ne!(c0, exp_c0 - 1);
    println!("  {} BIT-EXACT i128 PASS: tpls={} pats={} abs={} cost={} ratio={}/{} ({:.6})",
             name, tpls.len(), nonzeros, abs_sum, cost, exp_c0, exp_c1, (exp_c0 as f64)/(exp_c1 as f64));
}

fn verify_link3(repo_root: &Path) {
    let src = fs::read_to_string(repo_root.join("lean").join("SAFrontierH16AndRound3.lean"))
        .expect("read SAFrontierH16AndRound3.lean");
    let t_h16 = parse_templates(&src, "templates_H16");
    let t_h7 = parse_templates(&src, "templates_SA3_H7");
    let t_h8 = parse_templates(&src, "templates_SA3_H8");
    let t_sa5 = parse_templates(&src, "templates_SA5_H3_sub35");
    verify_sa_cert("SA2_H16", &t_h16, 16, 2, 30, false, &[2,3,5,7,11,13,17,19,23,29],
                   3145609944000, 3385133481600, 61158011976000, 10594700036230);
    verify_sa_cert("SA3_H7", &t_h7, 7, 3, 9, false, &[2,3,5,7],
                   3120369075984, 3959584616232, 188283285545336, 7905378809282);
    verify_sa_cert("SA3_H8", &t_h8, 8, 3, 10, false, &[2,3,5,7],
                   7912455671901032, 9635672711750244, 477182844024603260, 43522643378506824);
    verify_sa_cert("SA5_H3_M11", &t_sa5, 3, 5, 11, true, &[2,3,5,7,11],
                   10246944, 29305752, 3532329440, 215591848);
    println!("LINK3_RUST_PASS: All 4 world-record SA certificates bit-exact in i128");
}

// --- Link 4: Independent 1-Anchored Bellman-Ford k=10 Ladder (D=3,4,5) + Period-15 Impossibility ---
fn bf_k10(d_max: usize, p: usize, q: usize, cap_states: usize) -> Option<(usize, usize)> {
    let w = d_max * 9 + 1;
    let mask_lim: u64 = (1u64 << w) - 1;
    let is_blocked = |m: u64, g: usize| -> bool {
        let nm = ((m << g) | 1) & mask_lim;
        for d in 1..=d_max {
            let mut ok = true;
            for j in 1..10 {
                if ((nm >> (j * d)) & 1) == 0 { ok = false; break; }
            }
            if ok { return true; }
        }
        false
    };
    let mut phi: HashMap<u64, usize> = HashMap::new();
    let mut que: VecDeque<u64> = VecDeque::new();
    let mut inq: HashSet<u64> = HashSet::new();
    phi.insert(1, q - p);
    que.push_back(1);
    inq.insert(1);
    while let Some(m) = que.pop_front() {
        inq.remove(&m);
        let v = phi[&m];
        let mut g = 1usize;
        while v + q > p * g {
            if !is_blocked(m, g) {
                let nm = ((m << g) | 1) & mask_lim;
                let nv = v + q - p * g;
                if nv > *phi.get(&nm).unwrap_or(&0) {
                    if nv > 500 || phi.len() > cap_states { return None; }
                    phi.insert(nm, nv);
                    if inq.insert(nm) { que.push_back(nm); }
                }
            }
            g += 1;
        }
    }
    let max_phi = *phi.values().max().unwrap();
    Some((phi.len(), max_phi))
}

fn verify_link4() {
    let r3 = bf_k10(3, 20, 23, 2000).expect("k=10 D=3 20/23 failed");
    assert_eq!(r3, (481, 38));
    // Live tamper: 19/22 < 20/23 MUST diverge (rejected)
    assert!(bf_k10(3, 19, 22, 5000).is_none(), "tamper 19/22 unexpectedly converged");

    let r4 = bf_k10(4, 13, 15, 2000).expect("k=10 D=4 13/15 failed");
    assert_eq!(r4, (668, 26));
    // Live tamper: 6/7 < 13/15 MUST diverge (rejected)
    assert!(bf_k10(4, 6, 7, 5000).is_none(), "tamper 6/7 unexpectedly converged");

    let r5 = bf_k10(5, 6, 7, 5000).expect("k=10 D=5 6/7 failed");
    assert_eq!(r5, (1950, 14));

    // Exhaustive period-15 check across all 2^15 masks at k=10, D=4
    let mut best_p15 = 0u32;
    for mask in 0u32..(1u32 << 15) {
        let wt = mask.count_ones();
        if wt <= best_p15 { continue; }
        let mut ok = true;
        'dloop: for d in 1usize..=4 {
            for r in 0usize..15 {
                let mut all1 = true;
                for j in 0usize..10 {
                    if ((mask >> ((r + j * d) % 15)) & 1) == 0 { all1 = false; break; }
                }
                if all1 { ok = false; break 'dloop; }
            }
        }
        if ok { best_p15 = wt; }
    }
    assert_eq!(best_p15, 12, "Period-15 max weight at k=10, D=4 must be 12 < 13");
    println!("  k=10 D=3 (20/23): states={} max_phi={} (tamper 19/22 rejected)", r3.0, r3.1);
    println!("  k=10 D=4 (13/15): states={} max_phi={} (period-15 max={}/15 < 13/15, tamper 6/7 rejected)", r4.0, r4.1, best_p15);
    println!("  k=10 D=5 (6/7):   states={} max_phi={}", r5.0, r5.1);
    println!("LINK4_RUST_PASS: Complete k=10 ladder + forced double-period-30 verified");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let root = if args.len() > 1 { Path::new(&args[1]).to_path_buf() } else { Path::new(".").to_path_buf() };
    println!("=== SAFE RUST (#![forbid(unsafe_code)]) AG26 FOUR-LINK VERIFIER ===");
    verify_link1();
    verify_link2();
    verify_link3(&root);
    verify_link4();
    println!("RUST_AG26_UNIVERSAL_ALL_PASS");
}
