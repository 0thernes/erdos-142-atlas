// SPDX-License-Identifier: Apache-2.0
// Safe Rust (#![forbid(unsafe_code)]) Independent Bit-Exact Verifier for AG27 / Paper 19
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
#![forbid(unsafe_code)]

const FIBER_SPEC_428: [(u8, u8, u8, bool); 32] = [
    (21,  0,  0, true),   // 0
    ( 2, 24,  0, false),  // 1
    ( 7, 25,  0, false),  // 2
    (28,  0,  0, true),   // 3
    (11,  0,  0, true),   // 4
    (30,  0,  0, true),   // 5
    (15,  0,  0, true),   // 6
    (26,  0,  0, true),   // 7
    (13,  0,  0, true),   // 8
    ( 2,  4, 16, false),  // 9
    ( 7,  8, 16, false),  // 10
    (16,  0,  0, true),   // 11
    ( 2,  0,  0, true),   // 12
    ( 3,  0,  0, true),   // 13
    ( 6,  0,  0, true),   // 14
    ( 3,  4,  0, false),  // 15
    ( 4,  0,  0, true),   // 16
    ( 3,  4, 24, false),  // 17
    ( 2,  0,  0, true),   // 18
    ( 1,  0,  0, true),   // 19
    (19,  0,  0, true),   // 20
    (10,  0,  0, true),   // 21
    (23,  0,  0, true),   // 22
    (14,  0,  0, true),   // 23
    (25,  0,  0, true),   // 24
    ( 7, 18,  0, false),  // 25
    ( 7,  8,  0, false),  // 26
    ( 8,  0,  0, true),   // 27
    ( 4, 27,  0, false),  // 28
    (18,  0,  0, true),   // 29
    (27,  0,  0, true),   // 30
    (22,  0,  0, true),   // 31
];

fn parity_dot(x: u8, y: u8) -> bool {
    ((x & y).count_ones() & 1) == 1
}

fn z4_add5(a: usize, b: usize) -> usize {
    let c1 = a >> 5;
    let v1 = a & 31;
    let c2 = b >> 5;
    let v2 = b & 31;
    ((c1 ^ c2) << 5) | ((v1 ^ v2) ^ (c1 & c2))
}

fn ceil_kth_root(k: u32, n: u128) -> u128 {
    let mut t: u128 = 1;
    while t.pow(k) < n {
        t += 1;
    }
    t
}

fn is_3ap(mut x: [usize; 3]) -> bool {
    x.sort_unstable();
    x[0] < x[1] && x[1] < x[2] && x[0] + x[2] == 2 * x[1]
}

fn main() {
    // 1. Exhaustive 1024 x 1023 4-AP-free verification of the 428 witness in (Z/4Z)^5
    let mut mem = [false; 1024];
    let mut card = 0usize;
    let (mut n16, mut n8, mut n4) = (0usize, 0usize, 0usize);
    for c in 0..32usize {
        let (p1, p2, p3, b1) = FIBER_SPEC_428[c];
        let mut fc = 0usize;
        for v in 0..32u8 {
            let ok = (parity_dot(p1, v) == b1) && !parity_dot(p2, v) && !parity_dot(p3, v);
            mem[(c << 5) | (v as usize)] = ok;
            if ok {
                fc += 1;
                card += 1;
            }
        }
        match fc {
            16 => n16 += 1,
            8 => n8 += 1,
            4 => n4 += 1,
            _ => panic!("Unexpected fiber size {}", fc),
        }
    }
    assert_eq!(card, 428);
    assert_eq!((n16, n8, n4), (23, 6, 3));

    let mut pairs_checked = 0u64;
    for a in 0..1024usize {
        for g in 1..1024usize {
            pairs_checked += 1;
            if !mem[a] { continue; }
            let a1 = z4_add5(a, g);
            if !mem[a1] { continue; }
            let a2 = z4_add5(a1, g);
            if a2 == a || !mem[a2] { continue; }
            let a3 = z4_add5(a2, g);
            assert!(!mem[a3], "4-AP detected at a={}, g={}", a, g);
        }
    }

    // 2. Folded 7-cube Q_7 (F_2^6, weight-{0,2,5}, exact Walsh-Hoffman Parseval)
    let gens: [u8; 7] = [1, 2, 4, 8, 16, 32, 63];
    let mut xor_g = 0u8;
    for &d in &gens { xor_g ^= d; }
    assert_eq!(xor_g, 0);
    let mut w_ind = [false; 64];
    let mut w_card = 0usize;
    for x in 0..64u8 {
        let pc = x.count_ones();
        if pc == 0 || pc == 2 || pc == 5 {
            w_ind[x as usize] = true;
            w_card += 1;
        }
    }
    assert_eq!(w_card, 22);
    for x in 0..64u8 {
        if w_ind[x as usize] {
            for &d in &gens {
                assert!(!w_ind[(x ^ d) as usize]);
            }
        }
    }
    let mut parseval: i128 = 0;
    let mut weighted: i128 = 0;
    let mut min_eig: i128 = 100;
    for chi in 0..64u8 {
        let mut hat: i128 = 0;
        for x in 0..64u8 {
            if w_ind[x as usize] {
                hat += if parity_dot(chi, x) { -1 } else { 1 };
            }
        }
        let mut s_chi: i128 = 0;
        for &d in &gens {
            s_chi += if parity_dot(chi, d) { -1 } else { 1 };
        }
        if s_chi < min_eig { min_eig = s_chi; }
        parseval += hat * hat;
        weighted += s_chi * hat * hat;
    }
    assert_eq!(parseval, 64 * 22);
    assert_eq!(weighted, 0);
    assert_eq!(min_eig, -5);
    assert_eq!((5 * 64) / 12, 26);

    // 3. Projective F_2^5 hyperplane incidence (15 hyperplanes per nonzero point)
    for x in 1..32u8 {
        let mut inc = 0usize;
        for psi in 1..32u8 {
            if !parity_dot(psi, x) { inc += 1; }
        }
        assert_eq!(inc, 15);
    }
    assert_eq!((31 * 11) / 15, 22);

    // 4. Macroscopic collapse integers n=6, 7, 10
    let u6 = 49u128 * 32 + (64 - 49) * ((5 * 64) / 12);
    let u7 = 64u128 * 64 + (128 - 64) * ((5 * 128) / 12);
    let u10 = 121u128 * 512 + (1024 - 121) * ((9 * 1024) / 20);
    assert_eq!((u6, u7, u10), (1958, 7488, 477332));

    // 5. Exhaustive kapTwin3 completeness on 0 <= u < v < 80
    let mut twin_cnt = 0usize;
    for u in 0..80usize {
        for v in (u + 1)..80usize {
            let mut cands = Vec::new();
            if (u + 2 * v) % 3 == 0 && u < 4 * v {
                cands.push(((u + 2 * v) / 3, (4 * v - u) / 3));
            }
            if (2 * u + v) % 3 == 0 {
                cands.push(((2 * u + v) / 3, (u + 2 * v) / 3));
            }
            if 4 * u >= v && (4 * u - v) % 3 == 0 {
                cands.push(((4 * u - v) / 3, (2 * u + v) / 3));
            }
            assert!(cands.len() <= 3);
            for j0 in 0..240usize {
                if j0 == u || j0 == v { continue; }
                for j1 in (j0 + 1)..240usize {
                    if j1 == u || j1 == v { continue; }
                    if is_3ap([u, j0, j1]) && is_3ap([v, j0, j1]) {
                        assert!(cands.contains(&(j0, j1)), "Missing twin ({},{}) for ({},{})", j0, j1, u, v);
                        twin_cnt += 1;
                    }
                }
            }
        }
    }

    // 6. Exact i128 Shifted-Bernoulli Mobius Rank-1 Identity on N=5, m=2, q=19
    let n_mob = 5usize;
    let q: i128 = 19;
    let mut rows: Vec<u8> = vec![0];
    for i in 0..n_mob { rows.push(1u8 << i); }
    for i in 0..n_mob {
        for j in (i + 1)..n_mob {
            rows.push((1u8 << i) | (1u8 << j));
        }
    }
    let v_val = |idx: usize| -> i128 { ((idx as i128 * 13 + 5) % 17) - 8 };
    let mut v_map = [0i128; 32];
    for (idx, &mask) in rows.iter().enumerate() {
        v_map[mask as usize] = v_val(idx);
    }
    for u in 0..n_mob {
        let ubit = 1u8 << u;
        let mut lhs: i128 = 0;
        for &i_m in &rows {
            for &j_m in &rows {
                let un = i_m | j_m | ubit;
                let exp = 6u32 - un.count_ones();
                lhs += v_map[i_m as usize] * v_map[j_m as usize] * q.pow(exp);
            }
        }
        let mut u_mob = [0i128; 32];
        for &a_m in &rows {
            let mut s: i128 = 0;
            for &i_m in &rows {
                if (i_m & a_m) == a_m {
                    s += v_map[i_m as usize] * q.pow(2 - i_m.count_ones());
                }
            }
            u_mob[a_m as usize] = s;
        }
        let mut rhs: i128 = 0;
        for &a_m in &rows {
            if (a_m & ubit) != 0 { continue; }
            let au = a_m | ubit;
            let u_au = if au.count_ones() <= 2 { u_mob[au as usize] } else { 0 };
            let sum_term = u_mob[a_m as usize] + (q - 1) * u_au;
            rhs += q * (q - 1).pow(a_m.count_ones()) * sum_term * sum_term;
        }
        assert_eq!(lhs, rhs, "Shifted Mobius identity mismatch at u={}", u);
    }

    // 7. Exact ceilKthRoot checks
    for k in 3..=7u32 {
        for n in 0..=500u128 {
            let t = ceil_kth_root(k, n);
            assert!(t >= 1 && n <= t.pow(k));
            if n >= 1 { assert!((t - 1).pow(k) < n); }
        }
    }

    println!("=== SAFE RUST (#![forbid(unsafe_code)]) AG27 BIT-EXACT AUDIT: PASS ===");
    println!("  (Z/4Z)^5 428 witness: card={}, fibers=(23x16, 6x8, 3x4), exhaustive_pairs={}", card, pairs_checked);
    println!("  Folded 7-cube Q_7: card={}, Parseval={}, weighted={}, min_eig={}, Hoffman<=26", w_card, parseval, weighted, min_eig);
    println!("  Macroscopic collapse: n=6->{}, n=7->{}, n=10->{}", u6, u7, u10);
    println!("  kapTwin3 (0<=u<v<80): {} twins 100% matched; Shifted-Bernoulli Mobius i128 exact (5/5); ceilKthRoot (2505/2505) PASS!", twin_cnt);
}
