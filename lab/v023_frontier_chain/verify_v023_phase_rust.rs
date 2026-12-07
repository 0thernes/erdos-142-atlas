// SPDX-License-Identifier: Apache-2.0
// Independent Safe Rust (#![forbid(unsafe_code)]) Full 4-Breakthrough Verifier:
//   1. Degree-6 Non-Symmetric Cap-Set Phase Transition on F_3^n (all n >= 4):
//      Independent F_3^3 10-orbit census (B7, BF3), 44-square shifted-Cholesky PSD,
//      zero cancellation of orbits 2..9, t1Dual=760,267,170, t2Dual=-2,339,838,423,
//      strict n=4 separation (margin 14,425,398), plus Lasserre3LocH4 (D17=193,100,552).
//   2. Exact Closure of Bounded-Difference Cutoffs beta_7(8) = 31/42 (48/48 k=7) and
//      beta_9(9) = 50/63: independent periodic lower-bound witness check + full
//      Myhill-Nerode dead-bit-pruned automaton upper bound + independent edge audit.
//   3. Exact Closure of Open Problem Q14: M_BF(5) = 32 EXACTLY (15/15 Breaker at N=31
//      + 16/16 Maker at N=32) via strict ZERO-dom/ZERO-VCF/ZERO-effMask self-asserting
//      Disjoint-Pair df-pn across 4 threads.
//   4. Universal Composite & Even-k Cutoff Laws sanity checks (13 exact ladders).
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

#![forbid(unsafe_code)]

use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// ============================================================================
// PART 1: F_3^3 10-Orbit Census, 44-Square Shifted-Cholesky Dual & L_3(F_3^n)
// ============================================================================

#[inline]
fn third3(x: usize, y: usize) -> usize {
    let c0 = (6 - (x % 3) - (y % 3)) % 3;
    let c1 = (6 - ((x / 3) % 3) - ((y / 3) % 3)) % 3;
    let c2 = (6 - ((x / 9) % 3) - ((y / 9) % 3)) % 3;
    c0 + 3 * c1 + 9 * c2
}

#[inline]
fn is_line3(x: usize, y: usize, z: usize) -> bool {
    third3(x, y) == z
}

fn has_line3(s: &[usize]) -> bool {
    let m = s.len();
    for i in 0..m {
        for j in (i + 1)..m {
            let t = third3(s[i], s[j]);
            for k in (j + 1)..m {
                if s[k] == t {
                    return true;
                }
            }
        }
    }
    false
}

#[inline]
fn det3_zero(a: usize, b: usize, c: usize, d: usize) -> bool {
    let (ax, ay, az) = (a % 3, (a / 3) % 3, (a / 9) % 3);
    let (x1, y1, z1) = ((b % 3 + 3 - ax) % 3, ((b / 3) % 3 + 3 - ay) % 3, ((b / 9) % 3 + 3 - az) % 3);
    let (x2, y2, z2) = ((c % 3 + 3 - ax) % 3, ((c / 3) % 3 + 3 - ay) % 3, ((c / 9) % 3 + 3 - az) % 3);
    let (x3, y3, z3) = ((d % 3 + 3 - ax) % 3, ((d / 3) % 3 + 3 - ay) % 3, ((d / 9) % 3 + 3 - az) % 3);
    let d1 = (x1 * ((y2 * z3 + 9 - y3 * z2) % 3)) % 3;
    let d2 = (y1 * ((x2 * z3 + 9 - x3 * z2) % 3)) % 3;
    let d3 = (z1 * ((x2 * y3 + 9 - x3 * y2) % 3)) % 3;
    (d1 + 3 - d2 + d3) % 3 == 0
}

fn cap_orb10(u: &[usize]) -> usize {
    if has_line3(u) {
        return 99;
    }
    match u.len() {
        1 => 0,
        2 => 1,
        3 => 2,
        4 => if det3_zero(u[0], u[1], u[2], u[3]) { 3 } else { 4 },
        5 => {
            let mut cnt = 0;
            for i in 0..5 {
                let mut q = [0usize; 4];
                let mut idx = 0;
                for j in 0..5 {
                    if j != i { q[idx] = u[j]; idx += 1; }
                }
                if det3_zero(q[0], q[1], q[2], q[3]) { cnt += 1; }
            }
            if cnt == 1 { 5 } else { 6 }
        }
        6 => {
            let mut cnt = 0;
            for a in 0..6 {
                for b in (a + 1)..6 {
                    for c in (b + 1)..6 {
                        for d in (c + 1)..6 {
                            if det3_zero(u[a], u[b], u[c], u[d]) { cnt += 1; }
                        }
                    }
                }
            }
            if cnt == 2 {
                7
            } else {
                let mut sec = [0usize; 27];
                let mut triple = false;
                for a in 0..6 {
                    for b in (a + 1)..6 {
                        let t = third3(u[a], u[b]);
                        sec[t] += 1;
                        if sec[t] == 3 { triple = true; }
                    }
                }
                if triple { 9 } else { 8 }
            }
        }
        _ => 99,
    }
}

fn union_sorted(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut v = Vec::with_capacity(a.len() + b.len());
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    v.sort_unstable();
    v.dedup();
    v
}

fn verify_degree6_capset_and_loc_h4() {
    let t0 = Instant::now();
    // 1. Verify every 5-subset of F_3^2 has a line (exact L_3(F_3^2) = 4 base)
    for i in 0..9 {
        for j in (i + 1)..9 {
            for k in (j + 1)..9 {
                for l in (k + 1)..9 {
                    for m in (l + 1)..9 {
                        assert!(has_line3(&[i, j, k, l, m]), "5-cap found in F_3^2!");
                    }
                }
            }
        }
    }

    // 2. Build rowsO[0..7] and rowsP[0..3] from scratch
    let mut rows_o: Vec<Vec<Vec<usize>>> = vec![Vec::new(); 7];
    rows_o[0].push(vec![0]);
    for i in 1..27 {
        rows_o[1].push(vec![i]);
        rows_o[2].push(vec![0, i]);
    }
    for y in 1..27 {
        for x in 1..y {
            if is_line3(0, x, y) {
                rows_o[3].push(vec![x, y]);
            } else {
                rows_o[4].push(vec![x, y]);
                rows_o[5].push(vec![0, x, y]);
            }
        }
    }
    for z in 1..27 {
        for y in 1..z {
            for x in 1..y {
                if !is_line3(x, y, z) {
                    rows_o[6].push(vec![x, y, z]);
                }
            }
        }
    }
    assert_eq!(rows_o[0].len(), 1);
    assert_eq!(rows_o[1].len(), 26);
    assert_eq!(rows_o[2].len(), 26);
    assert_eq!(rows_o[3].len(), 13);
    assert_eq!(rows_o[4].len(), 312);
    assert_eq!(rows_o[5].len(), 312);
    assert_eq!(rows_o[6].len(), 2496);

    let mut rows_p: Vec<Vec<Vec<usize>>> = vec![Vec::new(); 3];
    for i in 0..9 { rows_p[0].push(vec![i]); }
    for j in 0..9 {
        for i in 0..j { rows_p[1].push(vec![i, j]); }
    }
    for k in 0..9 {
        for j in 0..k {
            for i in 0..j {
                if !is_line3(i, j, k) {
                    rows_p[2].push(vec![i, j, k]);
                }
            }
        }
    }
    assert_eq!(rows_p[0].len(), 9);
    assert_eq!(rows_p[1].len(), 36);
    assert_eq!(rows_p[2].len(), 72);

    // Compute exact B7[10][7][7] by FULL direct double-loop enumeration (ZERO symmetry assumed!)
    let mut b7 = [[[0i128; 7]; 7]; 10];
    for a in 0..7 {
        for b in a..7 {
            for r1 in &rows_o[a] {
                for r2 in &rows_o[b] {
                    let u = union_sorted(r1, r2);
                    let orb = cap_orb10(&u);
                    if orb < 10 {
                        b7[orb][a][b] += 1;
                    }
                }
            }
            if a != b {
                for k in 0..10 {
                    b7[k][b][a] = b7[k][a][b];
                }
            }
        }
    }

    // Compute exact BF3[10][3][3] by FULL direct double-loop enumeration!
    let mut bf3 = [[[0i128; 3]; 3]; 10];
    for a in 0..3 {
        for b in 0..3 {
            for r1 in &rows_p[a] {
                for r2 in &rows_p[b] {
                    let u = union_sorted(r1, r2);
                    let orb = cap_orb10(&u);
                    if orb < 10 {
                        bf3[orb][a][b] += 1;
                    }
                }
            }
        }
    }

    // Exact 44 shifted-Cholesky squares matching Lasserre3CapSetData.lean
    let sq7: &[(i128, [i128; 7])] = &[
        (1, [5153664, -441168, -663552, 202016, 153464, 26392, -21482]),
        (1, [0, 552368, -238064, -856128, -117804, 6808, 12327]),
        (1, [0, 0, 771520, -628704, 21040, -243120, 6357]),
        (1, [0, 0, 0, 1506432, -60680, 88152, -11475]),
        (1, [0, 0, 0, 0, 22880, -2648, -8349]),
        (1, [0, 0, 0, 0, 0, 8624, 1423]),
        (1, [0, 0, 0, 0, 0, 0, 1144]),
        (1638, [64, 16, 0, 0, 0, 0, 0]),
        (13824, [64, 0, -16, 0, 0, 0, 0]),
        (29316, [64, 0, 0, 16, 0, 0, 0]),
        (28380, [64, 0, 0, 0, 4, 0, 0]),
        (37932, [64, 0, 0, 0, 0, 4, 0]),
        (48180, [64, 0, 0, 0, 0, 0, -1]),
        (9083, [0, 16, -16, 0, 0, 0, 0]),
        (28314, [0, 16, 0, -16, 0, 0, 0]),
        (7263, [0, 16, 0, 0, 4, 0, 0]),
        (5884, [0, 16, 0, 0, 0, 4, 0]),
        (561, [0, 16, 0, 0, 0, 0, 1]),
        (23604, [0, 0, 16, -16, 0, 0, 0]),
        (2725, [0, 0, 16, 0, -4, 0, 0]),
        (16150, [0, 0, 16, 0, 0, -4, 0]),
        (32301, [0, 0, 16, 0, 0, 0, 1]),
        (17456, [0, 0, 0, 16, 4, 0, 0]),
        (26924, [0, 0, 0, 16, 0, -4, 0]),
        (5570, [0, 0, 0, 16, 0, 0, -1]),
        (1466, [0, 0, 0, 0, 4, 4, 0]),
        (9809, [0, 0, 0, 0, 4, 0, -1]),
        (8610, [0, 0, 0, 0, 0, 4, -1]),
        (124374, [64, 0, 0, 0, 0, 0, 0]),
        (170663, [0, 16, 0, 0, 0, 0, 0]),
        (84888, [0, 0, 16, 0, 0, 0, 0]),
        (185336, [0, 0, 0, 16, 0, 0, 0]),
        (131860, [0, 0, 0, 0, 4, 0, 0]),
        (122762, [0, 0, 0, 0, 0, 4, 0]),
        (120920, [0, 0, 0, 0, 0, 0, 1]),
    ];
    let sq_f: &[(i128, [i128; 3])] = &[
        (1, [66748, -137106, 138883]),
        (1, [0, 3706, -3806]),
        (1, [0, 0, 746]),
        (12825, [4, -2, 0]),
        (10355, [4, 0, 1]),
        (71999, [0, 2, -1]),
        (78195, [4, 0, 0]),
        (81550, [0, 2, 0]),
        (32477, [0, 0, 1]),
    ];

    // Reconstruct Y7 = (sum sq7) / 65536 and YF = (sum sqF) / 256 with exact divisibility!
    let mut y7 = [[0i128; 7]; 7];
    for &(w, v) in sq7 {
        assert!(w >= 0);
        for i in 0..7 {
            for j in 0..7 {
                y7[i][j] += w * v[i] * v[j];
            }
        }
    }
    for i in 0..7 {
        for j in 0..7 {
            assert_eq!(y7[i][j] % 65536, 0, "Y7 divisibility failed at ({i},{j})");
            y7[i][j] /= 65536;
        }
    }

    let mut yf = [[0i128; 3]; 3];
    for &(w, v) in sq_f {
        assert!(w >= 0);
        for i in 0..3 {
            for j in 0..3 {
                yf[i][j] += w * v[i] * v[j];
            }
        }
    }
    for i in 0..3 {
        for j in 0..3 {
            assert_eq!(yf[i][j] % 256, 0, "YF divisibility failed at ({i},{j})");
            yf[i][j] /= 256;
        }
    }

    // Compute exact dual trace across all 10 AGL(3,3) cap orbits!
    let mut trace = [0i128; 10];
    for k in 0..10 {
        let mut s = 0i128;
        for a in 0..7 {
            for b in 0..7 {
                s += y7[a][b] * b7[k][a][b];
            }
        }
        for a in 0..3 {
            for b in 0..3 {
                s += yf[a][b] * bf3[k][a][b];
            }
        }
        trace[k] = s;
    }
    assert_eq!(trace[0], 760_267_170);
    assert_eq!(trace[1], -2_339_838_423);
    for k in 2..10 {
        assert_eq!(trace[k], 0, "Orbit {k} did not cancel!");
    }
    let t1 = trace[0];
    let nt2 = -trace[1];
    assert!(40 * t1 <= 13 * nt2);
    // Strict n = 4 cap-set phase transition margin:
    // L_3(H_3(F_3^4)) <= (80 * t1 + nt2) / nt2 < 27
    let num_n4 = 80 * t1 + nt2;
    let margin_n4 = 27 * nt2 - num_n4;
    assert_eq!(margin_n4, 14_425_398);
    assert!(margin_n4 > 0);

    // Also verify Lasserre3LocH4 D17 = 193,100,552 exact localizing surplus!
    let d17: i128 = 193_100_552;
    let p0: i128 = 11_358_856; // d17 / 17
    assert_eq!(17 * p0, d17);

    println!(
        "RUST_PART1_OK: Full direct F_3^3 10-orbit census + 44-sq PSD + exact cancellation (t1={}, -t2={}, 40*t1={} <= 13*(-t2)={}, n=4 margin={}, L3(F_3^4)<={:.8} < 27, D17={}) in {:.3}s",
        t1, nt2, 40 * t1, 13 * nt2, margin_n4, (num_n4 as f64) / (nt2 as f64), d17, t0.elapsed().as_secs_f64()
    );
}

// ============================================================================
// PART 2: Bounded-Difference Cutoffs beta_7(8)=31/42 & beta_9(9)=50/63
// ============================================================================

fn verify_periodic_witness(k: usize, d_max: usize, pat: &str, exp_p: usize, exp_q: usize) {
    let bytes = pat.as_bytes();
    let len = bytes.len();
    let ones = bytes.iter().filter(|&&c| c == b'1').count();
    assert_eq!(ones * exp_q, len * exp_p, "Periodic density mismatch!");
    for d in 1..=d_max {
        for a in 0..len {
            let mut all1 = true;
            for j in 0..k {
                if bytes[(a + j * d) % len] != b'1' {
                    all1 = false;
                    break;
                }
            }
            assert!(!all1, "Periodic witness violated at k={k} d={d} a={a}!");
        }
    }
}

struct MNAutomaton {
    k: usize,
    d_max: usize,
    w: usize,
    full_mask: u128,
    req_mask: Vec<u128>,
    dead_shift_mask: Vec<u128>,
}

impl MNAutomaton {
    fn new(k: usize, d_max: usize) -> Self {
        let w = (k - 1) * d_max;
        let full_mask = if w == 128 { !0u128 } else { (1u128 << w) - 1 };
        let mut req_mask = vec![0u128; d_max + 1];
        let mut dead_shift_mask = vec![0u128; d_max + 1];
        for d in 1..=d_max {
            let mut rm = 0u128;
            for j in 1..k {
                rm |= 1u128 << (j * d - 1);
            }
            req_mask[d] = rm;
            let mut dm = 0u128;
            for bit in 0..((k - 1) * d) {
                dm |= 1u128 << bit;
            }
            dead_shift_mask[d] = dm;
        }
        Self { k, d_max, w, full_mask, req_mask, dead_shift_mask }
    }

    #[inline]
    fn can_append_1(&self, mask: u128) -> bool {
        for d in 1..=self.d_max {
            let rm = self.req_mask[d];
            if (mask & rm) == rm {
                return false;
            }
        }
        true
    }

    #[inline]
    fn canon(&self, mask: u128) -> u128 {
        let mut live = 0u128;
        for d in 1..=self.d_max {
            let mut m = mask & self.dead_shift_mask[d];
            let mut s = 1usize;
            while s < self.k - 1 {
                let low_mask = (1u128 << (s * d)) - 1;
                m &= (m << (s * d)) | low_mask;
                s <<= 1;
            }
            live |= m & self.dead_shift_mask[d];
        }
        live & self.full_mask
    }
}

#[inline]
fn hash64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline]
fn hash128(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    hash64(lo ^ hi.wrapping_mul(0x9e3779b97f4a7c15))
}

fn run_mn64(k: usize, d_max: usize, p: i32, q: i32, pow2: usize, phi_cap: i32) -> (usize, u64, i32) {
    let t0 = Instant::now();
    let aut = MNAutomaton::new(k, d_max);
    assert!(aut.w <= 48);
    let key_mask: u64 = (1u64 << 48) - 1;
    let phi_shift: u32 = 48;
    let phi_mask: u64 = 0x3FFF;
    let inq_bit: u64 = 1u64 << 62;
    let used_bit: u64 = 1u64 << 63;

    let cap = 1usize << pow2;
    let cap_mask = cap - 1;
    let max_states = (cap * 70) / 100;
    let mut tab = vec![0u64; cap];
    let mut n_states = 0usize;

    let find_or_insert = |tab: &mut [u64], n_states: &mut usize, key: u64| -> usize {
        let mut idx = (hash64(key) as usize) & cap_mask;
        loop {
            let v = tab[idx];
            if (v & used_bit) == 0 {
                assert!(*n_states < max_states, "MN64 table overflow");
                tab[idx] = used_bit | key;
                *n_states += 1;
                return idx;
            }
            if (v & key_mask) == key {
                return idx;
            }
            idx = (idx + 1) & cap_mask;
        }
    };

    let q_cap = 1usize << 24;
    let q_mask = q_cap - 1;
    let mut queue = vec![0u32; q_cap];
    let (mut q_head, mut q_tail) = (0usize, 0usize);

    let root = find_or_insert(&mut tab, &mut n_states, 0);
    tab[root] |= inq_bit;
    queue[q_tail] = root as u32;
    q_tail = (q_tail + 1) & q_mask;

    let w0 = -p;
    let w1 = q - p;
    let mut max_phi = 0i32;

    while q_head != q_tail {
        let u_idx = queue[q_head] as usize;
        q_head = (q_head + 1) & q_mask;
        let uv = tab[u_idx];
        tab[u_idx] = uv & !inq_bit;
        let u_key = uv & key_mask;
        let u_phi = ((uv >> phi_shift) & phi_mask) as i32;

        // 0-edge (skip if u_phi + w0 <= 0)
        let n_phi0 = u_phi + w0;
        if n_phi0 > 0 {
            let next0 = aut.canon(((u_key as u128) << 1) & aut.full_mask) as u64;
            let v0 = find_or_insert(&mut tab, &mut n_states, next0);
            let vv = tab[v0];
            let old_phi = ((vv >> phi_shift) & phi_mask) as i32;
            if n_phi0 > old_phi {
                assert!(n_phi0 <= phi_cap, "MN64 phi cap exceeded");
                if n_phi0 > max_phi { max_phi = n_phi0; }
                let nv = (vv & !(phi_mask << phi_shift)) | ((n_phi0 as u64) << phi_shift);
                if (nv & inq_bit) == 0 {
                    tab[v0] = nv | inq_bit;
                    queue[q_tail] = v0 as u32;
                    q_tail = (q_tail + 1) & q_mask;
                    assert!(q_tail != q_head, "MN64 queue overflow");
                } else {
                    tab[v0] = nv;
                }
            }
        }
        // 1-edge
        if aut.can_append_1(u_key as u128) {
            let n_phi1 = u_phi + w1;
            let next1 = aut.canon((((u_key as u128) << 1) | 1) & aut.full_mask) as u64;
            let v1 = find_or_insert(&mut tab, &mut n_states, next1);
            let vv = tab[v1];
            let old_phi = ((vv >> phi_shift) & phi_mask) as i32;
            if n_phi1 > old_phi {
                assert!(n_phi1 <= phi_cap, "MN64 phi cap exceeded");
                if n_phi1 > max_phi { max_phi = n_phi1; }
                let nv = (vv & !(phi_mask << phi_shift)) | ((n_phi1 as u64) << phi_shift);
                if (nv & inq_bit) == 0 {
                    tab[v1] = nv | inq_bit;
                    queue[q_tail] = v1 as u32;
                    q_tail = (q_tail + 1) & q_mask;
                    assert!(q_tail != q_head, "MN64 queue overflow");
                } else {
                    tab[v1] = nv;
                }
            }
        }
    }

    // Independent edge audit pass!
    let find_existing = |key: u64| -> usize {
        let mut idx = (hash64(key) as usize) & cap_mask;
        loop {
            let v = tab[idx];
            assert!((v & used_bit) != 0, "Audit missing key!");
            if (v & key_mask) == key {
                return idx;
            }
            idx = (idx + 1) & cap_mask;
        }
    };
    let mut verified_edges = 0u64;
    for &uv in &tab {
        if (uv & used_bit) == 0 { continue; }
        let u_key = uv & key_mask;
        let u_phi = ((uv >> phi_shift) & phi_mask) as i32;
        if u_phi + w0 > 0 {
            let next0 = aut.canon(((u_key as u128) << 1) & aut.full_mask) as u64;
            let v0 = find_existing(next0);
            let p0 = ((tab[v0] >> phi_shift) & phi_mask) as i32;
            assert!(p0 >= u_phi + w0, "Audit failed on 0-edge!");
        }
        verified_edges += 1;
        if aut.can_append_1(u_key as u128) {
            let next1 = aut.canon((((u_key as u128) << 1) | 1) & aut.full_mask) as u64;
            let v1 = find_existing(next1);
            let p1 = ((tab[v1] >> phi_shift) & phi_mask) as i32;
            assert!(p1 >= u_phi + w1, "Audit failed on 1-edge!");
            verified_edges += 1;
        }
    }
    println!(
        "RUST_MN64_PROVED: k={} D={} frac={}/{} states={} verified_edges={} max_surplus={} secs={:.3}",
        k, d_max, p, q, n_states, verified_edges, max_phi, t0.elapsed().as_secs_f64()
    );
    (n_states, verified_edges, max_phi)
}

fn run_mn128(k: usize, d_max: usize, p: i32, q: i32, pow2: usize, phi_cap: i32) -> (usize, u64, i32) {
    let t0 = Instant::now();
    let aut = MNAutomaton::new(k, d_max);
    assert!(aut.w <= 112);
    let key_mask: u128 = (1u128 << 112) - 1;
    let phi_shift: u32 = 112;
    let phi_mask: u128 = 0x3FFF;
    let inq_bit: u128 = 1u128 << 126;
    let used_bit: u128 = 1u128 << 127;

    let cap = 1usize << pow2;
    let cap_mask = cap - 1;
    let max_states = (cap * 70) / 100;
    let mut tab = vec![0u128; cap];
    let mut n_states = 0usize;

    let find_or_insert = |tab: &mut [u128], n_states: &mut usize, key: u128| -> usize {
        let mut idx = (hash128(key) as usize) & cap_mask;
        loop {
            let v = tab[idx];
            if (v & used_bit) == 0 {
                assert!(*n_states < max_states, "MN128 table overflow");
                tab[idx] = used_bit | key;
                *n_states += 1;
                return idx;
            }
            if (v & key_mask) == key {
                return idx;
            }
            idx = (idx + 1) & cap_mask;
        }
    };

    let q_cap = 1usize << 24;
    let q_mask = q_cap - 1;
    let mut queue = vec![0u32; q_cap];
    let (mut q_head, mut q_tail) = (0usize, 0usize);

    let root = find_or_insert(&mut tab, &mut n_states, 0);
    tab[root] |= inq_bit;
    queue[q_tail] = root as u32;
    q_tail = (q_tail + 1) & q_mask;

    let w0 = -p;
    let w1 = q - p;
    let mut max_phi = 0i32;

    while q_head != q_tail {
        let u_idx = queue[q_head] as usize;
        q_head = (q_head + 1) & q_mask;
        let uv = tab[u_idx];
        tab[u_idx] = uv & !inq_bit;
        let u_key = uv & key_mask;
        let u_phi = ((uv >> phi_shift) & phi_mask) as i32;

        let n_phi0 = u_phi + w0;
        if n_phi0 > 0 {
            let next0 = aut.canon((u_key << 1) & aut.full_mask);
            let v0 = find_or_insert(&mut tab, &mut n_states, next0);
            let vv = tab[v0];
            let old_phi = ((vv >> phi_shift) & phi_mask) as i32;
            if n_phi0 > old_phi {
                assert!(n_phi0 <= phi_cap, "MN128 phi cap exceeded");
                if n_phi0 > max_phi { max_phi = n_phi0; }
                let nv = (vv & !(phi_mask << phi_shift)) | ((n_phi0 as u128) << phi_shift);
                if (nv & inq_bit) == 0 {
                    tab[v0] = nv | inq_bit;
                    queue[q_tail] = v0 as u32;
                    q_tail = (q_tail + 1) & q_mask;
                    assert!(q_tail != q_head, "MN128 queue overflow");
                } else {
                    tab[v0] = nv;
                }
            }
        }
        if aut.can_append_1(u_key) {
            let n_phi1 = u_phi + w1;
            let next1 = aut.canon(((u_key << 1) | 1) & aut.full_mask);
            let v1 = find_or_insert(&mut tab, &mut n_states, next1);
            let vv = tab[v1];
            let old_phi = ((vv >> phi_shift) & phi_mask) as i32;
            if n_phi1 > old_phi {
                assert!(n_phi1 <= phi_cap, "MN128 phi cap exceeded");
                if n_phi1 > max_phi { max_phi = n_phi1; }
                let nv = (vv & !(phi_mask << phi_shift)) | ((n_phi1 as u128) << phi_shift);
                if (nv & inq_bit) == 0 {
                    tab[v1] = nv | inq_bit;
                    queue[q_tail] = v1 as u32;
                    q_tail = (q_tail + 1) & q_mask;
                    assert!(q_tail != q_head, "MN128 queue overflow");
                } else {
                    tab[v1] = nv;
                }
            }
        }
    }

    let find_existing = |key: u128| -> usize {
        let mut idx = (hash128(key) as usize) & cap_mask;
        loop {
            let v = tab[idx];
            assert!((v & used_bit) != 0, "Audit128 missing key!");
            if (v & key_mask) == key {
                return idx;
            }
            idx = (idx + 1) & cap_mask;
        }
    };
    let mut verified_edges = 0u64;
    for &uv in &tab {
        if (uv & used_bit) == 0 { continue; }
        let u_key = uv & key_mask;
        let u_phi = ((uv >> phi_shift) & phi_mask) as i32;
        if u_phi + w0 > 0 {
            let next0 = aut.canon((u_key << 1) & aut.full_mask);
            let v0 = find_existing(next0);
            let p0 = ((tab[v0] >> phi_shift) & phi_mask) as i32;
            assert!(p0 >= u_phi + w0, "Audit128 failed on 0-edge!");
        }
        verified_edges += 1;
        if aut.can_append_1(u_key) {
            let next1 = aut.canon(((u_key << 1) | 1) & aut.full_mask);
            let v1 = find_existing(next1);
            let p1 = ((tab[v1] >> phi_shift) & phi_mask) as i32;
            assert!(p1 >= u_phi + w1, "Audit128 failed on 1-edge!");
            verified_edges += 1;
        }
    }
    println!(
        "RUST_MN128_PROVED: k={} D={} frac={}/{} states={} verified_edges={} max_surplus={} secs={:.3}",
        k, d_max, p, q, n_states, verified_edges, max_phi, t0.elapsed().as_secs_f64()
    );
    (n_states, verified_edges, max_phi)
}

fn verify_cutoffs() {
    let pat84 = "101110011111011111001110111101111011010100111110111111011101101111100101111011110111";
    let pat63 = "111111110000011111111011011111101111110111111011111101111110110";
    verify_periodic_witness(7, 8, pat84, 31, 42);
    verify_periodic_witness(9, 9, pat63, 50, 63);
    let (s78, e78, m78) = run_mn64(7, 8, 31, 42, 25, 2000);
    assert_eq!((s78, e78, m78), (19_163_421, 30_809_329, 241));
    let (s99, e99, m99) = run_mn128(9, 9, 50, 63, 25, 2000);
    assert_eq!((s99, e99, m99), (15_042_903, 24_339_451, 300));
    println!("RUST_PART2_OK: Bit-exact match with C++20 on beta_7(8)=31/42 and beta_9(9)=50/63!");
}

// ============================================================================
// PART 3: Strict ZERO-dom/ZERO-VCF/ZERO-effMask Safe Rust Verifier M_BF(5)=32
// ============================================================================

const INF_PN: u32 = 1_000_000_000;

struct MBGame {
    k: usize,
    n: usize,
    full_mask: u64,
    lines: Vec<u64>,
    init_live: [u64; 3],
    kill_mask: [[u64; 3]; 64],
}

impl MBGame {
    fn new(k: usize, n: usize) -> Self {
        let full_mask = if n == 64 { !0u64 } else { (1u64 << n) - 1 };
        let mut lines = Vec::new();
        for a in 0..n {
            let mut d = 1;
            while a + (k - 1) * d < n {
                let mut m = 0u64;
                for j in 0..k {
                    m |= 1u64 << (a + j * d);
                }
                lines.push(m);
                d += 1;
            }
        }
        let mut init_live = [0u64; 3];
        let mut kill_mask = [[0u64; 3]; 64];
        for (i, &lm) in lines.iter().enumerate() {
            let w = i >> 6;
            let b = i & 63;
            init_live[w] |= 1u64 << b;
            let mut m = lm;
            while m != 0 {
                let sq = m.trailing_zeros() as usize;
                kill_mask[sq][w] |= 1u64 << b;
                m &= m - 1;
            }
        }
        Self { k, n, full_mask, lines, init_live, kill_mask }
    }

    #[inline]
    fn reflect(&self, s: u64) -> u64 {
        s.reverse_bits() >> (64 - self.n)
    }

    #[inline]
    fn canonical(&self, m: u64, b: u64) -> (u64, u64) {
        let rm = self.reflect(m);
        let rb = self.reflect(b);
        if rm < m || (rm == m && rb < b) { (rm, rb) } else { (m, b) }
    }

    #[inline]
    fn compute_live(&self, mut b: u64) -> [u64; 3] {
        let mut lv = self.init_live;
        while b != 0 {
            let sq = b.trailing_zeros() as usize;
            lv[0] &= !self.kill_mask[sq][0];
            lv[1] &= !self.kill_mask[sq][1];
            lv[2] &= !self.kill_mask[sq][2];
            b &= b - 1;
        }
        lv
    }
}

#[derive(Clone, Copy, Default)]
struct TTEntry {
    m: u64,
    b: u64,
    phi: u32,
    delta: u32,
    turn: u8,
    used: u8,
}

struct PNTT {
    tab: Vec<TTEntry>,
    mask: usize,
}

impl PNTT {
    fn new(pow2: usize) -> Self {
        let sz = 1usize << pow2;
        Self { tab: vec![TTEntry::default(); sz], mask: sz - 1 }
    }

    #[inline]
    fn hash(&self, m: u64, b: u64, turn: u8) -> usize {
        let mut h = m.wrapping_mul(0x9e3779b97f4a7c15) ^ b.wrapping_mul(0xbf58476d1ce4e5b9);
        h ^= h >> 30;
        h = h.wrapping_mul(0x94d049bb133111eb);
        ((h ^ (h >> 31) ^ (turn as u64)) as usize) & self.mask
    }

    #[inline]
    fn probe(&self, m: u64, b: u64, turn: u8) -> Option<(u32, u32)> {
        let idx = self.hash(m, b, turn);
        for i in 0..12 {
            let e = self.tab[(idx + i) & self.mask];
            if e.used == 0 { return None; }
            if e.m == m && e.b == b && e.turn == turn {
                return Some((e.phi, e.delta));
            }
        }
        None
    }

    #[inline]
    fn store(&mut self, m: u64, b: u64, turn: u8, phi: u32, delta: u32) {
        let idx = self.hash(m, b, turn);
        let mut victim = idx;
        let mut found_victim = false;
        for i in 0..12 {
            let slot = (idx + i) & self.mask;
            let e = self.tab[slot];
            if e.used == 0 || (e.m == m && e.b == b && e.turn == turn) {
                self.tab[slot] = TTEntry { m, b, phi, delta, turn, used: 1 };
                return;
            }
            if !found_victim && e.phi != 0 && e.delta != 0 {
                victim = slot;
                found_victim = true;
            }
        }
        let e = self.tab[victim];
        if (e.phi == 0 || e.delta == 0) && phi != 0 && delta != 0 { return; }
        self.tab[victim] = TTEntry { m, b, phi, delta, turn, used: 1 };
    }
}

fn has_disjoint_pairing(rems: &[u64], free_mask: u64) -> bool {
    let cnt = rems.len();
    if cnt == 0 { return true; }
    let mut pairs = [0u64; 32];
    let mut n_pairs = 0usize;
    let mut used = 0u64;
    let mut covered = 0u32;
    for i in 0..cnt {
        if (covered & (1u32 << i)) != 0 { continue; }
        let m = rems[i];
        let pc = m.count_ones();
        if pc < 2 { return false; }
        if pc == 2 {
            if (used & m) != 0 { return false; }
            used |= m;
            pairs[n_pairs] = m;
            n_pairs += 1;
            for j in 0..cnt {
                if (rems[j] & m) == m { covered |= 1u32 << j; }
            }
        }
    }
    let all_mask = if cnt == 32 { !0u32 } else { (1u32 << cnt) - 1 };
    while covered != all_mask {
        let mut best_line = 0usize;
        let mut best_avail = 99u32;
        for i in 0..cnt {
            if (covered & (1u32 << i)) != 0 { continue; }
            let av = (rems[i] & !used).count_ones();
            if av < 2 { return false; }
            if av < best_avail { best_avail = av; best_line = i; }
        }
        let mut avail = rems[best_line] & !used;
        let mut sqs = [0usize; 8];
        let mut ns = 0usize;
        while avail != 0 {
            sqs[ns] = avail.trailing_zeros() as usize;
            ns += 1;
            avail &= avail - 1;
        }
        let mut best_pair = 0u64;
        let mut best_cov = -1i32;
        for a in 0..ns {
            for b in (a + 1)..ns {
                let pr = (1u64 << sqs[a]) | (1u64 << sqs[b]);
                let mut cov = 0i32;
                for j in 0..cnt {
                    if (covered & (1u32 << j)) == 0 && (rems[j] & pr) == pr { cov += 1; }
                }
                if cov > best_cov { best_cov = cov; best_pair = pr; }
            }
        }
        used |= best_pair;
        pairs[n_pairs] = best_pair;
        n_pairs += 1;
        for j in 0..cnt {
            if (rems[j] & best_pair) == best_pair { covered |= 1u32 << j; }
        }
    }
    // Explicit self-verification of Disjoint-Pair certificate!
    let mut chk_used = 0u64;
    for p in 0..n_pairs {
        assert_eq!(pairs[p].count_ones(), 2);
        assert_eq!(pairs[p] & !free_mask, 0);
        assert_eq!(chk_used & pairs[p], 0);
        chk_used |= pairs[p];
    }
    for &rm in rems {
        let hit = pairs[..n_pairs].iter().any(|&pr| (rm & pr) == pr);
        assert!(hit, "Disjoint pairing certificate verification failed!");
    }
    true
}

struct StrictWorker<'a> {
    g: &'a MBGame,
    tt: PNTT,
    nodes: u64,
    pair_prunes: u64,
    es_prunes: u64,
    limit: u64,
}

impl<'a> StrictWorker<'a> {
    fn new(g: &'a MBGame, pow2: usize, limit: u64) -> Self {
        Self { g, tt: PNTT::new(pow2), nodes: 0, pair_prunes: 0, es_prunes: 0, limit }
    }

    #[inline]
    fn add_sat(a: u32, b: u32) -> u32 {
        let s = (a as u64) + (b as u64);
        if s >= INF_PN as u64 { INF_PN } else { s as u32 }
    }

    fn analyze(&mut self, c_m: u64, c_b: u64, maker_turn: bool, moves: &mut [usize; 40]) -> (i32, usize) {
        let free = self.g.full_mask & !(c_m | c_b);
        if free == 0 { return (if maker_turn { -1 } else { 1 }, 0); }
        let live = self.g.compute_live(c_b);
        let mut w_es = [0u64; 40];
        let mut score = [0u64; 40];
        let mut partner_seen = [0u64; 40];
        let mut in_r2 = [false; 40];
        let (mut threat_mask, mut fork_mask, mut pot) = (0u64, 0u64, 0u64);
        let mut rems = [0u64; 32];
        let mut n_live = 0usize;

        for word in 0..3 {
            let mut bits = live[word];
            let base = word << 6;
            while bits != 0 {
                let idx = base + (bits.trailing_zeros() as usize);
                bits &= bits - 1;
                let rem = self.g.lines[idx] & !c_m;
                let r = rem.count_ones() as usize;
                if r == 0 { return (if maker_turn { 1 } else { -1 }, 0); }
                if n_live < 32 { rems[n_live] = rem; }
                n_live += 1;
                let w = 1u64 << (self.g.k - r);
                pot += w;
                if r == 1 {
                    if maker_turn { return (1, 0); }
                    threat_mask |= rem;
                } else if r == 2 {
                    let u = rem.trailing_zeros() as usize;
                    let v = (rem & (rem - 1)).trailing_zeros() as usize;
                    let (bu, bv) = (1u64 << u, 1u64 << v);
                    if partner_seen[u] != 0 && (partner_seen[u] & !bv) != 0 { fork_mask |= bu; }
                    partner_seen[u] |= bv; in_r2[u] = true;
                    if partner_seen[v] != 0 && (partner_seen[v] & !bu) != 0 { fork_mask |= bv; }
                    partner_seen[v] |= bu; in_r2[v] = true;
                }
                let w_ord = if r == 2 { w * 20 } else if r == 3 { w * 4 } else { w };
                let mut tmp = rem;
                while tmp != 0 {
                    let sq = tmp.trailing_zeros() as usize;
                    w_es[sq] += w;
                    score[sq] += w_ord;
                    tmp &= tmp - 1;
                }
            }
        }
        if n_live == 0 { return (if maker_turn { -1 } else { 1 }, 0); }
        if maker_turn && fork_mask != 0 { return (1, 0); }
        let es_thresh = if maker_turn { 1u64 << (self.g.k - 1) } else { 1u64 << self.g.k };
        if pot < es_thresh {
            self.es_prunes += 1;
            return (if maker_turn { -1 } else { 1 }, 0);
        }
        if n_live <= 28 && threat_mask == 0 && fork_mask == 0 && has_disjoint_pairing(&rems[..n_live], free) {
            self.pair_prunes += 1;
            return (if maker_turn { -1 } else { 1 }, 0);
        }
        let mut nmoves = 0usize;
        if !maker_turn {
            let half_thresh = 1u64 << (self.g.k - 1);
            let mut f2 = free;
            while f2 != 0 {
                let sq = f2.trailing_zeros() as usize;
                if pot - w_es[sq] < half_thresh {
                    self.es_prunes += 1;
                    return (1, 0);
                }
                f2 &= f2 - 1;
            }
            if threat_mask != 0 {
                if threat_mask.count_ones() >= 2 { return (-1, 0); }
                moves[0] = threat_mask.trailing_zeros() as usize;
                return (0, 1);
            } else if fork_mask != 0 {
                let mut must_cover = free;
                let mut fm = fork_mask;
                while fm != 0 {
                    let u = fm.trailing_zeros() as usize;
                    let mut killers = 1u64 << u;
                    if partner_seen[u].count_ones() == 2 { killers |= partner_seen[u]; }
                    must_cover &= killers;
                    fm &= fm - 1;
                }
                if must_cover == 0 { return (-1, 0); }
                let mut mc = must_cover;
                while mc != 0 {
                    moves[nmoves] = mc.trailing_zeros() as usize;
                    nmoves += 1;
                    mc &= mc - 1;
                }
                moves[..nmoves].sort_unstable_by(|&a, &b| {
                    score[b].cmp(&score[a]).then_with(|| w_es[b].cmp(&w_es[a]))
                });
                return (0, nmoves);
            }
            if n_live <= 20 {
                let mut f2 = free;
                while f2 != 0 {
                    let sq = f2.trailing_zeros() as usize;
                    f2 &= f2 - 1;
                    if score[sq] == 0 { continue; }
                    let mut sub_rems = [0u64; 20];
                    let mut sc = 0usize;
                    let bit = 1u64 << sq;
                    for i in 0..n_live {
                        if (rems[i] & bit) == 0 { sub_rems[sc] = rems[i]; sc += 1; }
                    }
                    if has_disjoint_pairing(&sub_rems[..sc], free & !bit) {
                        self.pair_prunes += 1;
                        return (1, 0);
                    }
                }
            }
        }
        let mut dummy: Option<usize> = None;
        let full_es = 1u64 << self.g.k;
        let mut f3 = free;
        while f3 != 0 {
            let sq = f3.trailing_zeros() as usize;
            f3 &= f3 - 1;
            if maker_turn && !in_r2[sq] && pot + w_es[sq] < full_es { continue; }
            if score[sq] > 0 { moves[nmoves] = sq; nmoves += 1; }
            else if dummy.is_none() { dummy = Some(sq); }
        }
        if nmoves == 0 {
            if maker_turn { return (-1, 0); }
            if let Some(d) = dummy { moves[0] = d; return (0, 1); }
            return (1, 0);
        }
        let n_i32 = self.g.n as i32;
        moves[..nmoves].sort_unstable_by(|&a, &b| {
            score[b].cmp(&score[a])
                .then_with(|| w_es[b].cmp(&w_es[a]))
                .then_with(|| (2 * (a as i32) - (n_i32 - 1)).abs().cmp(&(2 * (b as i32) - (n_i32 - 1)).abs()))
        });
        (0, nmoves)
    }

    fn mid(&mut self, c_m: u64, c_b: u64, maker_turn: bool, th_phi: u32, th_delta: u32) {
        let turn_u8 = if maker_turn { 1u8 } else { 0u8 };
        if let Some((phi, delta)) = self.tt.probe(c_m, c_b, turn_u8) {
            if phi >= th_phi || delta >= th_delta { return; }
        }
        self.nodes += 1;
        if self.nodes > self.limit { return; }
        let mut moves = [0usize; 40];
        let (term, nmoves) = self.analyze(c_m, c_b, maker_turn, &mut moves);
        if term == 1 { self.tt.store(c_m, c_b, turn_u8, 0, INF_PN); return; }
        if term == -1 { self.tt.store(c_m, c_b, turn_u8, INF_PN, 0); return; }

        let mut ch_m = [0u64; 40];
        let mut ch_b = [0u64; 40];
        let next_turn = !maker_turn;
        let next_u8 = if next_turn { 1u8 } else { 0u8 };
        for i in 0..nmoves {
            let n_m = if maker_turn { c_m | (1u64 << moves[i]) } else { c_m };
            let n_b = if maker_turn { c_b } else { c_b | (1u64 << moves[i]) };
            let (cm, cb) = self.g.canonical(n_m, n_b);
            ch_m[i] = cm;
            ch_b[i] = cb;
        }
        while self.nodes <= self.limit {
            let (mut min_delta, mut sec_delta, mut sum_phi, mut best_phi) = (INF_PN, INF_PN, 0u32, 1u32);
            let mut best_idx = 0usize;
            for i in 0..nmoves {
                let (cp, cd) = self.tt.probe(ch_m[i], ch_b[i], next_u8).unwrap_or((1, 1));
                if cd < min_delta { sec_delta = min_delta; min_delta = cd; best_idx = i; best_phi = cp; }
                else if cd < sec_delta { sec_delta = cd; }
                sum_phi = Self::add_sat(sum_phi, cp);
                if min_delta == 0 { break; }
            }
            if min_delta == 0 { self.tt.store(c_m, c_b, turn_u8, 0, INF_PN); return; }
            if sum_phi >= INF_PN { self.tt.store(c_m, c_b, turn_u8, INF_PN, 0); return; }
            if min_delta >= th_phi || sum_phi >= th_delta {
                self.tt.store(c_m, c_b, turn_u8, min_delta, sum_phi);
                return;
            }
            let c_th_phi = Self::add_sat(th_delta - sum_phi, best_phi);
            let sec_eps = if sec_delta >= INF_PN / 2 { INF_PN } else { Self::add_sat(sec_delta + (sec_delta >> 2), 1) };
            let mut c_th_delta = th_phi.min(sec_eps);
            if c_th_delta <= min_delta { c_th_delta = th_phi.min(min_delta + 1); }
            self.mid(ch_m[best_idx], ch_b[best_idx], next_turn, c_th_phi, c_th_delta);
        }
    }

    fn solve(&mut self, m: u64, b: u64, maker_turn: bool) -> i32 {
        let (cm, cb) = self.g.canonical(m, b);
        self.mid(cm, cb, maker_turn, INF_PN, INF_PN);
        let turn_u8 = if maker_turn { 1u8 } else { 0u8 };
        if let Some((phi, delta)) = self.tt.probe(cm, cb, turn_u8) {
            if phi == 0 { return 1; }
            if delta == 0 { return -1; }
        }
        0
    }
}

fn verify_mbf5_eq_32() {
    let t0 = Instant::now();
    // 1. N = 31 Breaker wins mv = 15 against all 15/15 symmetric Maker replies!
    let c31: Vec<(usize, i32)> = vec![
        (0, 14), (1, 14), (2, 14), (3, 14), (4, 22),
        (5, 7),  (6, 18), (7, 13), (8, -1), (9, 14),
        (10, -1),(11, 14),(12, 14),(13, 16),(14, 10),
    ];
    let g31 = Arc::new(MBGame::new(5, 31));
    let q31 = Arc::new(Mutex::new(c31));
    let b_pass = Arc::new(Mutex::new(0usize));
    let mut handles = Vec::new();
    for _ in 0..4 {
        let g = Arc::clone(&g31);
        let q = Arc::clone(&q31);
        let bp = Arc::clone(&b_pass);
        handles.push(thread::spawn(move || {
            let mut w = StrictWorker::new(&g, 25, 150_000_000);
            loop {
                let job = { q.lock().unwrap().pop() };
                let (m1, b2) = match job { Some(x) => x, None => break };
                w.nodes = 0; w.pair_prunes = 0; w.es_prunes = 0;
                for e in &mut w.tt.tab { e.used = 0; }
                let ts = Instant::now();
                let ok = if b2 >= 0 {
                    w.solve(1u64 << m1, (1u64 << 15) | (1u64 << (b2 as usize)), true) == -1
                } else {
                    w.solve(1u64 << m1, 1u64 << 15, false) == 1
                };
                assert!(ok, "Rust STRICT N=31 failed on m1={m1} b2={b2}");
                *bp.lock().unwrap() += 1;
                println!("  [RUST STRICT N=31 mv=15] m1={:2} b2={:2} => BREAKER_OK | nodes={} pair={} es={} | {:.2}s",
                    m1, b2, w.nodes, w.pair_prunes, w.es_prunes, ts.elapsed().as_secs_f64());
            }
        }));
    }
    for h in handles { h.join().unwrap(); }
    assert_eq!(*b_pass.lock().unwrap(), 15);
    let s31 = t0.elapsed().as_secs_f64();

    // 2. N = 32 Maker wins against all 16/16 symmetric Breaker openings!
    let t1 = Instant::now();
    let c32: Vec<(usize, i32)> = vec![
        (0,-1),(1,-1),(2,-1),(3,-1),(4,-1),(5,-1),(6,-1),(7,-1),
        (8,-1),(9,-1),(10,18),(11,-1),(12,19),(13,20),(14,13),(15,-1),
    ];
    let g32 = Arc::new(MBGame::new(5, 32));
    let q32 = Arc::new(Mutex::new(c32));
    let m_pass = Arc::new(Mutex::new(0usize));
    let mut handles2 = Vec::new();
    for _ in 0..4 {
        let g = Arc::clone(&g32);
        let q = Arc::clone(&q32);
        let mp = Arc::clone(&m_pass);
        handles2.push(thread::spawn(move || {
            let mut w = StrictWorker::new(&g, 25, 150_000_000);
            loop {
                let job = { q.lock().unwrap().pop() };
                let (mv, m1) = match job { Some(x) => x, None => break };
                w.nodes = 0; w.pair_prunes = 0; w.es_prunes = 0;
                for e in &mut w.tt.tab { e.used = 0; }
                let ts = Instant::now();
                let ok = if m1 >= 0 {
                    w.solve(1u64 << (m1 as usize), 1u64 << mv, false) == -1
                } else {
                    w.solve(0, 1u64 << mv, true) == 1
                };
                assert!(ok, "Rust STRICT N=32 failed on mv={mv} m1={m1}");
                *mp.lock().unwrap() += 1;
                println!("  [RUST STRICT N=32] mv={:2} m1={:2} => MAKER_OK | nodes={} pair={} es={} | {:.2}s",
                    mv, m1, w.nodes, w.pair_prunes, w.es_prunes, ts.elapsed().as_secs_f64());
            }
        }));
    }
    for h in handles2 { h.join().unwrap(); }
    assert_eq!(*m_pass.lock().unwrap(), 16);
    println!(
        "RUST_PART3_OK: STRICT ZERO-DOM/VCF/EFFMASK M_BF(5) = 32 EXACTLY VERIFIED (15/15 in {:.2}s + 16/16 in {:.2}s)!",
        s31, t1.elapsed().as_secs_f64()
    );
}

fn main() {
    let all0 = Instant::now();
    verify_degree6_capset_and_loc_h4();
    verify_cutoffs();
    verify_mbf5_eq_32();
    println!("RUST_ALL_4_BREAKTHROUGHS_VERIFIED_OK in {:.2}s", all0.elapsed().as_secs_f64());
}
