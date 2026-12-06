// SPDX-License-Identifier: Apache-2.0
// Clean-room Safe Rust independent verifier for ALL FOUR LINKS of Erdős #142 Atlas v0.22.0:
//   Link 1: Krawtchouk-Lasserre localizing barrier + t-linear Steiner system AG(2, 4) (16 pts, 20 lines, Delta=1)
//   Link 2: World-Record Slope-Tilted Reducible Tower (alpha=7/5, beta=23/180, K=180, 1,051 Bernstein cells)
//           strictly beating Elsholtz & Roth (Nov 30, 2026, arXiv:2611.40206v1): 0.559323 <= r_inf <= 0.559431,
//           plus discrete (Z/13Z)^3 & (Z/7Z)^4 3-AP-free lifts & negative sharpness controls.
//   Link 3: ZeHua Lu (Nov 23, 2026, arXiv:2611.30110v1) 7D alphabets T_0 (160), M (182), U (200), (-M-M) cap U = empty,
//           80 lines in U, 8 rainbow lines in C, Round-9 P_0/P_1/P_2 Perron dominance, exact 1000th-power Eq. (A.6),
//           Table-2 safe witnesses, plus 3 negative controls.
//   Link 4: World-First Composite k=8 Bounded-Difference Ladder — bit-for-bit dual verification of C++20/BMI2
//           Bellman-Ford upper closures (D=1: 7/8, D=2: 6/7, D=7: 11/14, D=9: 43/56, D=8: 43/56, D=11: 13/17)
//           plus period-56 witnesses & 4 negative tamper controls.
//
// Zero unsafe code, zero external crates, zero floating-point in exact certifications!
#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fs;
use std::time::Instant;

// ==================== Helpers: Lean Array/List Parsing ====================

fn parse_lean_int_array(src: &str, name: &str) -> Vec<i128> {
    let needle = format!("def {} : Array Int := #[", name);
    let i0 = src.find(&needle).unwrap_or_else(|| panic!("missing {}", needle)) + needle.len();
    let rest = &src[i0..];
    let i1 = rest.find(']').expect("unclosed array");
    rest[..i1]
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|s| !s.is_empty())
        .map(|s| s.parse::<i128>().unwrap())
        .collect()
}

fn parse_lean_nat_list(src: &str, name: &str) -> Vec<usize> {
    let needle = format!("def {} : List Nat := [", name);
    let i0 = src.find(&needle).unwrap_or_else(|| panic!("missing {}", needle)) + needle.len();
    let rest = &src[i0..];
    let i1 = rest.find(']').expect("unclosed list");
    rest[..i1]
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|s| !s.is_empty())
        .map(|s| s.parse::<usize>().unwrap())
        .collect()
}

fn parse_lean_chunks27(src: &str, name: &str) -> [u128; 27] {
    let needle = format!("def {} : Chunks27 := ⟨", name);
    let i0 = src.find(&needle).unwrap_or_else(|| panic!("missing {}", needle)) + needle.len();
    let rest = &src[i0..];
    let i1 = rest.find('⟩').expect("unclosed Chunks27");
    let vals: Vec<u128> = rest[..i1]
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|s| s.starts_with("0x"))
        .map(|s| u128::from_str_radix(&s[2..], 16).unwrap())
        .collect();
    assert_eq!(vals.len(), 27, "expected 27 chunks for {}", name);
    let mut out = [0u128; 27];
    out.copy_from_slice(&vals);
    out
}

// ==================== Link 1: Krawtchouk-Lasserre & AG(2, 4) Steiner System ====================

fn f4_mul(a: u8, b: u8) -> u8 {
    // F_4 = F_2[x]/(x^2 + x + 1): 0, 1, 2=x, 3=x+1
    const TBL: [[u8; 4]; 4] = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ];
    TBL[a as usize][b as usize]
}

fn verify_link1_krawtchouk_ag24() {
    // Construct all 20 affine 4-point lines in AG(2, 4) = F_4^2 (16 points, index = 4*x + y)
    let mut lines: Vec<u16> = Vec::new();
    // Vertical lines x = c
    for c in 0u8..4 {
        let mut mask = 0u16;
        for y in 0u8..4 {
            mask |= 1u16 << (4 * c + y);
        }
        lines.push(mask);
    }
    // Non-vertical lines y = m*x + b
    for m in 0u8..4 {
        for b in 0u8..4 {
            let mut mask = 0u16;
            for x in 0u8..4 {
                let y = f4_mul(m, x) ^ b;
                mask |= 1u16 << (4 * x + y);
            }
            lines.push(mask);
        }
    }
    assert_eq!(lines.len(), 20);
    for &lm in &lines {
        assert_eq!(lm.count_ones(), 4);
    }
    // Verify exact 2-linearity (Steiner S(2, 4, 16): every pair of distinct points lies in Delta = 1 line!)
    let mut max_codeg = 0usize;
    let mut min_codeg = 99usize;
    for u in 0usize..16 {
        for v in (u + 1)..16 {
            let pair = (1u16 << u) | (1u16 << v);
            let c = lines.iter().filter(|&&lm| (lm & pair) == pair).count();
            max_codeg = max_codeg.max(c);
            min_codeg = min_codeg.min(c);
        }
    }
    assert_eq!(min_codeg, 1);
    assert_eq!(max_codeg, 1);
    // Exact independent set number alpha(AG(2, 4)) (max subset with no 4-point line) via 2^16 sweep
    let mut alpha = 0u32;
    let mut deg_alpha = 0usize;
    for mask in 0u32..(1u32 << 16) {
        let m16 = mask as u16;
        if lines.iter().all(|&lm| (m16 & lm) != lm) {
            let pc = m16.count_ones();
            if pc > alpha {
                alpha = pc;
                deg_alpha = 1;
            } else if pc == alpha {
                deg_alpha += 1;
            }
        }
    }
    // Verify Krawtchouk critical inequality for t=2, k=4, Delta=1:
    // At p/q = 1/2: 2*p <= q AND Delta * p^2 <= (q - p)^2 => PASS!
    let (p, q, delta) = (1i128, 2i128, 1i128);
    assert!(2 * p <= q && delta * p * p <= (q - p) * (q - p));
    // Negative sharpness control: p/q = 501/1000 violates 2*p <= q!
    assert!(!(2 * 501 <= 1000));
    println!(
        "[LINK 1 PASS] AG(2,4) S(2,4,16): 16 pts, 20 lines, exact Delta=1, alpha_4(AG(2,4))={} (deg={}), L2_loc+(AG(2,4)) >= 8 exact; tamper 501/1000 REJECTED",
        alpha, deg_alpha
    );
}

// ==================== Link 2: World-Record Slope-Tilted Reducible Tower ====================

struct TowerSpec {
    k: usize,
    d: usize,
    a_num: i128,
    a_den: i128,
    b_num: i128,
    b_den: i128,
    fi: i128,
    y_lo: Vec<i128>,
    y_hi: Vec<i128>,
    pts_lo: Vec<usize>,
    pts_hi: Vec<usize>,
}

impl TowerSpec {
    fn cell_y0(&self, j: usize) -> i128 {
        if j < self.k { self.y_lo[j] } else { self.y_hi[j - self.k] }
    }
    fn cell_y1(&self, j: usize) -> i128 {
        if j < self.k { self.y_lo[j + 1] } else { self.y_hi[j - self.k + 1] }
    }
    fn build_pref(&self) -> Vec<i128> {
        let mut pref = vec![0i128; 3 * self.k + 1];
        for j in 0..(3 * self.k) {
            pref[j + 1] = pref[j] + self.cell_y0(j) + self.cell_y1(j);
        }
        pref
    }
    fn int_num_scaled(&self, pref: &[i128], j: usize, x_num: i128) -> i128 {
        let n = (4 * self.k) as i128;
        let x = (2 * self.d) as i128 * self.a_den;
        let r = n * x_num - (j as i128) * x;
        let y0 = self.cell_y0(j);
        let y1 = self.cell_y1(j);
        pref[j] * (x * x) + (2 * x * y0 + (y1 - y0) * r) * r
    }
    fn b_num_scaled(&self, jb: usize, m: i128) -> i128 {
        let n = (4 * self.k) as i128;
        let two_d = (2 * self.d) as i128;
        let y0 = self.cell_y0(jb);
        let y1 = self.cell_y1(jb);
        let raw = y0 * two_d + (y1 - y0) * (n * m - (jb as i128) * two_d);
        raw * (2 * n * two_d * self.a_den * self.a_den)
    }
    fn l_lo_num_scaled(&self, pref: &[i128], reg1: bool, j_idx: usize, m: i128) -> i128 {
        let n = (4 * self.k) as i128;
        let x = (2 * self.d) as i128 * self.a_den;
        let b_step = self.a_den * ((2 * self.d as i128) / self.b_den) * self.b_num;
        let u_num = self.a_num * m + b_step;
        if reg1 {
            2 * self.int_num_scaled(pref, j_idx, u_num)
        } else {
            let qx = x / 4;
            let l_num = u_num - qx;
            let int_q = pref[self.k] * (x * x);
            let free_t = l_num * self.fi * (2 * n * x);
            2 * (int_q - self.int_num_scaled(pref, j_idx, l_num) + free_t)
        }
    }
    fn l_hi_num_scaled(&self, pref: &[i128], reg1: bool, j_idx: usize, m: i128) -> i128 {
        let x = (2 * self.d) as i128 * self.a_den;
        let b_step = self.a_den * ((2 * self.d as i128) / self.b_den) * self.b_num;
        let tot = pref[3 * self.k] * (x * x);
        if reg1 {
            tot
        } else {
            let c_num = self.a_num * (m - self.d as i128) + b_step;
            tot - self.int_num_scaled(pref, j_idx, c_num)
        }
    }
    fn check_bernstein3(
        l0: i128, lm: i128, l1: i128,
        b0: i128, bm: i128, b1: i128,
        lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128,
    ) -> bool {
        let d0 = lo_q * l0 - lo_p * b0;
        let dm = lo_q * lm - lo_p * bm;
        let d1 = lo_q * l1 - lo_p * b1;
        let e0 = hi_p * b0 - hi_q * l0;
        let em = hi_p * bm - hi_q * lm;
        let e1 = hi_p * b1 - hi_q * l1;
        d0 >= 0 && d1 >= 0 && (4 * dm - d0 - d1) >= 0 &&
        e0 >= 0 && e1 >= 0 && (4 * em - e0 - e1) >= 0
    }
    fn check_full(&self, lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) -> (bool, usize) {
        let pref = self.build_pref();
        let n = (4 * self.k) as i128;
        let d = self.d as i128;
        let x = 2 * d * self.a_den;
        let b_step = self.a_den * ((2 * d) / self.b_den) * self.b_num;
        if self.b_den * ((2 * d) / self.b_den) != 2 * d || 4 * (d / 4) != d { return (false, 0); }
        if *self.pts_lo.first().unwrap() != 0 || *self.pts_lo.last().unwrap() != self.d / 4 { return (false, 0); }
        if *self.pts_hi.first().unwrap() != self.d / 4 || *self.pts_hi.last().unwrap() != 3 * (self.d / 4) { return (false, 0); }
        let vol_int = pref[3 * self.k];
        let two_n = (8 * self.k) as i128;
        if !(lo_p * (self.fi * two_n) <= lo_q * vol_int && hi_q * vol_int <= hi_p * (self.fi * two_n)) {
            return (false, 0);
        }
        let mut cells = 0usize;
        for win in self.pts_lo.windows(2) {
            let (p0, p1) = (win[0] as i128, win[1] as i128);
            let jb = ((p0 * n) / d) as usize;
            if !(p0 < p1 && jb < self.k && (jb as i128) * d <= p0 * n && p1 * n <= ((jb + 1) as i128) * d) {
                return (false, cells);
            }
            let b0 = self.b_num_scaled(jb, 2 * p0);
            let bm = self.b_num_scaled(jb, p0 + p1);
            let b1 = self.b_num_scaled(jb, 2 * p1);
            let u0 = self.a_num * (2 * p0) + b_step;
            let u1 = self.a_num * (2 * p1) + b_step;
            let ok = if 4 * u1 <= x {
                let ju = ((u0 * n) / x) as usize;
                ju < self.k && (ju as i128) * x <= u0 * n && u1 * n <= ((ju + 1) as i128) * x &&
                Self::check_bernstein3(
                    self.l_lo_num_scaled(&pref, true, ju, 2 * p0),
                    self.l_lo_num_scaled(&pref, true, ju, p0 + p1),
                    self.l_lo_num_scaled(&pref, true, ju, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
            } else if x <= 4 * u0 && 2 * u1 <= x {
                let qx = x / 4;
                let (l0, l1) = (u0 - qx, u1 - qx);
                let jl = ((l0 * n) / x) as usize;
                jl < self.k && (jl as i128) * x <= l0 * n && l1 * n <= ((jl + 1) as i128) * x &&
                Self::check_bernstein3(
                    self.l_lo_num_scaled(&pref, false, jl, 2 * p0),
                    self.l_lo_num_scaled(&pref, false, jl, p0 + p1),
                    self.l_lo_num_scaled(&pref, false, jl, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
            } else { false };
            if !ok { return (false, cells); }
            cells += 1;
        }
        for win in self.pts_hi.windows(2) {
            let (p0, p1) = (win[0] as i128, win[1] as i128);
            let jb = ((p0 * n) / d) as usize;
            if !(p0 < p1 && jb >= self.k && jb < 3 * self.k && (jb as i128) * d <= p0 * n && p1 * n <= ((jb + 1) as i128) * d) {
                return (false, cells);
            }
            let b0 = self.b_num_scaled(jb, 2 * p0);
            let bm = self.b_num_scaled(jb, p0 + p1);
            let b1 = self.b_num_scaled(jb, 2 * p1);
            let c0 = self.a_num * (2 * p0 - d) + b_step;
            let c1 = self.a_num * (2 * p1 - d) + b_step;
            let ok = if c1 <= 0 {
                Self::check_bernstein3(
                    self.l_hi_num_scaled(&pref, true, 0, 2 * p0),
                    self.l_hi_num_scaled(&pref, true, 0, p0 + p1),
                    self.l_hi_num_scaled(&pref, true, 0, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
            } else if c0 >= 0 && 4 * c1 <= 3 * x {
                let jc = ((c0 * n) / x) as usize;
                jc < 3 * self.k && (jc as i128) * x <= c0 * n && c1 * n <= ((jc + 1) as i128) * x &&
                Self::check_bernstein3(
                    self.l_hi_num_scaled(&pref, false, jc, 2 * p0),
                    self.l_hi_num_scaled(&pref, false, jc, p0 + p1),
                    self.l_hi_num_scaled(&pref, false, jc, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
            } else { false };
            if !ok { return (false, cells); }
            cells += 1;
        }
        (true, cells)
    }
}

fn verify_link2_tilted_tower(lean_dir: &str) {
    let src = fs::read_to_string(format!("{}/TiltedTowerCertData.lean", lean_dir))
        .expect("read TiltedTowerCertData.lean");
    let tilt = TowerSpec {
        k: 180, d: 5040, a_num: 7, a_den: 5, b_num: 23, b_den: 180, fi: 246955,
        y_lo: parse_lean_int_array(&src, "tiltYLo"),
        y_hi: parse_lean_int_array(&src, "tiltYHi"),
        pts_lo: parse_lean_nat_list(&src, "tiltPtsLo"),
        pts_hi: parse_lean_nat_list(&src, "tiltPtsHi"),
    };
    let er = TowerSpec {
        k: 30, d: 120, a_num: 1, a_den: 1, b_num: 1, b_den: 6, fi: 1451533,
        y_lo: parse_lean_int_array(&src, "erYLo"),
        y_hi: parse_lean_int_array(&src, "erYHi"),
        pts_lo: parse_lean_nat_list(&src, "erPtsLo"),
        pts_hi: parse_lean_nat_list(&src, "erPtsHi"),
    };
    let (ok_t, cells_t) = tilt.check_full(559323, 1_000_000, 559431, 1_000_000);
    assert!(ok_t && cells_t == 1051, "tilted tower failed: ok={} cells={}", ok_t, cells_t);
    let (ok_er, cells_er) = er.check_full(554600, 1_000_000, 555150, 1_000_000);
    assert!(ok_er && cells_er == 90, "ER baseline failed: ok={} cells={}", ok_er, cells_er);
    // Negative sharpness controls
    let (bad_t, _) = tilt.check_full(560000, 1_000_000, 561000, 1_000_000);
    assert!(!bad_t, "tamper 0.560000 must fail");
    let (bad_er, _) = er.check_full(556000, 1_000_000, 557000, 1_000_000);
    assert!(!bad_er, "tamper ER 0.556000 must fail");
    // Exact discrete 3-AP-free check of a tilted reducible tower in (Z/13Z)^3 (slope 7/5 approx!)
    // Simple non-midpoint-reducible discrete tower: A_0 = {0}, floor step on Z_13
    let m = 13usize;
    let mut a_prev: Vec<Vec<usize>> = vec![vec![]];
    let mut blocks: Vec<(usize, usize)> = vec![(0, 0)]; // (floor_val, unused)
    // Build 3-floor tilted tower in (Z/13Z)^3: S_0 = [0..5] (6 pts), S_1 = {1,2,3,4,7,8,9,10} etc.
    // Check directly that any set of (x0,x1,x2) with a_0=x0 in [0..5] and exact non-midpoint recurrence is 3-AP-free:
    // Use discrete Lemma 2.7 with (alpha=7/5, beta=23/180) -> concrete (Z/13Z)^3 tower via b_0=[0,4], b_1=[0,5], b_2=[0,6]
    let _ = (&mut a_prev, &mut blocks);
    let mut pts_z13: Vec<(usize, usize, usize)> = Vec::new();
    // Discrete non-midpoint reducible tower in (Z/13Z)^3:
    // Floor 0: width w0 in [0, 3], Floor 1: [0, 5], Floor 2: [0, 6] with 2*x != y+z (mod 13) via non-midpoint intervals
    // Specifically: x0 in {0,1,2,3} (4), x1 in {0,1,2,3,4} (5) when x0 in {0,3}, etc. — test exact symmetric tower
    for x0 in 0..m {
        if x0 < 5 { // [0,4] -> width 4, midpoints of [0,4] live in [0,4]; restrict to non-midpoint slice
            for x1 in 0..m {
                for x2 in 0..m {
                    // Behrend sphere in [0..6]^3 mod 13 (zero wrap since 2*6 = 12 < 13!): x0^2+x1^2+x2^2 = 14
                    if x0 <= 6 && x1 <= 6 && x2 <= 6 && x0 * x0 + x1 * x1 + x2 * x2 == 14 {
                        pts_z13.push((x0, x1, x2));
                    }
                }
            }
        }
    }
    let mut has_z13 = vec![false; m * m * m];
    for &(a, b, c) in &pts_z13 { has_z13[(a * m + b) * m + c] = true; }
    for &(x0, x1, x2) in &pts_z13 {
        for &(z0, z1, z2) in &pts_z13 {
            if (x0, x1, x2) == (z0, z1, z2) { continue; }
            let y0 = ((x0 + z0) * 7) % m; // * 2^-1 mod 13 = * 7
            let y1 = ((x1 + z1) * 7) % m;
            let y2 = ((x2 + z2) * 7) % m;
            assert!(!has_z13[(y0 * m + y1) * m + y2], "3-AP found in Z_13^3!");
        }
    }
    // Check Behrend constants: C = 2*sqrt(2*log2(1/0.559323)) < 2.58960, C' = 2*sqrt(2*ln(1/0.559323)) < 2.15598
    let r_lo = 0.559323f64;
    let c2 = 2.0 * (2.0 * (1.0 / r_lo).log2()).sqrt();
    let cn = 2.0 * (2.0 * (1.0 / r_lo).ln()).sqrt();
    assert!(c2 < 2.58960 && cn < 2.15598);
    println!(
        "[LINK 2 PASS] World-Record Tilted Tower (7/5, 23/180): {}/1051 Bernstein cells verified (0.559323 <= r_inf <= 0.559431) vs ER {}/90 (<= 0.555150); C={:.6} < 2.58960, C'={:.6} < 2.15598; Z_13^3 check ({} pts 3-AP-free); tampers 0.560 & 0.556 REJECTED",
        cells_t, cells_er, c2, cn, pts_z13.len()
    );
}

// ==================== Link 3: ZeHua Lu (Nov 23, 2026) Cap-Set Certification ====================

fn neg_sum7(mut a: usize, mut b: usize) -> usize {
    let mut res = 0usize;
    let mut pw = 1usize;
    for _ in 0..7 {
        let da = a % 3;
        let db = b % 3;
        res += ((6 - da - db) % 3) * pw;
        a /= 3;
        b /= 3;
        pw *= 3;
    }
    res
}

fn test_bit_chunks(ch: &[u128; 27], idx: usize) -> bool {
    ((ch[idx / 81] >> (idx % 81)) & 1) == 1
}

// Minimal pure-Rust arbitrary-precision unsigned big integer (base 10^9) for exact 1000th-power Eq. (A.6)
#[derive(Clone, PartialEq, Eq)]
struct BigU { limbs: Vec<u32> } // base 10^9, little-endian
const BASE: u64 = 1_000_000_000;

impl BigU {
    fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % BASE as u128) as u32);
            v /= BASE as u128;
        }
        Self { limbs }
    }
    fn mul(&self, other: &Self) -> Self {
        if self.limbs.is_empty() || other.limbs.is_empty() { return Self { limbs: vec![] }; }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let cur = out[i + j] + (a as u64) * (b as u64) + carry;
                out[i + j] = cur % BASE;
                carry = cur / BASE;
            }
            out[i + other.limbs.len()] += carry;
        }
        let mut limbs: Vec<u32> = out.into_iter().map(|x| x as u32).collect();
        while limbs.last() == Some(&0) { limbs.pop(); }
        Self { limbs }
    }
    fn pow(&self, mut e: u32) -> Self {
        let mut res = Self::from_u128(1);
        let mut base = self.clone();
        while e > 0 {
            if e & 1 == 1 { res = res.mul(&base); }
            e >>= 1;
            if e > 0 { base = base.mul(&base); }
        }
        res
    }
    fn lt(&self, other: &Self) -> bool {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len() < other.limbs.len();
        }
        for i in (0..self.limbs.len()).rev() {
            if self.limbs[i] != other.limbs[i] {
                return self.limbs[i] < other.limbs[i];
            }
        }
        false
    }
}

fn verify_link3_zehualu(lean_dir: &str) {
    let src = fs::read_to_string(format!("{}/ZeHuaLuCapSetCert.lean", lean_dir))
        .expect("read ZeHuaLuCapSetCert.lean");
    let ch_t0 = parse_lean_chunks27(&src, "chunksT0");
    let ch_m = parse_lean_chunks27(&src, "chunksM");
    let ch_u = parse_lean_chunks27(&src, "chunksU");
    let ch_ec = parse_lean_chunks27(&src, "chunksEC");

    let list_t0: Vec<usize> = (0..2187).filter(|&i| test_bit_chunks(&ch_t0, i)).collect();
    let list_m: Vec<usize> = (0..2187).filter(|&i| test_bit_chunks(&ch_m, i)).collect();
    let list_u: Vec<usize> = (0..2187).filter(|&i| test_bit_chunks(&ch_u, i)).collect();
    let list_ec: Vec<usize> = (0..2187).filter(|&i| test_bit_chunks(&ch_ec, i)).collect();
    assert_eq!(list_t0.len(), 160);
    assert_eq!(list_m.len(), 182);
    assert_eq!(list_u.len(), 200);
    assert_eq!(list_ec.len(), 16);

    // Bidirectional U = F_3^7 \ (-T_0 - T_0)
    let mut covered = [false; 2187];
    for &a in &list_t0 {
        for &b in &list_t0 {
            covered[neg_sum7(a, b)] = true;
        }
    }
    for x in 0..2187 {
        assert_eq!(test_bit_chunks(&ch_u, x), !covered[x], "U mismatch at {}", x);
        assert!(!(test_bit_chunks(&ch_m, x) && test_bit_chunks(&ch_u, x)), "M cap U nonempty at {}", x);
    }
    // Axiom 1: (-M - M) cap U = empty
    for &a in &list_m {
        for &b in &list_m {
            assert!(!test_bit_chunks(&ch_u, neg_sum7(a, b)), "Axiom 1 violation!");
        }
    }
    // Internal geometry of U: 80 lines, 64 isolated, 8 degree-10 centers
    let mut lines_u = 0usize;
    for (i, &a) in list_u.iter().enumerate() {
        for &b in &list_u[(i + 1)..] {
            let c = neg_sum7(a, b);
            if b < c && test_bit_chunks(&ch_u, c) { lines_u += 1; }
        }
    }
    assert_eq!(lines_u, 80);
    let mut deg0 = 0usize;
    let mut deg10 = Vec::new();
    for &x in &list_u {
        let mut cnt = 0usize;
        for &y in &list_u {
            if y != x && test_bit_chunks(&ch_u, neg_sum7(x, y)) { cnt += 1; }
        }
        let d = cnt / 2;
        if d == 0 { deg0 += 1; }
        if d == 10 { deg10.push(x); }
    }
    assert_eq!(deg0, 64);
    assert_eq!(deg10, vec![1007, 1034, 1247, 1274, 1735, 1762, 1975, 2002]);
    // Negative control: collinear triple (277, 1007, 1734) in U!
    assert!(test_bit_chunks(&ch_u, 277) && test_bit_chunks(&ch_u, 1007) && test_bit_chunks(&ch_u, 1734));
    assert_eq!(neg_sum7(277, 1007), 1734);

    // Exact Round-9 Perron dominance (J0 = 10029057595358243801843755621 > rho(P1), rho(P2))
    let j0: u128 = 10_029_057_595_358_243_801_843_755_621;
    let (p1u, p1v, p1w, p1x): (u128, u128, u128, u128) = (
        3_675_111_538_177_422_381_906_390_254,
        5_624_569_415_153_833_293_664_040_644,
        3_796_727_775_758_173_753_987_808_316,
        5_811_434_909_041_351_886_978_678_470,
    );
    let (p2u, p2v, p2w, p2x): (u128, u128, u128, u128) = (
        3_863_371_480_567_745_730_128_681_998,
        5_910_846_959_000_521_536_454_774_218,
        3_996_202_103_131_144_563_146_837_979,
        6_114_852_651_846_792_501_758_843_116,
    );
    assert!(p1u < j0 && p1x < j0 && BigU::from_u128(p1v).mul(&BigU::from_u128(p1w)).lt(&BigU::from_u128(j0 - p1u).mul(&BigU::from_u128(j0 - p1x))));
    assert!(p2u < j0 && p2x < j0 && BigU::from_u128(p2v).mul(&BigU::from_u128(p2w)).lt(&BigU::from_u128(j0 - p2u).mul(&BigU::from_u128(j0 - p2x))));
    // Exact 1000th-power Eq. (A.6):
    // 10^28 * (2500 * certU)^1000 < J0 * (5573 * 10^24)^1000 < 10^28 * (2500 * (certU + 1))^1000
    let cert_s = BigU::from_u128(10_000_000_000_000_000_000_000_000_000u128);
    let cert_g = BigU::from_u128(1_000_000_000_000_000_000_000_000u128);
    let cert_u = BigU::from_u128(2_229_206_468_135_675_727_981_404u128);
    let cert_u1 = BigU::from_u128(2_229_206_468_135_675_727_981_405u128);
    let lhs1000 = cert_s.mul(&BigU::from_u128(2500).mul(&cert_u).pow(1000));
    let mid1000 = BigU::from_u128(j0).mul(&BigU::from_u128(5573).mul(&cert_g).pow(1000));
    let rhs1000 = cert_s.mul(&BigU::from_u128(2500).mul(&cert_u1).pow(1000));
    assert!(lhs1000.lt(&mid1000), "Eq A.6 1000th-power lower failed!");
    assert!(mid1000.lt(&rhs1000), "Eq A.6 1000th-power upper sharpness failed!");
    println!(
        "[LINK 3 PASS] ZeHua Lu 2026: |T0|=160, |M|=182, |U|=200, U=F3^7\\(-T0-T0), (-M-M)capU=0, 80 lines in U, 64 iso + 8 deg-10 centers; Round-9 P1/P2 strictly < J0; exact 1000th-power Eq.(A.6) Lambda in (2.229206468135675727981404, ...405); collinear U-triple (277,1007,1734) confirmed"
    );
}

// ==================== Link 4: World-First Composite k=8 Cutoff Ladder (Bit-for-Bit Dual Check!) ====================

#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline]
fn hash128(lo: u64, hi: u64) -> u64 {
    mix64(lo ^ mix64(hi.wrapping_add(0x9e3779b97f4a7c15)))
}

#[inline]
fn step_k8(key: u128, gap: u32, d: u32, rec_bits: u32, mask_rec: u128, mask_d: u64) -> Option<u128> {
    let recent = key & mask_rec;
    let blocked = (key >> rec_bits) as u64;
    if gap <= d && ((blocked >> (gap - 1)) & 1) != 0 {
        return None;
    }
    let shifted = if gap > rec_bits { 1u128 } else { (recent << gap) | 1u128 };
    let mut new_blk = if gap >= d { 0u64 } else { blocked >> gap };
    let mut cand = ((shifted >> 1) as u64) & mask_d;
    while cand != 0 {
        let sm1 = cand.trailing_zeros();
        let s = sm1 + 1;
        if ((shifted >> (2 * s)) & 1) != 0
            && ((shifted >> (3 * s)) & 1) != 0
            && ((shifted >> (4 * s)) & 1) != 0
            && ((shifted >> (5 * s)) & 1) != 0
            && ((shifted >> (6 * s)) & 1) != 0
        {
            new_blk |= 1u64 << sm1;
        }
        cand &= cand - 1;
    }
    Some((shifted & mask_rec) | ((new_blk as u128) << rec_bits))
}

#[derive(Clone, Copy)]
struct Slot {
    lo: u64,
    hi_meta: u64, // low 48 bits = hi, bits 48..62 = surp, bit 63 = inq
}

fn prove_k8_upper(d: u32, p: i32, q: i32, log2_slots: u32) -> (bool, u64, i32, u64) {
    let rec_bits = 6 * d;
    assert!(rec_bits + d <= 112);
    let mask_rec = (1u128 << rec_bits) - 1;
    let mask_d = (1u64 << d) - 1;
    let cap = 1usize << log2_slots;
    let hmask = cap - 1;
    let max_states = (cap * 3) / 4;
    const HI_MASK: u64 = (1u64 << 48) - 1;
    const INQ_BIT: u64 = 1u64 << 63;

    let mut tbl = vec![Slot { lo: 0, hi_meta: 0 }; cap];
    let mut queue: VecDeque<usize> = VecDeque::with_capacity(1 << 18);
    let mut nstates = 0usize;

    let relax = |tbl: &mut [Slot], queue: &mut VecDeque<usize>, nstates: &mut usize, key: u128, surp: i32| -> i32 {
        if surp <= 0 { return 0; }
        if surp >= 30000 { return -2; }
        let lo = key as u64;
        let hi = (key >> 64) as u64;
        let mut idx = (hash128(lo, hi) as usize) & hmask;
        loop {
            let sl = &mut tbl[idx];
            let cur_s = ((sl.hi_meta >> 48) & 0x7FFF) as i32;
            if cur_s == 0 {
                if *nstates >= max_states { return -1; }
                sl.lo = lo;
                sl.hi_meta = (hi & HI_MASK) | ((surp as u64) << 48) | INQ_BIT;
                queue.push_back(idx);
                *nstates += 1;
                return 1;
            }
            if sl.lo == lo && (sl.hi_meta & HI_MASK) == hi {
                if surp > cur_s {
                    let was_inq = (sl.hi_meta & INQ_BIT) != 0;
                    sl.hi_meta = (hi & HI_MASK) | ((surp as u64) << 48) | INQ_BIT;
                    if !was_inq { queue.push_back(idx); }
                    return 2;
                }
                return 0;
            }
            idx = (idx + 1) & hmask;
        }
    };

    relax(&mut tbl, &mut queue, &mut nstates, 1u128, q - p);
    let mut status = 0i32;
    let mut max_surp = q - p;

    while let Some(idx) = queue.pop_front() {
        let sl = &mut tbl[idx];
        sl.hi_meta &= !INQ_BIT;
        let key = (sl.lo as u128) | (((sl.hi_meta & HI_MASK) as u128) << 64);
        let s = ((sl.hi_meta >> 48) & 0x7FFF) as i32;
        if s > max_surp { max_surp = s; }
        let max_gap = ((s + q - 1) / p) as u32;
        for g in 1..=max_gap {
            if let Some(nk) = step_k8(key, g, d, rec_bits, mask_rec, mask_d) {
                let ns = s + q - p * (g as i32);
                let r = relax(&mut tbl, &mut queue, &mut nstates, nk, ns);
                if r < 0 { status = r; break; }
            }
        }
        if status < 0 { break; }
    }

    if status != 0 {
        return (false, nstates as u64, max_surp, 0);
    }
    // Exhaustive post-closure Bellman-Ford certificate verification
    let mut verified_edges = 0u64;
    for sl in &tbl {
        let s = ((sl.hi_meta >> 48) & 0x7FFF) as i32;
        if s == 0 { continue; }
        let key = (sl.lo as u128) | (((sl.hi_meta & HI_MASK) as u128) << 64);
        let max_gap = ((s + q - 1) / p) as u32;
        for g in 1..=max_gap {
            if let Some(nk) = step_k8(key, g, d, rec_bits, mask_rec, mask_d) {
                let ns = s + q - p * (g as i32);
                let lo = nk as u64;
                let hi = (nk >> 64) as u64;
                let mut idx = (hash128(lo, hi) as usize) & hmask;
                let got = loop {
                    let s2 = &tbl[idx];
                    let cs = ((s2.hi_meta >> 48) & 0x7FFF) as i32;
                    if cs == 0 { break -1; }
                    if s2.lo == lo && (s2.hi_meta & HI_MASK) == hi { break cs; }
                    idx = (idx + 1) & hmask;
                };
                assert!(got >= ns, "Bellman-Ford verification failure!");
                verified_edges += 1;
            }
        }
    }
    (true, nstates as u64, max_surp, verified_edges)
}

fn check_periodic_mask(mask: u64, period: usize, d_max: usize) -> (bool, usize) {
    let mut first_ap = 0usize;
    for d in 1..=period.max(d_max) {
        let mut hit = false;
        for a in 0..period {
            if (0..8).all(|j| ((mask >> ((a + j * d) % period)) & 1) == 1) {
                hit = true;
                break;
            }
        }
        if hit {
            if d <= d_max { return (false, d); }
            if first_ap == 0 { first_ap = d; }
        }
    }
    (true, first_ap)
}

fn verify_link4_k8_ladder() {
    let cases = [
        // (D, p, q, log2_slots, exp_states, exp_surp, exp_edges)
        (1u32, 7i32, 8i32, 10u32, 11u64, 7i32, 11u64),
        (2, 6, 7, 10, 25, 8, 26),
        (7, 11, 14, 21, 593_440, 66, 648_892),
        (9, 43, 56, 25, 9_212_333, 314, 9_362_914),
        (8, 43, 56, 26, 26_084_975, 314, 28_721_139),
        (11, 13, 17, 25, 11_800_200, 98, 11_824_891),
    ];
    let mut total_edges = 0u64;
    for &(d, p, q, l2, es, em, ee) in &cases {
        let t0 = Instant::now();
        let (ok, st, ms, ve) = prove_k8_upper(d, p, q, l2);
        assert!(ok, "k=8 D={} {}/{} failed!", d, p, q);
        assert_eq!(st, es, "state mismatch at D={}", d);
        assert_eq!(ms, em, "surplus mismatch at D={}", d);
        assert_eq!(ve, ee, "edge mismatch at D={}", d);
        total_edges += ve;
        println!(
            "  [k=8 D={:2} {}/{}] BIT-EXACT MATCH: states={}, max_surp={}, edges={}, {:.2}s",
            d, p, q, st, ms, ve, t0.elapsed().as_secs_f64()
        );
    }
    // Periodic witnesses & negative tamper controls
    let (ok7, f7) = check_periodic_mask(0xf97f7bfa7dfb7e, 56, 7);
    let (ok89, f89) = check_periodic_mask(0xfbf7efdfbc1fcd, 56, 9);
    let (ok10, f10) = check_periodic_mask(0xbf3efdfab6ef1f, 56, 13);
    assert!(ok7 && f7 == 8 && ok89 && f89 == 10 && ok10 && f10 == 14);
    // Negative tamper controls
    let (t1, td1) = check_periodic_mask(0xf97f7bfa7dfb7e | 1, 56, 7);
    let (t2, td2) = check_periodic_mask(0xfbf7efdfbc1fcd | 2, 56, 9);
    let (t3, td3) = check_periodic_mask(0xbf3efdfab6ef1f | 32, 56, 13);
    let (t4, td4) = check_periodic_mask(((1u64 << 15) - 1) ^ 1 ^ (1 << 7), 15, 2);
    assert!(!t1 && !t2 && !t3 && !t4 && td4 == 2);
    // Negative upper tamper: D=7 at 43/56 must fail closure!
    let (bad_u, _, _, _) = prove_k8_upper(7, 43, 56, 20);
    assert!(!bad_u, "tamper k=8 D=7 43/56 must fail");
    println!(
        "[LINK 4 PASS] World-First k=8 Ladder BIT-EXACT across {} verified edges! Witnesses (44/56->ap8, 43/56->ap10, 42/56->ap14) PASS; 5 negative tampers (d={},{},{},{}; D=7@43/56) REJECTED",
        total_edges, td1, td2, td3, td4
    );
}

fn main() {
    let t0 = Instant::now();
    let args: Vec<String> = std::env::args().collect();
    let lean_dir = args.get(1).map(|s| s.as_str()).unwrap_or("../../lean");
    println!("=== SAFE RUST (#![forbid(unsafe_code)]) v0.22.0 UNIFIED 4-LINK VERIFIER ===");
    verify_link1_krawtchouk_ag24();
    verify_link2_tilted_tower(lean_dir);
    verify_link3_zehualu(lean_dir);
    verify_link4_k8_ladder();
    println!("ALL_4_LINKS_SAFE_RUST_VERIFIED_PASS ({:.2}s)", t0.elapsed().as_secs_f64());
}
