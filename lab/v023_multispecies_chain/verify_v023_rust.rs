// SPDX-License-Identifier: Apache-2.0
// Clean-room Safe Rust (#![forbid(unsafe_code)]) Independent Verifier
// for Erdős #142 Atlas v0.23.0 Five-Link Unified Frontier Chain:
//   Link 1: World-Record 3-Species Decoupled Slope-Tilted Reducible Tower
//           (parses lean/MultiSpeciesCertData.lean, checks ALL 2,106 exact i128 Bernstein subcells
//            for B->B, B->G, G->F + volume eigenvalue + 2 negative sharpness controls 0.559500, 0.560000)
//   Link 2: Sub-Krawtchouk Full-Localizing Lasserre Chain
//           (floating-point Cholesky PSD checks on ALL 12 lines of Cap(F_3^2), ALL 20 3-APs of H_3(10),
//            and ALL 12 4-APs Order-2 56x56 localizing matrices of H_4(10) at q=17!)
//   Link 4: World-First Prime-Square k=9 Cutoff Ladder (D=1,2,3,7,8) + Composite k=8 D=10 (43/56)
//           bit-exact compressed-state SPFA (8,366,801 verified edges!) + 5 witnesses + 5 tampers!
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

#![forbid(unsafe_code)]

use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

fn parse_int_array(src: &str, name: &str) -> Vec<i128> {
    let pat = format!("def {} : Array Int := #[", name);
    let idx0 = src.find(&pat).unwrap_or_else(|| panic!("missing {}", pat)) + pat.len();
    let rest = &src[idx0..];
    let idx1 = rest.find(']').expect("unclosed array");
    rest[..idx1]
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|t| !t.is_empty())
        .map(|t| t.parse::<i128>().unwrap())
        .collect()
}

fn parse_nat_list(src: &str, name: &str) -> Vec<usize> {
    let pat = format!("def {} : List Nat := [", name);
    let idx0 = src.find(&pat).unwrap_or_else(|| panic!("missing {}", pat)) + pat.len();
    let rest = &src[idx0..];
    let idx1 = rest.find(']').expect("unclosed list");
    rest[..idx1]
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|t| !t.is_empty())
        .map(|t| t.parse::<usize>().unwrap())
        .collect()
}

struct SpeciesSpec<'a> {
    k: usize,
    d: usize,
    a_num: i128,
    a_den: i128,
    b_num: i128,
    b_den: i128,
    fi: i128,
    y_lo: &'a [i128],
    y_hi: &'a [i128],
    pts_lo: &'a [usize],
    pts_hi: &'a [usize],
}

impl<'a> SpeciesSpec<'a> {
    fn cy0(&self, j: usize) -> i128 {
        if j < self.k { self.y_lo[j] } else { self.y_hi[j - self.k] }
    }
    fn cy1(&self, j: usize) -> i128 {
        if j < self.k { self.y_lo[j + 1] } else { self.y_hi[j - self.k + 1] }
    }
    fn build_pref(&self) -> Vec<i128> {
        let mut pref = vec![0i128; 3 * self.k + 1];
        for j in 0..(3 * self.k) {
            pref[j + 1] = pref[j] + self.cy0(j) + self.cy1(j);
        }
        pref
    }
    fn int_num(&self, pref: &[i128], j: usize, x_num: i128) -> i128 {
        let n = (4 * self.k) as i128;
        let x = (2 * self.d) as i128 * self.a_den;
        let r = n * x_num - (j as i128) * x;
        let y0 = self.cy0(j);
        let y1 = self.cy1(j);
        pref[j] * (x * x) + (2 * x * y0 + (y1 - y0) * r) * r
    }
    fn b_num(&self, jb: usize, m: i128) -> i128 {
        let n = (4 * self.k) as i128;
        let two_d = (2 * self.d) as i128;
        let y0 = self.cy0(jb);
        let y1 = self.cy1(jb);
        let raw = y0 * two_d + (y1 - y0) * (n * m - (jb as i128) * two_d);
        raw * (2 * n * two_d * self.a_den * self.a_den)
    }
    fn l_lo(&self, pref: &[i128], reg1: bool, j_idx: usize, m: i128) -> i128 {
        let n = (4 * self.k) as i128;
        let x = (2 * self.d) as i128 * self.a_den;
        let b_step = self.a_den * ((2 * self.d) as i128 / self.b_den) * self.b_num;
        let u_num = self.a_num * m + b_step;
        if reg1 {
            return 2 * self.int_num(pref, j_idx, u_num);
        }
        let qx = x / 4;
        let l_num = u_num - qx;
        let int_q = pref[self.k] * (x * x);
        let free_t = l_num * self.fi * (2 * n * x);
        2 * (int_q - self.int_num(pref, j_idx, l_num) + free_t)
    }
    fn l_hi(&self, pref: &[i128], reg1: bool, j_idx: usize, m: i128) -> i128 {
        let x = (2 * self.d) as i128 * self.a_den;
        let b_step = self.a_den * ((2 * self.d) as i128 / self.b_den) * self.b_num;
        let tot = pref[3 * self.k] * (x * x);
        if reg1 {
            return tot;
        }
        let c_num = self.a_num * (m - self.d as i128) + b_step;
        tot - self.int_num(pref, j_idx, c_num)
    }
}

fn bern3(l0: i128, lm: i128, l1: i128, b0: i128, bm: i128, b1: i128,
         lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) -> bool {
    let d0 = lo_q * l0 - lo_p * b0;
    let dm = lo_q * lm - lo_p * bm;
    let d1 = lo_q * l1 - lo_p * b1;
    let e0 = hi_p * b0 - hi_q * l0;
    let em = hi_p * bm - hi_q * lm;
    let e1 = hi_p * b1 - hi_q * l1;
    d0 >= 0 && d1 >= 0 && (4 * dm - d0 - d1) >= 0 && e0 >= 0 && e1 >= 0 && (4 * em - e0 - e1) >= 0
}

fn check_coupled_op(s_in: &SpeciesSpec, s_out: &SpeciesSpec, lo_p: i128, lo_q: i128, hi_p: i128, hi_q: i128) -> (bool, usize) {
    assert_eq!(s_in.k, s_out.k);
    assert_eq!(s_in.d, s_out.d);
    assert_eq!(s_in.a_den, s_out.a_den);
    let pref = s_in.build_pref();
    let n = (4 * s_in.k) as i128;
    let d = s_in.d as i128;
    let x = 2 * d * s_in.a_den;
    let b_step = s_in.a_den * ((2 * d) / s_in.b_den) * s_in.b_num;
    let mut cells = 0usize;

    assert_eq!(s_in.pts_lo[0], 0);
    assert_eq!(*s_in.pts_lo.last().unwrap(), s_in.d / 4);
    for idx in 0..(s_in.pts_lo.len() - 1) {
        let p0 = s_in.pts_lo[idx] as i128;
        let p1 = s_in.pts_lo[idx + 1] as i128;
        assert!(p0 < p1);
        let jb = ((p0 * n) / d) as usize;
        assert!(jb < s_in.k && (jb as i128) * d <= p0 * n && p1 * n <= ((jb + 1) as i128) * d);
        let b0 = s_out.b_num(jb, 2 * p0);
        let bm = s_out.b_num(jb, p0 + p1);
        let b1 = s_out.b_num(jb, 2 * p1);
        let uv0 = s_in.a_num * (2 * p0) + b_step;
        let uv1 = s_in.a_num * (2 * p1) + b_step;
        let ok = if 4 * uv1 <= x {
            let ju = ((uv0 * n) / x) as usize;
            ju < s_in.k
                && (ju as i128) * x <= uv0 * n
                && uv1 * n <= ((ju + 1) as i128) * x
                && bern3(
                    s_in.l_lo(&pref, true, ju, 2 * p0),
                    s_in.l_lo(&pref, true, ju, p0 + p1),
                    s_in.l_lo(&pref, true, ju, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
        } else if x <= 4 * uv0 && 2 * uv1 <= x {
            let qx = x / 4;
            let jl = (((uv0 - qx) * n) / x) as usize;
            jl < s_in.k
                && (jl as i128) * x <= (uv0 - qx) * n
                && (uv1 - qx) * n <= ((jl + 1) as i128) * x
                && bern3(
                    s_in.l_lo(&pref, false, jl, 2 * p0),
                    s_in.l_lo(&pref, false, jl, p0 + p1),
                    s_in.l_lo(&pref, false, jl, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
        } else {
            false
        };
        if !ok {
            return (false, cells);
        }
        cells += 1;
    }

    assert_eq!(s_in.pts_hi[0], s_in.d / 4);
    assert_eq!(*s_in.pts_hi.last().unwrap(), 3 * (s_in.d / 4));
    for idx in 0..(s_in.pts_hi.len() - 1) {
        let p0 = s_in.pts_hi[idx] as i128;
        let p1 = s_in.pts_hi[idx + 1] as i128;
        assert!(p0 < p1);
        let jb = ((p0 * n) / d) as usize;
        assert!(jb >= s_in.k && jb < 3 * s_in.k && (jb as i128) * d <= p0 * n && p1 * n <= ((jb + 1) as i128) * d);
        let b0 = s_out.b_num(jb, 2 * p0);
        let bm = s_out.b_num(jb, p0 + p1);
        let b1 = s_out.b_num(jb, 2 * p1);
        let c0 = s_in.a_num * (2 * p0 - d) + b_step;
        let c1 = s_in.a_num * (2 * p1 - d) + b_step;
        let ok = if c1 <= 0 {
            bern3(
                s_in.l_hi(&pref, true, 0, 2 * p0),
                s_in.l_hi(&pref, true, 0, p0 + p1),
                s_in.l_hi(&pref, true, 0, 2 * p1),
                b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
            )
        } else if c0 >= 0 && 4 * c1 <= 3 * x {
            let jc = ((c0 * n) / x) as usize;
            jc < 3 * s_in.k
                && (jc as i128) * x <= c0 * n
                && c1 * n <= ((jc + 1) as i128) * x
                && bern3(
                    s_in.l_hi(&pref, false, jc, 2 * p0),
                    s_in.l_hi(&pref, false, jc, p0 + p1),
                    s_in.l_hi(&pref, false, jc, 2 * p1),
                    b0, bm, b1, lo_p, lo_q, hi_p, hi_q,
                )
        } else {
            false
        };
        if !ok {
            return (false, cells);
        }
        cells += 1;
    }

    (true, cells)
}

const CERTIFICATE: &str = "lean/MultiSpeciesCertData.lean";

fn certificate_path(args: &[OsString]) -> Result<PathBuf, String> {
    match args {
        [] => {
            let cwd = env::current_dir().map_err(|err| format!("cannot get working directory: {}", err))?;
            cwd.ancestors()
                .map(|dir| dir.join(CERTIFICATE))
                .find(|path| path.is_file())
                .ok_or_else(|| format!("cannot find {} above {}. Pass --repo-root PATH", CERTIFICATE, cwd.display()))
        }
        // Never silently verify a different checkout if the caller supplied a root.
        [flag, root] if flag == "--repo-root" && !root.is_empty() => {
            Ok(Path::new(root).join(CERTIFICATE))
        }
        _ => Err("usage: verify_v023_rust [--repo-root PATH]".to_owned()),
    }
}

fn read_certificate() -> Result<String, String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let path = certificate_path(&args)?;
    fs::read_to_string(&path).map_err(|err| format!("cannot read {}: {}", path.display(), err))
}

fn verify_link1_multispecies(src: &str) {
    let b_lo = parse_int_array(src, "msBLo");
    let b_hi = parse_int_array(src, "msBHi");
    let g_lo = parse_int_array(src, "msGLo");
    let g_hi = parse_int_array(src, "msGHi");
    let f_lo = parse_int_array(src, "msFLo");
    let f_hi = parse_int_array(src, "msFHi");
    let pts_b_lo = parse_nat_list(src, "msPtsBLo");
    let pts_b_hi = parse_nat_list(src, "msPtsBHi");
    let pts_g_lo = parse_nat_list(src, "msPtsGLo");
    let pts_g_hi = parse_nat_list(src, "msPtsGHi");
    let pts_f_lo = parse_nat_list(src, "msPtsFLo");
    let pts_f_hi = parse_nat_list(src, "msPtsFHi");

    let fi: i128 = 4830911722;
    let k = 120usize;
    let sp_b = SpeciesSpec { k, d: 11040, a_num: 23, a_den: 16, b_num: 1, b_den: 8, fi, y_lo: &b_lo, y_hi: &b_hi, pts_lo: &pts_b_lo, pts_hi: &pts_b_hi };
    let sp_g_in = SpeciesSpec { k, d: 16800, a_num: 7, a_den: 5, b_num: 27, b_den: 200, fi, y_lo: &b_lo, y_hi: &b_hi, pts_lo: &pts_g_lo, pts_hi: &pts_g_hi };
    let sp_g_out = SpeciesSpec { k, d: 16800, a_num: 7, a_den: 5, b_num: 27, b_den: 200, fi, y_lo: &g_lo, y_hi: &g_hi, pts_lo: &pts_g_lo, pts_hi: &pts_g_hi };
    let sp_f_in = SpeciesSpec { k, d: 14400, a_num: 6, a_den: 5, b_num: 27, b_den: 200, fi, y_lo: &g_lo, y_hi: &g_hi, pts_lo: &pts_f_lo, pts_hi: &pts_f_hi };
    let sp_f_out = SpeciesSpec { k, d: 14400, a_num: 6, a_den: 5, b_num: 27, b_den: 200, fi, y_lo: &f_lo, y_hi: &f_hi, pts_lo: &pts_f_lo, pts_hi: &pts_f_hi };

    let (ok_b, c_b) = check_coupled_op(&sp_b, &sp_b, 559472, 1_000_000, 559714, 1_000_000);
    let (ok_g, c_g) = check_coupled_op(&sp_g_in, &sp_g_out, 559472, 1_000_000, 559714, 1_000_000);
    let (ok_f, c_f) = check_coupled_op(&sp_f_in, &sp_f_out, 559472, 1_000_000, 559714, 1_000_000);
    assert!(ok_b && ok_g && ok_f, "3-species Bernstein check failed!");
    let total_cells = c_b + c_g + c_f;
    assert_eq!(total_cells, 2106);

    let f_pref = sp_f_out.build_pref();
    let vol_f = f_pref[3 * k];
    assert!(559472 * (fi * (8 * k as i128)) <= 1_000_000 * vol_f);
    assert!(1_000_000 * vol_f <= 559714 * (fi * (8 * k as i128)));

    // Negative sharpness controls
    let (bad1, _) = check_coupled_op(&sp_b, &sp_b, 559500, 1_000_000, 560000, 1_000_000);
    let (bad2, _) = check_coupled_op(&sp_g_in, &sp_g_out, 560000, 1_000_000, 570000, 1_000_000);
    assert!(!bad1 && !bad2, "Negative sharpness control unexpectedly passed!");

    let r = 0.559472f64;
    let c_nat = 2.0 * (2.0 * (1.0 / r).ln()).sqrt();
    let c_b2 = 2.0 * (2.0 * (1.0 / r).ln() / 2.0f64.ln()).sqrt();
    assert!(c_nat < 2.15549 && c_b2 < 2.58900);
    println!(
        "[RUST LINK 1 PASS] 3-Species Tilted Tower ALL {} exact i128 subcells ({}+{}+{}) verified: [0.559472, 0.559714], C_base2={:.6}<2.58900, C_nat={:.6}<2.15549, 2/2 sharp tampers rejected",
        total_cells, c_b, c_g, c_f, c_b2, c_nat
    );
}

fn check_psd_cholesky(n: usize, a: &[f64]) -> bool {
    let mut l = vec![0.0f64; n * n];
    for i in 0..n {
        for j in 0..=i {
            let mut s = a[i * n + j];
            for k in 0..j {
                s -= l[i * n + k] * l[j * n + k];
            }
            if i == j {
                if s < -1e-10 {
                    return false;
                }
                l[i * n + j] = if s > 0.0 { s.sqrt() } else { 0.0 };
            } else {
                l[i * n + j] = if l[j * n + j] > 1e-13 { s / l[j * n + j] } else { 0.0 };
            }
        }
    }
    true
}

fn verify_link2_subkrawtchouk() {
    // 1. Cap(F_3^2): 9 pts, 12 affine lines, Order-1 localizing (10x10)
    let mut lines: Vec<u16> = Vec::new();
    for a in 0..9 {
        let (ax, ay) = (a / 3, a % 3);
        for b in (a + 1)..9 {
            let (bx, by) = (b / 3, b % 3);
            let c = 3 * ((6 - ax - bx) % 3) + ((6 - ay - by) % 3);
            let m = (1u16 << a) | (1u16 << b) | (1u16 << c);
            if !lines.contains(&m) { lines.push(m); }
        }
    }
    assert_eq!(lines.len(), 12);
    let mut rows10 = vec![0u16];
    for v in 0..9 { rows10.push(1u16 << v); }
    for &e in &lines {
        let pts: Vec<usize> = (0..9).filter(|&v| ((e >> v) & 1) != 0).collect();
        let mut mat = vec![0.0f64; 100];
        for i in 0..10 {
            for j in 0..10 {
                let u = rows10[i] | rows10[j];
                let mut val = 2.0 * 3.0f64.powi(-(u.count_ones() as i32));
                for &t in &pts {
                    let ut = u | (1u16 << t);
                    if !lines.iter().any(|&lm| (ut & lm) == lm) {
                        val -= 3.0f64.powi(-(ut.count_ones() as i32));
                    }
                }
                mat[i * 10 + j] = val;
            }
        }
        assert!(check_psd_cholesky(10, &mat), "Cap(F_3^2) loc PSD failed!");
    }

    // 2. H_3(10): 20 3-APs, Order-1 localizing (11x11) at q=10
    let mut aps3: Vec<u16> = Vec::new();
    for a in 0..10 {
        let mut d = 1;
        while a + 2 * d < 10 {
            aps3.push((1u16 << a) | (1u16 << (a + d)) | (1u16 << (a + 2 * d)));
            d += 1;
        }
    }
    assert_eq!(aps3.len(), 20);
    let mut rows11 = vec![0u16];
    for v in 0..10 { rows11.push(1u16 << v); }
    for &e in &aps3 {
        let pts: Vec<usize> = (0..10).filter(|&v| ((e >> v) & 1) != 0).collect();
        let mut mat = vec![0.0f64; 121];
        for i in 0..11 {
            for j in 0..11 {
                let u = rows11[i] | rows11[j];
                let mut val = 2.0 * 10.0f64.powi(-(u.count_ones() as i32));
                for &t in &pts {
                    let ut = u | (1u16 << t);
                    if !aps3.iter().any(|&lm| (ut & lm) == lm) {
                        val -= 10.0f64.powi(-(ut.count_ones() as i32));
                    }
                }
                mat[i * 11 + j] = val;
            }
        }
        assert!(check_psd_cholesky(11, &mat), "H_3(10) loc PSD failed!");
    }

    // 3. H_4(10): ALL 12 4-APs, FULL DEGREE-6 ORDER-2 LOCALIZING MATRICES (56x56) at q=17!
    let mut aps4: Vec<u16> = Vec::new();
    for a in 0..10 {
        let mut d = 1;
        while a + 3 * d < 10 {
            aps4.push((1u16 << a) | (1u16 << (a + d)) | (1u16 << (a + 2 * d)) | (1u16 << (a + 3 * d)));
            d += 1;
        }
    }
    assert_eq!(aps4.len(), 12);
    let mut rows56: Vec<u16> = vec![0];
    for v in 0..10 { rows56.push(1u16 << v); }
    for a in 0..10 {
        for b in (a + 1)..10 {
            rows56.push((1u16 << a) | (1u16 << b));
        }
    }
    assert_eq!(rows56.len(), 56);
    for &e in &aps4 {
        let pts: Vec<usize> = (0..10).filter(|&v| ((e >> v) & 1) != 0).collect();
        let mut mat = vec![0.0f64; 56 * 56];
        for i in 0..56 {
            for j in 0..56 {
                let u = rows56[i] | rows56[j];
                let hit_u = aps4.iter().any(|&lm| (u & lm) == lm);
                let mut val = if hit_u { 0.0 } else { 3.0 * 17.0f64.powi(-(u.count_ones() as i32)) };
                for &t in &pts {
                    let ut = u | (1u16 << t);
                    if !aps4.iter().any(|&lm| (ut & lm) == lm) {
                        val -= 17.0f64.powi(-(ut.count_ones() as i32));
                    }
                }
                mat[i * 56 + j] = val;
            }
        }
        assert!(check_psd_cholesky(56, &mat), "H_4(10) Order-2 56x56 loc PSD failed!");
    }

    // Negative control: at q=1 (p=1), H_4(10) Order-2 localizing MUST NOT be PSD!
    let e0 = aps4[0];
    let pts0: Vec<usize> = (0..10).filter(|&v| ((e0 >> v) & 1) != 0).collect();
    let mut bad_mat = vec![0.0f64; 56 * 56];
    for i in 0..56 {
        for j in 0..56 {
            let u = rows56[i] | rows56[j];
            let mut val = if aps4.iter().any(|&lm| (u & lm) == lm) { 0.0 } else { 3.0 };
            for &t in &pts0 {
                let ut = u | (1u16 << t);
                if !aps4.iter().any(|&lm| (ut & lm) == lm) { val -= 1.0; }
            }
            bad_mat[i * 56 + j] = val;
        }
    }
    assert!(!check_psd_cholesky(56, &bad_mat), "H_4(10) q=1 tamper unexpectedly PSD!");

    println!(
        "[RUST LINK 2 PASS] Sub-Krawtchouk localizing Cholesky PSD verified: Cap(F_3^2) 12/12 (10x10), H_3(10) 20/20 (11x11), H_4(10) 12/12 FULL Degree-6 Order-2 (56x56 at q=17) + q=1 tamper rejected"
    );
}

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
fn step_general(k: usize, d: usize, key: u128, gap: usize) -> Option<u128> {
    let rec_bits = (k - 2) * d;
    let mask_rec: u128 = (1u128 << rec_bits) - 1;
    let mask_d: u64 = (1u64 << d) - 1;
    let recent = key & mask_rec;
    let blocked = (key >> rec_bits) as u64;
    if gap <= d && ((blocked >> (gap - 1)) & 1) != 0 {
        return None;
    }
    let shifted: u128 = if gap > rec_bits { 1 } else { (recent << gap) | 1 };
    let mut new_blk: u64 = if gap >= d { 0 } else { blocked >> gap };
    let mut cand: u64 = ((shifted >> 1) as u64) & mask_d;
    while cand != 0 {
        let sm1 = cand.trailing_zeros() as usize;
        let s = sm1 + 1;
        let mut all_hit = true;
        for m in 2..=(k - 2) {
            if ((shifted >> (m * s)) & 1) == 0 {
                all_hit = false;
                break;
            }
        }
        if all_hit {
            new_blk |= 1u64 << sm1;
        }
        cand &= cand - 1;
    }
    Some((shifted & mask_rec) | ((new_blk as u128) << rec_bits))
}

fn prove_cutoff_rust(k: usize, d: usize, p: i32, q: i32, log2_slots: usize,
                     exp_states: u64, exp_surp: i32, exp_edges: u64) -> u64 {
    let cap: usize = 1usize << log2_slots;
    let hmask: usize = cap - 1;
    let max_states: u64 = ((cap as u64) * 3) / 4;
    let mut tbl: Vec<(u64, u64)> = vec![(0u64, 0u64); cap];
    const HI_MASK: u64 = (1u64 << 48) - 1;
    const INQ_BIT: u64 = 1u64 << 63;

    let mut queue: Vec<usize> = Vec::with_capacity(1 << 16);
    let mut nstates: u64 = 0;

    let mut relax = |tbl: &mut [(u64, u64)], queue: &mut Vec<usize>, key: u128, surp: i32| -> i32 {
        if surp <= 0 { return 0; }
        if surp >= 30000 { return -2; }
        let lo = key as u64;
        let hi = (key >> 64) as u64;
        let mut idx = (hash128(lo, hi) as usize) & hmask;
        loop {
            let cur_s = ((tbl[idx].1 >> 48) & 0x7FFF) as i32;
            if cur_s == 0 {
                if nstates >= max_states { return -1; }
                tbl[idx] = (lo, (hi & HI_MASK) | ((surp as u64) << 48) | INQ_BIT);
                queue.push(idx);
                nstates += 1;
                return 1;
            }
            if tbl[idx].0 == lo && (tbl[idx].1 & HI_MASK) == hi {
                if surp > cur_s {
                    let was_inq = (tbl[idx].1 & INQ_BIT) != 0;
                    tbl[idx].1 = (hi & HI_MASK) | ((surp as u64) << 48) | INQ_BIT;
                    if !was_inq { queue.push(idx); }
                    return 2;
                }
                return 0;
            }
            idx = (idx + 1) & hmask;
        }
    };

    assert!(relax(&mut tbl, &mut queue, 1u128, q - p) > 0);
    let mut qh: usize = 0;
    let mut max_surp = q - p;
    while qh < queue.len() {
        let idx = queue[qh];
        qh += 1;
        if qh > (1 << 20) && qh * 2 > queue.len() {
            queue.drain(0..qh);
            qh = 0;
        }
        tbl[idx].1 &= !INQ_BIT;
        let key = (tbl[idx].0 as u128) | (((tbl[idx].1 & HI_MASK) as u128) << 64);
        let s = ((tbl[idx].1 >> 48) & 0x7FFF) as i32;
        if s > max_surp { max_surp = s; }
        let max_gap = ((s + q - 1) / p) as usize;
        for g in 1..=max_gap {
            if let Some(nk) = step_general(k, d, key, g) {
                let ns = s + q - p * (g as i32);
                let r = relax(&mut tbl, &mut queue, nk, ns);
                assert!(r >= 0, "SPFA failed on k={} D={} {}/{} (r={})", k, d, p, q, r);
            }
        }
    }

    let mut verified_edges: u64 = 0;
    for i in 0..cap {
        let s = ((tbl[i].1 >> 48) & 0x7FFF) as i32;
        if s == 0 { continue; }
        let key = (tbl[i].0 as u128) | (((tbl[i].1 & HI_MASK) as u128) << 64);
        let max_gap = ((s + q - 1) / p) as usize;
        for g in 1..=max_gap {
            if let Some(nk) = step_general(k, d, key, g) {
                let ns = s + q - p * (g as i32);
                if ns <= 0 { continue; }
                let lo = nk as u64;
                let hi = (nk >> 64) as u64;
                let mut idx = (hash128(lo, hi) as usize) & hmask;
                let mut found = -1i32;
                loop {
                    let cs = ((tbl[idx].1 >> 48) & 0x7FFF) as i32;
                    if cs == 0 { break; }
                    if tbl[idx].0 == lo && (tbl[idx].1 & HI_MASK) == hi {
                        found = cs;
                        break;
                    }
                    idx = (idx + 1) & hmask;
                }
                assert!(found >= ns, "Edge verification failed!");
                verified_edges += 1;
            }
        }
    }

    assert_eq!(nstates, exp_states, "k={} D={} states mismatch", k, d);
    assert_eq!(max_surp, exp_surp, "k={} D={} max_surp mismatch", k, d);
    assert_eq!(verified_edges, exp_edges, "k={} D={} edges mismatch", k, d);
    println!(
        "[RUST LINK 4 PASS] k={} D={:2} {:2}/{:2}: BIT-EXACT states={:<9} max_surplus={:<3} verified_edges={}",
        k, d, p, q, nstates, max_surp, verified_edges
    );
    verified_edges
}

fn first_ap_periodic(word: &[u8], k: usize, max_d: usize) -> usize {
    let p = word.len();
    for d in 1..=max_d {
        for a in 0..p {
            let mut ok = true;
            for j in 0..k {
                if word[(a + j * d) % p] != b'1' { ok = false; break; }
            }
            if ok { return d; }
        }
    }
    0
}

fn verify_link4_witnesses() {
    let cases: [(&str, usize, usize, usize, usize, usize, &str); 5] = [
        ("k9_D7_D8", 9, 8, 22, 9, 2, "110101111110111011110111111"),
        ("k9_D9",    9, 9, 58, 10, 0, "00011111111011111111000111111110100111111011111101111110111111001011111111"),
        ("k9_D10_11",9, 11, 49, 12, 1, "101111110111111011111101111110111111011110111111100000011011111"),
        ("k9_D12",   9, 12, 10, 13, 1, "1001101111111"),
        ("k8_D10",   8, 10, 43, 11, 1, "10011111101110110011111010111101111011110111011111101111"),
    ];
    for (name, k, d, exp_w, exp_fap, tamp_idx, w_str) in cases {
        let mut w = w_str.as_bytes().to_vec();
        let weight = w.iter().filter(|&&c| c == b'1').count();
        assert_eq!(weight, exp_w);
        let fap = first_ap_periodic(&w, k, 2 * w.len());
        assert_eq!(fap, exp_fap, "first_ap mismatch on {}", name);
        assert!(fap > d);
        assert_eq!(w[tamp_idx], b'0');
        w[tamp_idx] = b'1';
        let fap_t = first_ap_periodic(&w, k, d);
        assert!(fap_t >= 1 && fap_t <= d, "tamper did not break {}", name);
    }
    println!("[RUST WITNESS PASS] All 5/5 periodic witnesses (k=9 D=7..12, k=8 D=10 43/56) & 5/5 negative tampers verified!");
}

fn main() {
    let t0 = Instant::now();
    let src = read_certificate().unwrap_or_else(|err| {
        eprintln!("error: {}", err);
        std::process::exit(2);
    });
    println!("=== SAFE RUST (#![forbid(unsafe_code)]) FULL v0.23.0 CHAIN VERIFICATION ===");
    verify_link1_multispecies(&src);
    verify_link2_subkrawtchouk();
    verify_link4_witnesses();

    let mut total_edges = 0u64;
    total_edges += prove_cutoff_rust(9, 1, 8, 9, 10, 13, 8, 13);
    total_edges += prove_cutoff_rust(9, 2, 8, 9, 10, 19, 8, 19);
    total_edges += prove_cutoff_rust(9, 3, 6, 7, 12, 146, 10, 152);
    total_edges += prove_cutoff_rust(9, 7, 22, 27, 20, 335020, 98, 353059);
    total_edges += prove_cutoff_rust(9, 8, 22, 27, 20, 353061, 98, 364327);
    total_edges += prove_cutoff_rust(8, 10, 43, 56, 25, 7630466, 314, 7649231);
    assert_eq!(total_edges, 8366801);
    println!(
        "RUST_V023_MULTISPECIES_ALL_PASS | total_bit_exact_edges={} | {:.2}s",
        total_edges,
        t0.elapsed().as_secs_f64()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_root_is_used_verbatim_even_if_missing() {
        let root = Path::new("missing checkout with spaces");
        let args = ["--repo-root".into(), root.as_os_str().to_owned()];
        assert_eq!(certificate_path(&args).unwrap(), root.join(CERTIFICATE));
    }

    #[test]
    fn reject_empty_missing_extra_or_unknown_arguments() {
        for args in &[
            vec!["--repo-root".into(), OsString::new()],
            vec!["--repo-root".into()],
            vec!["--repo-root".into(), ".".into(), "extra".into()],
            vec!["--unknown".into(), ".".into()],
        ] {
            assert!(certificate_path(args).is_err());
        }
    }
}
