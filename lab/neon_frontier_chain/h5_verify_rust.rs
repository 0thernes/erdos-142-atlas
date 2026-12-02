// Independent Rust Implementation (u128 direct 775-line incidence verifier) for m_3(AG(3,5)) = alpha_4(H_5).
// Deliberately shares ZERO code or algebraic propagation formulas with h5_pencil_solver_v2.cpp:
//   - Constructs all 775 affine lines and 155 affine planes of AG(3,5) directly as u128 bitmasks.
//   - Independently enumerates all 9,000 size-11 and 96,600 size-10 caps of AG(2,5) and classifies AGL(2,5) orbits.
//   - Uses a DIFFERENT 3-secant alignment L0 cap = {0, 2, 4} (bitmask 21 instead of {0,1,2}=7).
//   - Propagates strictly via direct u128 5-point line masks: line_through[p][q]: u128 (if popcount(L & chosen) >= 3, forb |= L).
//   - Runs across all CPU threads via std::thread; verifies every candidate against all 775 lines and 155 planes.
//
// Compile: rustc -O -C target-cpu=native h5_verify_rust.rs -o h5_verify_rust.exe
// Usage:   h5_verify_rust.exe <target> <11|10|both>

use std::collections::BTreeSet;
use std::env;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

// Point index: p = 25*z + 5*x + y  (0..124)
#[inline]
fn pt_idx(z: usize, x: usize, y: usize) -> usize {
    25 * z + 5 * x + y
}

#[inline]
fn slice_pt(c: usize, b: usize) -> usize {
    let z = 1 + b / 5;
    let y = b % 5;
    let x = (c * z) % 5;
    pt_idx(z, x, y)
}

struct PlaneData {
    through25: [Vec<u32>; 25],
    // For fixed L0 = {0,2,4} (mask 21 = 0b10101):
    slice_lines: [Vec<(u32, u32)>; 20], // (other_bits_20, max_allowed_in_slice)
}

impl PlaneData {
    fn new() -> Self {
        let mut lset: BTreeSet<u32> = BTreeSet::new();
        for x in 0..5 {
            for y in 0..5 {
                for u in 0..5 {
                    for v in 0..5 {
                        if u == 0 && v == 0 {
                            continue;
                        }
                        let mut m = 0u32;
                        for j in 0..5 {
                            let px = (x + j * u) % 5;
                            let py = (y + j * v) % 5;
                            m |= 1u32 << (5 * px + py);
                        }
                        lset.insert(m);
                    }
                }
            }
        }
        assert_eq!(lset.len(), 30);
        let mut through25: [Vec<u32>; 25] = std::array::from_fn(|_| Vec::new());
        let mut slice_lines: [Vec<(u32, u32)>; 20] = std::array::from_fn(|_| Vec::new());
        let l0_cap: u32 = (1 << 0) | (1 << 2) | (1 << 4); // {0, 2, 4} = 21
        for &m in &lset {
            for p in 0..25 {
                if (m >> p) & 1 != 0 {
                    through25[p].push(m ^ (1u32 << p));
                }
            }
            if m == 31 {
                continue;
            }
            let m20 = m >> 5;
            let hit_l0 = (m & l0_cap).count_ones();
            let max_in_slice = 3 - hit_l0;
            for b in 0..20 {
                if (m20 >> b) & 1 != 0 {
                    slice_lines[b].push((m20 ^ (1u32 << b), max_in_slice));
                }
            }
        }
        Self { through25, slice_lines }
    }

    fn plane_orbits(&self, sz: u32) -> (usize, Vec<u32>) {
        let mut all = Vec::new();
        fn dfs(
            through: &[Vec<u32>; 25],
            sel: u32,
            mut avail: u32,
            cur: u32,
            target: u32,
            out: &mut Vec<u32>,
        ) {
            if cur == target {
                out.push(sel);
                return;
            }
            while avail != 0 && cur + avail.count_ones() >= target {
                let bit = avail & avail.wrapping_neg();
                avail ^= bit;
                let idx = bit.trailing_zeros() as usize;
                let mut nxt = avail;
                for &o in &through[idx] {
                    if (sel & o).count_ones() == 2 {
                        nxt &= !o;
                    }
                }
                dfs(through, sel | bit, nxt, cur + 1, target, out);
            }
        }
        dfs(&self.through25, 0, (1u32 << 25) - 1, 0, sz, &mut all);
        let total = all.len();

        let mut perms: Vec<[u8; 25]> = Vec::new();
        for a in 0..5 {
            for b in 0..5 {
                for c in 0..5 {
                    for d in 0..5 {
                        if (a * d + 25 - b * c) % 5 == 0 {
                            continue;
                        }
                        for s in 0..5 {
                            for t in 0..5 {
                                let mut perm = [0u8; 25];
                                for x in 0..5 {
                                    for y in 0..5 {
                                        let nx = (a * x + b * y + s) % 5;
                                        let ny = (c * x + d * y + t) % 5;
                                        perm[5 * x + y] = (5 * nx + ny) as u8;
                                    }
                                }
                                perms.push(perm);
                            }
                        }
                    }
                }
            }
        }

        let mut rem: BTreeSet<u32> = all.into_iter().collect();
        let mut reps = Vec::new();
        while let Some(&rep) = rem.iter().next() {
            reps.push(rep);
            for perm in &perms {
                let mut img = 0u32;
                let mut tmp = rep;
                while tmp != 0 {
                    let i = tmp.trailing_zeros() as usize;
                    tmp &= tmp - 1;
                    img |= 1u32 << perm[i];
                }
                rem.remove(&img);
            }
        }
        (total, reps)
    }

    // Align rep so L0 = {0..4} has EXACT cap {0, 2, 4} (mask 21) — DIFFERENT from C++'s {0, 1, 2}!
    fn align_to_024(&self, rep: u32) -> u32 {
        let mut pts = Vec::new();
        for i in 0..25 {
            if (rep >> i) & 1 != 0 {
                pts.push((i / 5, i % 5));
            }
        }
        for a in 0..5 {
            for b in 0..5 {
                for c in 0..5 {
                    for d in 0..5 {
                        if (a * d + 25 - b * c) % 5 == 0 {
                            continue;
                        }
                        for s in 0..5 {
                            for t in 0..5 {
                                let mut nm = 0u32;
                                for &(x, y) in &pts {
                                    let nx = (a * x + b * y + s) % 5;
                                    let ny = (c * x + d * y + t) % 5;
                                    nm |= 1u32 << (5 * nx + ny);
                                }
                                if (nm & 31) == 21 {
                                    return nm;
                                }
                            }
                        }
                    }
                }
            }
        }
        panic!("Orbit {} has no 3-secant!", rep);
    }

    fn enum_slices_024(&self, max_extra: usize) -> Vec<Vec<u32>> {
        let mut by_sz = vec![Vec::new(); max_extra + 1];
        fn dfs(
            through: &[Vec<u32>; 25],
            sel: u32,
            mut avail: u32,
            extra: usize,
            max_extra: usize,
            by_sz: &mut [Vec<u32>],
        ) {
            by_sz[extra].push(sel >> 5);
            if extra == max_extra {
                return;
            }
            while avail != 0 {
                let bit = avail & avail.wrapping_neg();
                avail ^= bit;
                let idx = bit.trailing_zeros() as usize;
                let mut nxt = avail;
                for &o in &through[idx] {
                    if (sel & o).count_ones() == 2 {
                        nxt &= !o;
                    }
                }
                dfs(through, sel | bit, nxt, extra + 1, max_extra, by_sz);
            }
        }
        dfs(&self.through25, 21, ((1u32 << 25) - 1) ^ 31, 0, max_extra, &mut by_sz);
        by_sz
    }
}

fn reduce_yshear(masks: &[u32]) -> Vec<u32> {
    let mut rem: BTreeSet<u32> = masks.iter().copied().collect();
    let mut reps = Vec::new();
    while let Some(&rep) = rem.iter().next() {
        reps.push(rep);
        for b in 0..5 {
            let mut img = 0u32;
            let mut tmp = rep;
            while tmp != 0 {
                let idx = tmp.trailing_zeros() as usize;
                tmp &= tmp - 1;
                let z = 1 + idx / 5;
                let y = idx % 5;
                let ny = (y + b * z) % 5;
                img |= 1u32 << (5 * (z - 1) + ny);
            }
            rem.remove(&img);
        }
    }
    reps
}

struct Geo35 {
    lines: Vec<u128>,
    planes: Vec<u128>,
    // line_of[p][q] = u128 5-point line through distinct points p, q in 0..124
    line_of: Vec<Vec<u128>>,
    // slice_mask[c] = u128 bitmask of the 20 points in slice c
    // Map each slice c (0..4) and bit b (0..19) -> global point p in 25..124
    sp: [[usize; 20]; 5],
    // Inverse: for global p in 25..124, (slice, bit)
    inv_slice: [u8; 125],
    inv_bit: [u8; 125],
}

impl Geo35 {
    fn new() -> Self {
        let mut lset: BTreeSet<u128> = BTreeSet::new();
        for z in 0..5 {
            for x in 0..5 {
                for y in 0..5 {
                    for dz in 0..5 {
                        for dx in 0..5 {
                            for dy in 0..5 {
                                if dz == 0 && dx == 0 && dy == 0 {
                                    continue;
                                }
                                let mut m = 0u128;
                                for j in 0..5 {
                                    let p = pt_idx((z + j * dz) % 5, (x + j * dx) % 5, (y + j * dy) % 5);
                                    m |= 1u128 << p;
                                }
                                lset.insert(m);
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(lset.len(), 775);
        let lines: Vec<u128> = lset.into_iter().collect();

        let mut pset: BTreeSet<u128> = BTreeSet::new();
        for a in 0..5 {
            for b in 0..5 {
                for c in 0..5 {
                    if a == 0 && b == 0 && c == 0 {
                        continue;
                    }
                    for d in 0..5 {
                        let mut m = 0u128;
                        for z in 0..5 {
                            for x in 0..5 {
                                for y in 0..5 {
                                    if (a * z + b * x + c * y) % 5 == d {
                                        m |= 1u128 << pt_idx(z, x, y);
                                    }
                                }
                            }
                        }
                        pset.insert(m);
                    }
                }
            }
        }
        assert_eq!(pset.len(), 155);
        let planes: Vec<u128> = pset.into_iter().collect();

        let mut line_of = vec![vec![0u128; 125]; 125];
        for &L in &lines {
            let mut pts = [0usize; 5];
            let mut k = 0;
            let mut t = L;
            while t != 0 {
                let p = t.trailing_zeros() as usize;
                t &= t - 1;
                pts[k] = p;
                k += 1;
            }
            assert_eq!(k, 5);
            for i in 0..5 {
                for j in 0..5 {
                    if i != j {
                        line_of[pts[i]][pts[j]] = L;
                    }
                }
            }
        }

        let mut sp = [[0usize; 20]; 5];
        let mut inv_slice = [255u8; 125];
        let mut inv_bit = [255u8; 125];
        for c in 0..5 {
            for b in 0..20 {
                let p = slice_pt(c, b);
                sp[c][b] = p;
                inv_slice[p] = c as u8;
                inv_bit[p] = b as u8;
            }
        }

        Self { lines, planes, line_of, sp, inv_slice, inv_bit }
    }

    // Project a u128 point mask onto slice c's 20-bit representation
    #[inline]
    fn project_slice(&self, mask128: u128, c: usize) -> u32 {
        let mut out = 0u32;
        let mut t = mask128;
        while t != 0 {
            let p = t.trailing_zeros() as usize;
            t &= t - 1;
            if self.inv_slice[p] as usize == c {
                out |= 1u32 << (self.inv_bit[p] as u32);
            }
        }
        out
    }

    fn verify_u128(&self, cap: u128, target: u32, max_plane: u32) -> bool {
        if cap.count_ones() != target {
            return false;
        }
        for &L in &self.lines {
            if (cap & L).count_ones() > 3 {
                return false;
            }
        }
        for &P in &self.planes {
            if (cap & P).count_ones() > max_plane {
                return false;
            }
        }
        true
    }
}

#[inline]
fn enum_sub<F: FnMut(u32)>(p25: &PlaneData, avail20: u32, need: u32, cb: &mut F) {
    if avail20.count_ones() < need {
        return;
    }
    fn rec<F: FnMut(u32)>(p25: &PlaneData, sel: u32, mut rem: u32, left: u32, cb: &mut F) {
        if left == 0 {
            cb(sel);
            return;
        }
        while rem != 0 && rem.count_ones() >= left {
            let bit = rem & rem.wrapping_neg();
            rem ^= bit;
            let b = bit.trailing_zeros() as usize;
            let mut nxt = rem;
            for &(other, max_pts) in &p25.slice_lines[b] {
                if (sel & other).count_ones() + 1 >= max_pts {
                    nxt &= !other;
                }
            }
            rec(p25, sel | bit, nxt, left - 1, cb);
        }
    }
    rec(p25, 0, avail20, need, cb);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let target: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(43);
    let mode = args.get(2).map(|s| s.as_str()).unwrap_or("both");
    let nthreads = thread::available_parallelism().map(|n| n.get()).unwrap_or(8);

    let t0 = Instant::now();
    let p25 = Arc::new(PlaneData::new());
    let geo = Arc::new(Geo35::new());

    println!(
        "[RUST-u128] AG(3,5) init: {} lines, {} planes, {} threads | T={} mode={}",
        geo.lines.len(),
        geo.planes.len(),
        nthreads,
        target,
        mode
    );

    let m0_list: Vec<usize> = match mode {
        "11" => vec![11],
        "10" => vec![10],
        _ => vec![11, 10],
    };

    let found_any = Arc::new(AtomicBool::new(false));
    let total_hits = Arc::new(AtomicU64::new(0));

    for &m0 in &m0_list {
        if found_any.load(Ordering::Relaxed) {
            break;
        }
        let max_s = m0 - 3;
        let rem_total = target - m0;
        let (total_plane_caps, raw_orbits) = p25.plane_orbits(m0 as u32);
        let orbits: Vec<u32> = raw_orbits.iter().map(|&r| p25.align_to_024(r)).collect();
        let by_sz = Arc::new(p25.enum_slices_024(max_s));
        let m0_red: Vec<Vec<u32>> = (0..=max_s).map(|s| reduce_yshear(&by_sz[s])).collect();

        // 2-transitivity profiles: s0 >= s1 >= max(s2, s3, s4)
        let mut groups: Vec<(usize, usize, usize, usize, usize, Vec<[usize; 3]>)> = Vec::new();
        for s0 in 0..=max_s {
            for s1 in 0..=s0 {
                let mut tails = Vec::new();
                let (mut mn2, mut mn3, mut mn4) = (99usize, 99usize, 99usize);
                for s2 in 0..=s1 {
                    for s3 in 0..=s1 {
                        if s0 + s1 + s2 + s3 <= rem_total {
                            let s4 = rem_total - s0 - s1 - s2 - s3;
                            if s4 <= s1 {
                                tails.push([s2, s3, s4]);
                                mn2 = mn2.min(s2);
                                mn3 = mn3.min(s3);
                                mn4 = mn4.min(s4);
                            }
                        }
                    }
                }
                if !tails.is_empty() {
                    groups.push((s0, s1, mn2, mn3, mn4, tails));
                }
            }
        }

        println!(
            "\n=== [RUST-u128] M0={} (T={}, rem={}): {} plane caps -> {} orbits, {} (s0,s1) groups ===",
            m0,
            target,
            rem_total,
            total_plane_caps,
            orbits.len(),
            groups.len()
        );

        for (oi, &p0_mask) in orbits.iter().enumerate() {
            if found_any.load(Ordering::Relaxed) {
                break;
            }
            let torb = Instant::now();
            let p0_u128 = p0_mask as u128;

            // Build tables strictly from direct u128 line_of[p][q] masks!
            // If (line & p0_u128) != 0, line already has 3 points => forbids all its points in slices 2,3,4!
            // Otherwise, if line hits slice 2 at bit b2, choosing b2 makes 3 points => forbids its points in slices 3,4!
            let mut forb01 = [[0u64; 20]; 20];
            let mut trig01_b2 = [[-1i8; 20]; 20];
            let mut trig01_f34 = [[0u64; 20]; 20];
            let mut nonp0_01_b3 = [[-1i8; 20]; 20];
            let mut nonp0_01_f4 = [[0u32; 20]; 20];
            let mut forb02 = [[0u64; 20]; 20];
            let mut forb12 = [[0u64; 20]; 20];
            let mut trig02_b3 = [[-1i8; 20]; 20];
            let mut trig02_f4 = [[0u32; 20]; 20];
            let mut trig12_b3 = [[-1i8; 20]; 20];
            let mut trig12_f4 = [[0u32; 20]; 20];
            let mut forb_to4 = [[[0u32; 20]; 20]; 3];

            for b0 in 0..20 {
                let q0 = geo.sp[0][b0];
                for b1 in 0..20 {
                    let q1 = geo.sp[1][b1];
                    let L01 = geo.line_of[q0][q1];
                    let s2 = geo.project_slice(L01, 2);
                    let s3 = geo.project_slice(L01, 3);
                    let s4 = geo.project_slice(L01, 4);
                    if (L01 & p0_u128) != 0 {
                        forb01[b0][b1] = (s2 as u64) | ((s3 as u64) << 20) | ((s4 as u64) << 40);
                    } else {
                        if s2 != 0 {
                            trig01_b2[b0][b1] = s2.trailing_zeros() as i8;
                            trig01_f34[b0][b1] = (s3 as u64) | ((s4 as u64) << 20);
                        }
                        if s3 != 0 && s4 != 0 {
                            nonp0_01_b3[b0][b1] = s3.trailing_zeros() as i8;
                            nonp0_01_f4[b0][b1] = s4;
                        }
                    }

                    let q2 = geo.sp[2][b1];
                    let L02 = geo.line_of[q0][q2];
                    let s3_02 = geo.project_slice(L02, 3);
                    let s4_02 = geo.project_slice(L02, 4);
                    if (L02 & p0_u128) != 0 {
                        forb02[b0][b1] = (s3_02 as u64) | ((s4_02 as u64) << 20);
                    } else if s3_02 != 0 && s4_02 != 0 {
                        trig02_b3[b0][b1] = s3_02.trailing_zeros() as i8;
                        trig02_f4[b0][b1] = s4_02;
                    }

                    let q1a = geo.sp[1][b0];
                    let L12 = geo.line_of[q1a][q2];
                    let s3_12 = geo.project_slice(L12, 3);
                    let s4_12 = geo.project_slice(L12, 4);
                    if (L12 & p0_u128) != 0 {
                        forb12[b0][b1] = (s3_12 as u64) | ((s4_12 as u64) << 20);
                    } else if s3_12 != 0 && s4_12 != 0 {
                        trig12_b3[b0][b1] = s3_12.trailing_zeros() as i8;
                        trig12_f4[b0][b1] = s4_12;
                    }

                    let q3 = geo.sp[3][b1];
                    for cA in 0..3 {
                        let L = geo.line_of[geo.sp[cA][b0]][q3];
                        if (L & p0_u128) != 0 {
                            forb_to4[cA][b0][b1] = geo.project_slice(L, 4);
                        }
                    }
                }
            }

            struct OrbitTables {
                forb01: [[u64; 20]; 20],
                trig01_b2: [[i8; 20]; 20],
                trig01_f34: [[u64; 20]; 20],
                nonp0_01_b3: [[i8; 20]; 20],
                nonp0_01_f4: [[u32; 20]; 20],
                forb02: [[u64; 20]; 20],
                forb12: [[u64; 20]; 20],
                trig02_b3: [[i8; 20]; 20],
                trig02_f4: [[u32; 20]; 20],
                trig12_b3: [[i8; 20]; 20],
                trig12_f4: [[u32; 20]; 20],
                forb_to4: [[[u32; 20]; 20]; 3],
            }

            let tables = Arc::new(OrbitTables {
                forb01,
                trig01_b2,
                trig01_f34,
                nonp0_01_b3,
                nonp0_01_f4,
                forb02,
                forb12,
                trig02_b3,
                trig02_f4,
                trig12_b3,
                trig12_f4,
                forb_to4,
            });

            let orb_pairs = Arc::new(AtomicU64::new(0));
            let orb_m2 = Arc::new(AtomicU64::new(0));
            let orb_m3 = Arc::new(AtomicU64::new(0));
            let orb_hits = Arc::new(AtomicU64::new(0));

            for &(s0, s1, min_s2, min_s3, min_s4, ref tails) in &groups {
                if found_any.load(Ordering::Relaxed) {
                    break;
                }
                let m0_list = Arc::new(m0_red[s0].clone());
                let m1_list = Arc::new(by_sz[s1].clone());
                let tails_arc = Arc::new(tails.clone());
                let rem234 = rem_total - s0 - s1;
                let next_idx = Arc::new(AtomicUsize::new(0));

                let mut handles = Vec::with_capacity(nthreads);
                for _ in 0..nthreads {
                    let p25 = Arc::clone(&p25);
                    let geo = Arc::clone(&geo);
                    let tables = Arc::clone(&tables);
                    let m0_list = Arc::clone(&m0_list);
                    let m1_list = Arc::clone(&m1_list);
                    let tails = Arc::clone(&tails_arc);
                    let next_idx = Arc::clone(&next_idx);
                    let found_any = Arc::clone(&found_any);
                    let total_hits = Arc::clone(&total_hits);
                    let orb_pairs = Arc::clone(&orb_pairs);
                    let orb_m2 = Arc::clone(&orb_m2);
                    let orb_m3 = Arc::clone(&orb_m3);
                    let orb_hits = Arc::clone(&orb_hits);

                    handles.push(thread::spawn(move || {
                        const ALL20: u32 = (1u32 << 20) - 1;
                        let mut lp = 0u64;
                        let mut lm2 = 0u64;
                        let mut lm3 = 0u64;
                        let mut lh = 0u64;

                        loop {
                            if found_any.load(Ordering::Relaxed) {
                                break;
                            }
                            let i0 = next_idx.fetch_add(1, Ordering::Relaxed);
                            if i0 >= m0_list.len() {
                                break;
                            }
                            let m0_mask = m0_list[i0];
                            let mut b0s = [0usize; 8];
                            let mut nb0 = 0usize;
                            let mut t = m0_mask;
                            while t != 0 {
                                b0s[nb0] = t.trailing_zeros() as usize;
                                nb0 += 1;
                                t &= t - 1;
                            }
                            let mut h0 = [0usize; 4];
                            for z in 0..4 {
                                h0[z] = ((m0_mask >> (5 * z)) & 31).count_ones() as usize;
                            }

                            let mut f01_m0 = [0u64; 20];
                            let mut f02_m0 = [0u64; 20];
                            let mut f03_m0 = [0u32; 20];
                            for k in 0..nb0 {
                                let b0 = b0s[k];
                                for b in 0..20 {
                                    f01_m0[b] |= tables.forb01[b0][b];
                                    f02_m0[b] |= tables.forb02[b0][b];
                                    f03_m0[b] |= tables.forb_to4[0][b0][b];
                                }
                            }

                            for &m1_mask in m1_list.iter() {
                                lp += 1;
                                let mut f234 = 0u64;
                                let mut b1s = [0usize; 8];
                                let mut nb1 = 0usize;
                                let mut t1 = m1_mask;
                                while t1 != 0 {
                                    let b1 = t1.trailing_zeros() as usize;
                                    b1s[nb1] = b1;
                                    nb1 += 1;
                                    f234 |= f01_m0[b1];
                                    t1 &= t1 - 1;
                                }

                                let av2 = ALL20 & !((f234 & ALL20 as u64) as u32);
                                let p2 = av2.count_ones() as usize;
                                if p2 < min_s2 {
                                    continue;
                                }
                                let av3 = ALL20 & !(((f234 >> 20) & ALL20 as u64) as u32);
                                let p3 = av3.count_ones() as usize;
                                if p3 < min_s3 {
                                    continue;
                                }
                                let av4 = ALL20 & !(((f234 >> 40) & ALL20 as u64) as u32);
                                let p4 = av4.count_ones() as usize;
                                if p4 < min_s4 || p2 + p3 + p4 < rem234 {
                                    continue;
                                }

                                let mut h01 = [0usize; 4];
                                let mut max_add = 0usize;
                                for z in 0..4 {
                                    h01[z] = h0[z] + ((m1_mask >> (5 * z)) & 31).count_ones() as usize;
                                    let cap_left = m0 - h01[z];
                                    let avz = (((av2 >> (5 * z)) & 31).count_ones()
                                        + ((av3 >> (5 * z)) & 31).count_ones()
                                        + ((av4 >> (5 * z)) & 31).count_ones()) as usize;
                                    max_add += cap_left.min(avz);
                                }
                                if max_add < rem234 {
                                    continue;
                                }

                                let mut f2_to_34 = [0u64; 20];
                                for b2 in 0..20 {
                                    if (av2 >> b2) & 1 == 0 {
                                        continue;
                                    }
                                    let mut g = f02_m0[b2];
                                    for k1 in 0..nb1 {
                                        g |= tables.forb12[b1s[k1]][b2];
                                    }
                                    f2_to_34[b2] = g;
                                }
                                for k0 in 0..nb0 {
                                    let b0 = b0s[k0];
                                    for k1 in 0..nb1 {
                                        let b2h = tables.trig01_b2[b0][b1s[k1]];
                                        if b2h >= 0 && ((av2 >> (b2h as u32)) & 1 != 0) {
                                            f2_to_34[b2h as usize] |= tables.trig01_f34[b0][b1s[k1]];
                                        }
                                    }
                                }

                                let mut f3_base = [0u32; 20];
                                for b3 in 0..20 {
                                    if (av3 >> b3) & 1 == 0 {
                                        continue;
                                    }
                                    let mut g = f03_m0[b3];
                                    for k1 in 0..nb1 {
                                        g |= tables.forb_to4[1][b1s[k1]][b3];
                                    }
                                    f3_base[b3] = g;
                                }
                                for k0 in 0..nb0 {
                                    let b0 = b0s[k0];
                                    for k1 in 0..nb1 {
                                        let b3h = tables.nonp0_01_b3[b0][b1s[k1]];
                                        if b3h >= 0 && ((av3 >> (b3h as u32)) & 1 != 0) {
                                            f3_base[b3h as usize] |= tables.nonp0_01_f4[b0][b1s[k1]];
                                        }
                                    }
                                }

                                let mut s2_bits = 0u32;
                                for tl in tails.iter() {
                                    if p2 >= tl[0] && p3 >= tl[1] && p4 >= tl[2] {
                                        s2_bits |= 1u32 << tl[0];
                                    }
                                }

                                for s2 in 0..=max_s {
                                    if (s2_bits >> s2) & 1 == 0 {
                                        continue;
                                    }
                                    let (mut mn3_2, mut mn4_2) = (99usize, 99usize);
                                    for tl in tails.iter() {
                                        if tl[0] == s2 {
                                            mn3_2 = mn3_2.min(tl[1]);
                                            mn4_2 = mn4_2.min(tl[2]);
                                        }
                                    }
                                    let rem34 = rem234 - s2;

                                    enum_sub(&p25, av2, s2 as u32, &mut |m2_mask| {
                                        if found_any.load(Ordering::Relaxed) {
                                            return;
                                        }
                                        lm2 += 1;
                                        let mut f34 = 0u64;
                                        let mut b2s = [0usize; 8];
                                        let mut nb2 = 0usize;
                                        let mut t2 = m2_mask;
                                        while t2 != 0 {
                                            let b2 = t2.trailing_zeros() as usize;
                                            b2s[nb2] = b2;
                                            nb2 += 1;
                                            f34 |= f2_to_34[b2];
                                            t2 &= t2 - 1;
                                        }

                                        let av3_2 = av3 & !((f34 & ALL20 as u64) as u32);
                                        let p3_2 = av3_2.count_ones() as usize;
                                        if p3_2 < mn3_2 {
                                            return;
                                        }
                                        let av4_2 = av4 & !(((f34 >> 20) & ALL20 as u64) as u32);
                                        let p4_2 = av4_2.count_ones() as usize;
                                        if p4_2 < mn4_2 || p3_2 + p4_2 < rem34 {
                                            return;
                                        }

                                        let mut h012 = [0usize; 4];
                                        let mut max_add34 = 0usize;
                                        for z in 0..4 {
                                            h012[z] = h01[z] + ((m2_mask >> (5 * z)) & 31).count_ones() as usize;
                                            if h012[z] > m0 {
                                                return;
                                            }
                                            let avz = (((av3_2 >> (5 * z)) & 31).count_ones()
                                                + ((av4_2 >> (5 * z)) & 31).count_ones()) as usize;
                                            max_add34 += (m0 - h012[z]).min(avz);
                                        }
                                        if max_add34 < rem34 {
                                            return;
                                        }

                                        let mut f3_to_4 = [0u32; 20];
                                        let mut t3a = av3_2;
                                        while t3a != 0 {
                                            let b3 = t3a.trailing_zeros() as usize;
                                            t3a &= t3a - 1;
                                            let mut g = f3_base[b3];
                                            for k2 in 0..nb2 {
                                                g |= tables.forb_to4[2][b2s[k2]][b3];
                                            }
                                            f3_to_4[b3] = g;
                                        }
                                        for k2 in 0..nb2 {
                                            let b2 = b2s[k2];
                                            for k0 in 0..nb0 {
                                                let b3h = tables.trig02_b3[b0s[k0]][b2];
                                                if b3h >= 0 && ((av3_2 >> (b3h as u32)) & 1 != 0) {
                                                    f3_to_4[b3h as usize] |= tables.trig02_f4[b0s[k0]][b2];
                                                }
                                            }
                                            for k1 in 0..nb1 {
                                                let b3h = tables.trig12_b3[b1s[k1]][b2];
                                                if b3h >= 0 && ((av3_2 >> (b3h as u32)) & 1 != 0) {
                                                    f3_to_4[b3h as usize] |= tables.trig12_f4[b1s[k1]][b2];
                                                }
                                            }
                                        }

                                        for tl in tails.iter() {
                                            if tl[0] != s2 {
                                                continue;
                                            }
                                            let (s3, s4) = (tl[1], tl[2]);
                                            if p3_2 < s3 || p4_2 < s4 {
                                                continue;
                                            }
                                            enum_sub(&p25, av3_2, s3 as u32, &mut |m3_mask| {
                                                if found_any.load(Ordering::Relaxed) {
                                                    return;
                                                }
                                                lm3 += 1;
                                                let mut f4 = 0u32;
                                                let mut t3 = m3_mask;
                                                while t3 != 0 {
                                                    f4 |= f3_to_4[t3.trailing_zeros() as usize];
                                                    t3 &= t3 - 1;
                                                }
                                                let av4_3 = av4_2 & !f4;
                                                if (av4_3.count_ones() as usize) < s4 {
                                                    return;
                                                }
                                                let mut max_add4 = 0usize;
                                                for z in 0..4 {
                                                    let h0123 = h012[z] + ((m3_mask >> (5 * z)) & 31).count_ones() as usize;
                                                    if h0123 > m0 {
                                                        return;
                                                    }
                                                    let avz = ((av4_3 >> (5 * z)) & 31).count_ones() as usize;
                                                    max_add4 += (m0 - h0123).min(avz);
                                                }
                                                if max_add4 < s4 {
                                                    return;
                                                }
                                                enum_sub(&p25, av4_3, s4 as u32, &mut |m4_mask| {
                                                    let mut cap = p0_u128;
                                                    let ms = [m0_mask, m1_mask, m2_mask, m3_mask, m4_mask];
                                                    for c in 0..5 {
                                                        let mut tc = ms[c];
                                                        while tc != 0 {
                                                            let b = tc.trailing_zeros() as usize;
                                                            tc &= tc - 1;
                                                            cap |= 1u128 << geo.sp[c][b];
                                                        }
                                                    }
                                                    if geo.verify_u128(cap, target as u32, m0 as u32) {
                                                        lh += 1;
                                                        found_any.store(true, Ordering::Relaxed);
                                                        total_hits.fetch_add(1, Ordering::Relaxed);
                                                        println!(
                                                            "  *** [RUST-u128] VERIFIED {}-CAP! *** M0={} orb={} P0={} m={:?}",
                                                            target, m0, oi, p0_mask, ms
                                                        );
                                                    }
                                                });
                                            });
                                        }
                                    });
                                }
                            }
                        }

                        orb_pairs.fetch_add(lp, Ordering::Relaxed);
                        orb_m2.fetch_add(lm2, Ordering::Relaxed);
                        orb_m3.fetch_add(lm3, Ordering::Relaxed);
                        orb_hits.fetch_add(lh, Ordering::Relaxed);
                    }));
                }
                for h in handles {
                    h.join().unwrap();
                }
            }

            println!(
                "  [RUST M0={} orb {}/{} P0={}] pairs={} m2={} m3={} hits={} t={:.2}s",
                m0,
                oi,
                orbits.len(),
                p0_mask,
                orb_pairs.load(Ordering::Relaxed),
                orb_m2.load(Ordering::Relaxed),
                orb_m3.load(Ordering::Relaxed),
                orb_hits.load(Ordering::Relaxed),
                torb.elapsed().as_secs_f64()
            );
        }
    }

    let w = total_hits.load(Ordering::Relaxed);
    println!(
        "\n[RUST-u128] DONE T={} mode={} witnesses={} verdict={} total_t={:.2}s",
        target,
        mode,
        w,
        if w > 0 { "SAT" } else { "UNSAT_EXHAUSTIVE" },
        t0.elapsed().as_secs_f64()
    );
}
