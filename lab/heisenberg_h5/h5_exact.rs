// SPDX-License-Identifier: Apache-2.0
// Exact parallel bitboard solver for m_3(AG(3,5)) = alpha_4(H_5) = 42.
//
// Two modes:
//   h5_exact 11 <target> [threads=16]
//     Exhausts every AG(3,5) 3-cap of size `target` containing an 11-point plane
//     (2 AGL(2,5) orbits: 106197 [|stab|=2] and 110485 [|stab|=4], canonicalizing z=1
//     under all 25 shears + stab(z=0) and assuming w1 = max(w1..w4) via z -> c*z).
//     - target=44 -> UNSAT in ~16.5s
//     - target=43 -> UNSAT in ~91s
//     - target=42 -> SAT positive control in ~0.2s: (106197, 112071, 16985808, 131076, 1215250)
//
//   h5_exact no11 43 [threads=16]
//     Self-contained exhaustion eliminating Edel-Landjev Theorem 8 dependence:
//     paired with the Lean-checked 155-plane double-counting theorem (`HeisenbergH5.cap43_has_plane_ge_10`,
//     deficit +606 > 0), rules out every 43-cap whose planes all have <= 10 points by exhausting
//     all 12 AGL(2,5) orbits of 10-caps (totaling all 96,600 10-caps in AG(2,5)).
//     - target=43 -> UNSAT across 128,978,013,388 nodes (~914s on 16 threads).

use std::collections::HashSet;
use std::env;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

fn idx2(x: usize, y: usize) -> usize {
    5 * x + y
}

struct PlaneGeom {
    lines_through: [[u32; 6]; 25],
}

impl PlaneGeom {
    fn new() -> Self {
        let mut lines_set: HashSet<u32> = HashSet::new();
        for x in 0..5 {
            for y in 0..5 {
                for u in 0..5 {
                    for v in 0..5 {
                        if u == 0 && v == 0 {
                            continue;
                        }
                        let mut m = 0u32;
                        for j in 0..5 {
                            m |= 1u32 << idx2((x + j * u) % 5, (y + j * v) % 5);
                        }
                        lines_set.insert(m);
                    }
                }
            }
        }
        assert_eq!(lines_set.len(), 30);
        let mut lines_through = [[0u32; 6]; 25];
        for i in 0..25 {
            let mut c = 0;
            for &m in &lines_set {
                if (m >> i) & 1 != 0 {
                    lines_through[i][c] = m ^ (1u32 << i);
                    c += 1;
                }
            }
            assert_eq!(c, 6);
        }
        Self { lines_through }
    }

    fn gen_caps_by_size(&self, min_sz: usize, max_sz: usize) -> Vec<Vec<u32>> {
        let mut out = vec![Vec::new(); max_sz + 1];
        fn dfs(
            g: &PlaneGeom,
            sel: u32,
            mut avail: u32,
            sz: usize,
            min_sz: usize,
            max_sz: usize,
            out: &mut [Vec<u32>],
        ) {
            if sz >= min_sz {
                out[sz].push(sel);
            }
            if sz == max_sz {
                return;
            }
            while avail != 0 {
                if sz + (avail.count_ones() as usize) < min_sz {
                    return;
                }
                let bit = avail & avail.wrapping_neg();
                avail ^= bit;
                let idx = bit.trailing_zeros() as usize;
                let mut nxt = avail;
                for &others in &g.lines_through[idx] {
                    if (sel & others).count_ones() == 2 {
                        nxt &= !others;
                    }
                }
                dfs(g, sel | bit, nxt, sz + 1, min_sz, max_sz, out);
            }
        }
        dfs(self, 0, (1u32 << 25) - 1, 0, min_sz, max_sz, &mut out);
        out
    }
}

fn stabilizer_agl25(mask0: u32) -> Vec<[u8; 25]> {
    let mut stab = Vec::new();
    for a in 0..5 {
        for b in 0..5 {
            for c in 0..5 {
                for d in 0..5 {
                    if (a * d + 25 - b * c) % 5 == 0 {
                        continue;
                    }
                    for s in 0..5 {
                        for t in 0..5 {
                            let mut img = 0u32;
                            let mut perm = [0u8; 25];
                            for x in 0..5 {
                                for y in 0..5 {
                                    let nx = (a * x + b * y + s) % 5;
                                    let ny = (c * x + d * y + t) % 5;
                                    let p = idx2(x, y);
                                    let np = idx2(nx, ny);
                                    perm[p] = np as u8;
                                    if (mask0 >> p) & 1 != 0 {
                                        img |= 1u32 << np;
                                    }
                                }
                            }
                            if img == mask0 {
                                stab.push(perm);
                            }
                        }
                    }
                }
            }
        }
    }
    stab
}

struct ObliqueTable {
    p234: [[(u8, u8, u8); 25]; 25],
}

impl ObliqueTable {
    fn new() -> Self {
        let mut p234 = [[(0u8, 0u8, 0u8); 25]; 25];
        for p0 in 0..25 {
            let (x0, y0) = (p0 / 5, p0 % 5);
            for p1 in 0..25 {
                let (x1, y1) = (p1 / 5, p1 % 5);
                let dx = (x1 + 5 - x0) % 5;
                let dy = (y1 + 5 - y0) % 5;
                let p2 = idx2((x0 + 2 * dx) % 5, (y0 + 2 * dy) % 5) as u8;
                let p3 = idx2((x0 + 3 * dx) % 5, (y0 + 3 * dy) % 5) as u8;
                let p4 = idx2((x0 + 4 * dx) % 5, (y0 + 4 * dy) % 5) as u8;
                p234[p0][p1] = (p2, p3, p4);
            }
        }
        Self { p234 }
    }
}

struct BranchSolver {
    f2_on3: [u32; 25],
    f2_on4: [u32; 25],
    f3_on4: [u32; 25],
    f23_on4: [[u32; 25]; 25],
}

impl BranchSolver {
    fn new(b0: u32, b1: u32, ob: &ObliqueTable) -> Self {
        let mut f2_on3 = [0u32; 25];
        let mut f2_on4 = [0u32; 25];
        let mut f3_on4 = [0u32; 25];
        let mut f23_on4 = [[0u32; 25]; 25];
        for p0 in 0..25 {
            let in0 = (b0 >> p0) & 1;
            for p1 in 0..25 {
                let in1 = (b1 >> p1) & 1;
                let c01 = in0 + in1;
                if c01 == 0 {
                    continue;
                }
                let (p2, p3, p4) = ob.p234[p0][p1];
                let (p2, p3, p4) = (p2 as usize, p3 as usize, p4 as usize);
                if c01 == 2 {
                    f2_on3[p2] |= 1u32 << p3;
                    f2_on4[p2] |= 1u32 << p4;
                    f3_on4[p3] |= 1u32 << p4;
                } else {
                    f23_on4[p2][p3] = 1u32 << p4;
                }
            }
        }
        Self {
            f2_on3,
            f2_on4,
            f3_on4,
            f23_on4,
        }
    }

    fn solve(
        &self,
        pg: &PlaneGeom,
        w1: usize,
        need: usize,
        nodes: &mut u64,
    ) -> Option<(u32, u32, u32)> {
        fn find_plane_cap(pg: &PlaneGeom, avail_init: u32, target: usize) -> Option<u32> {
            fn rec(
                pg: &PlaneGeom,
                sel: u32,
                mut av: u32,
                sz: usize,
                target: usize,
            ) -> Option<u32> {
                if sz == target {
                    return Some(sel);
                }
                while av != 0 {
                    if sz + (av.count_ones() as usize) < target {
                        return None;
                    }
                    let bit = av & av.wrapping_neg();
                    av ^= bit;
                    let idx = bit.trailing_zeros() as usize;
                    let mut nav = av;
                    for &others in &pg.lines_through[idx] {
                        if (sel & others).count_ones() == 2 {
                            nav &= !others;
                        }
                    }
                    if let Some(ans) = rec(pg, sel | bit, nav, sz + 1, target) {
                        return Some(ans);
                    }
                }
                None
            }
            rec(pg, 0, avail_init, 0, target)
        }

        fn dfs3(
            bs: &BranchSolver,
            pg: &PlaneGeom,
            b2: u32,
            sel3: u32,
            mut av3: u32,
            av4: u32,
            sz3: usize,
            max3: usize,
            need34: usize,
            nodes: &mut u64,
        ) -> Option<(u32, u32)> {
            *nodes += 1;
            let max_rem4 = max3.min(av4.count_ones() as usize);
            if sz3 + max_rem4 >= need34 {
                let need4 = need34.saturating_sub(sz3);
                if need4 == 0 {
                    return Some((sel3, 0));
                }
                if let Some(b4) = find_plane_cap(pg, av4, need4) {
                    return Some((sel3, b4));
                }
            }
            if sz3 == max3 {
                return None;
            }
            while av3 != 0 {
                let rem3 = (max3 - sz3).min(av3.count_ones() as usize);
                if sz3 + rem3 + max_rem4 < need34 {
                    return None;
                }
                let bit = av3 & av3.wrapping_neg();
                av3 ^= bit;
                let p3 = bit.trailing_zeros() as usize;
                let mut nav4 = av4 & !bs.f3_on4[p3];
                let mut m2 = b2;
                while m2 != 0 {
                    let p2 = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    nav4 &= !bs.f23_on4[p2][p3];
                }
                let nmax4 = max3.min(nav4.count_ones() as usize);
                let nrem3 = (max3 - sz3 - 1).min(av3.count_ones() as usize);
                if sz3 + 1 + nrem3 + nmax4 < need34 {
                    continue;
                }
                let mut nav3 = av3;
                for &others in &pg.lines_through[p3] {
                    if (sel3 & others).count_ones() == 2 {
                        nav3 &= !others;
                    }
                }
                if let Some(res) = dfs3(bs, pg, b2, sel3 | bit, nav3, nav4, sz3 + 1, max3, need34, nodes) {
                    return Some(res);
                }
            }
            None
        }

        fn dfs2(
            bs: &BranchSolver,
            pg: &PlaneGeom,
            sel2: u32,
            mut av2: u32,
            av3: u32,
            av4: u32,
            sz2: usize,
            w1: usize,
            need: usize,
            nodes: &mut u64,
        ) -> Option<(u32, u32, u32)> {
            *nodes += 1;
            let max3 = w1.min(av3.count_ones() as usize);
            let max4 = w1.min(av4.count_ones() as usize);
            if sz2 + max3 + max4 >= need && sz2 + 2 * w1 >= need {
                let need34 = need.saturating_sub(sz2);
                if let Some((b3, b4)) = dfs3(bs, pg, sel2, 0, av3, av4, 0, w1, need34, nodes) {
                    return Some((sel2, b3, b4));
                }
            }
            if sz2 == w1 {
                return None;
            }
            while av2 != 0 {
                let rem2 = (w1 - sz2).min(av2.count_ones() as usize);
                if sz2 + rem2 + max3 + max4 < need {
                    return None;
                }
                let bit = av2 & av2.wrapping_neg();
                av2 ^= bit;
                let p2 = bit.trailing_zeros() as usize;
                let nav3 = av3 & !bs.f2_on3[p2];
                let nav4 = av4 & !bs.f2_on4[p2];
                let nmax3 = w1.min(nav3.count_ones() as usize);
                let nmax4 = w1.min(nav4.count_ones() as usize);
                let nrem2 = (w1 - sz2 - 1).min(av2.count_ones() as usize);
                if sz2 + 1 + nrem2 + nmax3 + nmax4 < need {
                    continue;
                }
                let mut nav2 = av2;
                for &others in &pg.lines_through[p2] {
                    if (sel2 & others).count_ones() == 2 {
                        nav2 &= !others;
                    }
                }
                if let Some(res) = dfs2(bs, pg, sel2 | bit, nav2, nav3, nav4, sz2 + 1, w1, need, nodes) {
                    return Some(res);
                }
            }
            None
        }

        dfs2(
            self,
            pg,
            0,
            (1u32 << 25) - 1,
            (1u32 << 25) - 1,
            (1u32 << 25) - 1,
            0,
            w1,
            need,
            nodes,
        )
    }
}

fn canonicalize_b1(caps: &[u32], stab: &[[u8; 25]]) -> Vec<u32> {
    let mut seen: HashSet<u32> = HashSet::with_capacity(caps.len());
    let mut reps = Vec::new();
    let mut trans = [[0u8; 25]; 25];
    for a in 0..5 {
        for b in 0..5 {
            let ti = 5 * a + b;
            for x in 0..5 {
                for y in 0..5 {
                    trans[ti][idx2(x, y)] = idx2((x + a) % 5, (y + b) % 5) as u8;
                }
            }
        }
    }
    for &m in caps {
        if seen.contains(&m) {
            continue;
        }
        let mut min_m = m;
        for perm in stab {
            let mut pm = 0u32;
            let mut tmp = m;
            while tmp != 0 {
                let p = tmp.trailing_zeros() as usize;
                tmp &= tmp - 1;
                pm |= 1u32 << perm[p];
            }
            for tr in &trans {
                let mut tpm = 0u32;
                let mut t2 = pm;
                while t2 != 0 {
                    let p = t2.trailing_zeros() as usize;
                    t2 &= t2 - 1;
                    tpm |= 1u32 << tr[p];
                }
                seen.insert(tpm);
                if tpm < min_m {
                    min_m = tpm;
                }
            }
        }
        reps.push(min_m);
    }
    reps.sort_unstable();
    reps
}

fn verify_3cap(b0: u32, b1: u32, b2: u32, b3: u32, b4: u32) -> (usize, bool) {
    let bs = [b0, b1, b2, b3, b4];
    let has = |x: usize, y: usize, z: usize| -> bool { ((bs[z] >> idx2(x, y)) & 1) != 0 };
    let cnt: usize = bs.iter().map(|m| m.count_ones() as usize).sum();
    for x in 0..5 {
        for y in 0..5 {
            for z in 0..5 {
                for dx in 0..5 {
                    for dy in 0..5 {
                        for dz in 0..5 {
                            if dx == 0 && dy == 0 && dz == 0 {
                                continue;
                            }
                            let mut c = 0;
                            for j in 0..5 {
                                if has((x + j * dx) % 5, (y + j * dy) % 5, (z + j * dz) % 5) {
                                    c += 1;
                                }
                            }
                            if c >= 4 {
                                return (cnt, false);
                            }
                        }
                    }
                }
            }
        }
    }
    (cnt, true)
}

fn run_orbits(
    pg: &PlaneGeom,
    ob: &ObliqueTable,
    orbits: &[(&str, u32)],
    w0: usize,
    target: usize,
    threads: usize,
    label: &str,
) {
    let t0 = Instant::now();
    let min_w1 = (target - w0 + 3) / 4;
    let caps = pg.gen_caps_by_size(min_w1, w0);
    let mut grand_nodes = 0u64;
    let mut grand_reps = 0usize;
    for &(oname, b0) in orbits {
        let stab = stabilizer_agl25(b0);
        for w1 in (min_w1..=w0).rev() {
            let need = target - w0 - w1;
            let reps = canonicalize_b1(&caps[w1], &stab);
            grand_reps += reps.len();
            let tw = Instant::now();
            let next_idx = AtomicUsize::new(0);
            let total_nodes = AtomicU64::new(0);
            let found = AtomicBool::new(false);
            let witness = std::sync::Mutex::new(None::<(u32, u32, u32, u32)>);
            thread::scope(|s| {
                for _ in 0..threads {
                    s.spawn(|| {
                        let mut local_nodes = 0u64;
                        loop {
                            if found.load(Ordering::Relaxed) {
                                break;
                            }
                            let i = next_idx.fetch_add(1, Ordering::Relaxed);
                            if i >= reps.len() {
                                break;
                            }
                            let b1 = reps[i];
                            let bs = BranchSolver::new(b0, b1, ob);
                            if let Some((b2, b3, b4)) = bs.solve(pg, w1, need, &mut local_nodes) {
                                found.store(true, Ordering::Relaxed);
                                *witness.lock().unwrap() = Some((b1, b2, b3, b4));
                                break;
                            }
                        }
                        total_nodes.fetch_add(local_nodes, Ordering::Relaxed);
                    });
                }
            });
            let nodes = total_nodes.load(Ordering::Relaxed);
            grand_nodes += nodes;
            let found_w = *witness.lock().unwrap();
            if let Some((b1, b2, b3, b4)) = found_w {
                let (cnt, ok) = verify_3cap(b0, b1, b2, b3, b4);
                println!(
                    "SAT {} {} w1={} reps={} nodes={} size={} valid={} planes=({},{},{},{},{}) time={:.2}s",
                    label, oname, w1, reps.len(), nodes, cnt, ok, b0, b1, b2, b3, b4,
                    tw.elapsed().as_secs_f64()
                );
                return;
            }
            println!(
                "UNSAT {} {} (|stab|={}) w1={} need={}: {} reps, {} nodes in {:.2}s",
                label, oname, stab.len(), w1, need, reps.len(), nodes, tw.elapsed().as_secs_f64()
            );
        }
    }
    println!(
        "COMPLETE_UNSAT {} target={} total_reps={} total_nodes={} time={:.2}s",
        label, target, grand_reps, grand_nodes, t0.elapsed().as_secs_f64()
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("11");
    let target: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(43);
    let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
    let pg = PlaneGeom::new();
    let ob = ObliqueTable::new();
    if mode == "no11" {
        let orbits10 = [
            ("o10_01_40182", 40182u32),
            ("o10_02_40302", 40302u32),
            ("o10_03_40310", 40310u32),
            ("o10_04_40314", 40314u32),
            ("o10_05_40316", 40316u32),
            ("o10_06_40374", 40374u32),
            ("o10_07_40391", 40391u32),
            ("o10_08_101814", 101814u32),
            ("o10_09_103790", 103790u32),
            ("o10_10_106100", 106100u32),
            ("o10_11_106193", 106193u32),
            ("o10_12_110484", 110484u32),
        ];
        run_orbits(&pg, &ob, &orbits10, 10, target, threads, "no11");
    } else {
        let orbits11 = [("orb1_106197", 106197u32), ("orb2_110485", 110485u32)];
        run_orbits(&pg, &ob, &orbits11, 11, target, threads, "11plane");
    }
}
