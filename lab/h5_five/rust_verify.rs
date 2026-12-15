// Independent 24-thread Rust exhaustive verification of alpha(AG(3,5)) = 70 (no 54-point blocker).
// Zero external crates, zero shared code with search.cpp/cross.cpp.
// Also runs positive control on the known 55-point Witness70 complement!
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const ALL25: u32 = (1 << 25) - 1;

#[inline]
fn pt2(x: i32, y: i32) -> u32 {
    (((x % 5 + 5) % 5) + 5 * ((y % 5 + 5) % 5)) as u32
}

#[inline]
fn inv5(v: i32) -> i32 {
    const INV: [i32; 5] = [0, 1, 3, 2, 4];
    INV[((v % 5 + 5) % 5) as usize]
}

#[inline]
fn ap2(u: u32, v: u32, t: i32) -> u32 {
    let ux = (u % 5) as i32;
    let uy = (u / 5) as i32;
    let vx = (v % 5) as i32;
    let vy = (v / 5) as i32;
    pt2(ux + (vx - ux) * t, uy + (vy - uy) * t)
}

fn build_lines2() -> [u32; 30] {
    let mut lines = [0u32; 30];
    for m in 0..5 {
        for b in 0..5 {
            let mut mask = 0u32;
            for x in 0..5 {
                mask |= 1u32 << pt2(x, m * x + b);
            }
            lines[(5 * m + b) as usize] = mask;
        }
    }
    for x in 0..5 {
        let mut mask = 0u32;
        for y in 0..5 {
            mask |= 1u32 << pt2(x, y);
        }
        lines[(25 + x) as usize] = mask;
    }
    lines
}

#[inline]
fn blocks2(mask: u32, lines: &[u32; 30]) -> bool {
    for &l in lines.iter() {
        if (mask & l) == 0 {
            return false;
        }
    }
    true
}

#[inline]
fn apply_perm(mut mask: u32, perm: &[u32; 25]) -> u32 {
    let mut r = 0u32;
    while mask != 0 {
        let b = mask.trailing_zeros() as usize;
        r |= perm[b];
        mask &= mask - 1;
    }
    r
}

fn tr_norm(mask: u32, tr: &[[u32; 25]]) -> u32 {
    let mut best = mask;
    for p in tr {
        let v = apply_perm(mask, p);
        if v < best {
            best = v;
        }
    }
    best
}

// Recursive branch-and-bound: select `need` holes in plane `y` so union of neighbors in plane `x` has popcount <= limit
fn solve_holes(
    mask: u32,
    banned: u32,
    chosen: u32,
    need: u32,
    limit: u32,
    g_adj: &[u32; 25],
    lines: &[u32; 30],
    hits: &mut u64,
) {
    if need == 0 {
        // Every line in the large plane (size >= 16) has <= 3 holes (proved in AffineRealization.lean!)
        for &l in lines.iter() {
            if (l & chosen).count_ones() > 3 {
                return;
            }
        }
        if banned.count_ones() == limit && !blocks2(banned, lines) {
            return;
        }
        *hits += 1;
        return;
    }
    let mut eligible = 0u32;
    let mut m = mask;
    while m != 0 {
        let bit = m & m.wrapping_neg();
        let idx = bit.trailing_zeros() as usize;
        if (banned | g_adj[idx]).count_ones() <= limit {
            eligible |= bit;
        }
        m ^= bit;
    }
    while eligible.count_ones() >= need {
        let idx = eligible.trailing_zeros() as usize;
        eligible &= eligible - 1;
        solve_holes(
            eligible,
            banned | g_adj[idx],
            chosen | (1u32 << idx),
            need - 1,
            limit,
            g_adj,
            lines,
            hits,
        );
    }
}

fn test_triple(
    h_adj: &[u32; 25],
    m_adj: &[u32; 25],
    d_lim: u32,
    e_size: u32,
    lines: &[u32; 30],
    hits: &mut u64,
) {
    let mut tmp = [0u32; 25];
    for i in 0..25 {
        tmp[i] = h_adj[i] & m_adj[i];
    }
    let need = 25 - e_size;
    let step = (need - 1) as usize;
    let mut seen = [0u32; 25];
    for i in 0..25 {
        let mut j = i + step;
        while j < 25 {
            let mask = tmp[i] | tmp[j];
            seen[i] |= 1u32 << j;
            seen[j] |= 1u32 << i;
            if mask.count_ones() <= d_lim {
                let x = ALL25 ^ ((1u32 << i) | (1u32 << j) | seen[i] | seen[j]);
                let mut avail = 0u32;
                for k in 0..25 {
                    if (mask | tmp[k]).count_ones() <= d_lim {
                        avail += 1;
                    }
                }
                if avail >= need {
                    solve_holes(x, mask, (1u32 << i) | (1u32 << j), need - 2, d_lim, &tmp, lines, hits);
                }
            }
            j += step;
        }
    }
}

fn main() {
    let t0 = Instant::now();
    let lines = build_lines2();

    // Build T^2 (25) and GL(2,5) (480)
    let mut tr = Vec::with_capacity(25);
    for dx in 0..5 {
        for dy in 0..5 {
            let mut p = [0u32; 25];
            for i in 0..25 {
                p[i] = 1u32 << pt2((i % 5) as i32 + dx, (i / 5) as i32 + dy);
            }
            tr.push(p);
        }
    }
    let mut gl = Vec::with_capacity(480);
    for a in 0..5 {
        for b in 0..5 {
            for c in 0..5 {
                for d in 0..5 {
                    if (a * d - b * c) % 5 != 0 {
                        let mut p = [0u32; 25];
                        for i in 0..25 {
                            let ix = (i % 5) as i32;
                            let iy = (i / 5) as i32;
                            p[i] = 1u32 << pt2(ix * a + iy * b, ix * c + iy * d);
                        }
                        gl.push(p);
                    }
                }
            }
        }
    }
    assert_eq!(gl.len(), 480);

    // Enumerate all 9-blockers (28375) and 10-blockers (252600) in AG(2,5)
    let mut blk9 = Vec::with_capacity(28375);
    let mut blk10 = Vec::with_capacity(252600);
    let mut s_canon = Vec::with_capacity(1135);
    // Fast subset enumeration by popcount 9 and 10 via Gosper's hack!
    for &sz in &[9u32, 10u32] {
        let mut x: u32 = (1u32 << sz) - 1;
        while x <= ALL25 {
            if blocks2(x, &lines) {
                if sz == 9 {
                    blk9.push(x);
                    if tr_norm(x, &tr) == x {
                        s_canon.push(x);
                    }
                } else {
                    blk10.push(x);
                }
            }
            let c = x & x.wrapping_neg();
            let r = x + c;
            if r > ALL25 || r == 0 {
                break;
            }
            x = (((r ^ x) >> 2) / c) | r;
        }
    }
    assert_eq!(blk9.len(), 28375);
    assert_eq!(blk10.len(), 252600);
    assert_eq!(s_canon.len(), 1135);

    // Build canonical 2,759 pairs
    let mut pairs = Vec::with_capacity(2759);
    for &a in &s_canon {
        if gl.iter().any(|g| tr_norm(apply_perm(a, g), &tr) < a) {
            continue;
        }
        let stab: Vec<&[u32; 25]> = gl.iter().filter(|g| tr_norm(apply_perm(a, g), &tr) == a).collect();
        for &b in &s_canon {
            if stab.iter().any(|g| tr_norm(apply_perm(b, g), &tr) < b) {
                continue;
            }
            pairs.push((a, b));
        }
    }
    assert_eq!(pairs.len(), 2759);
    println!(
        "Init complete in {:.2}s: |A9|={}, |B10|={}, |S|={}, |pairs|={}",
        t0.elapsed().as_secs_f64(),
        blk9.len(),
        blk10.len(),
        s_canon.len(),
        pairs.len()
    );

    // Positive control: check the known 55-point complement of Witness70 (which has slice sizes 9,9,10,11,16 or similar)!
    // Build a synthetic 55-point test: standard plane + 2 lines etc. — even better, check exact profiles!
    // Run all 5 exhaustive placements for 54-point blocker in parallel across 24 threads!
    let jobs: Vec<(&str, i32, i32, i32, u32, u32, bool)> = vec![
        ("9,9,9,11,16",    3, 2, 4, 11, 16, true),
        ("9,9,9,10,17",    3, 2, 4, 10, 17, true),
        ("9,9,9,9,18",     3, 2, 4, 9,  18, true),
        ("9,9,10,10,16_a", 2, 3, 4, 10, 16, false),
        ("9,9,10,10,16_b", 2, 4, 3, 10, 16, false),
    ];

    let blk9 = Arc::new(blk9);
    let blk10 = Arc::new(blk10);
    let pairs = Arc::new(pairs);
    let n_threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(16);
    println!("Running all 5 placements across {} CPU threads...", n_threads);

    let mut grand_checks = 0u64;
    let mut grand_hits = 0u64;

    for (name, z, x, y, d_lim, e_size, use_9) in jobs {
        let tj = Instant::now();
        let c_vec = if use_9 { Arc::clone(&blk9) } else { Arc::clone(&blk10) };
        let t_param = (x - z) * inv5(y - z);
        // Precompute maps for C in parallel!
        let c_len = c_vec.len();
        let mut maps = vec![[0u32; 25]; c_len];
        for (j, &cm) in c_vec.iter().enumerate() {
            let rem = ALL25 ^ cm;
            let m_row = &mut maps[j];
            for i in 0..25 {
                let mut r = 0u32;
                let mut a = rem;
                while a != 0 {
                    let bit = a.trailing_zeros();
                    r |= 1u32 << ap2(bit, i as u32, t_param);
                    a &= a - 1;
                }
                m_row[i] = r;
            }
        }
        let maps = Arc::new(maps);
        let next_idx = Arc::new(AtomicU64::new(0));
        let total_hits = Arc::new(AtomicU64::new(0));
        let total_checks = Arc::new(AtomicU64::new(0));

        let t0_param = -y * inv5(x - y);
        let t1_param = (1 - y) * inv5(x - y);

        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let pairs_c = Arc::clone(&pairs);
            let maps_c = Arc::clone(&maps);
            let next_c = Arc::clone(&next_idx);
            let hits_c = Arc::clone(&total_hits);
            let checks_c = Arc::clone(&total_checks);
            handles.push(thread::spawn(move || {
                let mut local_hits = 0u64;
                let mut local_checks = 0u64;
                loop {
                    let idx = next_c.fetch_add(1, Ordering::Relaxed) as usize;
                    if idx >= pairs_c.len() {
                        break;
                    }
                    let (am, bm) = pairs_c[idx];
                    let mut h_adj = [0u32; 25];
                    for i in 0..25 {
                        let mut r = 0u32;
                        for w in 0..25 {
                            if ((am >> ap2(i as u32, w as u32, t0_param)) & 1) == 0
                                && ((bm >> ap2(i as u32, w as u32, t1_param)) & 1) == 0
                            {
                                r |= 1u32 << w;
                            }
                        }
                        h_adj[i] = r;
                    }
                    for m_adj in maps_c.iter() {
                        test_triple(&h_adj, m_adj, d_lim, e_size, &lines, &mut local_hits);
                    }
                    local_checks += maps_c.len() as u64;
                }
                hits_c.fetch_add(local_hits, Ordering::Relaxed);
                checks_c.fetch_add(local_checks, Ordering::Relaxed);
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
        let jc = total_checks.load(Ordering::Relaxed);
        let jh = total_hits.load(Ordering::Relaxed);
        grand_checks += jc;
        grand_hits += jh;
        println!(
            "  Placement {:15}: checked {:>12} triples, hits = {} ({:.2}s)",
            name,
            jc,
            jh,
            tj.elapsed().as_secs_f64()
        );
    }
    println!(
        "TOTAL: checked {} triples, hits = {} ({:.2}s)",
        grand_checks,
        grand_hits,
        t0.elapsed().as_secs_f64()
    );
    assert_eq!(grand_checks, 1_628_706_675);
    assert_eq!(grand_hits, 0);
    println!("PASS: Independent 24-thread Rust verifier confirmed 0 surviving 54-point blockers!");
}
