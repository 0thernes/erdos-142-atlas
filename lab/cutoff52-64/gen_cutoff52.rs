// SPDX-License-Identifier: Apache-2.0
// Multi-threaded block-checkpoint certificate generator for k=3, D=52, p=14, q=65.
// Uses exact (D-recent, D-blocked) compression (formalized in lean/Cutoff52Plateau.lean),
// emits canonical AP3BLOCK binary sorted by (recent, blocked), and verifies closure.
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

#[inline(always)]
fn step_k3(d: usize, key: u128, gap: usize) -> Option<u128> {
    debug_assert!(d >= 1 && d <= 64);
    let mask_d: u64 = if d == 64 { u64::MAX } else { (1u64 << d) - 1 };
    let recent = key as u64;
    let blocked = (key >> 64) as u64;
    if gap <= d && ((blocked >> (gap - 1)) & 1) != 0 {
        return None;
    }
    // New pending endpoints created with the newly placed site as middle term:
    // an older occupied site at age i < D now sits at age (gap + i), so it blocks
    // future offset e = gap + i (stored at bit e - 1 = gap + i - 1), i.e., recent << (gap - 1).
    let new_blocked = if gap >= d {
        0u64
    } else {
        (blocked >> gap) | ((recent << (gap - 1)) & mask_d)
    };
    let new_recent = if gap >= d {
        1u64
    } else {
        ((recent << gap) | 1u64) & mask_d
    };
    Some((new_recent as u128) | ((new_blocked as u128) << 64))
}

fn walk_dfs(
    d: usize,
    p: u32,
    q: u32,
    max_score: u32,
    key: u128,
    score: u32,
    depth: usize,
    out: &mut HashMap<u128, u32>,
    visits: &mut u64,
    leaves: &mut u64,
    peak: &mut u32,
    aborted: &AtomicBool,
    visit_limit: u64,
) {
    *visits += 1;
    if score > *peak {
        *peak = score;
    }
    if score > max_score || *visits > visit_limit {
        aborted.store(true, Ordering::Relaxed);
        return;
    }
    if (*visits & 0xFFFF) == 0 && aborted.load(Ordering::Relaxed) {
        return;
    }
    if depth == 0 {
        *leaves += 1;
        let e = out.entry(key).or_insert(0);
        if score > *e {
            *e = score;
        }
        return;
    }
    let max_gap = (1 + (score - 1) / p) as usize;
    for gap in 1..=max_gap {
        if let Some(nkey) = step_k3(d, key, gap) {
            let nscore = score + q - p * (gap as u32);
            walk_dfs(
                d, p, q, max_score, nkey, nscore, depth - 1,
                out, visits, leaves, peak, aborted, visit_limit,
            );
            if aborted.load(Ordering::Relaxed) {
                return;
            }
        }
    }
}

fn expand_batch(
    d: usize,
    p: u32,
    q: u32,
    max_score: u32,
    threads: usize,
    batch: &[(u128, u32)],
    depth: usize,
    aborted: &AtomicBool,
    visit_budget: u64,
) -> (HashMap<u128, u32>, u64, u64, u32) {
    if batch.is_empty() {
        return (HashMap::new(), 0, 0, 0);
    }
    let n_threads = threads.min(batch.len()).max(1);
    let next_i = AtomicUsize::new(0);
    let global_visits = AtomicU64::new(0);
    let global_leaves = AtomicU64::new(0);
    let global_peak = AtomicU32::new(0);

    let partials: Vec<HashMap<u128, u32>> = thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let ni = &next_i;
            let gv = &global_visits;
            let gl = &global_leaves;
            let gp = &global_peak;
            let ab = aborted;
            handles.push(s.spawn(move || {
                let mut local_out: HashMap<u128, u32> = HashMap::new();
                let mut lp: u32 = 0;
                loop {
                    if ab.load(Ordering::Relaxed) {
                        break;
                    }
                    let i = ni.fetch_add(1, Ordering::Relaxed);
                    if i >= batch.len() {
                        break;
                    }
                    let (key, sc) = batch[i];
                    let used = gv.load(Ordering::Relaxed);
                    if used >= visit_budget {
                        ab.store(true, Ordering::Relaxed);
                        break;
                    }
                    let mut lv: u64 = 0;
                    let mut ll: u64 = 0;
                    walk_dfs(
                        d, p, q, max_score, key, sc, depth,
                        &mut local_out, &mut lv, &mut ll, &mut lp, ab, visit_budget - used,
                    );
                    gl.fetch_add(ll, Ordering::Relaxed);
                    if gv.fetch_add(lv, Ordering::Relaxed) + lv >= visit_budget {
                        ab.store(true, Ordering::Relaxed);
                    }
                }
                gp.fetch_max(lp, Ordering::Relaxed);
                local_out
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut merged: HashMap<u128, u32> = HashMap::new();
    for pm in partials {
        for (k, v) in pm {
            let e = merged.entry(k).or_insert(0);
            if v > *e {
                *e = v;
            }
        }
    }
    (
        merged,
        global_visits.load(Ordering::Relaxed),
        global_leaves.load(Ordering::Relaxed),
        global_peak.load(Ordering::Relaxed),
    )
}

fn write_ap3block(
    path: &str,
    d: u32,
    p: u32,
    q: u32,
    first: u32,
    block: u32,
    peak: u32,
    table: &HashMap<u128, u32>,
) {
    let mut rows: Vec<(u64, u64, u32)> = table
        .iter()
        .map(|(&k, &v)| (k as u64, (k >> 64) as u64, v))
        .collect();
    rows.sort_unstable_by_key(|&(rec, blk, _)| (rec, blk));

    let f = File::create(path).expect("create output certificate");
    let mut w = BufWriter::new(f);
    w.write_all(b"AP3BLOCK").unwrap();
    for &x in &[d, p, q, first, block, peak, rows.len() as u32] {
        w.write_all(&x.to_le_bytes()).unwrap();
    }
    for (rec, blk, sc) in rows {
        w.write_all(&rec.to_le_bytes()).unwrap();
        w.write_all(&blk.to_le_bytes()).unwrap();
        w.write_all(&sc.to_le_bytes()).unwrap();
    }
    w.flush().unwrap();
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 7 {
        eprintln!("usage: gen_cutoff52 D p q first_depth block_depth out.ap3 [threads=16]");
        std::process::exit(2);
    }
    let d: usize = args[1].parse().unwrap();
    let p: u32 = args[2].parse().unwrap();
    let q: u32 = args[3].parse().unwrap();
    let first_depth: usize = args[4].parse().unwrap();
    let block_depth: usize = args[5].parse().unwrap();
    let out_path = &args[6];
    let threads: usize = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(16);

    assert!(d >= 1 && d <= 64 && p >= 1 && q > p);
    let t0 = Instant::now();
    let aborted = AtomicBool::new(false);
    let max_score: u32 = 10_000;
    let max_visits: u64 = 50_000_000_000;

    let split_d = first_depth.min(5);
    let mut seeds: HashMap<u128, u32> = HashMap::new();
    let mut init_v = 0u64;
    let mut init_l = 0u64;
    let mut peak = q - p;
    walk_dfs(
        d, p, q, max_score, 1u128, q - p, split_d,
        &mut seeds, &mut init_v, &mut init_l, &mut peak, &aborted, max_visits,
    );
    let seed_vec: Vec<(u128, u32)> = seeds.into_iter().collect();
    let rem_first = first_depth - split_d;

    let mut table: HashMap<u128, u32> = HashMap::with_capacity(1 << 18);
    let mut frontier: Vec<(u128, u32)> = Vec::new();
    let (init_cp, v0, _, p0) = expand_batch(
        d, p, q, max_score, threads, &seed_vec, rem_first, &aborted, max_visits,
    );
    let mut total_visits = init_v + v0;
    peak = peak.max(p0);
    for (k, v) in init_cp {
        table.insert(k, v);
        frontier.push((k, v));
    }

    let mut round = 0usize;
    while !frontier.is_empty() && !aborted.load(Ordering::Relaxed) {
        round += 1;
        let (next_cp, vr, _, pr) = expand_batch(
            d, p, q, max_score, threads, &frontier, block_depth, &aborted, max_visits - total_visits,
        );
        total_visits += vr;
        peak = peak.max(pr);
        frontier.clear();
        for (k, v) in next_cp {
            match table.get_mut(&k) {
                Some(old) => {
                    if v > *old {
                        *old = v;
                        frontier.push((k, v));
                    }
                }
                None => {
                    table.insert(k, v);
                    frontier.push((k, v));
                }
            }
        }
    }
    assert!(!aborted.load(Ordering::Relaxed), "search hit limit");

    // Independent verification pass over root block + every stored checkpoint.
    let all_cp: Vec<(u128, u32)> = table.iter().map(|(&k, &v)| (k, v)).collect();
    let ver_ab = AtomicBool::new(false);
    let (v_init, vv0, vl0, vp0) = expand_batch(
        d, p, q, max_score, threads, &seed_vec, rem_first, &ver_ab, u64::MAX / 2,
    );
    for (k, v) in v_init {
        assert!(*table.get(&k).expect("root checkpoint missing") >= v);
    }
    let (v_next, vv1, vl1, vp1) = expand_batch(
        d, p, q, max_score, threads, &all_cp, block_depth, &ver_ab, u64::MAX / 2,
    );
    for (k, v) in v_next {
        assert!(*table.get(&k).expect("recurring checkpoint missing") >= v);
    }
    let ver_peak = peak.max(vp0).max(vp1);

    write_ap3block(
        out_path, d as u32, p, q, first_depth as u32, block_depth as u32, ver_peak, &table,
    );
    println!(
        "UPPER D={} p={} q={} first={} block={} checkpoints={} rounds={} gen_visits={} ver_visits={} ver_leaves={} max={} time={:.2}s file={}",
        d, p, q, first_depth, block_depth, table.len(), round,
        total_visits, init_v + vv0 + vv1, vl0 + vl1, ver_peak,
        t0.elapsed().as_secs_f64(), out_path
    );
}
