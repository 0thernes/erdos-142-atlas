// SPDX-License-Identifier: Apache-2.0
// Independent multi-threaded safe-Rust cross-verifier for Attack 18
// Same half-interval reduction as halves.cpp, with direct bit scans,
// explicit witness checks and a parallel top-level split. The controller
// compares stdout with the separate C++ run for the same total budget.
// This executable computes one table and does not perform that comparison.
//
// Compile: rustc -O halves_rust.rs -o halves_rust
// Usage:   halves_rust [MAX_DELETIONS]   (default 12)

#![forbid(unsafe_code)]
use std::env;
use std::process;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const H: usize = 32;
const W: usize = 182;
const N: usize = 365;

#[inline]
fn is_ap(a: usize, b: usize, c: usize) -> bool {
    a + b == 2 * c || a + c == 2 * b || b + c == 2 * a
}

#[derive(Copy, Clone, Default)]
struct Bits182 {
    w0: u64,
    w1: u64,
    w2: u64,
}

impl Bits182 {
    #[inline]
    fn set(&mut self, i: usize) {
        if i < 64 {
            self.w0 |= 1u64 << i;
        } else if i < 128 {
            self.w1 |= 1u64 << (i - 64);
        } else {
            self.w2 |= 1u64 << (i - 128);
        }
    }

    #[inline]
    fn count(self) -> u32 {
        self.w0.count_ones() + self.w1.count_ones() + self.w2.count_ones()
    }

    #[inline]
    fn difference_assign(&mut self, other: Bits182) {
        self.w0 &= !other.w0;
        self.w1 &= !other.w1;
        self.w2 &= !other.w2;
    }

    #[inline]
    fn pop_first(&mut self) -> Option<usize> {
        if self.w0 != 0 {
            let i = self.w0.trailing_zeros() as usize;
            self.w0 &= self.w0 - 1;
            Some(i)
        } else if self.w1 != 0 {
            let i = self.w1.trailing_zeros() as usize;
            self.w1 &= self.w1 - 1;
            Some(64 + i)
        } else if self.w2 != 0 {
            let i = self.w2.trailing_zeros() as usize;
            self.w2 &= self.w2 - 1;
            Some(128 + i)
        } else {
            None
        }
    }
}

struct Tables {
    left_pts: [usize; H],
    right_pts: [usize; H],
    seed_idx: [i32; N],
    // pair_ban[i][j] = extras x in [0, W) forming a 3-AP with L[i] and L[j] (j < i)
    pair_ban: Vec<Vec<Bits182>>,
    link: [u32; W],
    // left_extra_ban[x][i] = extras y in [0, W) forming a 3-AP with x and L[i]
    left_extra_ban: Vec<Vec<Bits182>>,
    // triple_ban[x][y] = extras z in [0, W) forming a 3-AP with x and y
    triple_ban: Vec<Vec<Bits182>>,
    // cross_req[x][i] = bitmask of j in 0..H where (x, L[i], R[j]) is 3-AP
    cross_req: Vec<[u32; H]>,
    // right_pair_req[x][y] = bitmask of j in 0..H where (x, y, R[j]) is 3-AP
    right_pair_req: Vec<Vec<u32>>,
    // right_edges[x] = list of 2-bit masks (1<<i)|(1<<j) where (x, R[i], R[j]) is 3-AP
    right_edges: Vec<Vec<u32>>,
    // greedy disjoint matching lower bound on right deletions forced by choosing x
    match_lb: [u32; W],
}

fn pack(r: &[Bits182]) -> Vec<Bits182> {
    let mut v = vec![Bits182::default(); 1024];
    for block in 0..4 {
        for i in 1usize..256 {
            let a = v[block*256+(i & (i-1))];
            let b = r[block*8+i.trailing_zeros() as usize];
            v[block*256+i] = Bits182 {w0:a.w0|b.w0,w1:a.w1|b.w1,w2:a.w2|b.w2};
        }
    }
    v
}

#[inline]
fn lookup(r: &[Bits182], keep: u32) -> Bits182 {
    let mut bits = Bits182::default();
    for (i, m) in keep.to_le_bytes().iter().enumerate() {
        let a = r[i*256 + *m as usize];
        bits.w0 |= a.w0;
        bits.w1 |= a.w1;
        bits.w2 |= a.w2;
    }
    bits
}

impl Tables {
    fn build() -> Self {
        let mut left_pts = [0usize; H];
        let mut right_pts = [0usize; H];
        let mut seed_idx = [-1i32; N];
        for i in 0..H {
            let mut val = 0usize;
            let mut p3 = 1usize;
            for bit in 0..5 {
                if (i >> bit) & 1 != 0 {
                    val += p3;
                }
                p3 *= 3;
            }
            left_pts[i] = val;
            right_pts[i] = val + 243;
            seed_idx[left_pts[i]] = i as i32;
            seed_idx[right_pts[i]] = (i + H) as i32;
        }
        // Independent check: seed is 3-AP-free and symmetric around 182
        for i in 0..H {
            assert_eq!(left_pts[i] + right_pts[H - 1 - i], 364);
        }
        for x in 0..N {
            if seed_idx[x] >= 0 {
                for y in (x + 1)..N {
                    if seed_idx[y] >= 0 && 2 * y - x < N && seed_idx[2 * y - x] >= 0 {
                        panic!("Seed contains 3-AP ({}, {}, {})", x, y, 2 * y - x);
                    }
                }
            }
        }

        let mut pair_ban = vec![vec![Bits182::default(); H]; H];
        let mut left_extra_ban = vec![[Bits182::default(); H]; W];
        let mut triple_ban = vec![vec![Bits182::default(); W]; W];
        let mut cross_req = vec![[0u32; H]; W];
        let mut right_pair_req = vec![vec![0u32; W]; W];
        let mut right_edges = vec![Vec::new(); W];
        let mut match_lb = [0u32; W];

        for x in 0..W {
            let mut used = 0u32;
            for i in 0..H {
                for j in 0..i {
                    if is_ap(x, left_pts[i], left_pts[j]) {
                        pair_ban[i][j].set(x);
                    }
                    if is_ap(x, right_pts[i], right_pts[j]) {
                        let e = (1u32 << i) | (1u32 << j);
                        right_edges[x].push(e);
                        if (used & e) == 0 {
                            used |= e;
                            match_lb[x] += 1;
                        }
                    }
                }
                for j in 0..H {
                    if is_ap(x, left_pts[i], right_pts[j]) {
                        cross_req[x][i] |= 1u32 << j;
                    }
                }
                for y in 0..W {
                    if y != x {
                        if is_ap(x, y, left_pts[i]) {
                            left_extra_ban[x][i].set(y);
                        }
                        if is_ap(x, y, right_pts[i]) {
                            right_pair_req[x][y] |= 1u32 << i;
                        }
                    }
                }
            }
            for y in 0..W {
                if y != x {
                    for z in 0..W {
                        if is_ap(x, y, z) {
                            triple_ban[x][y].set(z);
                        }
                    }
                }
            }
        }

        // Compress four tables of eight sites for the inner loops.
        let pair_ban = pair_ban.iter().map(|r| pack(r)).collect();
        let left_extra_ban = left_extra_ban.iter().map(|r| pack(r)).collect();
        let mut link = [0u32; W];
        for x in 0..W {
            let mut rights = 0;
            for i in 0..H {
                let t = cross_req[x][i];
                if t != 0 {
                    assert!(x >= 122 && t.is_power_of_two() && (t & rights)==0);
                    rights |= t;
                    link[x] |= 1u32 << i;
                }
            }
        }
        Self {
            link,
            left_pts,
            right_pts,
            seed_idx,
            pair_ban,
            left_extra_ban,
            triple_ban,
            cross_req,
            right_pair_req,
            right_edges,
            match_lb,
        }
    }

    #[inline]
    fn ban_for_new_left(&self, pos: usize, keep: u32) -> Bits182 {
        lookup(&self.pair_ban[pos],keep)
    }

    #[inline]
    fn ban_extra_left(&self,x:usize,keep:u32) -> Bits182 {
        lookup(&self.left_extra_ban[x],keep)
    }

    // Discard a singleton when its own distinct obligations exceed b.
    // Each disjoint pair forbidden by a retained left site then loses
    // at least one more place. Never subtract for overlapping pairs.
    fn feasible(&self,keep:u32,v:&mut Bits182,k:usize,b:u32)->bool {
        let mut mid = (v.w1 >> 58) | (v.w2 << 6);
        while mid!=0 {
            let i=mid.trailing_zeros() as usize;
            mid &= mid-1;
            if (self.link[122+i] & keep).count_ones()>b {
                if i<6 { v.w1 &= !(1u64 << (58+i)); }
                else { v.w2 &= !(1u64 << (i-6)); }
            }
        }
        let mut remaining=*v;
        let mut capacity=remaining.count() as usize;
        if capacity<=k {return false;}
        while let Some(x)=remaining.pop_first(){
            let conflict=self.ban_extra_left(x,keep);
            let a=remaining.w0 & conflict.w0;
            let b=remaining.w1 & conflict.w1;
            let c=remaining.w2 & conflict.w2;
            if a!=0 {remaining.w0 ^= a & a.wrapping_neg();}
            else if b!=0 {remaining.w1 ^= b & b.wrapping_neg();}
            else if c!=0 {remaining.w2 ^= c & c.wrapping_neg();}
            else {continue;}
            capacity-=1;
            if capacity<=k {return false;}
        }
        true
    }

    #[inline]
    fn cross_mask(&self, x: usize, keep: u32) -> u32 {
        let mut out = 0u32;
        let mut m = keep & self.link[x];
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            out |= self.cross_req[x][i];
        }
        out
    }
}

#[derive(Default)]
struct Counts {
    halves: u64,
    subsets: u64,
    assignments: u64,
    finishes: u64,
}

fn complete(a: &mut Vec<usize>, avail: &[usize], cnt: &mut Counts) {
    cnt.finishes += 1;
    if a.len() == 65 {
        let mut sorted = a.clone();
        sorted.sort_unstable();
        for i in 0..65 {
            for j in 0..i {
                assert_ne!(sorted[i], sorted[j]);
                for t in 0..j {
                    assert!(!is_ap(sorted[i], sorted[j], sorted[t]));
                }
            }
        }
        eprintln!("WITNESS FOUND: {:?}", sorted);
        process::exit(7);
    }
    let mut i = 0;
    while i < avail.len() && a.len() + avail.len() - i >= 65 {
        let x = avail[i];
        let mut next = Vec::new();
        for &z in &avail[(i + 1)..] {
            let mut ok = true;
            for &y in a.iter() {
                if is_ap(x, y, z) {
                    ok = false;
                    break;
                }
            }
            if ok {
                next.push(z);
            }
        }
        a.push(x);
        complete(a, &next, cnt);
        a.pop();
        i += 1;
    }
}

fn ready(tab: &Tables, keep: u32, gone: u32, chosen: &[usize], k: usize, cnt: &mut Counts) {
    cnt.assignments += 1;
    let mut a = Vec::with_capacity(65);
    for i in 0..H {
        if (keep & (1u32 << i)) != 0 {
            a.push(tab.left_pts[i]);
        }
        if (gone & (1u32 << i)) == 0 {
            a.push(tab.right_pts[i]);
        }
    }
    for i in 0..=k {
        a.push(chosen[i]);
    }
    let mut bad = [false; N];
    for &x in &a {
        bad[x] = true;
        for &y in &a {
            if y != x {
                if 2 * x >= y && 2 * x - y < N {
                    bad[2 * x - y] = true;
                }
                if (x + y) % 2 == 0 {
                    bad[(x + y) / 2] = true;
                }
            }
        }
    }
    let mut avail = Vec::new();
    for x in 0..N {
        if tab.seed_idx[x] < 0 && !bad[x] {
            avail.push(x);
        }
    }
    if a.len() + avail.len() >= 65 {
        complete(&mut a, &avail, cnt);
    }
}

fn free_choices(
    tab: &Tables,
    keep: u32,
    gone: u32,
    mut optional: u32,
    chosen: &[usize],
    k: usize,
    b: u32,
    cnt: &mut Counts,
) {
    ready(tab, keep, gone, chosen, k, cnt);
    if gone.count_ones() == b {
        return;
    }
    while optional != 0 {
        let m = optional & optional.wrapping_neg();
        optional ^= m;
        free_choices(tab, keep, gone | m, optional, chosen, k, b, cnt);
    }
}

fn cover(
    tab: &Tables,
    keep: u32,
    gone: u32,
    fixed: u32,
    chosen: &[usize],
    k: usize,
    b: u32,
    cnt: &mut Counts,
) {
    if gone.count_ones() > b {
        return;
    }
    for i in 0..=k {
        for &e in &tab.right_edges[chosen[i]] {
            if (e & gone) == 0 {
                let opt = e & !fixed;
                if opt == 0 {
                    return;
                }
                let u = opt & opt.wrapping_neg();
                cover(tab, keep, gone | u, fixed, chosen, k, b, cnt);
                if opt != u {
                    cover(tab, keep, gone | (opt ^ u), fixed | u, chosen, k, b, cnt);
                }
                return;
            }
        }
    }
    free_choices(tab, keep, gone, !(gone | fixed), chosen, k, b, cnt);
}

fn add_left(
    tab: &Tables,
    keep: u32,
    mut v: Bits182,
    n: usize,
    forced: u32,
    chosen: &mut [usize; 32],
    k: usize,
    b: u32,
    cnt: &mut Counts,
) {
    if n == k + 1 {
        cnt.subsets += 1;
        cover(tab, keep, forced, 0, chosen, k, b, cnt);
        return;
    }
    while (v.count() as usize) + n >= k + 1 {
        let x = match v.pop_first() {
            Some(val) => val,
            None => break,
        };
        let mut req = forced | tab.cross_mask(x, keep);
        for i in 0..n {
            req |= tab.right_pair_req[x][chosen[i]];
        }
        if req.count_ones() > b {
            continue;
        }
        let mut rem = v;
        rem.difference_assign(tab.ban_extra_left(x, keep));
        for i in 0..n {
            rem.difference_assign(tab.triple_ban[x][chosen[i]]);
        }
        chosen[n] = x;
        add_left(tab, keep, rem, n + 1, req, chosen, k, b, cnt);
    }
}

fn select_left(
    tab: &Tables,
    pos: usize,
    d: usize,
    keep: u32,
    mut v: Bits182,
    k: usize,
    b: u32,
    chosen: &mut [usize; 32],
    cnt: &mut Counts,
) {
    if (v.count() as usize) <= k {
        return;
    }
    if pos == H {
        cnt.halves += 1;
        if k >= 5 && !tab.feasible(keep,&mut v,k,b) { return; }
        add_left(tab, keep, v, 0, 0, chosen, k, b, cnt);
        return;
    }
    if d < k {
        select_left(tab, pos + 1, d + 1, keep, v, k, b, chosen, cnt);
    }
    if k - d < H - pos {
        v.difference_assign(tab.ban_for_new_left(pos, keep));
        select_left(tab, pos + 1, d, keep | (1u32 << pos), v, k, b, chosen, cnt);
    }
}

fn collect_prefix_tasks(
    tab: &Tables,
    pos: usize,
    split_depth: usize,
    d: usize,
    keep: u32,
    mut v: Bits182,
    k: usize,
    out: &mut Vec<(usize, usize, u32, Bits182)>,
) {
    if (v.count() as usize) <= k {
        return;
    }
    if pos == split_depth {
        out.push((pos, d, keep, v));
        return;
    }
    if d < k {
        collect_prefix_tasks(tab, pos + 1, split_depth, d + 1, keep, v, k, out);
    }
    if k - d < H - pos {
        v.difference_assign(tab.ban_for_new_left(pos, keep));
        collect_prefix_tasks(tab, pos + 1, split_depth, d, keep | (1u32 << pos), v, k, out);
    }
}

fn main() {
    let lim: usize = env::args()
        .nth(1)
        .map(|s| s.parse().expect("integer 0..=14"))
        .unwrap_or(12);
    assert!(lim <= 14);
    let args: Vec<_> = env::args().skip(2).map(|s| s.parse::<usize>().expect("number")).collect();
    let (start, end, shard) = match args.as_slice() {
        [] => (0, lim, None),
        &[lo, hi] => (lo, hi, None),
        &[lo, hi, prefix] if lo >= 7 && prefix < 32 => (lo, hi, Some(prefix as u32)),
        _ => panic!("MAX_DELETIONS [START END [KEEP_LOW5]]"),
    };
    assert!(start <= end && end <= lim);

    let t_start = Instant::now();
    let tab = Arc::new(Tables::build());
    let nthreads = thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(2);

    println!("max_deletions {}", lim);
    println!("left_del viable_masks forced_fit_33 right_completions tail_nodes");

    if let Some(p) = shard { println!("keep_low5 {}", p); }
    for k in start..=end {
        let b = (lim - k) as u32;
        let mut init_v = Bits182::default();
        for x in 0..W {
            if tab.seed_idx[x] < 0 && tab.match_lb[x] <= b {
                init_v.set(x);
            }
        }

        let split_depth = if k >= 7 { 10 } else { 0 };
        let mut tasks = Vec::new();
        collect_prefix_tasks(&tab, 0, split_depth, 0, 0, init_v, k, &mut tasks);

        if let Some(p) = shard {
            assert!(split_depth >= 5);
            tasks.retain(|&(_, _, keep, _)| keep & 31 == p);
        }
        if tasks.len() <= 1 {
            let mut chosen = [0usize; 32];
            let mut cnt = Counts::default();
            for (pos, d, keep, v) in tasks {
                select_left(&tab, pos, d, keep, v, k, b, &mut chosen, &mut cnt);
            }
            println!(
                "{} {} {} {} {}",
                k, cnt.halves, cnt.subsets, cnt.assignments, cnt.finishes
            );
        } else {
            let tasks = Arc::new(tasks);
            let next_idx = Arc::new(AtomicU64::new(0));
            let mut handles = Vec::new();
            let workers = nthreads.min(tasks.len());
            for _ in 0..workers {
                let tab_c = Arc::clone(&tab);
                let tasks_c = Arc::clone(&tasks);
                let idx_c = Arc::clone(&next_idx);
                handles.push(thread::spawn(move || {
                    let mut chosen = [0usize; 32];
                    let mut cnt = Counts::default();
                    loop {
                        let idx = idx_c.fetch_add(1, Ordering::Relaxed) as usize;
                        if idx >= tasks_c.len() {
                            break;
                        }
                        let (pos, d, keep, v) = tasks_c[idx];
                        select_left(&tab_c, pos, d, keep, v, k, b, &mut chosen, &mut cnt);
                    }
                    cnt
                }));
            }
            let mut total = Counts::default();
            for h in handles {
                let c = h.join().unwrap();
                total.halves += c.halves;
                total.subsets += c.subsets;
                total.assignments += c.assignments;
                total.finishes += c.finishes;
            }
            println!(
                "{} {} {} {} {}",
                k, total.halves, total.subsets, total.assignments, total.finishes
            );
        }
    }
    if shard.is_none() && start == 0 && end == lim {
        println!("EXHAUSTED");
    } else {
        println!("PARTIAL");
    }
    eprintln!(
        "Finished with {} threads at total deletion budget {} in {:.2}s.",
        nthreads,
        lim,
        t_start.elapsed().as_secs_f64()
    );
}
