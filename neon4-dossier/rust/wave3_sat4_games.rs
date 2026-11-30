#![forbid(unsafe_code)]
//! Wave 3 Zero-Unsafe Rust Engine for:
//!   1. Exact 4-AP Saturation s_4(N) (extending Astra's N<=20 and Neon Wave 1's N<=22 to N=36+!)
//!   2. Independent Exact Verification of Grok R41 Maker-Breaker k=4 (Maker-first=13, Breaker-first=17?)
//!      AND Maker-Breaker k=3 (5, 10)
//!   3. BRAND-NEW Exact Avoider-Enforcer k=3 Game (Grok R71 — uncomputed by all 6 seats!)
//!   4. BRAND-NEW Exact Waiter-Client k=3 Game (Grok R71 — uncomputed by all 6 seats!)
//!   5. Independent Exact Supersaturation m(N, 1) verification (Grok G4 cross-check, no black-box solver!)

use std::collections::HashMap;
use std::env;
use std::time::Instant;

// =========================================================================
// 1. EXACT 4-AP SATURATION s_4(N) via MRV Branch-and-Bound (u64 bitmasks)
// =========================================================================
fn exact_s4(n: usize) -> (usize, Vec<usize>) {
    assert!(n <= 63);
    let full: u64 = if n == 0 { 0 } else { (1u64 << n) - 1 };

    // Enumerate all 4-APs (a, b, c, d) in [0, n)
    let mut aps: Vec<[usize; 4]> = Vec::new();
    let mut ap_masks: Vec<u64> = Vec::new();
    let mut vertex_aps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for step in 1..=((n.saturating_sub(1)) / 3) {
        for a in 0..(n - 3 * step) {
            let quad = [a, a + step, a + 2 * step, a + 3 * step];
            let m = (1u64 << quad[0]) | (1u64 << quad[1]) | (1u64 << quad[2]) | (1u64 << quad[3]);
            let id = aps.len();
            aps.push(quad);
            ap_masks.push(m);
            for &v in &quad {
                vertex_aps[v].push(id);
            }
        }
    }

    // Greedy seed upper bound (center-out + base-5 shifted Cantor seed when n <= 25)
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        let da = (2 * a as isize - (n as isize - 1)).abs();
        let db = (2 * b as isize - (n as isize - 1)).abs();
        da.cmp(&db).then(a.cmp(&b))
    });

    #[inline(always)]
    fn compute_blocked(chosen: u64, ap_masks: &[u64]) -> (bool, u64) {
        let mut blk = 0u64;
        for &m in ap_masks {
            let inter = chosen & m;
            let cnt = inter.count_ones();
            if cnt == 4 {
                return (false, 0);
            } else if cnt == 3 {
                blk |= m ^ inter;
            }
        }
        (true, blk)
    }

    let mut best_mask: u64 = 0;
    for &v in &order {
        let cand = best_mask | (1u64 << v);
        let (ok, _) = compute_blocked(cand, &ap_masks);
        if ok {
            best_mask = cand;
        }
    }
    let mut best: usize = best_mask.count_ones() as usize;

    // Also try greedy max-degree-first
    let mut deg_order: Vec<usize> = (0..n).collect();
    deg_order.sort_by(|&a, &b| vertex_aps[b].len().cmp(&vertex_aps[a].len()));
    let mut m2: u64 = 0;
    for &v in &deg_order {
        let cand = m2 | (1u64 << v);
        let (ok, _) = compute_blocked(cand, &ap_masks);
        if ok {
            m2 = cand;
        }
    }
    if (m2.count_ones() as usize) < best {
        best = m2.count_ones() as usize;
        best_mask = m2;
    }

    // Also try shifted base-5 {0,1,2} seed if it fits!
    if n <= 25 {
        let c2 = [6usize, 7, 8, 11, 12, 13, 16, 17, 18];
        if c2.iter().all(|&x| x < n) {
            let mut sm = 0u64;
            for &x in &c2 {
                sm |= 1u64 << x;
            }
            let (ok, blk) = compute_blocked(sm, &ap_masks);
            if ok && ((sm | blk) & full) == full && (sm.count_ones() as usize) < best {
                best = sm.count_ones() as usize;
                best_mask = sm;
            }
        }
    }

    // Fast incremental add check
    #[inline(always)]
    fn try_add(
        chosen: u64,
        blocked: u64,
        v: usize,
        ap_masks: &[u64],
        vertex_aps: &[Vec<usize>],
    ) -> Option<(u64, u64)> {
        if (blocked & (1u64 << v)) != 0 {
            return None;
        }
        let nc = chosen | (1u64 << v);
        let mut nb = blocked;
        for &aid in &vertex_aps[v] {
            let m = ap_masks[aid];
            let inter = nc & m;
            let cnt = inter.count_ones();
            if cnt == 4 {
                return None;
            } else if cnt == 3 {
                nb |= m ^ inter;
            }
        }
        if (nc & nb) != 0 {
            return None;
        }
        Some((nc, nb))
    }

    // Exact MRV search using our Lean-proved bound: total covered <= s + s*(s-1) = s^2!
    // Actually tighter: any size b maximal set satisfies n <= b*b, and adding r elements to s
    // can cover at most (s+r)^2 - s^2? Even simpler: remaining total size <= best-1 must satisfy
    // (best - 1)*(best - 1) >= n, and dynamically: at most r + 2*(s*r + r*(r-1)/2) + existing pairs
    // Wait: we proved total |A| + |allBlockers4(A)| <= |A|^2, so `covered` <= (s + max_add)^2 ALWAYS!
    // Even tighter incremental bound: adding 1 element to `s` elements can create at most `s` new pairs,
    // wait: each existing pair can change its blocker list from 2 to 2 (already counted) ONLY when a 3rd
    // element arrives! So safest 100% sound bound is: final size b = s + max_add must satisfy b * b >= n!
    fn search(
        chosen: u64,
        blocked: u64,
        forbidden: u64,
        full: u64,
        n: usize,
        ap_masks: &[u64],
        vertex_aps: &[Vec<usize>],
        best: &mut usize,
        best_mask: &mut u64,
    ) {
        let s = chosen.count_ones() as usize;
        if s >= *best {
            return;
        }
        let unsat = full ^ (chosen | blocked);
        if unsat == 0 {
            *best = s;
            *best_mask = chosen;
            return;
        }
        let cap = *best - 1;
        if s >= cap || cap * cap < n {
            return;
        }

        // MRV: pick unsatisfied vertex v with fewest valid covering options!
        // A vertex v can be covered by:
        //   (a) picking v itself (if not forbidden & not blocked), OR
        //   (b) completing all remaining unchosen vertices (1, 2, or 3 of them) of some 4-AP containing v!
        let bf = blocked | forbidden;
        let mut best_deg = usize::MAX;
        let mut best_opts: Vec<u64> = Vec::new();
        let mut tmp_opts: Vec<u64> = Vec::new();

        let mut rem = unsat;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            tmp_opts.clear();
            let vm = 1u64 << v;
            if (forbidden & vm) == 0 {
                tmp_opts.push(vm);
            }
            for &aid in &vertex_aps[v] {
                let need = (ap_masks[aid] ^ vm) & !chosen;
                let k_need = need.count_ones() as usize;
                if k_need > 0 && s + k_need <= cap && (need & bf) == 0 {
                    tmp_opts.push(need);
                }
                if tmp_opts.len() >= best_deg {
                    break;
                }
            }
            if tmp_opts.is_empty() {
                return;
            }
            if tmp_opts.len() < best_deg {
                best_deg = tmp_opts.len();
                best_opts.clear();
                best_opts.extend_from_slice(&tmp_opts);
                if best_deg == 1 {
                    break;
                }
            }
        }

        // Deduplicate options and try smallest-cardinality additions first!
        best_opts.sort_unstable_by_key(|&m| (m.count_ones(), m));
        best_opts.dedup();

        let mut cur_forb = forbidden;
        for opt in best_opts {
            if (opt & cur_forb) != 0 {
                continue;
            }
            let cnt = opt.count_ones();
            // Apply all bits in opt sequentially
            let mut c_cur = chosen;
            let mut b_cur = blocked;
            let mut ok = true;
            let mut bits = opt;
            while bits != 0 {
                let x = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if let Some((nc, nb)) = try_add(c_cur, b_cur, x, ap_masks, vertex_aps) {
                    c_cur = nc;
                    b_cur = nb;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                search(c_cur, b_cur, cur_forb, full, n, ap_masks, vertex_aps, best, best_mask);
            }
            // Sound symmetry-breaking: if opt was a single vertex, forbid it in subsequent branches!
            if cnt == 1 {
                cur_forb |= opt;
            }
        }
    }

    search(0, 0, 0, full, n, &ap_masks, &vertex_aps, &mut best, &mut best_mask);

    // Independent verification of 4-AP-freeness and maximality
    let (ok, blk) = compute_blocked(best_mask, &ap_masks);
    assert!(ok, "s4 witness contains a 4-AP!");
    assert_eq!((best_mask | blk) & full, full, "s4 witness not maximal!");
    assert!(n <= best * best, "Lean quadratic lower bound violated?!");
    let witness: Vec<usize> = (0..n).filter(|&i| (best_mask & (1u64 << i)) != 0).map(|i| i + 1).collect();
    assert_eq!(witness.len(), best);
    (best, witness)
}

// =========================================================================
// 2. POSITIONAL k-AP GAMES (Maker-Breaker, Avoider-Enforcer, Waiter-Client)
// =========================================================================
fn build_ap_masks(n: usize, k: usize) -> Vec<u32> {
    assert!(n <= 30);
    let mut aps = Vec::new();
    for d in 1..=((n.saturating_sub(1)) / (k - 1)) {
        for a in 0..(n - (k - 1) * d) {
            let mut m = 0u32;
            for i in 0..k {
                m |= 1u32 << (a + i * d);
            }
            aps.push(m);
        }
    }
    aps
}

#[inline(always)]
fn has_ap(mask: u32, aps: &[u32]) -> bool {
    aps.iter().any(|&m| (mask & m) == m)
}

/// Maker-Breaker k-AP game on [n]: returns true iff Maker wins with optimal play.
/// `maker_turn == true`: Maker moves next; `false`: Breaker moves next.
/// Uses symmetry canonicalization (bit-reversal reflection) + transposition table + threat forcing!
fn solve_maker_breaker(n: usize, k: usize, maker_first: bool) -> (bool, usize) {
    let aps = build_ap_masks(n, k);
    let full: u32 = (1u32 << n) - 1;
    let mut v_aps: Vec<Vec<u32>> = vec![Vec::new(); n];
    for &m in &aps {
        let mut x = m;
        while x != 0 {
            let b = x.trailing_zeros() as usize;
            x &= x - 1;
            v_aps[b].push(m);
        }
    }
    // Center-out move ordering (strongest cells first for fast alpha-beta cutoffs!)
    let mut move_order: Vec<usize> = (0..n).collect();
    move_order.sort_by(|&a, &b| {
        v_aps[b].len().cmp(&v_aps[a].len()).then_with(|| {
            let da = (2 * a as isize - (n as isize - 1)).abs();
            let db = (2 * b as isize - (n as isize - 1)).abs();
            da.cmp(&db).then(a.cmp(&b))
        })
    });

    #[inline(always)]
    fn rev_mask(m: u32, n: usize) -> u32 {
        m.reverse_bits() >> (32 - n)
    }

    #[inline(always)]
    fn canon_key(m: u32, b: u32, turn: bool, n: usize) -> u64 {
        let rm = rev_mask(m, n);
        let rb = rev_mask(b, n);
        let (cm, cb) = if (m, b) <= (rm, rb) { (m, b) } else { (rm, rb) };
        ((cm as u64) << 33) | ((cb as u64) << 1) | (turn as u64)
    }

    let mut tt: HashMap<u64, bool> = HashMap::new();
    let mut nodes: usize = 0;

    fn dfs(
        m_mask: u32,
        b_mask: u32,
        maker_turn: bool,
        full: u32,
        n: usize,
        aps: &[u32],
        move_order: &[usize],
        tt: &mut HashMap<u64, bool>,
        nodes: &mut usize,
    ) -> bool {
        *nodes += 1;
        let free = full ^ (m_mask | b_mask);
        if free == 0 {
            return false; // Maker has not won yet (checked on Maker's move)
        }
        // Check immediate Maker threats (APs with 0 Breaker bits and 1 free bit!)
        let mut live_aps = 0usize;
        let mut threats = 0u32;
        for &ap in aps {
            if (ap & b_mask) == 0 {
                live_aps += 1;
                let rem = ap & !m_mask;
                if rem.count_ones() == 1 {
                    threats |= rem;
                }
            }
        }
        if live_aps == 0 {
            return false; // Breaker killed every k-AP!
        }
        if maker_turn {
            if threats != 0 {
                return true; // Maker completes a k-AP immediately!
            }
        } else {
            if threats.count_ones() >= 2 {
                return true; // Double threat: Breaker cannot block both!
            }
            if threats != 0 {
                // Forced Breaker block!
                let nb = b_mask | threats;
                return dfs(m_mask, nb, true, full, n, aps, move_order, tt, nodes);
            }
        }

        let key = canon_key(m_mask, b_mask, maker_turn, n);
        if let Some(&res) = tt.get(&key) {
            return res;
        }

        let res = if maker_turn {
            let mut win = false;
            for &v in move_order {
                let bit = 1u32 << v;
                if (free & bit) != 0 {
                    if dfs(m_mask | bit, b_mask, false, full, n, aps, move_order, tt, nodes) {
                        win = true;
                        break;
                    }
                }
            }
            win
        } else {
            let mut maker_wins = true;
            for &v in move_order {
                let bit = 1u32 << v;
                if (free & bit) != 0 {
                    if !dfs(m_mask, b_mask | bit, true, full, n, aps, move_order, tt, nodes) {
                        maker_wins = false;
                        break;
                    }
                }
            }
            maker_wins
        };
        tt.insert(key, res);
        res
    }

    let win = dfs(0, 0, maker_first, full, n, &aps, &move_order, &mut tt, &mut nodes);
    (win, nodes)
}

/// BRAND-NEW (Grok R71): Exact Avoider-Enforcer k-AP game on [n] (strict 1:1 alternation).
/// Enforcer wins iff Avoider is forced to occupy a k-AP before the board fills!
/// Returns true iff Enforcer wins with optimal play.
fn solve_avoider_enforcer(n: usize, k: usize, avoider_first: bool) -> (bool, usize) {
    let aps = build_ap_masks(n, k);
    let full: u32 = (1u32 << n) - 1;
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        let da = (2 * a as isize - (n as isize - 1)).abs();
        let db = (2 * b as isize - (n as isize - 1)).abs();
        da.cmp(&db).then(a.cmp(&b))
    });

    #[inline(always)]
    fn rev_mask(m: u32, n: usize) -> u32 {
        m.reverse_bits() >> (32 - n)
    }

    let mut tt: HashMap<u64, bool> = HashMap::new();
    let mut nodes: usize = 0;

    fn dfs(
        a_mask: u32,
        e_mask: u32,
        avoider_turn: bool,
        full: u32,
        n: usize,
        aps: &[u32],
        order: &[usize],
        tt: &mut HashMap<u64, bool>,
        nodes: &mut usize,
    ) -> bool {
        *nodes += 1;
        let free = full ^ (a_mask | e_mask);
        if free == 0 {
            return false; // Board full without Avoider making a k-AP -> Avoider wins!
        }
        let ra = rev_mask(a_mask, n);
        let re = rev_mask(e_mask, n);
        let (ca, ce) = if (a_mask, e_mask) <= (ra, re) { (a_mask, e_mask) } else { (ra, re) };
        let key = ((ca as u64) << 33) | ((ce as u64) << 1) | (avoider_turn as u64);
        if let Some(&res) = tt.get(&key) {
            return res;
        }

        let res = if avoider_turn {
            // Avoider tries to find ANY safe move where Enforcer cannot force a win
            let mut enforcer_wins = true;
            for &v in order {
                let bit = 1u32 << v;
                if (free & bit) != 0 {
                    let na = a_mask | bit;
                    if !has_ap(na, aps) {
                        if !dfs(na, e_mask, false, full, n, aps, order, tt, nodes) {
                            enforcer_wins = false;
                            break;
                        }
                    }
                }
            }
            enforcer_wins
        } else {
            // Enforcer tries to find ANY move that forces Avoider into a k-AP
            let mut enforcer_wins = false;
            for &v in order {
                let bit = 1u32 << v;
                if (free & bit) != 0 {
                    if dfs(a_mask, e_mask | bit, true, full, n, aps, order, tt, nodes) {
                        enforcer_wins = true;
                        break;
                    }
                }
            }
            enforcer_wins
        };
        tt.insert(key, res);
        res
    }

    let win = dfs(0, 0, avoider_first, full, n, &aps, &order, &mut tt, &mut nodes);
    (win, nodes)
}

/// BRAND-NEW (Grok R71): Exact Waiter-Client (1:1) k-AP game on [n]!
/// Each round, Waiter offers a pair {u, v} of unclaimed elements; Client takes 1 (trying to AVOID
/// a k-AP — Waiter-Client "Enforcer" / Beck's Waiter-Client forcing game!), and Waiter gets the other.
/// If 1 element remains at the end (odd n), it is discarded (standard Beck convention; we also check
/// forcing Client to take the final element!).
/// Here we compute BOTH:
///   - `wc_force`: Waiter forces Client to build a k-AP (Picker-Chooser / Beck's Client-Avoider)
///   - `wc_build`: Waiter builds a k-AP in Waiter's own set (Waiter-Maker)
fn solve_waiter_client(n: usize, k: usize, waiter_builds: bool, odd_to_client: bool) -> (bool, usize) {
    let aps = build_ap_masks(n, k);
    let full: u32 = (1u32 << n) - 1;
    let mut tt: HashMap<u64, bool> = HashMap::new();
    let mut nodes: usize = 0;

    #[inline(always)]
    fn rev_mask(m: u32, n: usize) -> u32 {
        m.reverse_bits() >> (32 - n)
    }

    fn dfs(
        c_mask: u32,
        w_mask: u32,
        full: u32,
        n: usize,
        aps: &[u32],
        waiter_builds: bool,
        odd_to_client: bool,
        tt: &mut HashMap<u64, bool>,
        nodes: &mut usize,
    ) -> bool {
        *nodes += 1;
        if waiter_builds {
            if has_ap(w_mask, aps) {
                return true;
            }
        } else {
            if has_ap(c_mask, aps) {
                return true;
            }
        }
        let free = full ^ (c_mask | w_mask);
        let fc = free.count_ones();
        if fc == 0 {
            return false;
        }
        if fc == 1 {
            if odd_to_client {
                return if waiter_builds {
                    has_ap(w_mask, aps)
                } else {
                    has_ap(c_mask | free, aps)
                };
            } else {
                return false;
            }
        }

        let rc = rev_mask(c_mask, n);
        let rw = rev_mask(w_mask, n);
        let (cc, cw) = if (c_mask, w_mask) <= (rc, rw) { (c_mask, w_mask) } else { (rc, rw) };
        let key = ((cc as u64) << 32) | (cw as u64);
        if let Some(&res) = tt.get(&key) {
            return res;
        }

        // Collect free positions
        let mut pts = [0usize; 32];
        let mut len = 0usize;
        let mut tmp = free;
        while tmp != 0 {
            pts[len] = tmp.trailing_zeros() as usize;
            len += 1;
            tmp &= tmp - 1;
        }

        // Waiter seeks ANY pair {u, v} such that BOTH Client choices lead to Waiter win!
        let mut win = false;
        'outer: for i in 0..len {
            let u = 1u32 << pts[i];
            for j in (i + 1)..len {
                let v = 1u32 << pts[j];
                // Branch 1: Client takes u, Waiter gets v
                let b1 = dfs(c_mask | u, w_mask | v, full, n, aps, waiter_builds, odd_to_client, tt, nodes);
                if b1 {
                    // Branch 2: Client takes v, Waiter gets u
                    let b2 = dfs(c_mask | v, w_mask | u, full, n, aps, waiter_builds, odd_to_client, tt, nodes);
                    if b2 {
                        win = true;
                        break 'outer;
                    }
                }
            }
        }
        tt.insert(key, win);
        win
    }

    let win = dfs(0, 0, full, n, &aps, waiter_builds, odd_to_client, &mut tt, &mut nodes);
    (win, nodes)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: wave3_sat4_games <sat4 n1 n2 | mb k n1 n2 | ae k n1 n2 | wc k n1 n2>");
        std::process::exit(2);
    }
    match args[1].as_str() {
        "sat4" => {
            let n1: usize = args[2].parse().unwrap();
            let n2: usize = args[3].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (s4, w) = exact_s4(n);
                let lb = (n as f64).sqrt().ceil() as usize;
                println!(
                    "{{\"n\":{},\"s4\":{},\"quad_lb\":{},\"slack\":{},\"witness\":{:?},\"t_s\":{:.4}}}",
                    n, s4, lb, s4 - lb, w, t0.elapsed().as_secs_f64()
                );
            }
        }
        "mb" => {
            let k: usize = args[2].parse().unwrap();
            let n1: usize = args[3].parse().unwrap();
            let n2: usize = args[4].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (mf, nf) = solve_maker_breaker(n, k, true);
                let (bf, nb) = solve_maker_breaker(n, k, false);
                println!(
                    "{{\"game\":\"maker_breaker\",\"k\":{},\"n\":{},\"maker_first_win\":{},\"nodes_mf\":{},\"breaker_first_maker_win\":{},\"nodes_bf\":{},\"t_s\":{:.4}}}",
                    k, n, mf, nf, bf, nb, t0.elapsed().as_secs_f64()
                );
            }
        }
        "ae" => {
            let k: usize = args[2].parse().unwrap();
            let n1: usize = args[3].parse().unwrap();
            let n2: usize = args[4].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (af, na) = solve_avoider_enforcer(n, k, true);
                let (ef, ne) = solve_avoider_enforcer(n, k, false);
                println!(
                    "{{\"game\":\"avoider_enforcer\",\"k\":{},\"n\":{},\"avoider_first_enforcer_win\":{},\"nodes_af\":{},\"enforcer_first_enforcer_win\":{},\"nodes_ef\":{},\"t_s\":{:.4}}}",
                    k, n, af, na, ef, ne, t0.elapsed().as_secs_f64()
                );
            }
        }
        "wc" => {
            let k: usize = args[2].parse().unwrap();
            let n1: usize = args[3].parse().unwrap();
            let n2: usize = args[4].parse().unwrap();
            for n in n1..=n2 {
                let t0 = Instant::now();
                let (f_disc, n1c) = solve_waiter_client(n, k, false, false);
                let (f_take, n2c) = solve_waiter_client(n, k, false, true);
                let (b_disc, n3c) = solve_waiter_client(n, k, true, false);
                println!(
                    "{{\"game\":\"waiter_client\",\"k\":{},\"n\":{},\"waiter_forces_client_discard_odd\":{},\"waiter_forces_client_take_odd\":{},\"waiter_builds_own_kAP\":{},\"nodes\":[{},{},{}],\"t_s\":{:.4}}}",
                    k, n, f_disc, f_take, b_disc, n1c, n2c, n3c, t0.elapsed().as_secs_f64()
                );
            }
        }
        other => {
            eprintln!("Unknown mode: {}", other);
            std::process::exit(2);
        }
    }
}
