// Independent Rust 1.94.1 Verifier for Maker-Breaker k-AP Positional Games:
//   1. Independently checks k=4 exact boundaries (N=12 MF, 13 MF, 16 BF, 17 BF)
//   2. Independently checks k=5 Maker-First exact threshold (Q14: N=26, 27 -> Breaker; N=28, 29 -> Maker)
//   3. Probes k=5 Breaker-First exact threshold M_BF(5)!
//   4. Zero shared code with C++ mb_es_solver_v2.cpp; uses independent HashMap TT (no mirror symmetry
//      required on small checks, optional canonicalization, NO skipping w[v]==0 moves).
//
// Compile: rustc -O mb_verify_rust.rs -o mb_verify_rust.exe
use std::collections::HashMap;
use std::env;
use std::time::Instant;

struct Game {
    k: usize,
    n: usize,
    two_k: u32,
    aps: Vec<u64>,
    use_mirror: bool,
    tt: HashMap<(u64, u64, bool), bool>,
    nodes: u64,
    es_prunes: u64,
    fork_prunes: u64,
    node_limit: u64,
    aborted: bool,
}

impl Game {
    fn new(k: usize, n: usize, use_mirror: bool, node_limit: u64) -> Self {
        let mut aps = Vec::new();
        for a in 0..n {
            let mut d = 1usize;
            while a + (k - 1) * d < n {
                let mut mask = 0u64;
                for j in 0..k {
                    mask |= 1u64 << (a + j * d);
                }
                aps.push(mask);
                d += 1;
            }
        }
        Game {
            k,
            n,
            two_k: 1u32 << k,
            aps,
            use_mirror,
            tt: HashMap::with_capacity(1 << 20),
            nodes: 0,
            es_prunes: 0,
            fork_prunes: 0,
            node_limit,
            aborted: false,
        }
    }

    #[inline]
    fn mirror(&self, x: u64) -> u64 {
        let mut r = 0u64;
        let mut t = x;
        while t != 0 {
            let v = t.trailing_zeros() as usize;
            t &= t - 1;
            r |= 1u64 << (self.n - 1 - v);
        }
        r
    }

    #[inline]
    fn key(&self, m: u64, b: u64, maker_turn: bool) -> (u64, u64, bool) {
        if !self.use_mirror {
            return (m, b, maker_turn);
        }
        let rm = self.mirror(m);
        let rb = self.mirror(b);
        if (rm, rb) < (m, b) {
            (rm, rb, maker_turn)
        } else {
            (m, b, maker_turn)
        }
    }

    fn eval(&self, m: u64, b: u64) -> (u32, [u32; 64], u64, u32, bool, u64) {
        let mut phi = 0u32;
        let mut w = [0u32; 64];
        let mut threat_mask = 0u64;
        let mut n_threats = 0u32;
        let mut maker_won = false;
        let mut partner = [0u64; 64];
        let mut fork_mask = 0u64;

        for &a in &self.aps {
            if (a & b) != 0 {
                continue;
            }
            let cnt = (a & m).count_ones() as usize;
            if cnt == self.k {
                maker_won = true;
                return (self.two_k, w, threat_mask, n_threats, true, 0);
            }
            let wt = 1u32 << cnt;
            phi += wt;
            let mut rem = a & !m;
            if cnt == self.k - 1 {
                if (threat_mask & rem) == 0 {
                    n_threats += 1;
                }
                threat_mask |= rem;
            } else if cnt == self.k - 2 {
                let u = rem.trailing_zeros() as usize;
                let v = (rem & (rem - 1)).trailing_zeros() as usize;
                let bu = 1u64 << u;
                let bv = 1u64 << v;
                if (partner[u] & !bv) != 0 {
                    fork_mask |= bu;
                }
                partner[u] |= bv;
                if (partner[v] & !bu) != 0 {
                    fork_mask |= bv;
                }
                partner[v] |= bu;
            }
            while rem != 0 {
                let v = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                w[v] += wt;
            }
        }
        (phi, w, threat_mask, n_threats, maker_won, fork_mask)
    }

    fn solve_maker(&mut self, m: u64, b: u64) -> bool {
        if self.aborted {
            return false;
        }
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return false;
        }
        let k = self.key(m, b, true);
        if let Some(&res) = self.tt.get(&k) {
            return res;
        }

        let (phi, w, _tm, nt, won, fm) = self.eval(m, b);
        if won || nt > 0 {
            self.store(k, true);
            return true;
        }
        if fm != 0 {
            self.fork_prunes += 1;
            self.store(k, true);
            return true;
        }
        let full = if self.n == 64 { u64::MAX } else { (1u64 << self.n) - 1 };
        let free = full & !(m | b);
        if free == 0 {
            self.store(k, false);
            return false;
        }

        let mut moves = [0usize; 64];
        let mut nm = 0usize;
        let mut max_w = 0u32;
        let mut t = free;
        while t != 0 {
            let v = t.trailing_zeros() as usize;
            t &= t - 1;
            if w[v] > max_w {
                max_w = w[v];
            }
            moves[nm] = v;
            nm += 1;
        }
        if phi + max_w < self.two_k {
            self.es_prunes += 1;
            self.store(k, false);
            return false;
        }
        moves[..nm].sort_unstable_by(|&x, &y| w[y].cmp(&w[x]));

        let sym_root = self.use_mirror && m == 0 && b == 0;
        for i in 0..nm {
            let v = moves[i];
            if sym_root && v > (self.n - 1) / 2 {
                continue;
            }
            if phi + w[v] < self.two_k {
                self.es_prunes += 1;
                continue;
            }
            if self.solve_breaker(m | (1u64 << v), b) {
                self.store(k, true);
                return true;
            }
            if self.aborted {
                return false;
            }
        }
        self.store(k, false);
        false
    }

    fn solve_breaker(&mut self, m: u64, b: u64) -> bool {
        if self.aborted {
            return false;
        }
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return false;
        }
        let k = self.key(m, b, false);
        if let Some(&res) = self.tt.get(&k) {
            return res;
        }

        let (phi, w, tm, nt, won, _fm) = self.eval(m, b);
        if won {
            self.store(k, true);
            return true;
        }
        if phi < self.two_k {
            self.es_prunes += 1;
            self.store(k, false);
            return false;
        }
        if nt >= 2 {
            self.store(k, true);
            return true;
        }
        let full = if self.n == 64 { u64::MAX } else { (1u64 << self.n) - 1 };
        let free = full & !(m | b);
        if free == 0 {
            self.store(k, false);
            return false;
        }
        if nt == 1 {
            let v = tm.trailing_zeros() as usize;
            let res = self.solve_maker(m, b | (1u64 << v));
            if !self.aborted {
                self.store(k, res);
            }
            return res;
        }

        let mut moves = [0usize; 64];
        let mut nm = 0usize;
        let mut t = free;
        while t != 0 {
            let v = t.trailing_zeros() as usize;
            t &= t - 1;
            moves[nm] = v;
            nm += 1;
        }
        moves[..nm].sort_unstable_by(|&x, &y| w[y].cmp(&w[x]));

        let sym_root = self.use_mirror && m == 0 && b == 0;
        for i in 0..nm {
            let v = moves[i];
            if sym_root && v > (self.n - 1) / 2 {
                continue;
            }
            if !self.solve_maker(m, b | (1u64 << v)) {
                self.store(k, false);
                return false;
            }
            if self.aborted {
                return false;
            }
        }
        self.store(k, true);
        true
    }

    #[inline]
    fn store(&mut self, k: (u64, u64, bool), v: bool) {
        if self.tt.len() >= 12_000_000 {
            self.tt.clear();
        }
        self.tt.insert(k, v);
    }
}

fn run_case(k: usize, n: usize, mf: bool, use_mirror: bool, limit: u64) -> (bool, bool) {
    let t0 = Instant::now();
    let mut g = Game::new(k, n, use_mirror, limit);
    let mw = if mf { g.solve_maker(0, 0) } else { g.solve_breaker(0, 0) };
    let dt = t0.elapsed().as_secs_f64();
    let verdict = if g.aborted {
        "ABORTED"
    } else if mw {
        "MAKER_WINS"
    } else {
        "BREAKER_WINS"
    };
    println!(
        "[RUST_MB] k={} N={:2} {} mirror={} (aps={:3}) => {:<12} | nodes={} es={} fork={} t={:.3}s",
        k,
        n,
        if mf { "MF" } else { "BF" },
        if use_mirror { 1 } else { 0 },
        g.aps.len(),
        verdict,
        g.nodes,
        g.es_prunes,
        g.fork_prunes,
        dt
    );
    (mw, g.aborted)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 {
        let k: usize = args[1].parse().unwrap();
        let n: usize = args[2].parse().unwrap();
        let mf = args[3] == "MF";
        let mirror = args.get(4).map(|s| s == "1").unwrap_or(true);
        let limit: u64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(300_000_000);
        run_case(k, n, mf, mirror, limit);
        return;
    }

    // Default full verification suite:
    // 1. k=4 all 4 boundaries WITHOUT mirror symmetry (pure baseline!)
    assert_eq!(run_case(4, 12, true, false, 10_000_000), (false, false));
    assert_eq!(run_case(4, 13, true, false, 10_000_000), (true, false));
    assert_eq!(run_case(4, 16, false, false, 10_000_000), (false, false));
    assert_eq!(run_case(4, 17, false, false, 10_000_000), (true, false));

    // 2. k=5 Maker-First exact threshold Q14: N=26, 27 (Breaker) vs N=28, 29 (Maker)!
    assert_eq!(run_case(5, 26, true, true, 100_000_000), (false, false));
    assert_eq!(run_case(5, 27, true, true, 100_000_000), (false, false));
    assert_eq!(run_case(5, 28, true, true, 100_000_000), (true, false));
    assert_eq!(run_case(5, 29, true, true, 100_000_000), (true, false));

    println!("RUST_MB_Q14_VERIFIED_ALL_PASS: M_MF(4)=13, M_BF(4)=17, M_MF(5)=28");
}
