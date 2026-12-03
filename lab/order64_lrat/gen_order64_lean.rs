use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Exact Rust certificate generator & self-verifier for:
//   - lean/Order64DataZ64.lean    (Z_64 = 24,  78 Z_32 orbits)
//   - lean/Order64DataZ8xZ8.lean  (Z_8xZ_8 = 28, 88 Z_4xZ_8 orbits + shared 176-orbit WitTree)
//   - lean/Order64DataZ4xZ16.lean (Z_4xZ_16 = 26, z2x16_no_7_7 + 176 H_1 orbits)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Tree32 {
    Cover(Vec<u32>),
    CoverSplit(Vec<u32>, Vec<u32>),
    BanAP(usize, usize, Box<Tree32>),
    EdgeAP(usize, usize, Box<Tree32>),
    Branch(usize, Box<Tree32>, Box<Tree32>),
}

impl Tree32 {
    fn write_lean<W: Write>(&self, w: &mut W) -> std::io::Result<()> {
        match self {
            Tree32::Cover(cs) => {
                write!(w, "(.cover [")?;
                for (i, &c) in cs.iter().enumerate() {
                    if i > 0 { write!(w, ",")?; }
                    write!(w, "{}", c)?;
                }
                write!(w, "])")
            }
            Tree32::CoverSplit(c0, c1) => {
                write!(w, "(.coverSplit [")?;
                for (i, &c) in c0.iter().enumerate() {
                    if i > 0 { write!(w, ",")?; }
                    write!(w, "{}", c)?;
                }
                write!(w, "] [")?;
                for (i, &c) in c1.iter().enumerate() {
                    if i > 0 { write!(w, ",")?; }
                    write!(w, "{}", c)?;
                }
                write!(w, "])")
            }
            Tree32::BanAP(a, g, next) => {
                write!(w, "(.banAP {} {} ", a, g)?;
                next.write_lean(w)?;
                write!(w, ")")
            }
            Tree32::EdgeAP(a, g, next) => {
                write!(w, "(.edgeAP {} {} ", a, g)?;
                next.write_lean(w)?;
                write!(w, ")")
            }
            Tree32::Branch(v, ti, to) => {
                write!(w, "(.branch {} ", v)?;
                ti.write_lean(w)?;
                write!(w, " ")?;
                to.write_lean(w)?;
                write!(w, ")")
            }
        }
    }

    fn count_branches(&self) -> u64 {
        match self {
            Tree32::Cover(_) | Tree32::CoverSplit(_, _) => 0,
            Tree32::BanAP(_, _, n) | Tree32::EdgeAP(_, _, n) => n.count_branches(),
            Tree32::Branch(_, l, r) => 1 + l.count_branches() + r.count_branches(),
        }
    }
}

fn gen_ap4_32<F: Fn(usize, usize) -> usize>(mul: F) -> Vec<(usize, usize, u32)> {
    let mut seen = HashSet::new();
    let mut v = Vec::new();
    for a in 0..32 {
        for g in 0..32 {
            let t0 = a;
            let t1 = mul(t0, g);
            let t2 = mul(t1, g);
            let t3 = mul(t2, g);
            if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
                let m = (1u32 << t0) | (1u32 << t1) | (1u32 << t2) | (1u32 << t3);
                if seen.insert(m) {
                    v.push((a, g, m));
                }
            }
        }
    }
    v
}

// Compute adjacency + explicit O(1) witness list (u, v, a, g, w1, w2) with u < v
fn compute_adj_wits_32<F, FE, FO>(
    mul64: F,
    enc_e: FE,
    enc_o: FO,
    e_mask: u32,
) -> ([u32; 32], Vec<(usize, usize, usize, usize, usize, usize)>)
where
    F: Fn(usize, usize) -> usize,
    FE: Fn(usize) -> usize,
    FO: Fn(usize) -> usize,
{
    let mut is_e = [false; 64];
    let mut idx_of = [0usize; 64];
    for i in 0..32 {
        let ze = enc_e(i);
        let zo = enc_o(i);
        is_e[ze] = true;
        idx_of[ze] = i;
        is_e[zo] = false;
        idx_of[zo] = i;
    }
    let mut adj = [0u32; 32];
    let mut wits: Vec<(usize, usize, usize, usize, usize, usize)> = Vec::new();
    for a in 0..64 {
        for g in 0..64 {
            let t0 = a;
            let t1 = mul64(t0, g);
            let t2 = mul64(t1, g);
            let t3 = mul64(t2, g);
            if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
                let ts = [t0, t1, t2, t3];
                let mut e_idxs = [0usize; 4];
                let mut e_cnt = 0;
                let mut o_idxs = [0usize; 4];
                let mut o_cnt = 0;
                let mut e_all_in = true;
                for &t in &ts {
                    if is_e[t] {
                        let w = idx_of[t];
                        if ((e_mask >> w) & 1) == 0 {
                            e_all_in = false;
                            break;
                        }
                        e_idxs[e_cnt] = w;
                        e_cnt += 1;
                    } else {
                        o_idxs[o_cnt] = idx_of[t];
                        o_cnt += 1;
                    }
                }
                if e_all_in && e_cnt == 2 && o_cnt == 2 {
                    let (u, v) = if o_idxs[0] < o_idxs[1] {
                        (o_idxs[0], o_idxs[1])
                    } else {
                        (o_idxs[1], o_idxs[0])
                    };
                    if ((adj[u] >> v) & 1) == 0 {
                        adj[u] |= 1u32 << v;
                        adj[v] |= 1u32 << u;
                        wits.push((u, v, a, g, e_idxs[0], e_idxs[1]));
                    }
                }
            }
        }
    }
    (adj, wits)
}

fn clique_cover_best(avail: u32, adj: &[u32; 32]) -> (u32, Vec<u32>) {
    if avail == 0 {
        return (0, Vec::new());
    }
    let mut best_ub = avail.count_ones();
    let mut best_cliques = Vec::new();
    for mode in 0..3 {
        let mut av = avail;
        let mut cliques = Vec::new();
        let mut ub = 0u32;
        while av != 0 {
            let clique = if mode == 2 {
                let mut best_c = 0u32;
                let mut best_sz = 0u32;
                let mut t = av;
                while t != 0 {
                    let v = t.trailing_zeros() as usize;
                    t &= t - 1;
                    let mut c = 1u32 << v;
                    let mut cand = adj[v] & av;
                    while cand != 0 {
                        let mut bv = 0usize;
                        let mut bd = 0u32;
                        let mut tc = cand;
                        while tc != 0 {
                            let w = tc.trailing_zeros() as usize;
                            tc &= tc - 1;
                            let d = (adj[w] & cand).count_ones();
                            if d >= bd { bd = d; bv = w; }
                        }
                        c |= 1u32 << bv;
                        cand &= adj[bv];
                    }
                    let sz = c.count_ones();
                    if sz > best_sz { best_sz = sz; best_c = c; }
                }
                best_c
            } else {
                let mut best_v = 0usize;
                let mut best_d = if mode == 0 { 0u32 } else { 99u32 };
                let mut t = av;
                while t != 0 {
                    let v = t.trailing_zeros() as usize;
                    t &= t - 1;
                    let d = (adj[v] & av).count_ones();
                    if (mode == 0 && d >= best_d) || (mode == 1 && d < best_d) {
                        best_d = d; best_v = v;
                    }
                }
                let mut c = 1u32 << best_v;
                let mut cand = adj[best_v] & av;
                while cand != 0 {
                    let mut bv = 0usize;
                    let mut bd = 0u32;
                    let mut tc = cand;
                    while tc != 0 {
                        let w = tc.trailing_zeros() as usize;
                        tc &= tc - 1;
                        let d = (adj[w] & cand).count_ones();
                        if d >= bd { bd = d; bv = w; }
                    }
                    c |= 1u32 << bv;
                    cand &= adj[bv];
                }
                c
            };
            if clique.count_ones() >= 2 {
                cliques.push(clique);
            }
            av &= !clique;
            ub += 1;
        }
        if ub < best_ub {
            best_ub = ub;
            best_cliques = cliques;
        }
    }
    (best_ub, best_cliques)
}

// Wrap a leaf tree with ONLY the `edgeAP`s actually needed to validate the leaf cliques!
fn wrap_needed_edges(
    cliques: &[u32],
    base_adj: &[u32; 32],
    edge_map: &HashMap<(usize, usize), (usize, usize)>,
    leaf: Tree32,
) -> Tree32 {
    let mut needed: Vec<(usize, usize)> = Vec::new();
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    for &c in cliques {
        let mut t1 = c;
        while t1 != 0 {
            let u = t1.trailing_zeros() as usize;
            t1 &= t1 - 1;
            let mut t2 = t1;
            while t2 != 0 {
                let v = t2.trailing_zeros() as usize;
                t2 &= t2 - 1;
                if ((base_adj[u] >> v) & 1) == 0 {
                    let key = if u < v { (u, v) } else { (v, u) };
                    if seen.insert(key) {
                        let &(a, g) = edge_map.get(&key).expect("missing 2-hit edge witness");
                        needed.push((a, g));
                    }
                }
            }
        }
    }
    let mut t = leaf;
    for (a, g) in needed.into_iter().rev() {
        t = Tree32::EdgeAP(a, g, Box::new(t));
    }
    t
}

struct TreeBuilder<'a> {
    ap4s: &'a [(usize, usize, u32)],
    adj: [u32; 32],
    need_o: u32,
    mask0: u32,
    mask1: u32,
    cap0: u32,
    cap1: u32,
    prefer_subcoset_focus: bool,
}

impl<'a> TreeBuilder<'a> {
    // Fast lookahead evaluation (returns None if refuted, else Some((out_m, eff_ub, ub0, ub1)))
    fn eval_state(&self, in_m: u32, mut out_m: u32) -> Option<(u32, u32, u32, u32)> {
        let in0 = (in_m & self.mask0).count_ones();
        let in1 = (in_m & self.mask1).count_ones();
        if in0 > self.cap0 || in1 > self.cap1 {
            return None;
        }
        loop {
            let avail = (!in_m) & (!out_m);
            let cnt_in = in_m.count_ones();
            if cnt_in + avail.count_ones() < self.need_o {
                return None;
            }
            let mut new_out = 0u32;
            for &(_, _, m) in self.ap4s {
                if (m & out_m) != 0 { continue; }
                let hc = (m & in_m).count_ones();
                if hc == 4 { return None; }
                else if hc == 3 { new_out |= m & !in_m; }
            }
            if new_out == 0 { break; }
            out_m |= new_out;
        }
        let mut dyn_adj = self.adj;
        for &(_, _, m) in self.ap4s {
            if (m & out_m) != 0 { continue; }
            if (m & in_m).count_ones() == 2 {
                let rem = m & !in_m;
                let u = rem.trailing_zeros() as usize;
                let v = (rem & (rem - 1)).trailing_zeros() as usize;
                dyn_adj[u] |= 1u32 << v;
                dyn_adj[v] |= 1u32 << u;
            }
        }
        let avail = (!in_m) & (!out_m);
        let cnt_in = in_m.count_ones();
        let (ub_g, _) = clique_cover_best(avail, &dyn_adj);
        if cnt_in + ub_g < self.need_o {
            return None;
        }
        let (ub0_r, _) = clique_cover_best(avail & self.mask0, &dyn_adj);
        let (ub1_r, _) = clique_cover_best(avail & self.mask1, &dyn_adj);
        let ub0 = (in0 + ub0_r).min(self.cap0);
        let ub1 = (in1 + ub1_r).min(self.cap1);
        if ub0 + ub1 < self.need_o {
            return None;
        }
        let eff_ub = (cnt_in + ub_g).min(ub0 + ub1);
        Some((out_m, eff_ub, ub0, ub1))
    }

    // Build exact RefuteTree32 proving |O| < need_o
    fn build(&self, in_m: u32, mut out_m: u32) -> Tree32 {
        let in0 = (in_m & self.mask0).count_ones();
        let in1 = (in_m & self.mask1).count_ones();
        // Check if cap0/cap1 alone already kills it (coverSplit [] [] works if in0 >= cap0 & ub1...)
        if in0 > self.cap0 || in1 > self.cap1 {
            // Note: in0 <= cap0 always holds on valid reachable subsets; if in0 > cap0, check if
            // coverSplit [] [] holds? Wait: coverSplit uses min(cap0, in0 + ...) <= cap0!
            // If in0 > cap0 we can STILL fail ONLY if min(cap0, ...) + min(cap1, ...) < need_o!
            // Wait: if in0 == cap0 + 1, O cannot have all in_m bits, so O contradicts hcap0!
            // Wait: checkRefute32 ONLY closes via cover/coverSplit/banAP! It doesn't have an explicit
            // cap-overflow leaf! So we MUST NOT rely on `in0 > cap0` closing unless `cap0 + ub1 < need_o`
            // OR we simply NEVER branch into a vertex of subcoset 0 once `in0 == cap0`?
            // WAIT A SECOND! If `in0 == cap0`, then for ANY v in mask0 \ inM, setting `O v = true` makes
            // `in0' = cap0 + 1`, which cannot be closed unless `checkRefute32` has a cap-overflow check!
            // GREAT CATCH!! Look: we check `ub0 = min cap0 (countBits32 (inM &&& mask0) + ...)`!
            // Even better: if `in0 == cap0`, then `ub0 = cap0`, so we NEVER pick `v ∈ mask0` because
            // `coverSplit` already caps subcoset 0 at `cap0` regardless of `avail & mask0`!!
            // Let's make sure we NEVER branch on a vertex in `mask0` if `in0 >= cap0` (or `mask1` if `in1 >= cap1`)!
        }

        // 1. Unit propagate 4-APs and record exact BanAP chain!
        let mut bans: Vec<(usize, usize)> = Vec::new();
        loop {
            let avail = (!in_m) & (!out_m);
            let cnt_in = in_m.count_ones();
            if cnt_in + avail.count_ones() < self.need_o {
                let mut t = Tree32::Cover(Vec::new());
                for (a, g) in bans.into_iter().rev() {
                    t = Tree32::BanAP(a, g, Box::new(t));
                }
                return t;
            }
            let mut progressed = false;
            for &(a, g, m) in self.ap4s {
                if (m & out_m) != 0 { continue; }
                let hc = (m & in_m).count_ones();
                if hc == 4 {
                    // Immediate 4-hit contradiction!
                    let mut t = Tree32::BanAP(a, g, Box::new(Tree32::Cover(Vec::new())));
                    for (ba, bg) in bans.into_iter().rev() {
                        t = Tree32::BanAP(ba, bg, Box::new(t));
                    }
                    return t;
                } else if hc == 3 {
                    let rem = m & !in_m;
                    if (out_m & rem) == 0 {
                        out_m |= rem;
                        bans.push((a, g));
                        progressed = true;
                    }
                }
            }
            if !progressed { break; }
        }

        // 2. Collect dynamic 2-hit 4-AP edges
        let mut dyn_adj = self.adj;
        let mut edge_map: HashMap<(usize, usize), (usize, usize)> = HashMap::new();
        for &(a, g, m) in self.ap4s {
            if (m & out_m) != 0 { continue; }
            if (m & in_m).count_ones() == 2 {
                let rem = m & !in_m;
                let u = rem.trailing_zeros() as usize;
                let v = (rem & (rem - 1)).trailing_zeros() as usize;
                let key = if u < v { (u, v) } else { (v, u) };
                if ((self.adj[u] >> v) & 1) == 0 && !edge_map.contains_key(&key) {
                    dyn_adj[u] |= 1u32 << v;
                    dyn_adj[v] |= 1u32 << u;
                    edge_map.insert(key, (a, g));
                }
            }
        }

        let avail = (!in_m) & (!out_m);
        let cnt_in = in_m.count_ones();

        // 3. Check global clique cover (first with static adj only -> zero edgeAPs!, then dyn_adj)
        let (ub_gs, cl_gs) = clique_cover_best(avail, &self.adj);
        if cnt_in + ub_gs < self.need_o {
            let mut t = Tree32::Cover(cl_gs);
            for (a, g) in bans.into_iter().rev() { t = Tree32::BanAP(a, g, Box::new(t)); }
            return t;
        }
        let (ub_g, cl_g) = clique_cover_best(avail, &dyn_adj);
        if cnt_in + ub_g < self.need_o {
            let mut t = wrap_needed_edges(&cl_g, &self.adj, &edge_map, Tree32::Cover(cl_g.clone()));
            for (a, g) in bans.into_iter().rev() { t = Tree32::BanAP(a, g, Box::new(t)); }
            return t;
        }

        // 4. Check split clique cover (first static adj, then dyn_adj)
        let (ub0s, cl0s) = if in0 >= self.cap0 { (0, Vec::new()) } else { clique_cover_best(avail & self.mask0, &self.adj) };
        let (ub1s, cl1s) = if in1 >= self.cap1 { (0, Vec::new()) } else { clique_cover_best(avail & self.mask1, &self.adj) };
        if (in0 + ub0s).min(self.cap0) + (in1 + ub1s).min(self.cap1) < self.need_o {
            let mut t = Tree32::CoverSplit(cl0s, cl1s);
            for (a, g) in bans.into_iter().rev() { t = Tree32::BanAP(a, g, Box::new(t)); }
            return t;
        }
        let (ub0d, cl0d) = if in0 >= self.cap0 { (0, Vec::new()) } else { clique_cover_best(avail & self.mask0, &dyn_adj) };
        let (ub1d, cl1d) = if in1 >= self.cap1 { (0, Vec::new()) } else { clique_cover_best(avail & self.mask1, &dyn_adj) };
        if (in0 + ub0d).min(self.cap0) + (in1 + ub1d).min(self.cap1) < self.need_o {
            let mut all_cl = cl0d.clone();
            all_cl.extend_from_slice(&cl1d);
            let mut t = wrap_needed_edges(&all_cl, &self.adj, &edge_map, Tree32::CoverSplit(cl0d, cl1d));
            for (a, g) in bans.into_iter().rev() { t = Tree32::BanAP(a, g, Box::new(t)); }
            return t;
        }

        // 5. Branch! IMPORTANT: only branch on vertices in subcosets that haven't hit their cap!
        let mut branch_avail = avail;
        if in0 >= self.cap0 { branch_avail &= !self.mask0; }
        if in1 >= self.cap1 { branch_avail &= !self.mask1; }
        assert!(branch_avail != 0, "no branchable vertices left while not refuted!");

        // Optional subcoset focus for Z_4xZ_16 when one subcoset has tiny slack
        let cand_mask = if self.prefer_subcoset_focus {
            let eff0 = (in0 + ub0d).min(self.cap0);
            let eff1 = (in1 + ub1d).min(self.cap1);
            let slack0 = eff0 + self.cap1 - self.need_o; // wait: can be negative? no, eff0+eff1 >= need_o so eff0+cap1 >= need_o
            let slack1 = eff1 + self.cap0 - self.need_o;
            if slack0 <= 1 && (branch_avail & self.mask0) != 0 && (slack0 <= slack1 || (branch_avail & self.mask1) == 0) {
                branch_avail & self.mask0
            } else if slack1 <= 1 && (branch_avail & self.mask1) != 0 {
                branch_avail & self.mask1
            } else {
                branch_avail
            }
        } else {
            branch_avail
        };

        // 1-step lookahead (failed literal check first, then min product of remaining slacks)
        let mut best_v = cand_mask.trailing_zeros() as usize;
        let mut best_score = i64::MAX;
        let mut tmp = cand_mask;
        while tmp != 0 {
            let v = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            let r_in = self.eval_state(in_m | (1u32 << v), out_m | self.adj[v]);
            if r_in.is_none() {
                best_v = v;
                break;
            }
            let r_out = self.eval_state(in_m, out_m | (1u32 << v));
            if r_out.is_none() {
                best_v = v;
                break;
            }
            let (o1, eu1, _, _) = r_in.unwrap();
            let (o2, eu2, _, _) = r_out.unwrap();
            let s1 = eu1 as i64 - self.need_o as i64;
            let s2 = eu2 as i64 - self.need_o as i64;
            let av1 = ((!(in_m | (1u32 << v))) & (!o1)).count_ones() as i64;
            let av2 = ((!in_m) & (!o2)).count_ones() as i64;
            let score = (s1 + 1) * (s2 + 1) * 1000 + (s1 + s2) * 100 + av1 + av2;
            if score < best_score {
                best_score = score;
                best_v = v;
            }
        }

        let t_in = self.build(in_m | (1u32 << best_v), out_m | self.adj[best_v]);
        let t_out = self.build(in_m, out_m | (1u32 << best_v));
        let mut t = Tree32::Branch(best_v, Box::new(t_in), Box::new(t_out));
        for (a, g) in bans.into_iter().rev() {
            t = Tree32::BanAP(a, g, Box::new(t));
        }
        t
    }
}

// EXACT Rust mirror of Lean's `Order64TreeEngine.checkRefute32` to 100% self-verify every generated tree!
fn verify_tree_lean_exact<F: Fn(usize, usize) -> usize>(
    mul32: &F,
    mask0: u32,
    mask1: u32,
    cap0: u32,
    cap1: u32,
    need_o: u32,
    in_m: u32,
    out_m: u32,
    adj: &[u32; 32],
    tree: &Tree32,
) -> bool {
    let is_clique = |a: &[u32; 32], c: u32| -> bool {
        for u in 0..32 {
            if ((c >> u) & 1) != 0 {
                if (c & (a[u] | (1u32 << u))) != c {
                    return false;
                }
            }
        }
        true
    };
    let check_ap = |a: usize, g: usize| -> Option<(usize, usize, usize, usize)> {
        if a >= 32 || g >= 32 { return None; }
        let t0 = a;
        let t1 = mul32(t0, g);
        let t2 = mul32(t1, g);
        let t3 = mul32(t2, g);
        if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
            Some((t0, t1, t2, t3))
        } else {
            None
        }
    };
    match tree {
        Tree32::Cover(cliques) => {
            if !cliques.iter().all(|&c| is_clique(adj, c)) { return false; }
            let cov = cliques.iter().fold(0u32, |acc, &c| acc | c);
            let uncov = (!(in_m | out_m | cov)).count_ones();
            let ub = in_m.count_ones() + cliques.len() as u32 + uncov;
            ub < need_o
        }
        Tree32::CoverSplit(c0, c1) => {
            if !c0.iter().all(|&c| is_clique(adj, c)) { return false; }
            if !c1.iter().all(|&c| is_clique(adj, c)) { return false; }
            let cov0 = c0.iter().fold(0u32, |acc, &c| acc | c);
            let cov1 = c1.iter().fold(0u32, |acc, &c| acc | c);
            let uncov0 = (mask0 & !(in_m | out_m | cov0)).count_ones();
            let uncov1 = (mask1 & !(in_m | out_m | cov1)).count_ones();
            let ub0 = cap0.min((in_m & mask0).count_ones() + c0.len() as u32 + uncov0);
            let ub1 = cap1.min((in_m & mask1).count_ones() + c1.len() as u32 + uncov1);
            ub0 + ub1 < need_o
        }
        Tree32::BanAP(a, g, next) => {
            let (t0, t1, t2, t3) = match check_ap(*a, *g) { Some(x) => x, None => return false };
            let b0 = ((in_m >> t0) & 1) != 0;
            let b1 = ((in_m >> t1) & 1) != 0;
            let b2 = ((in_m >> t2) & 1) != 0;
            let b3 = ((in_m >> t3) & 1) != 0;
            if b0 && b1 && b2 && b3 { true }
            else if b0 && b1 && b2 { verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m, out_m | (1u32 << t3), adj, next) }
            else if b0 && b1 && b3 { verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m, out_m | (1u32 << t2), adj, next) }
            else if b0 && b2 && b3 { verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m, out_m | (1u32 << t1), adj, next) }
            else if b1 && b2 && b3 { verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m, out_m | (1u32 << t0), adj, next) }
            else { false }
        }
        Tree32::EdgeAP(a, g, next) => {
            let (t0, t1, t2, t3) = match check_ap(*a, *g) { Some(x) => x, None => return false };
            let b0 = ((in_m >> t0) & 1) != 0;
            let b1 = ((in_m >> t1) & 1) != 0;
            let b2 = ((in_m >> t2) & 1) != 0;
            let b3 = ((in_m >> t3) & 1) != 0;
            let (u, v) = if b0 && b1 { (t2, t3) }
                else if b0 && b2 { (t1, t3) }
                else if b0 && b3 { (t1, t2) }
                else if b1 && b2 { (t0, t3) }
                else if b1 && b3 { (t0, t2) }
                else if b2 && b3 { (t0, t1) }
                else { return false; };
            let mut adj2 = *adj;
            adj2[u] |= 1u32 << v;
            adj2[v] |= 1u32 << u;
            verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m, out_m, &adj2, next)
        }
        Tree32::Branch(v, ti, to) => {
            if *v >= 32 { return false; }
            verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m | (1u32 << *v), out_m | adj[*v], adj, ti) &&
            verify_tree_lean_exact(mul32, mask0, mask1, cap0, cap1, need_o, in_m, out_m | (1u32 << *v), adj, to)
        }
    }
}

// Write a balanced WitTree chunked cleanly to avoid deep recursion in Lean elaboration
fn write_wit_tree<W: Write>(w: &mut W, name: &str, items: &[(u32, u32)]) -> std::io::Result<()> {
    fn emit_rec<W: Write>(
        w: &mut W,
        name: &str,
        slice: &[(u32, u32)],
        counter: &mut usize,
        depth: usize,
    ) -> std::io::Result<String> {
        if slice.is_empty() {
            return Ok(".leaf".to_string());
        }
        let mid = slice.len() / 2;
        let (k, v) = slice[mid];
        if slice.len() <= 63 {
            fn inline_str(s: &[(u32, u32)]) -> String {
                if s.is_empty() { return ".leaf".to_string(); }
                let m = s.len() / 2;
                format!("(.node {} {} {} {})", s[m].0, s[m].1, inline_str(&s[..m]), inline_str(&s[m+1..]))
            }
            let id = *counter;
            *counter += 1;
            let def_name = format!("{}_{}", name, id);
            writeln!(w, "private def {} : WitTree := {}", def_name, inline_str(slice))?;
            return Ok(def_name);
        }
        let l_name = emit_rec(w, name, &slice[..mid], counter, depth + 1)?;
        let r_name = emit_rec(w, name, &slice[mid + 1..], counter, depth + 1)?;
        let id = *counter;
        *counter += 1;
        let def_name = format!("{}_{}", name, id);
        writeln!(w, "private def {} : WitTree := .node {} {} {} {}", def_name, k, v, l_name, r_name)?;
        Ok(def_name)
    }
    let mut counter = 0usize;
    let root = emit_rec(w, name, items, &mut counter, 0)?;
    writeln!(w, "def {} : WitTree := {}", name, root)
}

fn enum_16<F: Fn(usize, usize) -> usize>(mul16: F, min_sz: u32) -> Vec<u16> {
    let mut by_max: [Vec<u16>; 16] = std::array::from_fn(|_| Vec::new());
    let mut seen = HashSet::new();
    for a in 0..16 {
        for g in 0..16 {
            let t0 = a; let t1 = mul16(t0, g); let t2 = mul16(t1, g); let t3 = mul16(t2, g);
            if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
                let m = (1u16 << t0) | (1u16 << t1) | (1u16 << t2) | (1u16 << t3);
                if seen.insert(m) {
                    let mx = 15 - m.leading_zeros() as usize;
                    by_max[mx].push(m ^ (1u16 << mx));
                }
            }
        }
    }
    let mut res = Vec::new();
    fn dfs(pos: usize, mask: u16, cnt: u32, min_sz: u32, by_max: &[Vec<u16>; 16], res: &mut Vec<u16>) {
        if pos == 16 {
            if cnt >= min_sz { res.push(mask); }
            return;
        }
        if cnt + (16 - pos) as u32 >= min_sz {
            if by_max[pos].iter().all(|&req| (mask & req) != req) {
                dfs(pos + 1, mask | (1u16 << pos), cnt + 1, min_sz, by_max, res);
            }
            if cnt + (15 - pos) as u32 >= min_sz {
                dfs(pos + 1, mask, cnt, min_sz, by_max, res);
            }
        }
    }
    dfs(1, 1, 1, min_sz, &by_max, &mut res);
    res
}

fn gen_by_max_16<F: Fn(usize, usize) -> usize>(mul16: F) -> [Vec<(usize, usize, usize)>; 16] {
    let mut by_max: [Vec<(usize, usize, usize)>; 16] = std::array::from_fn(|_| Vec::new());
    let mut seen = HashSet::new();
    for a in 0..16 {
        for g in 0..16 {
            let t0 = a; let t1 = mul16(t0, g); let t2 = mul16(t1, g); let t3 = mul16(t2, g);
            if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
                let m = (1u16 << t0) | (1u16 << t1) | (1u16 << t2) | (1u16 << t3);
                if seen.insert(m) {
                    let mut arr = [t0, t1, t2, t3];
                    arr.sort_unstable();
                    by_max[arr[3]].push((arr[0], arr[1], arr[2]));
                }
            }
        }
    }
    by_max
}

fn write_by_max_16<W: Write>(w: &mut W, name: &str, bm: &[Vec<(usize, usize, usize)>; 16]) -> std::io::Result<()> {
    writeln!(w, "def {} : Nat → List (Nat × Nat × Nat)", name)?;
    for p in 0..16 {
        write!(w, "  | {} => [", p)?;
        for (i, &(a, b, c)) in bm[p].iter().enumerate() {
            if i > 0 { write!(w, ", ")?; }
            write!(w, "({}, {}, {})", a, b, c)?;
        }
        writeln!(w, "]")?;
    }
    writeln!(w, "  | _ => []")
}

fn write_wits_list<W: Write>(w: &mut W, name: &str, wits: &[(usize, usize, usize, usize, usize, usize)]) -> std::io::Result<()> {
    write!(w, "def {} : List (Nat × Nat × Nat × Nat × Nat × Nat) := [", name)?;
    for (i, &(u, v, a, g, w1, w2)) in wits.iter().enumerate() {
        if i > 0 { write!(w, ",")?; }
        write!(w, "({},{},{},{},{},{})", u, v, a, g, w1, w2)?;
    }
    writeln!(w, "]")
}

fn generate_z64(lean_dir: &Path) {
    let t0 = Instant::now();
    let mul64 = |a: usize, b: usize| (a + b) % 64;
    let mul32 = |a: usize, b: usize| (a + b) % 32;
    let mul16 = |a: usize, b: usize| (a + b) % 16;
    let bm16 = gen_by_max_16(mul16);

    // 1. Z_16 size >= 7 -> 19 orbits + witTree16
    let raw16 = enum_16(mul16, 7);
    let mut wit16_items: Vec<(u32, u32)> = Vec::new();
    let mut orbs16_set = HashSet::new();
    for &m in &raw16 {
        let mut best = u16::MAX;
        let mut best_code = 0u32;
        for u in (1..16).step_by(2) {
            for t in 0..16 {
                let mut nm = 0u16;
                for x in 0..16 {
                    if ((m >> ((u * x + t) % 16)) & 1) != 0 { nm |= 1u16 << x; }
                }
                if nm < best {
                    best = nm;
                    best_code = (u as u32) * 16 + (t as u32);
                }
            }
        }
        wit16_items.push((m as u32, best_code));
        orbs16_set.insert(best);
    }
    wit16_items.sort_unstable();
    let mut orbs16: Vec<u16> = orbs16_set.into_iter().collect();
    orbs16.sort_unstable();

    // 2. For each of 19 Z_16 orbits, compute adj16 in Z_32 and enumerate all E2 of size 13 - |E0|
    let mut by_max16_u16: [Vec<u16>; 16] = std::array::from_fn(|_| Vec::new());
    for p in 0..16 {
        for &(a, b, c) in &bm16[p] {
            by_max16_u16[p].push((1u16 << a) | (1u16 << b) | (1u16 << c));
        }
    }
    let mut adj16_tables: Vec<[u16; 16]> = Vec::new();
    let mut raw32_map: HashMap<u32, u32> = HashMap::new();
    let mut orbs32_set = HashSet::new();

    for &e0 in &orbs16 {
        let need_e2 = 13 - e0.count_ones();
        let mut adj16 = [0u16; 16];
        for a in 0..32 {
            for g in (1..32).step_by(2) {
                let t0 = a; let t1 = (t0 + g) % 32; let t2 = (t1 + g) % 32; let t3 = (t2 + g) % 32;
                let (ea, eb, oa, ob) = if t0 % 2 == 0 { (t0 / 2, t2 / 2, t1 / 2, t3 / 2) }
                                       else { (t1 / 2, t3 / 2, t0 / 2, t2 / 2) };
                if ((e0 >> ea) & 1) != 0 && ((e0 >> eb) & 1) != 0 {
                    adj16[oa] |= 1u16 << ob;
                    adj16[ob] |= 1u16 << oa;
                }
            }
        }
        adj16_tables.push(adj16);
        fn dfs_e2(pos: usize, mask: u16, forb: u16, cnt: u32, need: u32, bm: &[Vec<u16>; 16], adj: &[u16; 16], out: &mut Vec<u16>) {
            if pos == 16 { if cnt >= need { out.push(mask); } return; }
            let avail = (!forb) & (!((1u16 << pos) - 1));
            if cnt + avail.count_ones() < need { return; }
            if ((forb >> pos) & 1) == 0 && bm[pos].iter().all(|&req| (mask & req) != req) {
                dfs_e2(pos + 1, mask | (1u16 << pos), forb | adj[pos], cnt + 1, need, bm, adj, out);
            }
            dfs_e2(pos + 1, mask, forb, cnt, need, bm, adj, out);
        }
        let mut e2s = Vec::new();
        dfs_e2(0, 0, 0, 0, need_e2, &by_max16_u16, &adj16, &mut e2s);
        for e2 in e2s {
            let mut m32 = 0u32;
            for x in 0..16 {
                if ((e0 >> x) & 1) != 0 { m32 |= 1u32 << (2 * x); }
                if ((e2 >> x) & 1) != 0 { m32 |= 1u32 << (2 * x + 1); }
            }
            let mut best = u32::MAX;
            let mut best_code = 0u32;
            for u in (1..32).step_by(2) {
                for t in 0..32 {
                    let mut nm = 0u32;
                    for x in 0..32 {
                        if ((m32 >> ((u * x + t) % 32)) & 1) != 0 { nm |= 1u32 << x; }
                    }
                    if nm < best {
                        best = nm;
                        best_code = (u as u32) * 32 + (t as u32);
                    }
                }
            }
            raw32_map.insert(m32, best_code);
            orbs32_set.insert(best);
        }
    }
    let mut wit32_items: Vec<(u32, u32)> = raw32_map.into_iter().collect();
    wit32_items.sort_unstable();
    let mut orbs32: Vec<u32> = orbs32_set.into_iter().collect();
    orbs32.sort_unstable();

    // 3. Build + self-verify all 78 Z_64 RefuteTree32s
    let ap4_32 = gen_ap4_32(mul32);
    let mut total_branches = 0u64;
    let mut all_wits = Vec::new();
    let mut all_trees = Vec::new();
    for &e_mask in &orbs32 {
        let (adj, wits) = compute_adj_wits_32(mul64, |i| 2 * i, |i| 2 * i + 1, e_mask);
        let builder = TreeBuilder {
            ap4s: &ap4_32, adj, need_o: 12,
            mask0: 0x55555555, mask1: 0xAAAAAAAA, cap0: 8, cap1: 8,
            prefer_subcoset_focus: false,
        };
        let tree = builder.build(0, 0);
        assert!(
            verify_tree_lean_exact(&mul32, 0x55555555, 0xAAAAAAAA, 8, 8, 12, 0, 0, &adj, &tree),
            "Z64 tree failed self-check!"
        );
        total_branches += tree.count_branches();
        all_wits.push(wits);
        all_trees.push(tree);
    }

    // 4. Write lean/Order64DataZ64.lean
    let path = lean_dir.join("Order64DataZ64.lean");
    let mut w = BufWriter::new(File::create(&path).unwrap());
    writeln!(w, "/-").unwrap();
    writeln!(w, "SPDX-License-Identifier: Apache-2.0").unwrap();
    writeln!(w, "Auto-generated certificate data for `exact_Z64 : Z64.ExactMax 24` (78 Z_32 orbits).").unwrap();
    writeln!(w, "Total branches: {}. Verified against exact Lean `checkRefute32` semantics.", total_branches).unwrap();
    writeln!(w, "-/\n").unwrap();
    writeln!(w, "import Order64TreeEngine\n").unwrap();
    writeln!(w, "set_option autoImplicit false").unwrap();
    writeln!(w, "set_option relaxedAutoImplicit false\n").unwrap();
    writeln!(w, "namespace Order64DataZ64\n").unwrap();
    writeln!(w, "open Order64TreeEngine\n").unwrap();

    write_by_max_16(&mut w, "byMax16", &bm16).unwrap();
    writeln!(w).unwrap();
    write!(w, "def orbits16 : List (Nat × Nat) := [").unwrap();
    for (i, &m) in orbs16.iter().enumerate() {
        if i > 0 { write!(w, ", ").unwrap(); }
        write!(w, "({}, {})", m.count_ones(), m).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    write_wit_tree(&mut w, "witTree16", &wit16_items).unwrap();
    writeln!(w).unwrap();

    writeln!(w, "def adj16Z32 : Nat → List Nat").unwrap();
    for (i, &m) in orbs16.iter().enumerate() {
        write!(w, "  | {} => [", m).unwrap();
        for j in 0..16 {
            if j > 0 { write!(w, ",").unwrap(); }
            write!(w, "{}", adj16_tables[i][j]).unwrap();
        }
        writeln!(w, "]").unwrap();
    }
    writeln!(w, "  | _ => []\n").unwrap();

    write!(w, "def orbitsZ32 : List Nat := [").unwrap();
    for (i, &m) in orbs32.iter().enumerate() {
        if i > 0 { write!(w, ", ").unwrap(); }
        write!(w, "{}", m).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    write_wit_tree(&mut w, "witTreeZ32", &wit32_items).unwrap();
    writeln!(w).unwrap();

    for (i, wits) in all_wits.iter().enumerate() {
        write_wits_list(&mut w, &format!("witsZ64_{}", i), wits).unwrap();
    }
    writeln!(w).unwrap();
    for (i, tree) in all_trees.iter().enumerate() {
        write!(w, "def treeZ64_{} : RefuteTree32 := ", i).unwrap();
        tree.write_lean(&mut w).unwrap();
        writeln!(w).unwrap();
    }
    writeln!(w, "\ndef z64OrbitsData : List (Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) := [").unwrap();
    for (i, &m) in orbs32.iter().enumerate() {
        writeln!(w, "  ({}, witsZ64_{}, treeZ64_{}){}", m, i, i, if i + 1 < orbs32.len() { "," } else { "" }).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    writeln!(w, "end Order64DataZ64").unwrap();
    w.flush().unwrap();

    let sz = std::fs::metadata(&path).unwrap().len();
    println!("[GEN Z64] orbs16={} wit32={} orbs32={} branches={} bytes={} time={:.3}s",
        orbs16.len(), wit32_items.len(), orbs32.len(), total_branches, sz, t0.elapsed().as_secs_f64());
}

fn generate_z8x8_and_z4x16(lean_dir: &Path) {
    let t0 = Instant::now();
    let mul_z8x8 = |a: usize, b: usize| ((a / 8 + b / 8) % 8) * 8 + (a % 8 + b % 8) % 8;
    let mul_z4x16 = |a: usize, b: usize| ((a / 16 + b / 16) % 4) * 16 + (a % 16 + b % 16) % 16;
    let mul_z4x8 = |a: usize, b: usize| ((a / 8 + b / 8) % 4) * 8 + (a % 8 + b % 8) % 8;
    let mul_z2x8 = |a: usize, b: usize| ((a / 8 + b / 8) % 2) * 8 + (a % 8 + b % 8) % 8;
    let enc_e_88 = |i: usize| (i % 8) * 8 + 2 * (i / 8);
    let enc_o_88 = |i: usize| (i % 8) * 8 + 2 * (i / 8) + 1;
    let enc_e_416 = |i: usize| (i / 8) * 16 + 2 * (i % 8);
    let enc_o_416 = |i: usize| (i / 8) * 16 + 2 * (i % 8) + 1;

    let bm28 = gen_by_max_16(mul_z2x8);
    let mut bm28_u16: [Vec<u16>; 16] = std::array::from_fn(|_| Vec::new());
    for p in 0..16 {
        for &(a, b, c) in &bm28[p] {
            bm28_u16[p].push((1u16 << a) | (1u16 << b) | (1u16 << c));
        }
    }

    // 1. Z_2 x Z_8 size >= 8 with 0 in E0 -> 43 orbits under (p, c) -> (p + q*c + ta, s*c + tc)
    //    Notice this automorphism lifts to BOTH Z_4xZ_8 (and hence Z_8xZ_8 AND Z_4xZ_16)!
    //    Specifically: in Z_4xZ_8, (a, c) -> (a + 2*q*c + 2*ta, s*c + tc)!
    let raw28 = enum_16(mul_z2x8, 8);
    let mut wit28_items: Vec<(u32, u32)> = Vec::new();
    let mut orbs28_set = HashSet::new();
    for &m in &raw28 {
        let mut best = u16::MAX;
        let mut best_code = 0u32;
        for s in [1usize, 3, 5, 7] {
            for q in 0..2 {
                for ta in 0..2 {
                    for tc in 0..8 {
                        let mut nm = 0u16;
                        for x in 0..16 {
                            let np = (x / 8 + q * (x % 8) + ta) % 2;
                            let nc = (s * (x % 8) + tc) % 8;
                            if ((m >> (np * 8 + nc)) & 1) != 0 { nm |= 1u16 << x; }
                        }
                        if nm < best {
                            best = nm;
                            // code = (((s * 2 + q) * 2 + ta) * 8 + tc)
                            best_code = (((s * 2 + q) * 2 + ta) * 8 + tc) as u32;
                        }
                    }
                }
            }
        }
        wit28_items.push((m as u32, best_code));
        orbs28_set.insert(best);
    }
    wit28_items.sort_unstable();
    let mut orbs28: Vec<u16> = orbs28_set.into_iter().collect();
    orbs28.sort_unstable();

    // 2. For each of 43 orbits of Z_2 x Z_8, enumerate all valid E1 in Z_4 x Z_8 with |E0|+|E1| >= 15
    //    Canonicalize under the 64-element subgroup extending to BOTH Z_8xZ_8 and Z_4xZ_16:
    //    (a, c) -> (p*a + 2*q*c + ta, 2*r*a + s*c + tc) with p in {1,3}, q in {0,1}, r in {0..3}, s in {1,3,5,7}
    let mut adj16_tables: Vec<[u16; 16]> = Vec::new();
    let mut wit64_map: HashMap<u32, u32> = HashMap::new();
    let mut orbs176_set = HashSet::new();

    for &e0 in &orbs28 {
        let need_e1 = 15 - e0.count_ones();
        let mut adj16 = [0u16; 16];
        for a in 0..32 {
            for g in 0..32 {
                if (g / 8) % 2 == 0 { continue; }
                let t0 = a; let t1 = mul_z4x8(t0, g); let t2 = mul_z4x8(t1, g); let t3 = mul_z4x8(t2, g);
                if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
                    let (ea, eb, oa, ob) = if (t0 / 8) % 2 == 0 {
                        (((t0 / 8) / 2) * 8 + t0 % 8, ((t2 / 8) / 2) * 8 + t2 % 8,
                         ((t1 / 8) / 2) * 8 + t1 % 8, ((t3 / 8) / 2) * 8 + t3 % 8)
                    } else {
                        (((t1 / 8) / 2) * 8 + t1 % 8, ((t3 / 8) / 2) * 8 + t3 % 8,
                         ((t0 / 8) / 2) * 8 + t0 % 8, ((t2 / 8) / 2) * 8 + t2 % 8)
                    };
                    if ((e0 >> ea) & 1) != 0 && ((e0 >> eb) & 1) != 0 {
                        adj16[oa] |= 1u16 << ob;
                        adj16[ob] |= 1u16 << oa;
                    }
                }
            }
        }
        adj16_tables.push(adj16);
        fn dfs_e1(pos: usize, mask: u16, forb: u16, cnt: u32, need: u32, bm: &[Vec<u16>; 16], adj: &[u16; 16], out: &mut Vec<u16>) {
            if pos == 16 { if cnt >= need { out.push(mask); } return; }
            let avail = (!forb) & (!((1u16 << pos) - 1));
            if cnt + avail.count_ones() < need { return; }
            if ((forb >> pos) & 1) == 0 && bm[pos].iter().all(|&req| (mask & req) != req) {
                dfs_e1(pos + 1, mask | (1u16 << pos), forb | adj[pos], cnt + 1, need, bm, adj, out);
            }
            dfs_e1(pos + 1, mask, forb, cnt, need, bm, adj, out);
        }
        let mut e1s = Vec::new();
        dfs_e1(0, 0, 0, 0, need_e1, &bm28_u16, &adj16, &mut e1s);
        for e1 in e1s {
            let mut m32 = 0u32;
            for x in 0..16 {
                let p = x / 8; let c = x % 8;
                if ((e0 >> x) & 1) != 0 { m32 |= 1u32 << ((2 * p) * 8 + c); }
                if ((e1 >> x) & 1) != 0 { m32 |= 1u32 << ((2 * p + 1) * 8 + c); }
            }
            let mut best = u32::MAX;
            let mut best_code = 0u32;
            for p_idx in 0..2usize {
                let p = if p_idx == 0 { 1 } else { 3 };
                for q in 0..2usize {
                    for r in 0..4usize {
                        for s_idx in 0..4usize {
                            let s = 2 * s_idx + 1;
                            for ta in 0..4usize {
                                for tc in 0..8usize {
                                    let mut nm = 0u32;
                                    for i in 0..32 {
                                        let a = i / 8; let c = i % 8;
                                        let na = (p * a + 2 * q * c + ta) % 4;
                                        let nc = (2 * r * a + s * c + tc) % 8;
                                        if ((m32 >> (na * 8 + nc)) & 1) != 0 { nm |= 1u32 << i; }
                                    }
                                    if nm < best {
                                        best = nm;
                                        // Pack: (((((p_idx * 2 + q) * 4 + r) * 4 + s_idx) * 4 + ta) * 8 + tc)
                                        best_code = (((((p_idx * 2 + q) * 4 + r) * 4 + s_idx) * 4 + ta) * 8 + tc) as u32;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            wit64_map.insert(m32, best_code);
            orbs176_set.insert(best);
        }
    }
    let mut wit64_items: Vec<(u32, u32)> = wit64_map.into_iter().collect();
    wit64_items.sort_unstable();
    let mut orbs176: Vec<u32> = orbs176_set.into_iter().collect();
    orbs176.sort_unstable();

    // 3. Map the 176 orbits to the 88 Z_8xZ_8 orbits under full Aut(Z_4xZ_8)
    //    (a, c) -> (p*a + q*c + ta, 2*r*a + s*c + tc) with q in 0..4!
    let mut map176to88: Vec<(u32, u32)> = Vec::new();
    let mut orbs88_set = HashSet::new();
    for &m32 in &orbs176 {
        let mut best = u32::MAX;
        let mut best_code = 0u32;
        for p_idx in 0..2usize {
            let p = if p_idx == 0 { 1 } else { 3 };
            for q in 0..4usize {
                for r in 0..4usize {
                    for s_idx in 0..4usize {
                        let s = 2 * s_idx + 1;
                        for ta in 0..4usize {
                            for tc in 0..8usize {
                                let mut nm = 0u32;
                                for i in 0..32 {
                                    let a = i / 8; let c = i % 8;
                                    let na = (p * a + q * c + ta) % 4;
                                    let nc = (2 * r * a + s * c + tc) % 8;
                                    if ((m32 >> (na * 8 + nc)) & 1) != 0 { nm |= 1u32 << i; }
                                }
                                if nm < best {
                                    best = nm;
                                    // Pack: (((((p_idx * 4 + q) * 4 + r) * 4 + s_idx) * 4 + ta) * 8 + tc)
                                    best_code = (((((p_idx * 4 + q) * 4 + r) * 4 + s_idx) * 4 + ta) * 8 + tc) as u32;
                                }
                            }
                        }
                    }
                }
            }
        }
        map176to88.push((m32, best_code));
        orbs88_set.insert(best);
    }
    let mut orbs88: Vec<u32> = orbs88_set.into_iter().collect();
    orbs88.sort_unstable();

    let ap4_z4x8 = gen_ap4_32(mul_z4x8);

    // 4. Build + self-verify all 88 Z_8xZ_8 RefuteTree32s
    let mut br_88 = 0u64;
    let mut wits_88 = Vec::new();
    let mut trees_88 = Vec::new();
    for &e_mask in &orbs88 {
        let need_o = 29 - e_mask.count_ones();
        let (adj, wits) = compute_adj_wits_32(mul_z8x8, enc_e_88, enc_o_88, e_mask);
        let builder = TreeBuilder {
            ap4s: &ap4_z4x8, adj, need_o,
            mask0: 0x00FF00FF, mask1: 0xFF00FF00, cap0: 10, cap1: 10,
            prefer_subcoset_focus: false,
        };
        let tree = builder.build(0, 0);
        assert!(
            verify_tree_lean_exact(&mul_z4x8, 0x00FF00FF, 0xFF00FF00, 10, 10, need_o, 0, 0, &adj, &tree),
            "Z8xZ8 tree failed self-check!"
        );
        br_88 += tree.count_branches();
        wits_88.push(wits);
        trees_88.push(tree);
    }

    // Write lean/Order64DataZ8xZ8.lean
    let path88 = lean_dir.join("Order64DataZ8xZ8.lean");
    let mut w = BufWriter::new(File::create(&path88).unwrap());
    writeln!(w, "/-").unwrap();
    writeln!(w, "SPDX-License-Identifier: Apache-2.0").unwrap();
    writeln!(w, "Auto-generated certificate data for `exact_Z8xZ8 : Z8xZ8.ExactMax 28` (88 Z_4xZ_8 orbits)").unwrap();
    writeln!(w, "plus shared 176-orbit Z_4xZ_8 canonicalization WitTree reused by `Order64DataZ4xZ16`.").unwrap();
    writeln!(w, "Total Z_8xZ_8 branches: {}. Verified against exact Lean `checkRefute32` semantics.", br_88).unwrap();
    writeln!(w, "-/\n").unwrap();
    writeln!(w, "import Order64TreeEngine\n").unwrap();
    writeln!(w, "set_option autoImplicit false").unwrap();
    writeln!(w, "set_option relaxedAutoImplicit false\n").unwrap();
    writeln!(w, "namespace Order64DataZ8xZ8\n").unwrap();
    writeln!(w, "open Order64TreeEngine\n").unwrap();

    write_by_max_16(&mut w, "byMax28", &bm28).unwrap();
    writeln!(w).unwrap();
    write!(w, "def orbits28_8 : List (Nat × Nat) := [").unwrap();
    for (i, &m) in orbs28.iter().enumerate() {
        if i > 0 { write!(w, ", ").unwrap(); }
        write!(w, "({}, {})", m.count_ones(), m).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    write_wit_tree(&mut w, "witTree28_8", &wit28_items).unwrap();
    writeln!(w).unwrap();

    writeln!(w, "def adj16Z4xZ8 : Nat → List Nat").unwrap();
    for (i, &m) in orbs28.iter().enumerate() {
        write!(w, "  | {} => [", m).unwrap();
        for j in 0..16 {
            if j > 0 { write!(w, ",").unwrap(); }
            write!(w, "{}", adj16_tables[i][j]).unwrap();
        }
        writeln!(w, "]").unwrap();
    }
    writeln!(w, "  | _ => []\n").unwrap();

    write!(w, "def orbitsZ4xZ8_64 : List (Nat × Nat) := [").unwrap();
    for (i, &m) in orbs176.iter().enumerate() {
        if i > 0 { write!(w, ", ").unwrap(); }
        write!(w, "({}, {})", m.count_ones(), m).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    write_wit_tree(&mut w, "witTreeZ4xZ8_64", &wit64_items).unwrap();
    writeln!(w).unwrap();

    write!(w, "def orbitsZ8xZ8 : List (Nat × Nat) := [").unwrap();
    for (i, &m) in orbs88.iter().enumerate() {
        if i > 0 { write!(w, ", ").unwrap(); }
        write!(w, "({}, {})", m.count_ones(), m).unwrap();
    }
    writeln!(w, "]\n").unwrap();

    writeln!(w, "def map176to88 : Nat → Nat").unwrap();
    for &(m, code) in &map176to88 {
        writeln!(w, "  | {} => {}", m, code).unwrap();
    }
    writeln!(w, "  | _ => 0\n").unwrap();

    for (i, wits) in wits_88.iter().enumerate() {
        write_wits_list(&mut w, &format!("witsZ8xZ8_{}", i), wits).unwrap();
    }
    writeln!(w).unwrap();
    for (i, tree) in trees_88.iter().enumerate() {
        write!(w, "def treeZ8xZ8_{} : RefuteTree32 := ", i).unwrap();
        tree.write_lean(&mut w).unwrap();
        writeln!(w).unwrap();
    }
    writeln!(w, "\ndef z8x8OrbitsData : List (Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) := [").unwrap();
    for (i, &m) in orbs88.iter().enumerate() {
        writeln!(w, "  ({}, {}, witsZ8xZ8_{}, treeZ8xZ8_{}){}", m.count_ones(), m, i, i, if i + 1 < orbs88.len() { "," } else { "" }).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    writeln!(w, "end Order64DataZ8xZ8").unwrap();
    w.flush().unwrap();
    let sz88 = std::fs::metadata(&path88).unwrap().len();
    println!("[GEN Z8xZ8] orbs28={} wit64={} orbs176={} orbs88={} branches={} bytes={} time={:.3}s",
        orbs28.len(), wit64_items.len(), orbs176.len(), orbs88.len(), br_88, sz88, t0.elapsed().as_secs_f64());

    // 5. Build + self-verify all 176 Z_4xZ_16 RefuteTree32s + 19 Z_2xZ_16 adjacency tables!
    let t416 = Instant::now();
    // 19 Z_16 orbits adj in Z_2 x Z_16
    let raw16 = enum_16(|a, b| (a + b) % 16, 7);
    let mut orbs16_set = HashSet::new();
    for &m in &raw16 {
        let mut best = u16::MAX;
        for u in (1..16).step_by(2) {
            for t in 0..16 {
                let mut nm = 0u16;
                for x in 0..16 { if ((m >> ((u * x + t) % 16)) & 1) != 0 { nm |= 1u16 << x; } }
                if nm < best { best = nm; }
            }
        }
        orbs16_set.insert(best);
    }
    let mut orbs16: Vec<u16> = orbs16_set.into_iter().collect();
    orbs16.sort_unstable();
    let mut adj_z216_tables: Vec<[u16; 16]> = Vec::new();
    for &e0 in &orbs16 {
        let mut adj16 = [0u16; 16];
        for a in 0..32 {
            for g in 16..32 {
                let ap = a / 16; let ab = a % 16; let gp = g / 16; let gb = g % 16;
                let ts = [
                    (ap, ab),
                    ((ap + gp) % 2, (ab + gb) % 16),
                    ((ap + 2 * gp) % 2, (ab + 2 * gb) % 16),
                    ((ap + 3 * gp) % 2, (ab + 3 * gb) % 16),
                ];
                let mut uniq = HashSet::new();
                for &x in &ts { uniq.insert(x); }
                if uniq.len() == 4 {
                    let (ea, eb, oa, ob) = if ts[0].0 == 0 { (ts[0].1, ts[2].1, ts[1].1, ts[3].1) }
                                           else { (ts[1].1, ts[3].1, ts[0].1, ts[2].1) };
                    if ((e0 >> ea) & 1) != 0 && ((e0 >> eb) & 1) != 0 {
                        adj16[oa] |= 1u16 << ob;
                        adj16[ob] |= 1u16 << oa;
                    }
                }
            }
        }
        adj_z216_tables.push(adj16);
    }

    let mut br_416 = 0u64;
    let mut wits_416 = Vec::new();
    let mut trees_416 = Vec::new();
    for &e_mask in &orbs176 {
        let need_o = 27 - e_mask.count_ones();
        let (adj, wits) = compute_adj_wits_32(mul_z4x16, enc_e_416, enc_o_416, e_mask);
        let builder = TreeBuilder {
            ap4s: &ap4_z4x8, adj, need_o,
            mask0: 0x00FF00FF, mask1: 0xFF00FF00, cap0: 6, cap1: 6,
            prefer_subcoset_focus: true,
        };
        let tree = builder.build(0, 0);
        assert!(
            verify_tree_lean_exact(&mul_z4x8, 0x00FF00FF, 0xFF00FF00, 6, 6, need_o, 0, 0, &adj, &tree),
            "Z4xZ16 tree failed self-check!"
        );
        br_416 += tree.count_branches();
        wits_416.push(wits);
        trees_416.push(tree);
    }

    let path416 = lean_dir.join("Order64DataZ4xZ16.lean");
    let mut w = BufWriter::new(File::create(&path416).unwrap());
    writeln!(w, "/-").unwrap();
    writeln!(w, "SPDX-License-Identifier: Apache-2.0").unwrap();
    writeln!(w, "Auto-generated certificate data for `exact_Z4xZ16 : Z4xZ16.ExactMax 26` (176 H_1 orbits)").unwrap();
    writeln!(w, "plus 19-orbit adjacency table for the `z2x16_no_7_7` structural obstruction.").unwrap();
    writeln!(w, "Total Z_4xZ_16 branches: {}. Verified against exact Lean `checkRefute32` semantics.", br_416).unwrap();
    writeln!(w, "-/\n").unwrap();
    writeln!(w, "import Order64TreeEngine\n").unwrap();
    writeln!(w, "set_option autoImplicit false").unwrap();
    writeln!(w, "set_option relaxedAutoImplicit false\n").unwrap();
    writeln!(w, "namespace Order64DataZ4xZ16\n").unwrap();
    writeln!(w, "open Order64TreeEngine\n").unwrap();

    writeln!(w, "def adj16Z2xZ16 : Nat → List Nat").unwrap();
    for (i, &m) in orbs16.iter().enumerate() {
        write!(w, "  | {} => [", m).unwrap();
        for j in 0..16 {
            if j > 0 { write!(w, ",").unwrap(); }
            write!(w, "{}", adj_z216_tables[i][j]).unwrap();
        }
        writeln!(w, "]").unwrap();
    }
    writeln!(w, "  | _ => []\n").unwrap();

    for (i, wits) in wits_416.iter().enumerate() {
        write_wits_list(&mut w, &format!("witsZ4xZ16_{}", i), wits).unwrap();
    }
    writeln!(w).unwrap();
    for (i, tree) in trees_416.iter().enumerate() {
        write!(w, "def treeZ4xZ16_{} : RefuteTree32 := ", i).unwrap();
        tree.write_lean(&mut w).unwrap();
        writeln!(w).unwrap();
    }
    writeln!(w, "\ndef z4x16OrbitsData : List (Nat × Nat × List (Nat × Nat × Nat × Nat × Nat × Nat) × RefuteTree32) := [").unwrap();
    for (i, &m) in orbs176.iter().enumerate() {
        writeln!(w, "  ({}, {}, witsZ4xZ16_{}, treeZ4xZ16_{}){}", m.count_ones(), m, i, i, if i + 1 < orbs176.len() { "," } else { "" }).unwrap();
    }
    writeln!(w, "]\n").unwrap();
    writeln!(w, "end Order64DataZ4xZ16").unwrap();
    w.flush().unwrap();
    let sz416 = std::fs::metadata(&path416).unwrap().len();
    println!("[GEN Z4xZ16] orbs176={} branches={} bytes={} time={:.3}s",
        orbs176.len(), br_416, sz416, t416.elapsed().as_secs_f64());
}

fn main() {
    let lean_dir = Path::new("lean");
    generate_z64(lean_dir);
    generate_z8x8_and_z4x16(lean_dir);
    println!("ALL THREE ORDER-64 DATA MODULES GENERATED AND 100% SELF-VERIFIED!");
}
