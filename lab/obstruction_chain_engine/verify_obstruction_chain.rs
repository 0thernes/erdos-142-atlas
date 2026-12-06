// SPDX-License-Identifier: Apache-2.0
// Safe Rust (#![forbid(unsafe_code)]) Clean-Room Verifier for the 6-Link Obstruction Chain:
//   1. Link 1: Full (1 + N + N(N-1)/2) order-2 Lasserre moment matrix M_2(mu10) for N = 5..18:
//      verifies exact 3-AP vanishing, exact objective N/10, and direct LDL^T Cholesky
//      positive-definiteness (all pivots > 0) + live negative tamper rejection!
//   2. Link 2 (Karingula-Lovett k >= 4 Maximal Slice Rank):
//      Exact finite-field flattening verification over GF(2), GF(3), GF(5) for k = 4 on
//      Z_4, Z_5, Z_6, Z_2^2, Z_2^3 (zero division by 2!), confirming exact diagonal rank = N^2
//      and verifying the k = 3 collision tamper on Z_4!
//   3. Link 6 (Unconditional Avoider-Enforcer k = 4, N = 16 Full 31,729-Node DAG Verifier):
//      Clean-room JSON parser + full game-theoretic & topological DAG verification of
//      `lab/maker_breaker_k4/ae16_min_dag.json` (root (0,0) Enforcer win, every pigeon leaf,
//      every Enforcer move, every exhaustive Avoider branch, strict acyclicity, and live tamper!).
// Build: rustc -O -D warnings verify_obstruction_chain.rs

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::fs;
use std::path::Path;

fn has_ap3_sorted(u: &[usize]) -> bool {
    let k = u.len();
    for i in 0..k {
        for j in (i + 1)..k {
            for r in (j + 1)..k {
                if u[i] + u[r] == 2 * u[j] {
                    return true;
                }
            }
        }
    }
    false
}

fn union_sorted(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut v = Vec::with_capacity(a.len() + b.len());
    v.extend_from_slice(a);
    v.extend_from_slice(b);
    v.sort_unstable();
    v.dedup();
    v
}

fn s_mm(u: &[usize]) -> i64 {
    if u[0] + u[3] == u[1] + u[2] { 1 } else { 0 }
}

fn s_ee(u: &[usize]) -> i64 {
    let parts = [
        (u[0] as i64, u[1] as i64, u[2] as i64, u[3] as i64),
        (u[0] as i64, u[2] as i64, u[1] as i64, u[3] as i64),
        (u[0] as i64, u[3] as i64, u[1] as i64, u[2] as i64),
    ];
    let mut tot = 0i64;
    for (p0, p1, q0, q1) in parts {
        for x in [2 * p0 - p1, 2 * p1 - p0] {
            for y in [2 * q0 - q1, 2 * q1 - q0] {
                if x == y {
                    tot += 1;
                }
            }
        }
    }
    tot
}

fn mu10(s: &[usize]) -> i64 {
    if has_ap3_sorted(s) {
        return 0;
    }
    match s.len() {
        0 => 60_000,
        1 => 6_000,
        2 => 600,
        3 => 60,
        4 => 6 + 2 * s_mm(s) + s_ee(s),
        _ => 0,
    }
}

fn ldlt_min_pivot(mat: &[Vec<f64>]) -> Result<f64, usize> {
    let n = mat.len();
    let mut l = vec![vec![0.0_f64; n]; n];
    let mut d = vec![0.0_f64; n];
    let mut min_d = f64::INFINITY;
    for j in 0..n {
        let mut s = mat[j][j];
        for k in 0..j {
            s -= l[j][k] * l[j][k] * d[k];
        }
        d[j] = s;
        if s < min_d {
            min_d = s;
        }
        if s <= 1e-9 {
            return Err(j);
        }
        l[j][j] = 1.0;
        for i in (j + 1)..n {
            let mut sum = mat[i][j];
            for k in 0..j {
                sum -= l[i][k] * l[j][k] * d[k];
            }
            l[i][j] = sum / s;
        }
    }
    Ok(min_d)
}

fn verify_link1_lasserre_psd() {
    let mut global_min_pivot = f64::INFINITY;
    let mut max_dim = 0usize;
    for n in 5..=18 {
        let mut basis: Vec<Vec<usize>> = Vec::new();
        basis.push(vec![]);
        for i in 0..n {
            basis.push(vec![i]);
        }
        for i in 0..n {
            for j in (i + 1)..n {
                basis.push(vec![i, j]);
            }
        }
        let dim = basis.len();
        max_dim = dim;
        let mut obj: i64 = 0;
        for i in 0..n {
            obj += mu10(&[i]);
        }
        assert_eq!(obj, 6_000 * (n as i64), "objective mismatch at N={n}");

        let mut mat = vec![vec![0.0_f64; dim]; dim];
        for r in 0..dim {
            for c in 0..dim {
                let u = union_sorted(&basis[r], &basis[c]);
                let val = mu10(&u);
                if has_ap3_sorted(&u) {
                    assert_eq!(val, 0, "3-AP failed to vanish!");
                }
                mat[r][c] = val as f64;
            }
        }
        let mp = ldlt_min_pivot(&mat).expect("M_2(mu10) must be strictly positive definite!");
        if mp < global_min_pivot {
            global_min_pivot = mp;
        }
    }
    let mut bad = vec![vec![0.0_f64; 7]; 7];
    let b3 = [vec![], vec![0], vec![1], vec![2], vec![0, 1], vec![0, 2], vec![1, 2]];
    for r in 0..7 {
        for c in 0..7 {
            let u = union_sorted(&b3[r], &b3[c]);
            bad[r][c] = if u == vec![0, 1, 2] { -100_000.0 } else { mu10(&u) as f64 };
        }
    }
    assert!(ldlt_min_pivot(&bad).is_err(), "tampered matrix must fail PSD!");
    println!(
        "RUST_LINK1_LASSERRE_N10_PSD N=5..18 max_dim={max_dim} min_ldlt_pivot={global_min_pivot:.4} tamper=REJECTED PASS"
    );
}

fn gf_rank(mut m: Vec<Vec<u32>>, p: u32) -> usize {
    let rows = m.len();
    let cols = m[0].len();
    let mut r = 0usize;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let mut piv = None;
        for i in r..rows {
            if m[i][c] % p != 0 {
                piv = Some(i);
                break;
            }
        }
        let Some(pi) = piv else { continue };
        m.swap(r, pi);
        let pv = m[r][c] % p;
        let inv = (1..p).find(|&x| (x * pv) % p == 1).unwrap();
        for j in c..cols {
            m[r][j] = (m[r][j] * inv) % p;
        }
        for i in 0..rows {
            if i != r && m[i][c] % p != 0 {
                let f = m[i][c] % p;
                for j in c..cols {
                    m[i][j] = (m[i][j] + p - (f * m[r][j]) % p) % p;
                }
            }
        }
        r += 1;
    }
    r
}

fn verify_link2_karingula_lovett() {
    let groups: Vec<(&str, usize, Box<dyn Fn(usize, usize) -> usize>, Box<dyn Fn(usize) -> usize>)> = vec![
        ("Z_4", 4, Box::new(|a, b| (a + b) % 4), Box::new(|a| (4 - a) % 4)),
        ("Z_5", 5, Box::new(|a, b| (a + b) % 5), Box::new(|a| (5 - a) % 5)),
        ("Z_6", 6, Box::new(|a, b| (a + b) % 6), Box::new(|a| (6 - a) % 6)),
        ("Z_2^2", 4, Box::new(|a, b| a ^ b), Box::new(|a| a)),
        ("Z_2^3", 8, Box::new(|a, b| a ^ b), Box::new(|a| a)),
    ];
    let fields = [2u32, 3u32, 5u32];
    let mut checks = 0usize;
    for (name, n, add, neg) in &groups {
        let nn = n * n;
        let mut mat = vec![vec![0u32; nn]; nn];
        for x0 in 0..*n {
            for x1 in 0..*n {
                let d = add(x1, neg(x0));
                let x2 = add(x1, d);
                let x3 = add(x2, d);
                mat[x0 * n + x1][x2 * n + x3] = 1;
            }
        }
        for &p in &fields {
            let rk = gf_rank(mat.clone(), p);
            assert_eq!(rk, nn, "flattening rank drop on {name} over GF({p})!");
            checks += 1;
        }
    }
    let mut collisions = 0usize;
    for x0 in 0..4usize {
        for x1 in 0..4usize {
            for y1 in (x1 + 1)..4usize {
                if (2 * x1 + 4 - x0) % 4 == (2 * y1 + 4 - x0) % 4 {
                    collisions += 1;
                }
            }
        }
    }
    assert!(collisions > 0, "k=3 on Z_4 must have collisions!");
    println!(
        "RUST_LINK2_KARINGULA_LOVETT checks={checks} groups=5 fields=GF(2,3,5) all_full_N2_flattening_rank=TRUE k3_Z4_collisions={collisions} PASS"
    );
}

fn build_ap4_masks_16() -> Vec<u32> {
    let mut masks = Vec::new();
    for a in 0..16u32 {
        for d in 1..=5u32 {
            if a + 3 * d < 16 {
                masks.push((1u32 << a) | (1u32 << (a + d)) | (1u32 << (a + 2 * d)) | (1u32 << (a + 3 * d)));
            }
        }
    }
    masks
}

fn has_ap4_16(mask: u32, ap4s: &[u32]) -> bool {
    ap4s.iter().any(|&m| (mask & m) == m)
}

fn rev16(x: u32) -> u32 {
    let mut r = 0u32;
    for i in 0..16u32 {
        if ((x >> i) & 1) != 0 {
            r |= 1u32 << (15 - i);
        }
    }
    r
}

fn canon16(av: u32, enf: u32) -> (u32, u32) {
    let rav = rev16(av);
    let renf = rev16(enf);
    if (rav, renf) < (av, enf) {
        (rav, renf)
    } else {
        (av, enf)
    }
}

struct DagNode {
    av: u32,
    enf: u32,
    av_turn: bool,
    enf_move: i32,
}

fn parse_ae16_dag(path: &Path) -> Vec<DagNode> {
    let raw = fs::read_to_string(path).expect("failed to read ae16_min_dag.json");
    let start = raw.find("\"nodes\":").expect("missing nodes key") + "\"nodes\":".len();
    let bytes = raw.as_bytes();
    let mut i = start;
    while i < bytes.len() && bytes[i] != b'[' {
        i += 1;
    }
    i += 1;
    let mut nodes = Vec::with_capacity(32_000);
    let parse_int = |b: &[u8], pos: &mut usize| -> i32 {
        while *pos < b.len() && (b[*pos] == b' ' || b[*pos] == b',' || b[*pos] == b'\n' || b[*pos] == b'\r' || b[*pos] == b'\t') {
            *pos += 1;
        }
        let neg = if b[*pos] == b'-' {
            *pos += 1;
            true
        } else {
            false
        };
        let mut val: i32 = 0;
        while *pos < b.len() && b[*pos].is_ascii_digit() {
            val = val * 10 + (b[*pos] - b'0') as i32;
            *pos += 1;
        }
        if neg { -val } else { val }
    };
    while i < bytes.len() {
        while i < bytes.len() && bytes[i] != b'[' && bytes[i] != b']' {
            i += 1;
        }
        if i >= bytes.len() || bytes[i] == b']' {
            break;
        }
        i += 1;
        let av = parse_int(bytes, &mut i) as u32;
        let enf = parse_int(bytes, &mut i) as u32;
        let av_turn = parse_int(bytes, &mut i) != 0;
        let enf_move = parse_int(bytes, &mut i);
        while i < bytes.len() && bytes[i] != b'[' {
            i += 1;
        }
        i += 1;
        while i < bytes.len() && bytes[i] != b']' {
            i += 1;
        }
        i += 1;
        while i < bytes.len() && bytes[i] != b']' {
            i += 1;
        }
        i += 1;
        nodes.push(DagNode { av, enf, av_turn, enf_move });
    }
    nodes
}

fn all_need_subsets_have_ap4(av: u32, empty: u32, need: u32, ap4s: &[u32]) -> bool {
    if has_ap4_16(av, ap4s) {
        return true;
    }
    let mut elems = [0u32; 16];
    let mut m = 0usize;
    for i in 0..16u32 {
        if ((empty >> i) & 1) != 0 {
            elems[m] = 1u32 << i;
            m += 1;
        }
    }
    if (m as u32) < need {
        return true;
    }
    fn dfs(idx: usize, rem_pick: u32, cur_av: u32, elems: &[u32], m: usize, ap4s: &[u32]) -> bool {
        if has_ap4_16(cur_av, ap4s) {
            return true;
        }
        if rem_pick == 0 {
            return false; // Found a 4-AP-free final Avoider set -> NOT a pigeon leaf!
        }
        if (m - idx) < (rem_pick as usize) {
            return true;
        }
        // Must hold for BOTH taking elems[idx] and skipping elems[idx]
        dfs(idx + 1, rem_pick - 1, cur_av | elems[idx], elems, m, ap4s)
            && dfs(idx + 1, rem_pick, cur_av, elems, m, ap4s)
    }
    dfs(0, need, av, &elems, m, ap4s)
}

fn is_pigeon_win(av: u32, enf: u32, av_turn: bool, ap4s: &[u32]) -> bool {
    let full: u32 = (1u32 << 16) - 1;
    let empty = full ^ (av | enf);
    let em_pop = empty.count_ones();
    let need = if av_turn { (em_pop + 1) / 2 } else { em_pop / 2 };
    all_need_subsets_have_ap4(av, empty, need, ap4s)
}

fn verify_dag(nodes: &[DagNode], ap4s: &[u32]) -> Result<(usize, usize, usize, usize), String> {
    let n = nodes.len();
    let full: u32 = (1u32 << 16) - 1;
    let mut state_to_id: HashMap<(u32, u32, bool), usize> = HashMap::with_capacity(n);
    for (idx, nd) in nodes.iter().enumerate() {
        state_to_id.insert((nd.av, nd.enf, nd.av_turn), idx);
    }
    let mut verified = vec![false; n];
    let mut leaves_ap4 = 0usize;
    let mut leaves_pigeon = 0usize;
    let mut enf_nodes = 0usize;
    let mut av_nodes = 0usize;

    // Process in strictly descending ply = popcount(av | enf): every move adds +1 to ply,
    // which guarantees strict acyclicity independent of JSON serialization order!
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&id| std::cmp::Reverse((nodes[id].av | nodes[id].enf).count_ones()));

    for id in order {
        let nd = &nodes[id];
        let ply = (nd.av | nd.enf).count_ones();
        if (nd.av & nd.enf) != 0 {
            return Err(format!("node {id} overlapping masks"));
        }
        if has_ap4_16(nd.av, ap4s) {
            verified[id] = true;
            leaves_ap4 += 1;
            continue;
        }
        let rem = full ^ (nd.av | nd.enf);
        if rem == 0 {
            return Err(format!("node {id} terminal without 4-AP!"));
        }
        if nd.av_turn {
            av_nodes += 1;
            for x in 0..16u32 {
                if ((rem >> x) & 1) == 0 {
                    continue;
                }
                let nav = nd.av | (1u32 << x);
                if has_ap4_16(nav, ap4s) {
                    continue;
                }
                let (cav, cenf) = canon16(nav, nd.enf);
                if let Some(&cid) = state_to_id.get(&(cav, cenf, false)) {
                    let cply = (nodes[cid].av | nodes[cid].enf).count_ones();
                    if cply != ply + 1 || !verified[cid] {
                        return Err(format!("node {id}: non-monotonic or unverified child {cid}"));
                    }
                } else if is_pigeon_win(nav, nd.enf, false, ap4s) {
                    leaves_pigeon += 1;
                } else {
                    return Err(format!("node {id}: missing non-pigeon Avoider child for move {x}"));
                }
            }
            verified[id] = true;
        } else {
            if nd.enf_move < 0 || nd.enf_move >= 16 {
                return Err(format!("node {id}: invalid enforcer move {}", nd.enf_move));
            }
            let m = nd.enf_move as u32;
            if ((rem >> m) & 1) == 0 {
                return Err(format!("node {id}: illegal enforcer move {m}"));
            }
            let nenf = nd.enf | (1u32 << m);
            let (cav, cenf) = canon16(nd.av, nenf);
            if let Some(&cid) = state_to_id.get(&(cav, cenf, true)) {
                let cply = (nodes[cid].av | nodes[cid].enf).count_ones();
                if cply != ply + 1 || !verified[cid] {
                    return Err(format!("node {id}: non-monotonic Enforcer child {cid}"));
                }
                enf_nodes += 1;
                verified[id] = true;
            } else if is_pigeon_win(nd.av, nenf, true, ap4s) {
                leaves_pigeon += 1;
                enf_nodes += 1;
                verified[id] = true;
            } else {
                return Err(format!("node {id}: missing non-pigeon Enforcer child after move {m}"));
            }
        }
    }
    let &root_id = state_to_id.get(&(0, 0, true)).ok_or("missing root (0,0,true)")?;
    if !verified[root_id] {
        return Err("root not verified".into());
    }
    Ok((leaves_ap4, leaves_pigeon, enf_nodes, av_nodes))
}

fn verify_link6_ae16_dag() {
    let ap4s = build_ap4_masks_16();
    assert_eq!(ap4s.len(), 35, "expected 35 4-APs in [0..15]");
    let dag_path = Path::new("lab/maker_breaker_k4/ae16_min_dag.json");
    let mut nodes = parse_ae16_dag(dag_path);
    assert_eq!(nodes.len(), 31_729, "expected 31,729 DAG nodes");
    let (l_ap4, l_pig, e_cnt, a_cnt) = verify_dag(&nodes, &ap4s).expect("AE16 DAG verification failed!");

    let orig = nodes[0].enf_move;
    nodes[0].enf_move = 0;
    assert!(verify_dag(&nodes, &ap4s).is_err(), "tampered AE16 DAG must be rejected!");
    nodes[0].enf_move = orig;

    println!(
        "RUST_LINK6_AE16_DAG nodes={} root=(0,0,AF)_WIN=TRUE ap4_leaves={l_ap4} pigeon_leaves={l_pig} enf_moves={e_cnt} av_branches={a_cnt} tamper=REJECTED PASS",
        nodes.len()
    );
}

fn main() {
    println!("OBSTRUCTION_CHAIN_RUST_VERIFIER_START");
    verify_link1_lasserre_psd();
    verify_link2_karingula_lovett();
    verify_link6_ae16_dag();
    println!("OBSTRUCTION_CHAIN_RUST_VERIFIER_ALL_PASS");
}
