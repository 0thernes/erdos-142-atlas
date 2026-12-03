// Independent Clean-Room Rust 1.94.1 Verifier for the Order-16 Non-Abelian 3-AP & 4-AP Atlas
// Re-derives ALL 14 groups of order 16 from scratch, verifies all group axioms & 91 non-isomorphisms,
// and performs exact bitmask branch-and-bound for alpha_3(G), alpha_4(G), and alpha_4^{2s}(G),
// confirming:
//   - Theorem C.1: Quantum Pauli P_1 = D_8 * C_4 isospectral 4-AP drop (10 < 12)
//   - Theorem C.2: Opposite-sign 3-AP isospectral lift (6 < 8)
//   - Theorem C.3: Two-sided 4-AP modular splitting M_16 (8 < 10)
//
// Compile: rustc --edition 2021 -O verify_nonabelian.rs -o verify_nonabelian.exe

use std::collections::{BTreeMap, BTreeSet};

type Table16 = [[usize; 16]; 16];

fn make_table<F: Fn(usize, usize) -> usize>(f: F) -> Table16 {
    let mut t = [[0usize; 16]; 16];
    for i in 0..16 {
        for j in 0..16 {
            t[i][j] = f(i, j);
        }
    }
    t
}

fn verify_group_axioms(name: &str, t: &Table16) {
    for x in 0..16 {
        assert_eq!(t[0][x], x, "{name}: left id failed at {x}");
        assert_eq!(t[x][0], x, "{name}: right id failed at {x}");
        let mut seen_r = [false; 16];
        let mut seen_c = [false; 16];
        for y in 0..16 {
            seen_r[t[x][y]] = true;
            seen_c[t[y][x]] = true;
        }
        assert!(seen_r.iter().all(|&b| b), "{name}: row {x} not bijection");
        assert!(seen_c.iter().all(|&b| b), "{name}: col {x} not bijection");
    }
    for a in 0..16 {
        for b in 0..16 {
            let ab = t[a][b];
            for c in 0..16 {
                assert_eq!(t[ab][c], t[a][t[b][c]], "{name}: assoc failed ({a},{b},{c})");
            }
        }
    }
}

fn elem_order(t: &Table16, x: usize) -> usize {
    let mut cur = x;
    let mut k = 1;
    while cur != 0 {
        cur = t[cur][x];
        k += 1;
    }
    k
}

fn signature(t: &Table16) -> [usize; 7] {
    let mut o2 = 0; let mut o4 = 0; let mut o8 = 0; let mut o16 = 0;
    let mut zsz = 0; let mut zo4 = 0;
    let mut sqs = [false; 16];
    for x in 0..16 {
        let ord = elem_order(t, x);
        match ord { 2 => o2 += 1, 4 => o4 += 1, 8 => o8 += 1, 16 => o16 += 1, _ => {} }
        let central = (0..16).all(|y| t[x][y] == t[y][x]);
        if central {
            zsz += 1;
            if ord == 4 { zo4 += 1; }
        }
        sqs[t[x][x]] = true;
    }
    let nsq = sqs.iter().filter(|&&b| b).count();
    [o2, o4, o8, o16, zsz, zo4, nsq]
}

fn extract_edges(t: &Table16, k: usize, two_sided: bool) -> Vec<u16> {
    let mut set = BTreeSet::new();
    if !two_sided {
        for a in 0..16 {
            for g in 0..16 {
                let mut cur = a;
                let mut mask: u16 = 1u16 << a;
                let mut ok = true;
                for _ in 1..k {
                    cur = t[cur][g];
                    let bit = 1u16 << cur;
                    if (mask & bit) != 0 { ok = false; break; }
                    mask |= bit;
                }
                if ok { set.insert(mask); }
            }
        }
    } else {
        for a in 0..16 {
            for g in 0..16 {
                for h in 0..16 {
                    let mut cur = a;
                    let mut mask: u16 = 1u16 << a;
                    let mut ok = true;
                    for _ in 1..k {
                        cur = t[t[g][cur]][h];
                        let bit = 1u16 << cur;
                        if (mask & bit) != 0 { ok = false; break; }
                        mask |= bit;
                    }
                    if ok { set.insert(mask); }
                }
            }
        }
    }
    set.into_iter().collect()
}

fn exact_max_indep(edges: &[u16]) -> usize {
    // Exact exhaustive check over all 2^16 subsets via branch-and-bound
    fn dfs(edges: &[u16], pos: usize, cur: u16, sz: usize, best: &mut usize) {
        if sz + (16 - pos) <= *best { return; }
        if pos == 16 {
            if sz > *best { *best = sz; }
            return;
        }
        let next = cur | (1u16 << pos);
        if !edges.iter().any(|&e| (next & e) == e) {
            dfs(edges, pos + 1, next, sz + 1, best);
        }
        dfs(edges, pos + 1, cur, sz, best);
    }
    let mut best = 0;
    dfs(edges, 0, 0, 0, &mut best);
    best
}

fn build_all_14() -> Vec<(&'static str, &'static str, Table16, usize, usize, usize)> {
    let sd = |m: usize, k: usize, act: fn(usize, usize) -> usize| -> Table16 {
        make_table(|a, b| {
            let (x1, y1) = (a % m, a / m);
            let (x2, y2) = (b % m, b / m);
            ((x1 + act(y1, x2)) % m) + m * ((y1 + y2) % k)
        })
    };
    let d8 = |a: usize, b: usize| -> usize {
        let (x1, y1) = (a % 4, a / 4);
        let (x2, y2) = (b % 4, b / 4);
        let nx = if y1 == 1 { (x1 + 4 - x2) % 4 } else { (x1 + x2) % 4 };
        nx + 4 * ((y1 + y2) % 2)
    };
    let q8 = |a: usize, b: usize| -> usize {
        let (x1, y1) = (a % 4, a / 4);
        let (x2, y2) = (b % 4, b / 4);
        if y1 == 0 { ((x1 + x2) % 4) + 4 * y2 }
        else { ((x1 + 4 - x2 + if y2 == 1 { 2 } else { 0 }) % 4) + 4 * ((1 + y2) % 2) }
    };
    vec![
        ("SG(16,1)",  "C16",          make_table(|a, b| (a + b) % 16), 6, 8, 8),
        ("SG(16,2)",  "C4xC4",        make_table(|a, b| (((a>>2)+(b>>2))%4)*4 + (((a&3)+(b&3))%4)), 6, 10, 10),
        ("SG(16,5)",  "C8xC2",        make_table(|a, b| (((a>>1)+(b>>1))%8)*2 + ((a&1)^(b&1))), 8, 10, 10),
        ("SG(16,10)", "C4xC2^2",      make_table(|a, b| (((a>>2)+(b>>2))%4)*4 + (((a>>1)&1)^((b>>1)&1))*2 + ((a&1)^(b&1))), 8, 12, 12),
        ("SG(16,14)", "C2^4",         make_table(|a, b| a ^ b), 16, 16, 16),
        ("SG(16,7)",  "D16",          sd(8, 2, |y, x| if y != 0 { (8 - x) % 8 } else { x }), 8, 10, 7),
        ("SG(16,8)",  "SD16",         sd(8, 2, |y, x| if y != 0 { (3 * x) % 8 } else { x }), 6, 8, 6),
        ("SG(16,6)",  "M16",          sd(8, 2, |y, x| if y != 0 { (5 * x) % 8 } else { x }), 8, 10, 8),
        ("SG(16,9)",  "Q16",          make_table(|a, b| {
            let (x1, y1) = (a % 8, a / 8); let (x2, y2) = (b % 8, b / 8);
            if y1 == 0 { ((x1 + x2) % 8) + 8 * y2 }
            else { ((x1 + 8 - x2 + if y2 == 1 { 4 } else { 0 }) % 8) + 8 * ((1 + y2) % 2) }
        }), 6, 8, 7),
        ("SG(16,4)",  "C4:C4",        sd(4, 4, |y, x| if y % 2 != 0 { (4 - x) % 4 } else { x }), 8, 10, 9),
        ("SG(16,11)", "D8xC2",        make_table(|a, b| d8(a>>1, b>>1)*2 + ((a&1)^(b&1))), 8, 12, 10),
        ("SG(16,12)", "Q8xC2",        make_table(|a, b| q8(a>>1, b>>1)*2 + ((a&1)^(b&1))), 8, 10, 10),
        ("SG(16,13)", "D8*C4(Pauli)", make_table(|a, b| {
            let (x1, y1, z1) = ((a>>3)&1, (a>>2)&1, a&3);
            let (x2, y2, z2) = ((b>>3)&1, (b>>2)&1, b&3);
            ((x1 ^ x2) << 3) | ((y1 ^ y2) << 2) | ((z1 + z2 + 2 * y1 * x2) % 4)
        }), 8, 10, 9),
        ("SG(16,3)",  "(C4xC2):C2",   make_table(|u, v| {
            let (a1, b1, c1) = (u&3, (u>>2)&1, (u>>3)&1);
            let (a2, b2, c2) = (v&3, (v>>2)&1, (v>>3)&1);
            ((a1 + a2) % 4) | ((b1 ^ b2 ^ (c1 & (a2 & 1))) << 2) | ((c1 ^ c2) << 3)
        }), 8, 12, 9),
    ]
}

fn main() {
    let groups = build_all_14();
    assert_eq!(groups.len(), 14);
    let mut sigs = BTreeMap::new();
    println!("=== RUST 1.94.1 INDEPENDENT ALL-14 ORDER-16 NON-ABELIAN ATLAS VERIFIER ===");
    for (sg, name, tbl, exp3, exp4, exp42) in &groups {
        verify_group_axioms(name, tbl);
        let sig = signature(tbl);
        assert!(sigs.insert(sig, *name).is_none(), "Duplicate signature for {name}");
        let e3 = extract_edges(tbl, 3, false);
        let e4 = extract_edges(tbl, 4, false);
        let e42 = extract_edges(tbl, 4, true);
        let a3 = exact_max_indep(&e3);
        let a4 = exact_max_indep(&e4);
        let a42 = exact_max_indep(&e42);
        assert_eq!(a3, *exp3, "{name}: alpha3 mismatch");
        assert_eq!(a4, *exp4, "{name}: alpha4 mismatch");
        assert_eq!(a42, *exp42, "{name}: alpha4_2s mismatch");
        println!("  {sg:<10} {name:<14} sig={sig:?} | #3={:>3} a3={a3:>2} | #4={:>3} a4={a4:>2} | #4_2s={:>3} a4_2s={a42:>2} [PASS]",
                 e3.len(), e4.len(), e42.len());
    }
    println!("OVERALL RUST VERIFICATION: ALL 14 GROUPS, 91 NON-ISOS, AND 42 EXACT VALUES PASSED!");
}
