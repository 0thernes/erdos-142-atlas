// SPDX-License-Identifier: Apache-2.0
// Independent Safe Rust 1.94.1 Verifier (#![forbid(unsafe_code)], zero external crates) for:
//   1. Infinite Extraspecial 2-Group Half-Density Escape E_d^+, E_d^- (d = 1, 2, 3)
//   2. Order-64 Commutator Rigidity Staircase: Z_4^3 (36), H_4^(2) (36), Twist2 (34), H_4 (32)
//      - Exhaustive 64^3 group axioms, order spectra, commutator subgroups, unordered 4-AP counts
//      - Independent full-RUP LRAT proof verification on all CNF + LRAT pairs
//      - Live negative tamper control (B06)
//
// Build: rustc -O lab/order64_staircase/verify_order64_staircase.rs -o .tmp/verify_order64_staircase_rs.exe

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::process;

#[derive(Clone, Copy)]
struct Group64 {
    name: &'static str,
    kind: u8,
    expected_spec: [u32; 4],
    expected_ap4: usize,
    expected_comm: u32,
    expected_alpha4: u32,
}

#[inline]
fn enc64(x: u32, y: u32, z: u32) -> u32 {
    (x & 3) * 16 + (y & 3) * 4 + (z & 3)
}

#[inline]
fn q8_mul(u: u32, v: u32) -> u32 {
    let (u1, u2) = ((u >> 1) & 1, (u >> 2) & 1);
    let (v1, v2) = ((v >> 1) & 1, (v >> 2) & 1);
    (u ^ v) ^ (((u1 & v2) ^ (u1 & v1) ^ (u2 & v2)) & 1)
}

fn mul64(kind: u8, a: u32, b: u32) -> u32 {
    let (xa, ya, za) = ((a >> 4) & 3, (a >> 2) & 3, a & 3);
    let (xb, yb, zb) = ((b >> 4) & 3, (b >> 2) & 3, b & 3);
    match kind {
        0 => enc64(xa + xb, ya + yb, za + zb),
        1 => enc64(xa + xb, ya + yb, za + zb + 2 * xa * yb),
        2 => enc64(xa + xb, ya + yb + 2 * xa * zb, za + zb + 2 * xa * yb),
        3 => enc64(xa + xb, ya + yb, za + zb + xa * yb),
        4 => (((a >> 5) ^ (b >> 5)) << 5) | (q8_mul((a & 31) >> 2, (b & 31) >> 2) << 2) | ((a + b) & 3),
        5 => (q8_mul(a >> 3, b >> 3) << 3) | q8_mul(a & 7, b & 7),
        _ => unreachable!(),
    }
}

fn verify_group64(g: Group64) -> Result<(), String> {
    let mut inv = [0u32; 64];
    for a in 0..64u32 {
        if mul64(g.kind, 0, a) != a || mul64(g.kind, a, 0) != a {
            return Err(format!("{}: identity failed at {}", g.name, a));
        }
        let mut found = false;
        for b in 0..64u32 {
            if mul64(g.kind, a, b) == 0 && mul64(g.kind, b, a) == 0 {
                inv[a as usize] = b;
                found = true;
                break;
            }
        }
        if !found {
            return Err(format!("{}: inverse missing at {}", g.name, a));
        }
    }

    for a in 0..64u32 {
        for b in 0..64u32 {
            let ab = mul64(g.kind, a, b);
            for c in 0..64u32 {
                if mul64(g.kind, ab, c) != mul64(g.kind, a, mul64(g.kind, b, c)) {
                    return Err(format!("{}: associativity failed at ({},{},{})", g.name, a, b, c));
                }
            }
        }
    }

    let mut spec = [0u32; 4];
    for a in 0..64u32 {
        let mut cur = a;
        let mut ord = 1u32;
        while cur != 0 {
            cur = mul64(g.kind, cur, a);
            ord += 1;
            if ord > 64 {
                return Err(format!("{}: order overflow", g.name));
            }
        }
        match ord {
            1 => spec[0] += 1,
            2 => spec[1] += 1,
            4 => spec[2] += 1,
            8 => spec[3] += 1,
            _ => return Err(format!("{}: unexpected order {}", g.name, ord)),
        }
    }
    if spec != g.expected_spec {
        return Err(format!("{}: spec mismatch {:?} != {:?}", g.name, spec, g.expected_spec));
    }

    let mut comm_mask: u64 = 1;
    for a in 0..64u32 {
        for b in 0..64u32 {
            let c = mul64(g.kind, mul64(g.kind, inv[a as usize], inv[b as usize]), mul64(g.kind, a, b));
            comm_mask |= 1u64 << c;
        }
    }
    loop {
        let mut changed = false;
        for a in 0..64u32 {
            if (comm_mask >> a) & 1 == 0 {
                continue;
            }
            for b in 0..64u32 {
                if (comm_mask >> b) & 1 == 0 {
                    continue;
                }
                let p = mul64(g.kind, a, b);
                if (comm_mask >> p) & 1 == 0 {
                    comm_mask |= 1u64 << p;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let comm_size = comm_mask.count_ones();
    if comm_size != g.expected_comm {
        return Err(format!("{}: |G'| mismatch {} != {}", g.name, comm_size, g.expected_comm));
    }

    let mut ap4_set: HashSet<[u32; 4]> = HashSet::new();
    for t0 in 0..64u32 {
        for s in 0..64u32 {
            let t1 = mul64(g.kind, t0, s);
            let t2 = mul64(g.kind, t1, s);
            let t3 = mul64(g.kind, t2, s);
            if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 {
                let mut quad = [t0, t1, t2, t3];
                quad.sort_unstable();
                ap4_set.insert(quad);
            }
        }
    }
    if ap4_set.len() != g.expected_ap4 {
        return Err(format!("{}: ap4 count {} != {}", g.name, ap4_set.len(), g.expected_ap4));
    }

    println!(
        "RUST_GROUP64_OK {}: axioms=262144 spec=({},{},{},{}) |G'|={} ap4_edges={} target_alpha4={}",
        g.name, spec[0], spec[1], spec[2], spec[3], comm_size, ap4_set.len(), g.expected_alpha4
    );
    Ok(())
}

fn es_cocycle(d: u32, is_minus: bool, u: u32, v: u32) -> u32 {
    let mut acc = 0u32;
    for i in 0..d {
        acc ^= ((u >> (2 * i + 1)) & 1) & ((v >> (2 * i + 2)) & 1);
    }
    if is_minus && d >= 1 {
        acc ^= (((u >> 1) & 1) & ((v >> 1) & 1)) ^ (((u >> 2) & 1) & ((v >> 2) & 1));
    }
    acc & 1
}

fn es_mul(d: u32, is_minus: bool, u: u32, v: u32) -> u32 {
    (u ^ v) ^ es_cocycle(d, is_minus, u, v)
}

fn verify_extraspecial(d: u32, is_minus: bool) -> Result<(), String> {
    let n = 1u32 << (2 * d + 1);
    let half = n >> 1;
    for a in 0..n {
        let a2 = es_mul(d, is_minus, a, a);
        if a2 != 0 && a2 != 1 {
            return Err(format!("E_{}: unique square failed at {}", d, a));
        }
        for b in 0..n {
            let ab = es_mul(d, is_minus, a, b);
            for c in 0..n {
                if es_mul(d, is_minus, ab, c) != es_mul(d, is_minus, a, es_mul(d, is_minus, b, c)) {
                    return Err(format!("E_{}: assoc failed", d));
                }
            }
        }
    }
    if es_mul(d, is_minus, 2, 4) == es_mul(d, is_minus, 4, 2) {
        return Err(format!("E_{}: abelian!", d));
    }
    let mut card = 0u32;
    for a in 0..n {
        if (a & 1) == 0 {
            card += 1;
        }
        for g in 0..n {
            let t0 = a;
            let t1 = es_mul(d, is_minus, t0, g);
            let t2 = es_mul(d, is_minus, t1, g);
            if t0 != t1 && t0 != t2 && t1 != t2 && (t0 & 1) == 0 && (t1 & 1) == 0 && (t2 & 1) == 0 {
                return Err(format!("E_{}: AP3 violation", d));
            }
            let t3 = es_mul(d, is_minus, t2, g);
            if t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3
                && (t0 & 1) == 0 && (t1 & 1) == 0 && (t2 & 1) == 0 && (t3 & 1) == 0
            {
                return Err(format!("E_{}: AP4 violation", d));
            }
        }
    }
    if card != half {
        return Err(format!("E_{}: card mismatch", d));
    }
    let sign = if is_minus { "-" } else { "+" };
    println!(
        "RUST_EXTRASPECIAL_OK E_{}^{} (order={}): assoc={} unique_sq=OK |S|={} AP3Free=OK AP4Free=OK",
        d,
        sign,
        n,
        (n as u64) * (n as u64) * (n as u64),
        card
    );
    Ok(())
}

fn verify_lrat_pair(cnf_path: &str, lrat_path: &str, tamper: bool) -> Result<usize, String> {
    let cnf_text = fs::read_to_string(cnf_path).map_err(|e| e.to_string())?;
    let lrat_text = fs::read_to_string(lrat_path).map_err(|e| e.to_string())?;

    let mut num_vars = 0usize;
    let mut clauses: HashMap<usize, (Vec<i32>, bool)> = HashMap::new();
    let mut cid = 0usize;

    for raw in cnf_text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            let parts: Vec<&str> = line.split_whitespace().collect();
            num_vars = parts[2].parse().map_err(|_| "bad p cnf".to_string())?;
            continue;
        }
        let mut lits = Vec::new();
        for tok in line.split_whitespace() {
            let v: i32 = tok.parse().map_err(|_| "bad cnf lit".to_string())?;
            if v == 0 {
                break;
            }
            lits.push(v);
        }
        cid += 1;
        clauses.insert(cid, (lits, true));
    }

    let mut assign = vec![0i8; num_vars + 1];
    let mut trail: Vec<usize> = Vec::new();
    let mut derived_empty = false;
    let mut steps_checked = 0usize;

    for raw in lrat_text.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        let step_id: usize = parts[0].parse().map_err(|_| "bad step id".to_string())?;
        if parts[1] == "d" {
            for tok in &parts[2..] {
                let d_id: usize = tok.parse().map_err(|_| "bad del id".to_string())?;
                if d_id == 0 {
                    break;
                }
                if let Some(entry) = clauses.get_mut(&d_id) {
                    entry.1 = false;
                }
            }
            continue;
        }
        let mut idx = 1usize;
        let mut new_lits: Vec<i32> = Vec::new();
        while idx < parts.len() {
            let lit: i32 = parts[idx].parse().map_err(|_| "bad lrat lit".to_string())?;
            idx += 1;
            if lit == 0 {
                break;
            }
            new_lits.push(lit);
        }
        let mut hints: Vec<i64> = Vec::new();
        while idx < parts.len() {
            let h: i64 = parts[idx].parse().map_err(|_| "bad lrat hint".to_string())?;
            idx += 1;
            if h == 0 {
                break;
            }
            hints.push(h);
        }
        if tamper && steps_checked == 0 && !hints.is_empty() {
            hints.pop();
        }

        trail.clear();
        let mut conflict = false;
        for &lit in &new_lits {
            let v = lit.unsigned_abs() as usize;
            let neg_val = if lit > 0 { -1 } else { 1 };
            if assign[v] == 0 {
                assign[v] = neg_val;
                trail.push(v);
            } else if assign[v] != neg_val {
                conflict = true;
            }
        }
        if !conflict {
            for &h in &hints {
                if h < 0 {
                    return Err("RAT hint not expected".to_string());
                }
                let (hc_lits, active) = clauses.get(&(h as usize)).ok_or("missing hint clause")?;
                if !*active {
                    return Err("deleted hint clause".to_string());
                }
                let mut sat = false;
                let mut unit_lit = 0i32;
                let mut unassigned = 0usize;
                for &lit in hc_lits {
                    let v = lit.unsigned_abs() as usize;
                    let val = assign[v];
                    if val == 0 {
                        unassigned += 1;
                        unit_lit = lit;
                    } else if (lit > 0 && val == 1) || (lit < 0 && val == -1) {
                        sat = true;
                        break;
                    }
                }
                if sat {
                    continue;
                }
                if unassigned == 0 {
                    conflict = true;
                    break;
                }
                if unassigned == 1 {
                    let uv = unit_lit.unsigned_abs() as usize;
                    assign[uv] = if unit_lit > 0 { 1 } else { -1 };
                    trail.push(uv);
                } else {
                    for &v in &trail {
                        assign[v] = 0;
                    }
                    return Err("non-unit hint".to_string());
                }
            }
        }
        for &v in &trail {
            assign[v] = 0;
        }
        if !conflict {
            return Err("RUPCheckFailed".to_string());
        }
        if new_lits.is_empty() {
            derived_empty = true;
        }
        clauses.insert(step_id, (new_lits, true));
        steps_checked += 1;
    }

    if !derived_empty {
        return Err("NoEmptyClause".to_string());
    }
    Ok(steps_checked)
}

fn main() {
    let groups = [
        Group64 { name: "Z_4^3", kind: 0, expected_spec: [1, 7, 56, 0], expected_ap4: 448, expected_comm: 1, expected_alpha4: 36 },
        Group64 { name: "H_4^(2)", kind: 1, expected_spec: [1, 7, 56, 0], expected_ap4: 448, expected_comm: 2, expected_alpha4: 36 },
        Group64 { name: "Z_2xQ_8xZ_4", kind: 4, expected_spec: [1, 7, 56, 0], expected_ap4: 448, expected_comm: 2, expected_alpha4: 36 },
        Group64 { name: "Twist2", kind: 2, expected_spec: [1, 7, 56, 0], expected_ap4: 448, expected_comm: 4, expected_alpha4: 34 },
        Group64 { name: "H_4", kind: 3, expected_spec: [1, 7, 40, 16], expected_ap4: 832, expected_comm: 4, expected_alpha4: 32 },
        Group64 { name: "Q_8xQ_8", kind: 5, expected_spec: [1, 3, 60, 0], expected_ap4: 480, expected_comm: 4, expected_alpha4: 28 },
    ];
    for g in groups {
        if let Err(e) = verify_group64(g) {
            eprintln!("ERR: {}", e);
            process::exit(1);
        }
    }
    for d in [1u32, 2, 3] {
        for is_minus in [false, true] {
            if let Err(e) = verify_extraspecial(d, is_minus) {
                eprintln!("ERR: {}", e);
                process::exit(1);
            }
        }
    }

    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() % 2 != 0 {
        eprintln!("ERR: odd number of CNF/LRAT arguments");
        process::exit(2);
    }
    let mut total_steps = 0usize;
    let mut tamper_tested = false;
    for chunk in args.chunks(2) {
        match verify_lrat_pair(&chunk[0], &chunk[1], false) {
            Ok(st) => total_steps += st,
            Err(e) => {
                eprintln!("ERR verifying {}: {}", chunk[1], e);
                process::exit(1);
            }
        }
        if !tamper_tested {
            match verify_lrat_pair(&chunk[0], &chunk[1], true) {
                Ok(_) => {
                    eprintln!("ERR: tamper check passed unexpectedly!");
                    process::exit(1);
                }
                Err(e) => {
                    println!("RUST_TAMPER_REJECTED_OK ({}) on {}", e, chunk[1]);
                    tamper_tested = true;
                }
            }
        }
    }
    if !args.is_empty() {
        println!("RUST_LRAT_ALL_OK pairs={} total_steps_verified={}", args.len() / 2, total_steps);
    }
}
