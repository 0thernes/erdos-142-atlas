// SPDX-License-Identifier: Apache-2.0
// Independent zero-dependency Rust DRAT (RUP + RAT) UNSAT proof verifier
// for prime_thresholds (F-HOL-07).
//
// Usage: drat_check <formula.cnf> <proof.drat>
// Exits 0 iff every addition step in <proof.drat> is RUP (or RAT on its pivot
// literal) with respect to the active clause database, and the proof derives
// the empty clause. Exits non-zero on any invalid step or missing empty clause.

use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::process;

#[derive(Clone)]
struct Clause {
    lits: Vec<i32>,
    active: bool,
}

fn lit_to_idx(lit: i32) -> usize {
    if lit > 0 {
        (lit as usize) * 2
    } else {
        ((-lit) as usize) * 2 + 1
    }
}

struct Checker {
    max_var: usize,
    clauses: Vec<Clause>,
    /// Active clause indices keyed by sorted literal vector for exact deletion.
    clause_map: HashMap<Vec<i32>, Vec<usize>>,
    /// Occurrence list per literal index (for fast watched/unit propagation & RAT).
    /// Using 2-watched literals for blazing-fast RUP propagation!
    watches: Vec<Vec<usize>>,
    /// Unit clauses (length == 1) always tracked directly.
    units: Vec<usize>,
    /// Empty clause seen?
    has_empty: bool,
    /// Assignment array: 0 = unassigned, 1 = true, -1 = false (indexed by var 1..=max_var)
    val: Vec<i8>,
    trail: Vec<i32>,
}

impl Checker {
    fn new(max_var: usize) -> Self {
        let cap = (max_var + 2) * 2;
        Self {
            max_var,
            clauses: Vec::new(),
            clause_map: HashMap::new(),
            watches: vec![Vec::new(); cap],
            units: Vec::new(),
            has_empty: false,
            val: vec![0; max_var + 2],
            trail: Vec::new(),
        }
    }

    fn ensure_var(&mut self, v: usize) {
        if v > self.max_var {
            self.max_var = v;
            let need_val = self.max_var + 2;
            if self.val.len() < need_val {
                self.val.resize(need_val, 0);
            }
            let need_w = need_val * 2;
            if self.watches.len() < need_w {
                self.watches.resize(need_w, Vec::new());
            }
        }
    }

    #[inline]
    fn lit_val(&self, lit: i32) -> i8 {
        let v = lit.unsigned_abs() as usize;
        if v >= self.val.len() {
            return 0;
        }
        let s = self.val[v];
        if lit > 0 { s } else { -s }
    }

    #[inline]
    fn assign(&mut self, lit: i32) -> bool {
        let cur = self.lit_val(lit);
        if cur == 1 {
            return true;
        }
        if cur == -1 {
            return false;
        }
        let v = lit.unsigned_abs() as usize;
        self.val[v] = if lit > 0 { 1 } else { -1 };
        self.trail.push(lit);
        true
    }

    fn clear_trail(&mut self) {
        for &lit in &self.trail {
            let v = lit.unsigned_abs() as usize;
            self.val[v] = 0;
        }
        self.trail.clear();
    }

    fn normalize_key(lits: &[i32]) -> Vec<i32> {
        let mut k = lits.to_vec();
        k.sort_unstable();
        k.dedup();
        k
    }

    fn add_clause(&mut self, raw: Vec<i32>) {
        // Dedup preserving first literal (pivot for RAT)
        let mut lits = Vec::with_capacity(raw.len());
        let mut taut = false;
        for &l in &raw {
            self.ensure_var(l.unsigned_abs() as usize);
            if lits.contains(&(-l)) {
                taut = true;
            }
            if !lits.contains(&l) {
                lits.push(l);
            }
        }
        if taut {
            return;
        }
        let cid = self.clauses.len();
        let key = Self::normalize_key(&lits);
        if lits.is_empty() {
            self.has_empty = true;
        } else if lits.len() == 1 {
            self.units.push(cid);
        } else {
            self.watches[lit_to_idx(lits[0])].push(cid);
            self.watches[lit_to_idx(lits[1])].push(cid);
        }
        self.clauses.push(Clause { lits, active: true });
        self.clause_map.entry(key).or_default().push(cid);
    }

    fn delete_clause(&mut self, raw: &[i32]) {
        let key = Self::normalize_key(raw);
        if let Some(vec) = self.clause_map.get_mut(&key) {
            if let Some(cid) = vec.pop() {
                self.clauses[cid].active = false;
            }
        }
    }

    /// Run unit propagation from current trail; returns true if conflict reached.
    fn propagate(&mut self) -> bool {
        if self.has_empty {
            return true;
        }
        // First enqueue all active unit clauses
        for i in 0..self.units.len() {
            let cid = self.units[i];
            if !self.clauses[cid].active {
                continue;
            }
            let lit = self.clauses[cid].lits[0];
            if !self.assign(lit) {
                return true;
            }
        }

        let mut qhead = 0usize;
        while qhead < self.trail.len() {
            let p = self.trail[qhead];
            qhead += 1;
            let false_lit = -p;
            let w_idx = lit_to_idx(false_lit);

            let mut i = 0usize;
            while i < self.watches[w_idx].len() {
                let cid = self.watches[w_idx][i];
                if !self.clauses[cid].active {
                    self.watches[w_idx].swap_remove(i);
                    continue;
                }
                // Make false_lit be lits[1]
                if self.clauses[cid].lits[0] == false_lit {
                    self.clauses[cid].lits.swap(0, 1);
                }
                let first = self.clauses[cid].lits[0];
                if self.lit_val(first) == 1 {
                    i += 1;
                    continue;
                }
                // Search for replacement watch
                let mut found = false;
                let len = self.clauses[cid].lits.len();
                for j in 2..len {
                    let cand = self.clauses[cid].lits[j];
                    if self.lit_val(cand) != -1 {
                        self.clauses[cid].lits.swap(1, j);
                        self.watches[lit_to_idx(cand)].push(cid);
                        self.watches[w_idx].swap_remove(i);
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                // Unit or conflict
                if !self.assign(first) {
                    return true;
                }
                i += 1;
            }
        }
        false
    }

    /// Check whether `clause` is RUP under active database.
    fn is_rup(&mut self, clause: &[i32]) -> bool {
        self.clear_trail();
        for &lit in clause {
            self.ensure_var(lit.unsigned_abs() as usize);
            if !self.assign(-lit) {
                self.clear_trail();
                return true; // tautological clause (contains l and -l)
            }
        }
        let conflict = self.propagate();
        self.clear_trail();
        conflict
    }

    /// Full RAT check on pivot = clause[0] when RUP fails.
    fn is_rat(&mut self, clause: &[i32]) -> bool {
        if clause.is_empty() {
            return false;
        }
        let pivot = clause[0];
        let neg_pivot = -pivot;
        // Collect all active clauses containing -pivot
        let candidates: Vec<usize> = self
            .clauses
            .iter()
            .enumerate()
            .filter(|(_, c)| c.active && c.lits.contains(&neg_pivot))
            .map(|(idx, _)| idx)
            .collect();

        for cid in candidates {
            // Build resolvent: (clause \ {pivot}) U (D \ {-pivot})
            let mut resolvent = Vec::new();
            let mut taut = false;
            for &l in clause {
                if !resolvent.contains(&l) {
                    if resolvent.contains(&(-l)) {
                        taut = true;
                        break;
                    }
                    resolvent.push(l);
                }
            }
            if taut {
                continue;
            }
            let d_lits = self.clauses[cid].lits.clone();
            for &l in &d_lits {
                if l == neg_pivot {
                    continue;
                }
                if resolvent.contains(&(-l)) {
                    taut = true;
                    break;
                }
                if !resolvent.contains(&l) {
                    resolvent.push(l);
                }
            }
            if taut {
                continue;
            }
            if !self.is_rup(&resolvent) {
                return false;
            }
        }
        true
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("Usage: {} <formula.cnf> <proof.drat>", args[0]);
        process::exit(2);
    }

    let cnf_file = File::open(&args[1]).unwrap_or_else(|e| {
        eprintln!("Failed to open CNF {}: {}", args[1], e);
        process::exit(2);
    });
    let mut checker = Checker::new(1024);
    let mut orig_clauses = 0usize;
    let mut cur_clause = Vec::new();
    for line in BufReader::new(cnf_file).lines() {
        let line = line.unwrap();
        let s = line.trim();
        if s.is_empty() || s.starts_with('c') || s.starts_with('p') {
            continue;
        }
        for tok in s.split_whitespace() {
            let v: i32 = tok.parse().unwrap_or_else(|_| {
                eprintln!("Bad token in CNF: {}", tok);
                process::exit(2);
            });
            if v == 0 {
                checker.add_clause(std::mem::take(&mut cur_clause));
                orig_clauses += 1;
            } else {
                cur_clause.push(v);
            }
        }
    }
    if !cur_clause.is_empty() {
        checker.add_clause(cur_clause);
        orig_clauses += 1;
    }

    let drat_file = File::open(&args[2]).unwrap_or_else(|e| {
        eprintln!("Failed to open DRAT {}: {}", args[2], e);
        process::exit(2);
    });
    let mut rup_steps = 0usize;
    let mut rat_steps = 0usize;
    let mut del_steps = 0usize;
    let mut derived_empty = false;

    for (line_no, line) in BufReader::new(drat_file).lines().enumerate() {
        let line = line.unwrap();
        let s = line.trim();
        if s.is_empty() || s.starts_with('c') {
            continue;
        }
        let mut parts = s.split_whitespace();
        let first = match parts.next() {
            Some(tok) => tok,
            None => continue,
        };
        if first == "d" {
            let mut lits = Vec::new();
            for tok in parts {
                let v: i32 = tok.parse().unwrap();
                if v == 0 {
                    break;
                }
                lits.push(v);
            }
            checker.delete_clause(&lits);
            del_steps += 1;
            continue;
        }

        let mut lits = Vec::new();
        let v0: i32 = first.parse().unwrap_or_else(|_| {
            eprintln!("Bad DRAT token at line {}: {}", line_no + 1, first);
            process::exit(1);
        });
        if v0 != 0 {
            lits.push(v0);
            for tok in parts {
                let v: i32 = tok.parse().unwrap();
                if v == 0 {
                    break;
                }
                lits.push(v);
            }
        }

        if checker.is_rup(&lits) {
            rup_steps += 1;
        } else if checker.is_rat(&lits) {
            rat_steps += 1;
        } else {
            eprintln!("FAIL DRAT verification at line {}: clause {:?} is neither RUP nor RAT", line_no + 1, lits);
            process::exit(1);
        }

        if lits.is_empty() {
            derived_empty = true;
            break;
        }
        checker.add_clause(lits);
    }

    if !derived_empty {
        eprintln!("FAIL DRAT proof ended without deriving the empty clause");
        process::exit(1);
    }

    println!(
        "VERIFIED UNSAT: orig_clauses={} rup={} rat={} del={}",
        orig_clauses, rup_steps, rat_steps, del_steps
    );
}
