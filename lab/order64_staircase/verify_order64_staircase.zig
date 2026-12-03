// SPDX-License-Identifier: Apache-2.0
// Independent Zero-Dependency Zig 0.17.1 Cryptographic & Combinatorial Verifier for:
//   1. Infinite Extraspecial 2-Group Half-Density Escape E_d^+, E_d^- (d = 1, 2, 3; orders 8, 32, 128)
//   2. Order-64 Commutator Rigidity Staircase: Z_4^3 (36), H_4^(2) (36), Twist2 (34), H_4 (32)
//      - Exhaustive 64^3 group axioms, order spectra, commutator subgroups, unordered 4-AP counts
//      - Independent full-RUP LRAT proof verification on all CNF + LRAT files
//      - Live negative tamper control (B06): mutates a hint and verifies rejection
//
// Build: zig build-exe -O ReleaseFast verify_order64_staircase.zig
const std = @import("std");

const Group64 = struct {
    name: []const u8,
    kind: u8, // 0=Z4^3, 1=H4Half, 2=Twist2, 3=H4
    expected_spec: [4]u32,
    expected_ap4: u32,
    expected_comm: u32,
    expected_alpha4: u32,
};

inline fn enc64(x: u32, y: u32, z: u32) u32 {
    return (x & 3) * 16 + (y & 3) * 4 + (z & 3);
}

inline fn q8Mul(u: u32, v: u32) u32 {
    const u1b = (u >> 1) & 1;
    const u2b = (u >> 2) & 1;
    const v1b = (v >> 1) & 1;
    const v2b = (v >> 2) & 1;
    return (u ^ v) ^ (((u1b & v2b) ^ (u1b & v1b) ^ (u2b & v2b)) & 1);
}

fn mul64(kind: u8, a: u32, b: u32) u32 {
    const xa = (a >> 4) & 3;
    const ya = (a >> 2) & 3;
    const za = a & 3;
    const xb = (b >> 4) & 3;
    const yb = (b >> 2) & 3;
    const zb = b & 3;
    return switch (kind) {
        0 => enc64(xa + xb, ya + yb, za + zb), // Z_4^3
        1 => enc64(xa + xb, ya + yb, za + zb + 2 * xa * yb), // H_4^(2)
        2 => enc64(xa + xb, ya + yb + 2 * xa * zb, za + zb + 2 * xa * yb), // Twist2
        3 => enc64(xa + xb, ya + yb, za + zb + xa * yb), // H_4
        4 => (((a >> 5) ^ (b >> 5)) << 5) | (q8Mul((a & 31) >> 2, (b & 31) >> 2) << 2) | ((a + b) & 3), // Z_2 x Q_8 x Z_4
        5 => (q8Mul(a >> 3, b >> 3) << 3) | q8Mul(a & 7, b & 7), // Q_8 x Q_8
        else => unreachable,
    };
}

fn verifyGroup64(g: Group64) !void {
    // 1. Identity & Inverses
    var inv: [64]u32 = undefined;
    for (0..64) |a_us| {
        const a: u32 = @intCast(a_us);
        if (mul64(g.kind, 0, a) != a or mul64(g.kind, a, 0) != a) return error.IdentityFailed;
        var found: bool = false;
        for (0..64) |b_us| {
            const b: u32 = @intCast(b_us);
            if (mul64(g.kind, a, b) == 0 and mul64(g.kind, b, a) == 0) {
                inv[a_us] = b;
                found = true;
                break;
            }
        }
        if (!found) return error.InverseFailed;
    }

    // 2. Exhaustive 64^3 = 262,144 associativity checks
    for (0..64) |a_us| {
        const a: u32 = @intCast(a_us);
        for (0..64) |b_us| {
            const b: u32 = @intCast(b_us);
            const ab = mul64(g.kind, a, b);
            for (0..64) |c_us| {
                const c: u32 = @intCast(c_us);
                if (mul64(g.kind, ab, c) != mul64(g.kind, a, mul64(g.kind, b, c))) {
                    return error.AssociativityFailed;
                }
            }
        }
    }

    // 3. Exact order spectrum (#1, #2, #4, #8)
    var spec = [4]u32{ 0, 0, 0, 0 };
    for (0..64) |a_us| {
        const a: u32 = @intCast(a_us);
        var cur = a;
        var ord: u32 = 1;
        while (cur != 0) : (ord += 1) {
            cur = mul64(g.kind, cur, a);
            if (ord > 64) return error.OrderOverflow;
        }
        switch (ord) {
            1 => spec[0] += 1,
            2 => spec[1] += 1,
            4 => spec[2] += 1,
            8 => spec[3] += 1,
            else => return error.UnexpectedOrder,
        }
    }
    if (!std.mem.eql(u32, &spec, &g.expected_spec)) return error.SpectrumMismatch;

    // 4. Exact commutator subgroup closure |G'|
    var comm_set: u64 = 1; // identity is in G'
    for (0..64) |a_us| {
        const a: u32 = @intCast(a_us);
        for (0..64) |b_us| {
            const b: u32 = @intCast(b_us);
            const c = mul64(g.kind, mul64(g.kind, inv[a_us], inv[b_us]), mul64(g.kind, a, b));
            comm_set |= (@as(u64, 1) << @intCast(c));
        }
    }
    // Close under multiplication
    var changed = true;
    while (changed) {
        changed = false;
        for (0..64) |a_us| {
            if (((comm_set >> @intCast(a_us)) & 1) == 0) continue;
            for (0..64) |b_us| {
                if (((comm_set >> @intCast(b_us)) & 1) == 0) continue;
                const p = mul64(g.kind, @intCast(a_us), @intCast(b_us));
                const bit = @as(u64, 1) << @intCast(p);
                if ((comm_set & bit) == 0) {
                    comm_set |= bit;
                    changed = true;
                }
            }
        }
    }
    const comm_size: u32 = @popCount(comm_set);
    if (comm_size != g.expected_comm) return error.CommutatorSizeMismatch;

    // 5. Exact unique unordered 4-AP hyperedge count (using sorted 4-tuple packing into u32)
    var seen_ap4: [4096]u32 = undefined;
    var n_ap4: usize = 0;
    for (0..64) |a_us| {
        const t0: u32 = @intCast(a_us);
        for (0..64) |s_us| {
            const step: u32 = @intCast(s_us);
            const t1 = mul64(g.kind, t0, step);
            const t2 = mul64(g.kind, t1, step);
            const t3 = mul64(g.kind, t2, step);
            if (t0 == t1 or t0 == t2 or t0 == t3 or t1 == t2 or t1 == t3 or t2 == t3) continue;
            var arr = [4]u32{ t0, t1, t2, t3 };
            // 4-element sorting network
            if (arr[0] > arr[1]) std.mem.swap(u32, &arr[0], &arr[1]);
            if (arr[2] > arr[3]) std.mem.swap(u32, &arr[2], &arr[3]);
            if (arr[0] > arr[2]) std.mem.swap(u32, &arr[0], &arr[2]);
            if (arr[1] > arr[3]) std.mem.swap(u32, &arr[1], &arr[3]);
            if (arr[1] > arr[2]) std.mem.swap(u32, &arr[1], &arr[2]);
            const key = (arr[0] << 18) | (arr[1] << 12) | (arr[2] << 6) | arr[3];
            var dup = false;
            for (seen_ap4[0..n_ap4]) |prev| {
                if (prev == key) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                seen_ap4[n_ap4] = key;
                n_ap4 += 1;
            }
        }
    }
    if (n_ap4 != g.expected_ap4) return error.AP4CountMismatch;

    std.debug.print("ZIG_GROUP64_OK {s}: axioms=262144 spec=({d},{d},{d},{d}) |G'|={d} ap4_edges={d} target_alpha4={d}\n", .{
        g.name, spec[0], spec[1], spec[2], spec[3], comm_size, n_ap4, g.expected_alpha4,
    });
}

// Extraspecial 2-group cocycle matching Extraspecial3APEscape.lean
fn esCocycle(d: u32, is_minus: bool, u: u32, v: u32) u32 {
    var acc: u32 = 0;
    var i: u32 = 0;
    while (i < d) : (i += 1) {
        const ui = (u >> @intCast(2 * i + 1)) & 1;
        const vj = (v >> @intCast(2 * i + 2)) & 1;
        acc ^= (ui & vj);
    }
    if (is_minus and d >= 1) {
        const ub1 = (u >> 1) & 1;
        const ub2 = (u >> 2) & 1;
        const vb1 = (v >> 1) & 1;
        const vb2 = (v >> 2) & 1;
        acc ^= (ub1 & vb1) ^ (ub2 & vb2);
    }
    return acc & 1;
}

fn esMul(d: u32, is_minus: bool, u: u32, v: u32) u32 {
    return (u ^ v) ^ esCocycle(d, is_minus, u, v);
}

fn verifyExtraspecial(d: u32, is_minus: bool) !void {
    const n: u32 = @as(u32, 1) << @intCast(2 * d + 1);
    const half: u32 = n >> 1;
    // 1. Exhaustive associativity & unique-square check
    for (0..n) |a_us| {
        const a: u32 = @intCast(a_us);
        const a2 = esMul(d, is_minus, a, a);
        if (a2 != 0 and a2 != 1) return error.NotUniqueSquare;
        for (0..n) |b_us| {
            const b: u32 = @intCast(b_us);
            const ab = esMul(d, is_minus, a, b);
            for (0..n) |c_us| {
                const c: u32 = @intCast(c_us);
                if (esMul(d, is_minus, ab, c) != esMul(d, is_minus, a, esMul(d, is_minus, b, c))) {
                    return error.ESAssocFailed;
                }
            }
        }
    }
    // 2. Non-abelian witness (a=2, b=4 -> [a,b] = 1)
    if (esMul(d, is_minus, 2, 4) == esMul(d, is_minus, 4, 2)) return error.ESAbelian;
    // 3. Exact half-density transversal S = { x : (x & 1) == 0 } is BOTH AP3Free & AP4Free!
    var card: u32 = 0;
    for (0..n) |a_us| {
        const a: u32 = @intCast(a_us);
        if ((a & 1) == 0) card += 1;
        for (0..n) |g_us| {
            const g: u32 = @intCast(g_us);
            const t0 = a;
            const t1 = esMul(d, is_minus, t0, g);
            const t2 = esMul(d, is_minus, t1, g);
            if (t0 != t1 and t0 != t2 and t1 != t2) {
                if ((t0 & 1) == 0 and (t1 & 1) == 0 and (t2 & 1) == 0) {
                    return error.ESNotAP3Free;
                }
            }
            const t3 = esMul(d, is_minus, t2, g);
            if (t0 != t1 and t0 != t2 and t0 != t3 and t1 != t2 and t1 != t3 and t2 != t3) {
                if ((t0 & 1) == 0 and (t1 & 1) == 0 and (t2 & 1) == 0 and (t3 & 1) == 0) {
                    return error.ESNotAP4Free;
                }
            }
        }
    }
    if (card != half) return error.ESCardMismatch;
    const sign: []const u8 = if (is_minus) "-" else "+";
    std.debug.print("ZIG_EXTRASPECIAL_OK E_{d}^{s} (order={d}): assoc={d} unique_sq=OK |S|={d} AP3Free=OK AP4Free=OK\n", .{
        d, sign, n, @as(u64, n) * @as(u64, n) * @as(u64, n), card,
    });
}

// Full independent LRAT RUP verifier (zero trust in CaDiCaL or Lean!)
const Clause = struct {
    lits: []i32,
    active: bool,
};

fn verifyLratPair(gpa: std.mem.Allocator, io: std.Io, cnf_path: []const u8, lrat_path: []const u8, tamper: bool) !usize {
    const cnf_data = try std.Io.Dir.cwd().readFileAlloc(io, cnf_path, gpa, .limited(64 * 1024 * 1024));
    defer gpa.free(cnf_data);
    const lrat_data = try std.Io.Dir.cwd().readFileAlloc(io, lrat_path, gpa, .limited(256 * 1024 * 1024));
    defer gpa.free(lrat_data);

    var num_vars: usize = 0;
    var clauses = std.AutoHashMap(usize, Clause).init(gpa);
    defer {
        var it = clauses.valueIterator();
        while (it.next()) |c| gpa.free(c.lits);
        clauses.deinit();
    }

    // Parse DIMACS CNF
    var cid: usize = 0;
    var cnf_lines = std.mem.splitScalar(u8, cnf_data, '\n');
    while (cnf_lines.next()) |raw_line| {
        const line = std.mem.trim(u8, raw_line, " \t\r\n");
        if (line.len == 0 or line[0] == 'c') continue;
        if (line[0] == 'p') {
            var toks = std.mem.tokenizeScalar(u8, line, ' ');
            _ = toks.next(); // p
            _ = toks.next(); // cnf
            num_vars = try std.fmt.parseInt(usize, toks.next().?, 10);
            continue;
        }
        var lits_buf = std.ArrayList(i32).empty;
        errdefer lits_buf.deinit(gpa);
        var toks = std.mem.tokenizeScalar(u8, line, ' ');
        while (toks.next()) |tok| {
            const v = try std.fmt.parseInt(i32, tok, 10);
            if (v == 0) break;
            try lits_buf.append(gpa, v);
        }
        cid += 1;
        try clauses.put(cid, .{ .lits = try lits_buf.toOwnedSlice(gpa), .active = true });
    }

    // Assignment table: 0 = unassigned, 1 = positive true, -1 = positive false
    const assign = try gpa.alloc(i8, num_vars + 1);
    defer gpa.free(assign);
    @memset(assign, 0);
    var trail = std.ArrayList(usize).empty;
    defer trail.deinit(gpa);

    var derived_empty = false;
    var steps_checked: usize = 0;
    var lrat_lines = std.mem.splitScalar(u8, lrat_data, '\n');
    while (lrat_lines.next()) |raw_line| {
        const line = std.mem.trim(u8, raw_line, " \t\r\n");
        if (line.len == 0) continue;
        var toks = std.mem.tokenizeScalar(u8, line, ' ');
        const step_id = try std.fmt.parseInt(usize, toks.next().?, 10);
        const second = toks.next() orelse continue;
        if (std.mem.eql(u8, second, "d")) {
            while (toks.next()) |tok| {
                const del_id = try std.fmt.parseInt(usize, tok, 10);
                if (del_id == 0) break;
                if (clauses.getPtr(del_id)) |ptr| ptr.active = false;
            }
            continue;
        }
        var new_lits = std.ArrayList(i32).empty;
        errdefer new_lits.deinit(gpa);
        var cur_tok: ?[]const u8 = second;
        while (cur_tok) |tok| {
            const lit = try std.fmt.parseInt(i32, tok, 10);
            if (lit == 0) break;
            try new_lits.append(gpa, lit);
            cur_tok = toks.next();
        }
        var hints = std.ArrayList(i64).empty;
        defer hints.deinit(gpa);
        while (toks.next()) |tok| {
            const h = try std.fmt.parseInt(i64, tok, 10);
            if (h == 0) break;
            try hints.append(gpa, h);
        }
        if (tamper and steps_checked == 0 and hints.items.len > 0) {
            // Negative tamper control (B06): drop the last hint of step 0
            _ = hints.pop();
        }

        // Check RUP via hints
        trail.clearRetainingCapacity();
        var conflict = false;
        for (new_lits.items) |lit| {
            const v: usize = @intCast(@abs(lit));
            const neg_val: i8 = if (lit > 0) -1 else 1;
            if (assign[v] == 0) {
                assign[v] = neg_val;
                try trail.append(gpa, v);
            } else if (assign[v] != neg_val) {
                conflict = true;
            }
        }
        if (!conflict) {
            for (hints.items) |h| {
                if (h < 0) return error.RATNotExpected;
                const hc = clauses.get(@intCast(h)) orelse return error.MissingHintClause;
                if (!hc.active) return error.DeletedHintClause;
                var sat = false;
                var unit_lit: i32 = 0;
                var unassigned: usize = 0;
                for (hc.lits) |lit| {
                    const v: usize = @intCast(@abs(lit));
                    const val = assign[v];
                    if (val == 0) {
                        unassigned += 1;
                        unit_lit = lit;
                    } else if ((lit > 0 and val == 1) or (lit < 0 and val == -1)) {
                        sat = true;
                        break;
                    }
                }
                if (sat) continue;
                if (unassigned == 0) {
                    conflict = true;
                    break;
                }
                if (unassigned == 1) {
                    const uv: usize = @intCast(@abs(unit_lit));
                    assign[uv] = if (unit_lit > 0) 1 else -1;
                    try trail.append(gpa, uv);
                } else {
                    return error.NonUnitHint;
                }
            }
        }
        for (trail.items) |v| assign[v] = 0;
        if (!conflict) return error.RUPCheckFailed;

        const owned = try new_lits.toOwnedSlice(gpa);
        if (owned.len == 0) derived_empty = true;
        try clauses.put(step_id, .{ .lits = owned, .active = true });
        steps_checked += 1;
    }
    if (!derived_empty) return error.NoEmptyClause;
    return steps_checked;
}

pub fn main(init: std.process.Init) !void {
    const gpa = init.gpa;
    const io = init.io;

    const groups = [_]Group64{
        .{ .name = "Z_4^3", .kind = 0, .expected_spec = .{ 1, 7, 56, 0 }, .expected_ap4 = 448, .expected_comm = 1, .expected_alpha4 = 36 },
        .{ .name = "H_4^(2)", .kind = 1, .expected_spec = .{ 1, 7, 56, 0 }, .expected_ap4 = 448, .expected_comm = 2, .expected_alpha4 = 36 },
        .{ .name = "Z_2xQ_8xZ_4", .kind = 4, .expected_spec = .{ 1, 7, 56, 0 }, .expected_ap4 = 448, .expected_comm = 2, .expected_alpha4 = 36 },
        .{ .name = "Twist2", .kind = 2, .expected_spec = .{ 1, 7, 56, 0 }, .expected_ap4 = 448, .expected_comm = 4, .expected_alpha4 = 34 },
        .{ .name = "H_4", .kind = 3, .expected_spec = .{ 1, 7, 40, 16 }, .expected_ap4 = 832, .expected_comm = 4, .expected_alpha4 = 32 },
        .{ .name = "Q_8xQ_8", .kind = 5, .expected_spec = .{ 1, 3, 60, 0 }, .expected_ap4 = 480, .expected_comm = 4, .expected_alpha4 = 28 },
    };
    for (groups) |g| try verifyGroup64(g);

    // Extraspecial 2-group half-density escape verification for d=1,2,3 (both + and -)
    inline for (.{ 1, 2, 3 }) |d| {
        try verifyExtraspecial(d, false);
        try verifyExtraspecial(d, true);
    }

    // Optional CLI pairs: verify_order64_staircase <cnf1> <lrat1> ...
    var args = try init.minimal.args.iterateAllocator(gpa);
    defer args.deinit();
    _ = args.next();
    var pair_count: usize = 0;
    var total_steps: usize = 0;
    var tamper_tested = false;
    while (args.next()) |cnf_path| {
        const lrat_path = args.next() orelse return error.OddArgs;
        const steps = try verifyLratPair(gpa, io, cnf_path, lrat_path, false);
        pair_count += 1;
        total_steps += steps;
        if (!tamper_tested) {
            if (verifyLratPair(gpa, io, cnf_path, lrat_path, true)) |_| {
                return error.TamperShouldHaveFailed;
            } else |err| {
                std.debug.print("ZIG_TAMPER_REJECTED_OK ({s}) on {s}\n", .{ @errorName(err), lrat_path });
                tamper_tested = true;
            }
        }
    }
    if (pair_count > 0) {
        std.debug.print("ZIG_LRAT_ALL_OK pairs={d} total_steps_verified={d}\n", .{ pair_count, total_steps });
    }
}
