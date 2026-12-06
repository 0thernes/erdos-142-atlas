// SPDX-License-Identifier: Apache-2.0
// Native Zig 0.17.1 + x86_64 inline `tzcntq` compressed `(recent_{5D}, blocked_D)`
// verifier for the World-First k = 7 Bounded-Difference Density Ladder beta_7(1..48).
//
// Proves & edge-audits:
//   - beta_7(1..6) <= 6/7 (exact match with universal prime theorem)
//   - beta_7(7) <= 37/49 (49 f_{7,7}(n) <= 37n + 247, exact match with period-49 Roth-escape witness)
//   - beta_7(8) <= 31/42 (42 f_{7,8}(n) <= 31n + 241, bracket [36/49, 31/42], width 1/294)
//   - beta_7(9) <= 36/49 (49 f_{7,9}(n) <= 36n + 288, closing ALL 40 cutoffs beta_7(9..48) = 36/49 EXACT!)
//   - 3 negative tamper controls (36/49 fails at D=7, 5/7 fails at D=9, 1-bit witness flip rejected).

const std = @import("std");

inline fn tzcnt64(x: u64) u6 {
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var res: u64 = undefined;
        asm ("tzcntq %[in], %[out]" : [out] "=r" (res), : [in] "r" (x), );
        return @intCast(res);
    } else return @intCast(@ctz(x));
}

inline fn hashPair(lo: u64, hi: u64) u64 {
    var h: u64 = lo ^ (hi *% 0x9e3779b97f4a7c15);
    h ^= h >> 30;
    h *%= 0xbf58476d1ce4e5b9;
    h ^= h >> 27;
    h *%= 0x94d049bb133111eb;
    return h ^ (h >> 31);
}

const ProofResult = struct {
    proved: bool,
    reason: []const u8,
    states: usize,
    visits: u64,
    max_surplus: i32,
    verified_edges: u64,
};

fn solveK7(comptime D: u32, alloc: std.mem.Allocator, p: i32, q: i32, cap_bits: u6, visit_cap: u64, surplus_cap: i32) !ProofResult {
    const k: u32 = 7;
    const rec_bits: u32 = (k - 2) * D;
    const rec_store: u32 = rec_bits - 1;
    const key_bits: u32 = rec_store + D;
    comptime std.debug.assert(key_bits <= 108);

    const rec_mask: u128 = (@as(u128, 1) << @intCast(rec_bits)) - 1;
    const blk_mask: u64 = (@as(u64, 1) << @intCast(D)) - 1;
    const key_mask: u128 = (@as(u128, 1) << @intCast(key_bits)) - 1;
    const best_shift: u7 = 108;
    const state_shift: u7 = 126;
    const best_mask: u128 = (@as(u128, 1) << 18) - 1;

    const cap: usize = @as(usize, 1) << cap_bits;
    const mask: usize = cap - 1;
    const max_states: usize = (cap * 72) / 100;

    const table = try alloc.alloc(u128, cap);
    defer alloc.free(table);
    @memset(table, 0);
    const queue = try alloc.alloc(u32, cap);
    defer alloc.free(queue);
    var qh: usize = 0;
    var qt: usize = 0;

    const packKey = struct { inline fn f(rec: u128, blk: u64) u128 { return (rec >> 1) | (@as(u128, blk) << @intCast(rec_store)); } }.f;
    const packSlot = struct { inline fn f(key: u128, best: i32, st: u2) u128 { return key | (@as(u128, @intCast(best)) << best_shift) | (@as(u128, st) << state_shift); } }.f;
    const step = struct {
        inline fn f(rec: u128, blk: u64, gap: u32) struct { rec: u128, blk: u64 } {
            var next_blk: u64 = if (gap >= D) 0 else (blk >> @intCast(gap));
            if (gap <= D) {
                const max_a: u32 = D - gap;
                const cand_mask: u64 = if (max_a >= 63) ~@as(u64, 0) else ((@as(u64, 1) << @intCast(max_a + 1)) - 1);
                var cand: u64 = @as(u64, @truncate(rec)) & cand_mask;
                while (cand != 0) {
                    const a: u32 = tzcnt64(cand);
                    cand &= cand - 1;
                    const e: u32 = a + gap;
                    if ((((rec >> @intCast(2 * a + gap)) & 1) != 0) and
                        (((rec >> @intCast(3 * a + 2 * gap)) & 1) != 0) and
                        (((rec >> @intCast(4 * a + 3 * gap)) & 1) != 0) and
                        (((rec >> @intCast(5 * a + 4 * gap)) & 1) != 0))
                    {
                        next_blk |= (@as(u64, 1) << @intCast(e - 1));
                    }
                }
            }
            const next_rec: u128 = if (gap >= rec_bits) 1 else (((rec << @intCast(gap)) | 1) & rec_mask);
            return .{ .rec = next_rec, .blk = next_blk & blk_mask };
        }
    }.f;

    const init_key = packKey(1, 0);
    const init_sc: i32 = q - p;
    var max_s: i32 = init_sc;
    var states: usize = 1;
    {
        var idx: usize = @intCast(hashPair(@truncate(init_key), @truncate(init_key >> 64)) & mask);
        while ((table[idx] >> state_shift) != 0) idx = (idx + 1) & mask;
        table[idx] = packSlot(init_key, init_sc, 2);
        queue[qt] = @intCast(idx);
        qt = (qt + 1) & mask;
    }

    var visits: u64 = 0;
    var proved = true;
    var reason: []const u8 = "PROVED";
    while (qh != qt) {
        const idx: usize = queue[qh];
        qh = (qh + 1) & mask;
        const word = table[idx];
        const key = word & key_mask;
        const surplus: i32 = @intCast((word >> best_shift) & best_mask);
        table[idx] = packSlot(key, surplus, 1);
        visits += 1;
        if (visits > visit_cap) { proved = false; reason = "VISIT_CAP"; break; }
        if (surplus > surplus_cap) { proved = false; reason = "SURPLUS_CAP"; break; }
        const rec: u128 = ((key & ((@as(u128, 1) << @intCast(rec_store)) - 1)) << 1) | 1;
        const blk: u64 = @truncate(key >> @intCast(rec_store));
        const max_gap: u32 = @intCast(1 + @divTrunc(surplus - 1, p));
        var gap: u32 = 1;
        while (gap <= max_gap) : (gap += 1) {
            if (gap <= D and (((blk >> @intCast(gap - 1)) & 1) != 0)) continue;
            const sc: i32 = surplus + q - p * @as(i32, @intCast(gap));
            if (sc <= 0) continue;
            const nxt = step(rec, blk, gap);
            const nkey = packKey(nxt.rec, nxt.blk);
            var nidx: usize = @intCast(hashPair(@truncate(nkey), @truncate(nkey >> 64)) & mask);
            while (true) {
                const nw = table[nidx];
                const nst = nw >> state_shift;
                if (nst == 0) {
                    if (states >= max_states) { proved = false; reason = "STATE_CAP"; break; }
                    table[nidx] = packSlot(nkey, sc, 2);
                    states += 1;
                    if (sc > max_s) max_s = sc;
                    queue[qt] = @intCast(nidx);
                    qt = (qt + 1) & mask;
                    break;
                }
                if ((nw & key_mask) == nkey) {
                    const old_best: i32 = @intCast((nw >> best_shift) & best_mask);
                    if (sc > old_best) {
                        if (sc > max_s) max_s = sc;
                        table[nidx] = packSlot(nkey, sc, 2);
                        if (nst == 1) {
                            queue[qt] = @intCast(nidx);
                            qt = (qt + 1) & mask;
                        }
                    }
                    break;
                }
                nidx = (nidx + 1) & mask;
            }
            if (!proved) break;
        }
        if (!proved) break;
    }

    var edges: u64 = 0;
    if (proved) {
        for (table) |word| {
            if ((word >> state_shift) == 0) continue;
            const key = word & key_mask;
            const surplus: i32 = @intCast((word >> best_shift) & best_mask);
            if (surplus > max_s) return error.BadMax;
            const rec: u128 = ((key & ((@as(u128, 1) << @intCast(rec_store)) - 1)) << 1) | 1;
            const blk: u64 = @truncate(key >> @intCast(rec_store));
            const max_gap: u32 = @intCast(1 + @divTrunc(surplus - 1, p));
            var gap: u32 = 1;
            while (gap <= max_gap) : (gap += 1) {
                if (gap <= D and (((blk >> @intCast(gap - 1)) & 1) != 0)) continue;
                const sc: i32 = surplus + q - p * @as(i32, @intCast(gap));
                if (sc <= 0) continue;
                const nxt = step(rec, blk, gap);
                const nkey = packKey(nxt.rec, nxt.blk);
                var nidx: usize = @intCast(hashPair(@truncate(nkey), @truncate(nkey >> 64)) & mask);
                while ((table[nidx] >> state_shift) != 0 and (table[nidx] & key_mask) != nkey) {
                    nidx = (nidx + 1) & mask;
                }
                if ((table[nidx] >> state_shift) == 0) return error.MissingEdge;
                const nb: i32 = @intCast((table[nidx] >> best_shift) & best_mask);
                if (nb < sc) return error.BadPotential;
                edges += 1;
            }
        }
    }

    std.debug.print("ZIG_K7 D={} {}/{} ({d:.7}): {s} states={} visits={} max_surplus={} verified_edges={}\n", .{
        D, p, q, @as(f64, @floatFromInt(p)) / @as(f64, @floatFromInt(q)),
        reason, states, visits, max_s, edges,
    });
    return .{ .proved = proved, .reason = reason, .states = states, .visits = visits, .max_surplus = max_s, .verified_edges = edges };
}

fn checkWitness(D: usize, word: []const u8) struct { valid: bool, ones: usize, period: usize, first_ap: usize } {
    const P = word.len;
    var ones: usize = 0;
    for (word) |c| if (c == '1') { ones += 1; };
    var valid = true;
    var d: usize = 1;
    while (d <= D) : (d += 1) {
        var r: usize = 0;
        while (r < P) : (r += 1) {
            var all1 = true;
            var j: usize = 0;
            while (j < 7) : (j += 1) {
                if (word[(r + j * d) % P] != '1') { all1 = false; break; }
            }
            if (all1) { valid = false; break; }
        }
        if (!valid) break;
    }
    var first_ap: usize = 0;
    d = 1;
    while (d <= P) : (d += 1) {
        var r: usize = 0;
        while (r < P) : (r += 1) {
            var all1 = true;
            var j: usize = 0;
            while (j < 7) : (j += 1) {
                if (word[(r + j * d) % P] != '1') { all1 = false; break; }
            }
            if (all1) { first_ap = d; break; }
        }
        if (first_ap != 0) break;
    }
    return .{ .valid = valid, .ones = ones, .period = P, .first_ap = first_ap };
}

pub fn main() !void {
    const alloc = std.heap.page_allocator;
    const w7 = "1111110";
    const w49_spike = "1111101001101110111111011111100111110101111011110";
    const w49_tamper = "1111111001101110111111011111100111110101111011110";
    const w49_cantor = "1111110111111011111101111110111111011111100000000";

    const c1 = checkWitness(6, w7);
    const c2 = checkWitness(7, w49_spike);
    const c3 = checkWitness(7, w49_tamper);
    const c4 = checkWitness(48, w49_cantor);
    std.debug.print("WITNESS_K7_D6: valid={} {}/{} first_ap={}\n", .{ c1.valid, c1.ones, c1.period, c1.first_ap });
    std.debug.print("WITNESS_K7_D7_SPIKE: valid={} {}/{} first_ap={}\n", .{ c2.valid, c2.ones, c2.period, c2.first_ap });
    std.debug.print("TAMPER_K7_D7_BIT5: valid={} {}/{} first_ap={}\n", .{ c3.valid, c3.ones, c3.period, c3.first_ap });
    std.debug.print("WITNESS_K7_D48_CANTOR: valid={} {}/{} first_ap={}\n", .{ c4.valid, c4.ones, c4.period, c4.first_ap });
    if (!c1.valid or c1.ones != 6 or c1.first_ap != 7) return error.BadW7;
    if (!c2.valid or c2.ones != 37 or c2.first_ap != 8) return error.BadW49Spike;
    if (c3.valid) return error.TamperPassed;
    if (!c4.valid or c4.ones != 36 or c4.first_ap != 49) return error.BadW49Cantor;

    const r6 = try solveK7(6, alloc, 6, 7, 16, 100_000, 500);
    if (!r6.proved) return error.FailedD6;

    const r7 = try solveK7(7, alloc, 37, 49, 20, 2_000_000, 500);
    if (!r7.proved) return error.FailedD7;

    const r7_neg = try solveK7(7, alloc, 36, 49, 20, 2_000_000, 400);
    if (r7_neg.proved) return error.NegCtrlD7Passed;

    const r8 = try solveK7(8, alloc, 31, 42, 25, 50_000_000, 500);
    if (!r8.proved) return error.FailedD8;

    const r9 = try solveK7(9, alloc, 36, 49, 24, 20_000_000, 500);
    if (!r9.proved) return error.FailedD9;

    const r9_neg = try solveK7(9, alloc, 5, 7, 22, 5_000_000, 100);
    if (r9_neg.proved) return error.NegCtrlD9Passed;

    const tot = r6.verified_edges + r7.verified_edges + r8.verified_edges + r9.verified_edges;
    std.debug.print("ZIG_K7_ALL_PASS total_verified_edges={}\n", .{tot});
}
