// SPDX-License-Identifier: Apache-2.0
// Native Zig 0.17.1 + x86_64 inline `tzcntq` compressed `(recent_{(k-2)D}, blocked_D)`
// strict-prefix potential prover for bounded-difference k-AP-free densities beta_k(D).
//
// Soundness of the `(recent_{(k-2)D}, blocked_D)` state compression is formally proved
// in zero-Mathlib Lean 4.35.0 (`lean/GeneralCompression.lean`, `step_compress_all_k`,
// `k3_blocked_shift_formula`, `compressed_potential_sound_all_k`).
//
// Build:
//   zig build-exe -OReleaseFast -mcpu=native dflow_packed16.zig -femit-bin=dflow_packed16.exe
// Run:
//   ./dflow_packed16.exe          (full frontier + self-tests)
//   ./dflow_packed16.exe --fast   (self-tests + exact k=6 D=7..9 only, < 2s)

const std = @import("std");

inline fn tzcnt64(x: u64) u6 {
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var res: u64 = undefined;
        asm ("tzcntq %[in], %[out]"
            : [out] "=r" (res),
            : [in] "r" (x),
        );
        return @intCast(res);
    } else {
        return @intCast(@ctz(x));
    }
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

fn solvePacked16(
    comptime k: u32,
    comptime D: u32,
    alloc: std.mem.Allocator,
    p: i32,
    q: i32,
    cap_bits: u6,
    visit_cap: u64,
    surplus_cap: i32,
) !ProofResult {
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

    const packKey = struct {
        inline fn f(rec: u128, blk: u64) u128 {
            return (rec >> 1) | (@as(u128, blk) << @intCast(rec_store));
        }
    }.f;

    const packSlot = struct {
        inline fn f(key: u128, best: i32, st: u2) u128 {
            return key | (@as(u128, @intCast(best)) << best_shift) | (@as(u128, st) << state_shift);
        }
    }.f;

    const step = struct {
        inline fn f(rec: u128, blk: u64, gap: u32) struct { rec: u128, blk: u64 } {
            var next_blk: u64 = if (gap >= D) 0 else (blk >> @intCast(gap));
            if (gap <= D) {
                const max_a: u32 = D - gap;
                if (comptime k == 3) {
                    const shifted: u64 = @truncate(rec << @intCast(gap - 1));
                    next_blk |= (shifted & blk_mask);
                } else {
                    const cand_mask: u64 = if (max_a >= 63) ~@as(u64, 0) else ((@as(u64, 1) << @intCast(max_a + 1)) - 1);
                    var cand: u64 = @as(u64, @truncate(rec)) & cand_mask;
                    while (cand != 0) {
                        const a: u32 = tzcnt64(cand);
                        cand &= cand - 1;
                        const e: u32 = a + gap;
                        if (comptime k == 4) {
                            if (((rec >> @intCast(2 * a + gap)) & 1) != 0)
                                next_blk |= (@as(u64, 1) << @intCast(e - 1));
                        } else if (comptime k == 5) {
                            if ((((rec >> @intCast(2 * a + gap)) & 1) != 0) and
                                (((rec >> @intCast(3 * a + 2 * gap)) & 1) != 0))
                                next_blk |= (@as(u64, 1) << @intCast(e - 1));
                        } else if (comptime k == 6) {
                            if ((((rec >> @intCast(2 * a + gap)) & 1) != 0) and
                                (((rec >> @intCast(3 * a + 2 * gap)) & 1) != 0) and
                                (((rec >> @intCast(4 * a + 3 * gap)) & 1) != 0))
                                next_blk |= (@as(u64, 1) << @intCast(e - 1));
                        }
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
        // Complete independent closure audit over every stored state and legal transition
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

    std.debug.print("ZIG_PACKED16 k={} D={} {}/{} ({d:.7}): {s} states={} visits={} max_surplus={} verified_edges={}\n", .{
        k, D, p, q, @as(f64, @floatFromInt(p)) / @as(f64, @floatFromInt(q)),
        reason, states, visits, max_s, edges,
    });
    return .{
        .proved = proved,
        .reason = reason,
        .states = states,
        .visits = visits,
        .max_surplus = max_s,
        .verified_edges = edges,
    };
}

fn checkWitness(k: usize, D: usize, word: []const u8) struct { valid: bool, ones: usize, period: usize, first_ap: usize } {
    const P = word.len;
    var ones: usize = 0;
    for (word) |c| {
        if (c == '1') ones += 1;
    }
    var first_ap: usize = P;
    var d: usize = 1;
    while (d <= P) : (d += 1) {
        var found = false;
        var i: usize = 0;
        while (i < P) : (i += 1) {
            var ok = true;
            var j: usize = 0;
            while (j < k) : (j += 1) {
                if (word[(i + j * d) % P] != '1') {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                found = true;
                break;
            }
        }
        if (found) {
            first_ap = d;
            break;
        }
    }
    return .{ .valid = first_ap > D, .ones = ones, .period = P, .first_ap = first_ap };
}

pub fn main(init: std.process.Init.Minimal) !void {
    const alloc = std.heap.page_allocator;
    var fast_only = false;
    var args_it = try init.args.iterateAllocator(alloc);
    defer args_it.deinit();
    _ = args_it.next();
    while (args_it.next()) |arg| {
        if (std.mem.eql(u8, arg, "--fast")) fast_only = true;
    }

    std.debug.print("=== 1. SELF-CHECKS AGAINST KNOWN EXACT CUTOFFS ===\n", .{});
    const sc1 = try solvePacked16(3, 28, alloc, 8, 29, 20, 5_000_000, 10000);
    if (!sc1.proved or sc1.max_surplus != 136) return error.SelfCheckFailed;
    const sc2 = try solvePacked16(4, 11, alloc, 27, 56, 20, 5_000_000, 10000);
    if (!sc2.proved or sc2.max_surplus != 215) return error.SelfCheckFailed;
    const sc3 = try solvePacked16(5, 7, alloc, 16, 25, 20, 5_000_000, 10000);
    if (!sc3.proved or sc3.max_surplus != 96) return error.SelfCheckFailed;
    const sc4 = try solvePacked16(6, 5, alloc, 11, 15, 20, 5_000_000, 10000);
    if (!sc4.proved or sc4.max_surplus != 44) return error.SelfCheckFailed;

    std.debug.print("\n=== 2. NEW HYPER-PERIODIC WITNESSES & NEGATIVE TAMPER CONTROLS ===\n", .{});
    const w_k6_d7 = "110101111011100011111011011101110010110111101111011010011101110110111110001110111101011011110110001111101101111100011011110";
    const w_k6_d8 = "1111011110011101111010010111001111011110011101111010011111000111011110011101111010011111001011110111001111011100011111001011110111001111011110011101001011110111001111011110011111001001110111001111011110011111001011110101001111011110011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100111101011001110111101001111100111101111001010111101001111100111101111001110111001001111100";
    const w_k6_d9 = "1111010110011101111010011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100";
    const w_k6_d10 = "01011011111000101110111101";
    const w_k6_d11 = "101111100001111011011010111001111011110001101101111100011101";

    const c7 = checkWitness(6, 7, w_k6_d7);
    const c8 = checkWitness(6, 8, w_k6_d8);
    const c9 = checkWitness(6, 9, w_k6_d9);
    const c10 = checkWitness(6, 10, w_k6_d10);
    const c11 = checkWitness(6, 11, w_k6_d11);
    if (!c7.valid or c7.ones != 84 or c7.period != 123 or c7.first_ap != 8) return error.WitnessCheckFailed;
    if (!c8.valid or c8.ones != 277 or c8.period != 412 or c8.first_ap != 9) return error.WitnessCheckFailed;
    if (!c9.valid or c9.ones != 75 or c9.period != 112 or c9.first_ap != 10) return error.WitnessCheckFailed;
    if (!c10.valid or c10.ones != 17 or c10.period != 26 or c10.first_ap != 11) return error.WitnessCheckFailed;
    if (!c11.valid or c11.ones != 39 or c11.period != 60 or c11.first_ap != 12) return error.WitnessCheckFailed;
    std.debug.print("WITNESSES VERIFIED: D=7 (84/123=28/41, fap=8), D=8 (277/412, fap=9), D=9 (75/112, fap=10), D=10 (17/26, fap=11), D=11 (39/60=13/20, fap=12)\n", .{});

    // Negative tamper control: must reject 27/40 (< 28/41) at k=6 D=7!
    const neg = try solvePacked16(6, 7, alloc, 27, 40, 20, 2_000_000, 1500);
    if (neg.proved) return error.NegativeControlFailed;
    std.debug.print("NEGATIVE_CONTROL_PASS: k=6 D=7 27/40 correctly rejected ({s})\n", .{neg.reason});

    std.debug.print("\n=== 3. EXACT k = 6 LADDER (D = 7, 8, 9) ===\n", .{});
    const r7 = try solvePacked16(6, 7, alloc, 28, 41, 20, 20_000_000, 15000);
    if (!r7.proved or r7.max_surplus != 174) return error.ProofFailed;
    const r8 = try solvePacked16(6, 8, alloc, 277, 412, 22, 40_000_000, 15000);
    if (!r8.proved or r8.max_surplus != 1862) return error.ProofFailed;
    const r9 = try solvePacked16(6, 9, alloc, 75, 112, 22, 40_000_000, 15000);
    if (!r9.proved or r9.max_surplus != 514) return error.ProofFailed;

    if (fast_only) {
        std.debug.print("FAST_MODE_COMPLETE\n", .{});
        return;
    }

    std.debug.print("\n=== 4. FULL FRONTIER: k=6 D=10 EXACT (17/26), D=11 (15/23), D=12..14 (2/3), FIVE25 (14/23), TRIPLE52 (2/9) ===\n", .{});
    const r10 = try solvePacked16(6, 10, alloc, 17, 26, 26, 140_000_000, 15000);
    if (!r10.proved or r10.max_surplus != 131) return error.ProofFailed;
    const r11 = try solvePacked16(6, 11, alloc, 15, 23, 26, 140_000_000, 15000);
    if (!r11.proved or r11.max_surplus != 119) return error.ProofFailed;
    const r12 = try solvePacked16(6, 12, alloc, 2, 3, 20, 10_000_000, 15000);
    if (!r12.proved or r12.max_surplus != 14) return error.ProofFailed;
    const r13 = try solvePacked16(6, 13, alloc, 2, 3, 20, 10_000_000, 15000);
    if (!r13.proved or r13.max_surplus != 14) return error.ProofFailed;
    const r14 = try solvePacked16(6, 14, alloc, 2, 3, 20, 10_000_000, 15000);
    if (!r14.proved or r14.max_surplus != 14) return error.ProofFailed;
    const r5_25 = try solvePacked16(5, 25, alloc, 14, 23, 26, 140_000_000, 15000);
    if (!r5_25.proved or r5_25.max_surplus != 156) return error.ProofFailed;
    const r3_52 = try solvePacked16(3, 52, alloc, 2, 9, 26, 140_000_000, 15000);
    if (!r3_52.proved or r3_52.max_surplus != 62) return error.ProofFailed;

    std.debug.print("ALL_ZIG_PROOFS_VERIFIED_OK\n", .{});
}
