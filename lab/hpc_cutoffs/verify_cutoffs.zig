// SPDX-License-Identifier: Apache-2.0
// Clean-room third-language verifier in Zig 0.17 for exact bounded-difference cutoff closures:
//   - beta_6(7) = 28/41   (exact period-123 witness 84/123 + affine upper bound 41*f(n) <= 28*n + 174)
//   - beta_6(8) = 277/412 (exact minimal period-412 witness 277/412 + affine upper bound 412*f(n) <= 277*n + 1862)
// Independently cross-checks the x86-64 BMI2-SHLD ASM, portable C++20, and safe Rust implementations.
// Build: zig build-exe -OReleaseFast verify_cutoffs.zig

const std = @import("std");

const Entry = struct {
    surp: i32,
    inq: bool,
};

const ProofResult = struct {
    states: usize,
    max_surplus: i32,
    verified_edges: usize,
    secs: f64,
};

fn buildMasks(alloc: std.mem.Allocator, k: usize, d: usize) ![]u128 {
    const masks = try alloc.alloc(u128, d);
    for (1..d + 1) |step| {
        var m: u128 = 0;
        for (1..k) |j| {
            const pos: u7 = @intCast(j * step - 1);
            m |= (@as(u128, 1) << pos);
        }
        masks[step - 1] = m;
    }
    return masks;
}

inline fn canAppendOne(st: u128, masks: []const u128) bool {
    for (masks) |m| {
        if ((st & m) == m) return false;
    }
    return true;
}

fn verifyPeriodic(k: usize, word: []const u8) struct { ones: usize, period: usize, min_period: usize, first_ap: usize } {
    const p = word.len;
    var ones: usize = 0;
    for (word) |c| {
        if (c == '1') ones += 1;
    }
    var min_p: usize = p;
    for (1..p + 1) |cand| {
        if (p % cand == 0) {
            var ok = true;
            for (0..p) |i| {
                if (word[i] != word[i % cand]) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                min_p = cand;
                break;
            }
        }
    }
    var first_ap: usize = 0;
    for (1..p + 1) |step| {
        var hit = false;
        for (0..p) |a| {
            var all_one = true;
            for (0..k) |j| {
                if (word[(a + j * step) % p] != '1') {
                    all_one = false;
                    break;
                }
            }
            if (all_one) {
                hit = true;
                break;
            }
        }
        if (hit) {
            first_ap = step;
            break;
        }
    }
    return .{ .ones = ones, .period = p, .min_period = min_p, .first_ap = first_ap };
}

fn proveUpper(alloc: std.mem.Allocator, io: std.Io, k: usize, d: usize, p: i32, q: i32) !ProofResult {
    const t0 = std.Io.Clock.awake.now(io);
    const l: u7 = @intCast((k - 1) * d);
    const win_mask: u128 = (@as(u128, 1) << l) - 1;
    const masks = try buildMasks(alloc, k, d);
    defer alloc.free(masks);

    var map = std.AutoHashMap(u128, Entry).init(alloc);
    defer map.deinit();
    try map.ensureTotalCapacity(3_000_000);

    var queue: std.ArrayList(u128) = .empty;
    defer queue.deinit(alloc);
    try queue.ensureTotalCapacity(alloc, 1 << 20);

    try map.put(0, .{ .surp = 0, .inq = true });
    try queue.append(alloc, 0);

    var qhead: usize = 0;
    var max_s: i32 = 0;
    while (qhead < queue.items.len) {
        const st = queue.items[qhead];
        qhead += 1;
        if (qhead > (1 << 20) and qhead * 2 > queue.items.len) {
            const rem = queue.items.len - qhead;
            std.mem.copyForwards(u128, queue.items[0..rem], queue.items[qhead..]);
            queue.items.len = rem;
            qhead = 0;
        }
        const cur_ptr = map.getPtr(st).?;
        cur_ptr.inq = false;
        const s = cur_ptr.surp;
        if (s > max_s) max_s = s;

        if (s - p >= 0) {
            const st0 = (st << 1) & win_mask;
            const ns = s - p;
            const gop = try map.getOrPut(st0);
            if (!gop.found_existing) {
                gop.value_ptr.* = .{ .surp = ns, .inq = true };
                try queue.append(alloc, st0);
            } else if (ns > gop.value_ptr.surp) {
                gop.value_ptr.surp = ns;
                if (!gop.value_ptr.inq) {
                    gop.value_ptr.inq = true;
                    try queue.append(alloc, st0);
                }
            }
        }
        if (s + q - p >= 0 and canAppendOne(st, masks)) {
            const st1 = ((st << 1) | 1) & win_mask;
            const ns = s + q - p;
            const gop = try map.getOrPut(st1);
            if (!gop.found_existing) {
                gop.value_ptr.* = .{ .surp = ns, .inq = true };
                try queue.append(alloc, st1);
            } else if (ns > gop.value_ptr.surp) {
                gop.value_ptr.surp = ns;
                if (!gop.value_ptr.inq) {
                    gop.value_ptr.inq = true;
                    try queue.append(alloc, st1);
                }
            }
        }
    }

    // Independent edge-check pass over EVERY reachable state!
    var edges: usize = 0;
    var it = map.iterator();
    while (it.next()) |kv| {
        const st = kv.key_ptr.*;
        const s = kv.value_ptr.surp;
        if (s - p >= 0) {
            const st0 = (st << 1) & win_mask;
            const e0 = map.get(st0) orelse return error.MissingEdge0;
            if (e0.surp < s - p) return error.ViolatedEdge0;
            edges += 1;
        }
        if (s + q - p >= 0 and canAppendOne(st, masks)) {
            const st1 = ((st << 1) | 1) & win_mask;
            const e1 = map.get(st1) orelse return error.MissingEdge1;
            if (e1.surp < s + q - p) return error.ViolatedEdge1;
            edges += 1;
        }
    }

    const t1 = std.Io.Clock.awake.now(io);
    const ns_elapsed: i96 = t1.nanoseconds - t0.nanoseconds;
    return .{
        .states = map.count(),
        .max_surplus = max_s,
        .verified_edges = edges,
        .secs = @as(f64, @floatFromInt(ns_elapsed)) / 1e9,
    };
}

pub fn main(init: std.process.Init) !void {
    const alloc = std.heap.page_allocator;
    var out_buf: [4096]u8 = undefined;
    var stdout_w = std.Io.File.stdout().writer(init.io, &out_buf);
    const out = &stdout_w.interface;

    try out.print("=== Clean-Room Zig 0.17 Third-Language Cutoff Closure Verifier ===\n", .{});

    const w123 = "110111101101011110111000111110110111011100101101111011110110100111011101101111100011101111010110111101100011111011011111000";
    const r123 = verifyPeriodic(6, w123);
    if (r123.ones != 84 or r123.period != 123 or r123.min_period != 123 or r123.first_ap != 8) return error.Witness123Failed;
    try out.print("  [PASS] k=6 D=7 period-123 witness: {d}/{d} = 28/41 (min_period={d}, first_ap={d})\n", .{ r123.ones, r123.period, r123.min_period, r123.first_ap });

    const w412 = "0011101111010010111001111011110011101111010011111000111011110011101111010011111001011110111001111011100011111001011110111001111011110011101001011110111001111011110011111001001110111001111011110011111001011110101001111011110011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100111101011001110111101001111100111101111001010111101001111100111101111001110111001001111100111101111";
    const r412 = verifyPeriodic(6, w412);
    if (r412.ones != 277 or r412.period != 412 or r412.min_period != 412 or r412.first_ap != 9) return error.Witness412Failed;
    try out.print("  [PASS] k=6 D=8 period-412 witness: {d}/{d} (min_period={d}, first_ap={d})\n", .{ r412.ones, r412.period, r412.min_period, r412.first_ap });

    const p67 = try proveUpper(alloc, init.io, 6, 7, 28, 41);
    if (p67.states != 312285 or p67.max_surplus != 174 or p67.verified_edges != 329224) return error.Upper67Mismatch;
    try out.print("  [EXACT MATCH] k=6 D=7 28/41:   states={d} max_surplus={d} verified_edges={d} ({d:.3}s)\n", .{ p67.states, p67.max_surplus, p67.verified_edges, p67.secs });

    const p68 = try proveUpper(alloc, init.io, 6, 8, 277, 412);
    if (p68.states != 2288742 or p68.max_surplus != 1862 or p68.verified_edges != 2435294) return error.Upper68Mismatch;
    try out.print("  [EXACT MATCH] k=6 D=8 277/412: states={d} max_surplus={d} verified_edges={d} ({d:.3}s)\n", .{ p68.states, p68.max_surplus, p68.verified_edges, p68.secs });

    try out.print("ALL ZIG 0.17 THIRD-LANGUAGE VERIFICATIONS PASSED 100% BIT-FOR-BIT!\n", .{});
    try out.flush();
}
