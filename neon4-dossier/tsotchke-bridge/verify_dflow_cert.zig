// SPDX-License-Identifier: Apache-2.0
// Independent Zig 0.17.0 Exact Verifier for Compressed Block-Checkpoint D-Flow Certificates.
// Reads binary AP3BLK64 / AP3B128! / AP4BLK64 / AP5BLK64 / AP6BLK64 certificates produced by C++20/ASM
// and independently verifies:
//   1. Strict sorted uniqueness of all checkpoints,
//   2. Every interior score <= peak from initial state (1, 0, q - p) over firstDepth jumps,
//   3. Every interior score <= peak from every checkpoint over blockDepth jumps,
//   4. Every block-end leaf is strictly dominated by a stored checkpoint (stored.score >= leaf.score),
//   5. Cross-checks k-AP legality using an independent portable loop (ZERO inline ASM, ZERO BMI2!).
//
// Build: zig build-exe -O ReleaseFast verify_dflow_cert.zig
const std = @import("std");

const Row3 = struct { recent: u64, blocked: u64, score: u32 };
const Row3Wide = struct { recent: u128, blocked: u128, score: u32 };
const Row4 = struct { recent: u64, blocked: u32, score: u32 };
const Row56 = struct { recent: u128, blocked: u32, score: u32 };

fn readU32(data: []const u8, off: *usize) u32 {
    const v = std.mem.readInt(u32, data[off.*..][0..4], .little);
    off.* += 4;
    return v;
}

fn readU64(data: []const u8, off: *usize) u64 {
    const v = std.mem.readInt(u64, data[off.*..][0..8], .little);
    off.* += 8;
    return v;
}

fn mask64(n: u32) u64 {
    if (n == 0) return 0;
    if (n >= 64) return ~@as(u64, 0);
    return (@as(u64, 1) << @intCast(n)) - 1;
}

fn mask128(n: u32) u128 {
    if (n == 0) return 0;
    if (n >= 128) return ~@as(u128, 0);
    return (@as(u128, 1) << @intCast(n)) - 1;
}

fn findRow3(rows: []const Row3, recent: u64, blocked: u64) ?u32 {
    var lo: usize = 0;
    var hi: usize = rows.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const r = rows[mid];
        if (r.recent == recent and r.blocked == blocked) return r.score;
        if (r.recent < recent or (r.recent == recent and r.blocked < blocked)) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return null;
}

fn findRow3Wide(rows: []const Row3Wide, recent: u128, blocked: u128) ?u32 {
    var lo: usize = 0;
    var hi: usize = rows.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const r = rows[mid];
        if (r.recent == recent and r.blocked == blocked) return r.score;
        if (r.recent < recent or (r.recent == recent and r.blocked < blocked)) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return null;
}

fn findRow4(rows: []const Row4, recent: u64, blocked: u32) ?u32 {
    var lo: usize = 0;
    var hi: usize = rows.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const r = rows[mid];
        if (r.recent == recent and r.blocked == blocked) return r.score;
        if (r.recent < recent or (r.recent == recent and r.blocked < blocked)) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return null;
}

fn findRow56(rows: []const Row56, recent: u128, blocked: u32) ?u32 {
    var lo: usize = 0;
    var hi: usize = rows.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const r = rows[mid];
        if (r.recent == recent and r.blocked == blocked) return r.score;
        if (r.recent < recent or (r.recent == recent and r.blocked < blocked)) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return null;
}

const Stats = struct {
    checked: u64 = 0,
    leaves: u64 = 0,
    max_seen: u32 = 0,
};

fn walkK3(
    D: u32,
    p: u32,
    q: u32,
    peak: u32,
    rows: []const Row3,
    recent: u64,
    blocked: u64,
    score: u32,
    depth: u32,
    stats: *Stats,
) !void {
    stats.checked += 1;
    if (score > stats.max_seen) stats.max_seen = score;
    if (score > peak) return error.ScoreExceedsPeak;
    if (depth == 0) {
        stats.leaves += 1;
        const stored = findRow3(rows, recent, blocked) orelse return error.MissingCheckpoint;
        if (stored < score) return error.DominanceViolation;
        return;
    }
    const rmask = mask64(D + 1);
    const bmask = mask64(D);
    const max_gap: u32 = 1 + (score - 1) / p;
    var g: u32 = 1;
    while (g <= max_gap) : (g += 1) {
        if (g <= D and ((blocked >> @intCast(g - 1)) & 1) != 0) continue;
        // Independent portable update: new recent has bit 0 = 1 and bit i = old bit (i - g)
        const nrec: u64 = (1 | (if (g <= D) (recent << @intCast(g)) else 0)) & rmask;
        // Independent portable blocked update: shift old blocked down by g, OR with sites forbidden by pairs (t' - h, t')
        var nblk: u64 = if (g < D) (blocked >> @intCast(g)) else 0;
        var h: u32 = 1;
        while (h <= D) : (h += 1) {
            if (((nrec >> @intCast(h)) & 1) != 0) {
                nblk |= (@as(u64, 1) << @intCast(h - 1));
            }
        }
        nblk &= bmask;
        try walkK3(D, p, q, peak, rows, nrec, nblk, score + q - p * g, depth - 1, stats);
    }
}

fn walkK3Wide(
    D: u32,
    p: u32,
    q: u32,
    peak: u32,
    rows: []const Row3Wide,
    recent: u128,
    blocked: u128,
    score: u32,
    depth: u32,
    stats: *Stats,
) !void {
    stats.checked += 1;
    if (score > stats.max_seen) stats.max_seen = score;
    if (score > peak) return error.ScoreExceedsPeak;
    if (depth == 0) {
        stats.leaves += 1;
        const stored = findRow3Wide(rows, recent, blocked) orelse return error.MissingCheckpoint;
        if (stored < score) return error.DominanceViolation;
        return;
    }
    const rmask = mask128(D + 1);
    const bmask = mask128(D);
    const max_gap: u32 = 1 + (score - 1) / p;
    var g: u32 = 1;
    while (g <= max_gap) : (g += 1) {
        if (g <= D and ((blocked >> @intCast(g - 1)) & 1) != 0) continue;
        const nrec: u128 = (1 | (if (g <= D) (recent << @intCast(g)) else 0)) & rmask;
        const nblk: u128 = ((if (g < D) (blocked >> @intCast(g)) else 0) | (nrec >> 1)) & bmask;
        if (stats.checked <= 10000) {
            var chk_blk: u128 = if (g < D) (blocked >> @intCast(g)) else 0;
            var h: u32 = 1;
            while (h <= D) : (h += 1) {
                if (((nrec >> @intCast(h)) & 1) != 0) {
                    chk_blk |= (@as(u128, 1) << @intCast(h - 1));
                }
            }
            if ((chk_blk & bmask) != nblk) return error.BlockedMismatch;
        }
        try walkK3Wide(D, p, q, peak, rows, nrec, nblk, score + q - p * g, depth - 1, stats);
    }
}

fn walkK4(
    D: u32,
    p: u32,
    q: u32,
    peak: u32,
    rows: []const Row4,
    recent: u64,
    blocked: u32,
    score: u32,
    depth: u32,
    stats: *Stats,
) !void {
    stats.checked += 1;
    if (score > stats.max_seen) stats.max_seen = score;
    if (score > peak) return error.ScoreExceedsPeak;
    if (depth == 0) {
        stats.leaves += 1;
        const stored = findRow4(rows, recent, blocked) orelse return error.MissingCheckpoint;
        if (stored < score) return error.DominanceViolation;
        return;
    }
    const rmask = mask64(2 * D);
    const bmask: u32 = @intCast(mask64(D));
    const max_gap: u32 = 1 + (score - 1) / p;
    var g: u32 = 1;
    while (g <= max_gap) : (g += 1) {
        if (g <= D and ((blocked >> @intCast(g - 1)) & 1) != 0) continue;
        const shifted: u64 = if (g <= 2 * D and g < 64) (recent << @intCast(g)) else 0;
        var fresh: u32 = 0;
        var e: u32 = 1;
        while (e <= D) : (e += 1) {
            if (((shifted >> @intCast(e)) & 1) != 0 and ((shifted >> @intCast(2 * e)) & 1) != 0) {
                fresh |= (@as(u32, 1) << @intCast(e - 1));
            }
        }
        const old: u32 = if (g < D) (blocked >> @intCast(g)) else 0;
        try walkK4(D, p, q, peak, rows, (1 | shifted) & rmask, (old | fresh) & bmask, score + q - p * g, depth - 1, stats);
    }
}

fn walkK56(
    comptime K: u32,
    D: u32,
    p: u32,
    q: u32,
    peak: u32,
    rows: []const Row56,
    recent: u128,
    blocked: u32,
    score: u32,
    depth: u32,
    stats: *Stats,
) !void {
    stats.checked += 1;
    if (score > stats.max_seen) stats.max_seen = score;
    if (score > peak) return error.ScoreExceedsPeak;
    if (depth == 0) {
        stats.leaves += 1;
        const stored = findRow56(rows, recent, blocked) orelse return error.MissingCheckpoint;
        if (stored < score) return error.DominanceViolation;
        return;
    }
    const rmask = mask128((K - 2) * D);
    const bmask: u32 = @intCast(mask64(D));
    const max_gap: u32 = 1 + (score - 1) / p;
    var g: u32 = 1;
    while (g <= max_gap) : (g += 1) {
        if (g <= D and ((blocked >> @intCast(g - 1)) & 1) != 0) continue;
        const shifted: u128 = if (g < (K - 1) * D and g < 128) (recent << @intCast(g)) else 0;
        var fresh: u32 = 0;
        var e: u32 = 1;
        while (e <= D) : (e += 1) {
            if (K == 5) {
                if (((shifted >> @intCast(e)) & 1) != 0 and
                    ((shifted >> @intCast(2 * e)) & 1) != 0 and
                    ((shifted >> @intCast(3 * e)) & 1) != 0)
                {
                    fresh |= (@as(u32, 1) << @intCast(e - 1));
                }
            } else {
                if (((shifted >> @intCast(e)) & 1) != 0 and
                    ((shifted >> @intCast(2 * e)) & 1) != 0 and
                    ((shifted >> @intCast(3 * e)) & 1) != 0 and
                    ((shifted >> @intCast(4 * e)) & 1) != 0)
                {
                    fresh |= (@as(u32, 1) << @intCast(e - 1));
                }
            }
        }
        const old: u32 = if (g < D) (blocked >> @intCast(g)) else 0;
        try walkK56(K, D, p, q, peak, rows, (1 | shifted) & rmask, (old | fresh) & bmask, score + q - p * g, depth - 1, stats);
    }
}

pub fn main(init: std.process.Init) !void {
    const gpa = init.gpa;
    const io = init.io;
    var args = try init.minimal.args.iterateAllocator(gpa);
    defer args.deinit();
    _ = args.next();
    const path = args.next() orelse {
        std.debug.print("Usage: verify_dflow_cert <cert_path>\n", .{});
        std.process.exit(2);
    };

    const data = try std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .limited(256 * 1024 * 1024));
    defer gpa.free(data);
    if (data.len < 36) return error.TruncatedHeader;

    const magic = data[0..8];
    var off: usize = 8;
    const D = readU32(data, &off);
    const p = readU32(data, &off);
    const q = readU32(data, &off);
    const firstDepth = readU32(data, &off);
    const blockDepth = readU32(data, &off);
    const peak = readU32(data, &off);
    const count = readU32(data, &off);

    var stats = Stats{};
    if (std.mem.eql(u8, magic, "AP3BLK64")) {
        const expected = 36 + @as(usize, count) * 20;
        if (data.len != expected) return error.BadLength;
        const rows = try gpa.alloc(Row3, count);
        defer gpa.free(rows);
        for (rows, 0..) |*r, i| {
            r.* = .{ .recent = readU64(data, &off), .blocked = readU64(data, &off), .score = readU32(data, &off) };
            if (r.score == 0 or r.score > peak) return error.InvalidRowScore;
            if (i > 0) {
                const prev = rows[i - 1];
                if (r.recent < prev.recent or (r.recent == prev.recent and r.blocked <= prev.blocked)) return error.UnsortedRows;
            }
        }
        try walkK3(D, p, q, peak, rows, 1, 0, q - p, firstDepth, &stats);
        for (rows) |r| try walkK3(D, p, q, peak, rows, r.recent, r.blocked, r.score, blockDepth, &stats);
        std.debug.print("ZIG_VERIFIED_OK k=3 D={d} frac={d}/{d} peak={d} (max_seen={d}) ckpt={d} checked={d} leaves={d}\n", .{ D, p, q, peak, stats.max_seen, count, stats.checked, stats.leaves });
    } else if (std.mem.eql(u8, magic, "AP3B128!")) {
        const expected = 36 + @as(usize, count) * 36;
        if (data.len != expected) return error.BadLength;
        const rows = try gpa.alloc(Row3Wide, count);
        defer gpa.free(rows);
        for (rows, 0..) |*r, i| {
            const r0 = readU64(data, &off);
            const r1 = readU64(data, &off);
            const b0 = readU64(data, &off);
            const b1 = readU64(data, &off);
            const sc = readU32(data, &off);
            r.* = .{
                .recent = (@as(u128, r1) << 64) | @as(u128, r0),
                .blocked = (@as(u128, b1) << 64) | @as(u128, b0),
                .score = sc,
            };
            if (r.score == 0 or r.score > peak) return error.InvalidRowScore;
            if (i > 0) {
                const prev = rows[i - 1];
                if (r.recent < prev.recent or (r.recent == prev.recent and r.blocked <= prev.blocked)) return error.UnsortedRows;
            }
        }
        try walkK3Wide(D, p, q, peak, rows, 1, 0, q - p, firstDepth, &stats);
        for (rows) |r| try walkK3Wide(D, p, q, peak, rows, r.recent, r.blocked, r.score, blockDepth, &stats);
        std.debug.print("ZIG_VERIFIED_OK k=3 D={d} frac={d}/{d} peak={d} (max_seen={d}) ckpt={d} checked={d} leaves={d}\n", .{ D, p, q, peak, stats.max_seen, count, stats.checked, stats.leaves });
    } else if (std.mem.eql(u8, magic, "AP4BLK64")) {
        const expected = 36 + @as(usize, count) * 16;
        if (data.len != expected) return error.BadLength;
        const rows = try gpa.alloc(Row4, count);
        defer gpa.free(rows);
        for (rows, 0..) |*r, i| {
            r.* = .{ .recent = readU64(data, &off), .blocked = readU32(data, &off), .score = readU32(data, &off) };
            if (r.score == 0 or r.score > peak) return error.InvalidRowScore;
            if (i > 0) {
                const prev = rows[i - 1];
                if (r.recent < prev.recent or (r.recent == prev.recent and r.blocked <= prev.blocked)) return error.UnsortedRows;
            }
        }
        try walkK4(D, p, q, peak, rows, 1, 0, q - p, firstDepth, &stats);
        for (rows) |r| try walkK4(D, p, q, peak, rows, r.recent, r.blocked, r.score, blockDepth, &stats);
        std.debug.print("ZIG_VERIFIED_OK k=4 D={d} frac={d}/{d} peak={d} (max_seen={d}) ckpt={d} checked={d} leaves={d}\n", .{ D, p, q, peak, stats.max_seen, count, stats.checked, stats.leaves });
    } else if (std.mem.eql(u8, magic, "AP5BLK64") or std.mem.eql(u8, magic, "AP6BLK64")) {
        const is_k5 = std.mem.eql(u8, magic, "AP5BLK64");
        const expected = 36 + @as(usize, count) * 24;
        if (data.len != expected) return error.BadLength;
        const rows = try gpa.alloc(Row56, count);
        defer gpa.free(rows);
        for (rows, 0..) |*r, i| {
            const lo = readU64(data, &off);
            const hi = readU64(data, &off);
            r.* = .{ .recent = (@as(u128, hi) << 64) | @as(u128, lo), .blocked = readU32(data, &off), .score = readU32(data, &off) };
            if (r.score == 0 or r.score > peak) return error.InvalidRowScore;
            if (i > 0) {
                const prev = rows[i - 1];
                if (r.recent < prev.recent or (r.recent == prev.recent and r.blocked <= prev.blocked)) return error.UnsortedRows;
            }
        }
        if (is_k5) {
            try walkK56(5, D, p, q, peak, rows, 1, 0, q - p, firstDepth, &stats);
            for (rows) |r| try walkK56(5, D, p, q, peak, rows, r.recent, r.blocked, r.score, blockDepth, &stats);
            std.debug.print("ZIG_VERIFIED_OK k=5 D={d} frac={d}/{d} peak={d} (max_seen={d}) ckpt={d} checked={d} leaves={d}\n", .{ D, p, q, peak, stats.max_seen, count, stats.checked, stats.leaves });
        } else {
            try walkK56(6, D, p, q, peak, rows, 1, 0, q - p, firstDepth, &stats);
            for (rows) |r| try walkK56(6, D, p, q, peak, rows, r.recent, r.blocked, r.score, blockDepth, &stats);
            std.debug.print("ZIG_VERIFIED_OK k=6 D={d} frac={d}/{d} peak={d} (max_seen={d}) ckpt={d} checked={d} leaves={d}\n", .{ D, p, q, peak, stats.max_seen, count, stats.checked, stats.leaves });
        }
    } else {
        return error.UnknownMagic;
    }
}
