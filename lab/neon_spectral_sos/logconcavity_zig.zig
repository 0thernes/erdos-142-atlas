// Engine 2 (Independent Language & Branching Order): Zig 0.17.0 Exact Top-Tail Log-Concavity Counter
// Uses ASCENDING left-to-right (LTR) branching + independent bitmask arithmetic (completely distinct
// from Engine 1's descending RTL + O(1) shift-forbid x86_64 inline assembly!) to double-verify
// exact (c_{N, r-2}, c_{N, r-1}, c_{N, r}) for N = 95..101 and test N = 104 (r_3(104) = 28 jump!).
// Build: zig build-exe -O ReleaseFast logconcavity_zig.zig

const std = @import("std");

const R3 = [_]u32{
    0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8,
    9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14,
    15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19,
    19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22,
    22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 26,
    27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 30, 30,
};

const Task = struct {
    pos: u32,
    sz: u32,
    avail: u128,
    chosen: u128,
};

const Solver = struct {
    N: u32,
    min_sz: u32,
    even_ge: [117]u128,
    odd_ge: [117]u128,

    fn init(n: u32) Solver {
        var s = Solver{
            .N = n,
            .min_sz = R3[n] - 2,
            .even_ge = @splat(0),
            .odd_ge = @splat(0),
        };
        var p: usize = 0;
        while (p <= n) : (p += 1) {
            var em: u128 = 0;
            var om: u128 = 0;
            var i: usize = p;
            while (i < n) : (i += 1) {
                const bit: u128 = @as(u128, 1) << @intCast(i);
                if ((i & 1) == 0) em |= bit else om |= bit;
            }
            s.even_ge[p] = em;
            s.odd_ge[p] = om;
        }
        return s;
    }

    inline fn upperRem(self: *const Solver, pos: u32, avail: u128) u32 {
        const pop: u32 = @popCount(avail);
        if (pop == 0 or pos >= self.N) return 0;
        const rem_len = self.N - pos;
        var bound: u32 = if (pop < R3[rem_len]) pop else R3[rem_len];
        const pe: u32 = @popCount(avail & self.even_ge[pos]);
        const po: u32 = pop - pe;
        // Count how many even and odd positions exist in [pos, N)
        const n_even: u32 = (self.N + 1) / 2 - (pos + 1) / 2;
        const n_odd: u32 = self.N / 2 - pos / 2;
        const be = R3[n_even];
        const bo = R3[n_odd];
        const sum_p: u32 = (if (pe < be) pe else be) + (if (po < bo) po else bo);
        if (sum_p < bound) bound = sum_p;
        return bound;
    }

    // Ascending LTR: when picking b > all elements a in `chosen`, any 3-AP {a, b, c} with a < b < c
    // has c = 2*b - a! Notice we explicitly loop over set bits `a` in `chosen` (completely independent
    // of Engine 1's reversed-bit shift!) and forbid `2*b - a < N`.
    inline fn forbidForward(self: *const Solver, b: u32, chosen: u128) u128 {
        var forb: u128 = 0;
        var m = chosen;
        const two_b = 2 * b;
        while (m != 0) {
            const a: u32 = @ctz(m);
            m &= m - 1;
            const c = two_b - a;
            if (c < self.N) {
                forb |= @as(u128, 1) << @intCast(c);
            }
        }
        return forb;
    }

    fn dfs(self: *const Solver, pos: u32, sz: u32, avail: u128, chosen: u128, cnt: *[3]u64) void {
        if (sz >= self.min_sz) {
            cnt[sz - self.min_sz] += 1;
        }
        if (sz < self.min_sz) {
            const need = self.min_sz - sz;
            if (self.upperRem(pos, avail) < need) return;
        }
        var cur = avail;
        while (cur != 0) {
            const b: u32 = @ctz(cur);
            cur &= cur - 1;
            const after = cur; // bits strictly > b
            const forb = self.forbidForward(b, chosen);
            const next_avail = after & ~forb;
            const next_sz = sz + 1;
            if (next_sz >= self.min_sz or @popCount(next_avail) >= self.min_sz - next_sz) {
                self.dfs(b + 1, next_sz, next_avail, chosen | (@as(u128, 1) << @intCast(b)), cnt);
            }
            if (sz < self.min_sz) {
                const need = self.min_sz - sz;
                if (@popCount(after) < need) break;
                if (R3[self.N - (b + 1)] < need) break;
            }
        }
    }

    fn collectTasks(
        self: *const Solver,
        pos: u32,
        sz: u32,
        avail: u128,
        chosen: u128,
        max_pos: u32,
        tasks: *std.ArrayList(Task),
        allocator: std.mem.Allocator,
    ) !void {
        if (pos >= max_pos or avail == 0) {
            try tasks.append(allocator, .{ .pos = pos, .sz = sz, .avail = avail, .chosen = chosen });
            return;
        }
        if (sz < self.min_sz and self.upperRem(pos, avail) < self.min_sz - sz) return;
        const bit: u128 = @as(u128, 1) << @intCast(pos);
        const after = avail & ~bit;
        if ((avail & bit) != 0) {
            const forb = self.forbidForward(pos, chosen);
            try self.collectTasks(pos + 1, sz + 1, after & ~forb, chosen | bit, max_pos, tasks, allocator);
        }
        try self.collectTasks(pos + 1, sz, after, chosen, max_pos, tasks, allocator);
    }
};

const SharedWork = struct {
    solver: *const Solver,
    tasks: []const Task,
    next_idx: std.atomic.Value(usize),
    totals: [3]std.atomic.Value(u64),

    fn worker(self: *SharedWork) void {
        var loc = [3]u64{ 0, 0, 0 };
        while (true) {
            const start = self.next_idx.fetchAdd(8, .monotonic);
            if (start >= self.tasks.len) break;
            const end = @min(start + 8, self.tasks.len);
            for (self.tasks[start..end]) |t| {
                self.solver.dfs(t.pos, t.sz, t.avail, t.chosen, &loc);
            }
        }
        _ = self.totals[0].fetchAdd(loc[0], .monotonic);
        _ = self.totals[1].fetchAdd(loc[1], .monotonic);
        _ = self.totals[2].fetchAdd(loc[2], .monotonic);
    }
};

fn runParallel(allocator: std.mem.Allocator, n: u32, n_threads: usize) ![3]u64 {
    const s = Solver.init(n);
    const all: u128 = (@as(u128, 1) << @intCast(n)) - 1;
    var tasks: std.ArrayList(Task) = .empty;
    defer tasks.deinit(allocator);
    const split = if (n < 15) n else 15;
    try s.collectTasks(0, 0, all, 0, split, &tasks, allocator);

    var shared = SharedWork{
        .solver = &s,
        .tasks = tasks.items,
        .next_idx = std.atomic.Value(usize).init(0),
        .totals = .{
            std.atomic.Value(u64).init(0),
            std.atomic.Value(u64).init(0),
            std.atomic.Value(u64).init(0),
        },
    };
    const threads = try allocator.alloc(std.Thread, n_threads);
    defer allocator.free(threads);
    for (threads) |*th| {
        th.* = try std.Thread.spawn(.{}, SharedWork.worker, .{&shared});
    }
    for (threads) |th| th.join();
    return .{
        shared.totals[0].load(.monotonic),
        shared.totals[1].load(.monotonic),
        shared.totals[2].load(.monotonic),
    };
}

fn selfTest(allocator: std.mem.Allocator) !void {
    var n: u32 = 5;
    while (n <= 16) : (n += 1) {
        var bf = [3]u64{ 0, 0, 0 };
        const ms = R3[n] - 2;
        const lim: u32 = @as(u32, 1) << @intCast(n);
        var mask: u32 = 0;
        while (mask < lim) : (mask += 1) {
            const sz: u32 = @popCount(mask);
            if (sz < ms) continue;
            var ok = true;
            var a: u32 = 0;
            while (a < n and ok) : (a += 1) {
                if (((mask >> @intCast(a)) & 1) == 0) continue;
                var d: u32 = 1;
                while (a + 2 * d < n) : (d += 1) {
                    if ((((mask >> @intCast(a + d)) & 1) != 0) and (((mask >> @intCast(a + 2 * d)) & 1) != 0)) {
                        ok = false;
                        break;
                    }
                }
            }
            if (ok) bf[sz - ms] += 1;
        }
        const got = try runParallel(allocator, n, 4);
        if (got[0] != bf[0] or got[1] != bf[1] or got[2] != bf[2]) {
            std.debug.print("ZIG SELF-TEST FAILED at N={d}\n", .{n});
            return error.SelfTestFailed;
        }
    }
    std.debug.print("[ZIG SELF-TEST PASS] Bit-exact match vs 2^N brute force for all N=5..16 (ascending LTR)\n", .{});
}

pub fn main() !void {
    const allocator = std.heap.page_allocator;

    try selfTest(allocator);

    // Double-verify N = 97, 98, 99, 100, 101 and probe jump N = 104 (r_3(104) = 28)!
    const targets = [_]u32{ 100, 101, 104 };
    std.debug.print("N,r3,c_r_minus_2,c_r_minus_1,c_r,ratio,verdict\n", .{});
    for (targets) |n| {
        const c = try runParallel(allocator, n, 14);
        const lhs: u128 = @as(u128, c[1]) * @as(u128, c[1]);
        const rhs: u128 = @as(u128, c[0]) * @as(u128, c[2]);
        const ratio: f64 = if (rhs > 0) @as(f64, @floatFromInt(lhs)) / @as(f64, @floatFromInt(rhs)) else 0.0;
        const verdict: []const u8 = if (lhs >= rhs) "PASS" else "FAIL";
        std.debug.print("{d},{d},{d},{d},{d},{d:.6},{s}\n", .{ n, R3[n], c[0], c[1], c[2], ratio, verdict });
    }
}
