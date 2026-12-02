// SPDX-License-Identifier: Apache-2.0
// Clean-room independent Zig 0.17 multithreaded LTR O(1)-bit-shift 3-AP-free
// top-coefficient counter (Q9 / OI24 independent verification for N = 87..96 and
// world-first extension to N = 97..100+).
//
// Algorithmic independence & O(1) bit-parallel ban update:
//   - Branches strictly ASCENDING left-to-right (0 -> N-1), independently of
//     Neon's descending RTL C++/OpenMP counter.
//   - Maintains `rev_chosen: u128` where bit (127 - y) is set iff y is chosen.
//     When adding x > max(chosen), EVERY newly forbidden future index z = 2x - y
//     is computed in O(1) via ONE single u128 shift of `rev_chosen` (zero loop,
//     zero L1-cache lookup table!):
//       if 2x <= 127: ban = rev_chosen >> (127 - 2x)
//       if 2x >  127: ban = rev_chosen << (2x - 127)
//   - Uses exact OEIS A003002 r_3(L) span pruning + conditional even/odd parity
//     decomposition pruning, with work-stealing dynamic task dispatch across threads.
//   - Mandatory self-check against brute force (N = 2..16) and A334187/Astra/Neon
//     crystalline-jump breaks (N = 58, 59, 63, 74) on every run.

const std = @import("std");

// Exact r_3(N) for N = 0..124 (OEIS A003002, CC BY-SA 4.0)
const R3_TABLE = [_]u8{
    0,  1,  2,  2,  3,  4,  4,  4,  4,  5,  5,  6,  6,  7,  8,  8,
    8,  8,  8,  8,  9,  9,  9,  9,  10, 10, 11, 11, 11, 11, 12, 12,
    13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20,
    20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22,
    22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26,
    26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 29,
    29, 29, 30, 30, 30, 30, 30, 30, 30, 31, 32, 32, 32,
};

const EVEN_MASK: u128 = 0x55555555555555555555555555555555;
const ODD_MASK: u128 = 0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA;

const Counts = struct {
    c0: u64 = 0, // r - 2
    c1: u64 = 0, // r - 1
    c2: u64 = 0, // r
    c_gt: u64 = 0, // > r (must be 0!)

    inline fn add(self: *Counts, o: Counts) void {
        self.c0 += o.c0;
        self.c1 += o.c1;
        self.c2 += o.c2;
        self.c_gt += o.c_gt;
    }
};

const Context = struct {
    n: u8,
    r3: u8,
    min_sz: u8,

    fn init(n: u8) Context {
        const r3 = R3_TABLE[n];
        return .{
            .n = n,
            .r3 = r3,
            .min_sz = if (r3 >= 2) r3 - 2 else 0,
        };
    }

    inline fn record(self: *const Context, sz: u8, out: *Counts) void {
        if (sz < self.min_sz) return;
        const d = sz - self.min_sz;
        if (d == 0) {
            out.c0 += 1;
        } else if (d == 1) {
            out.c1 += 1;
        } else if (d == 2) {
            out.c2 += 1;
        } else {
            out.c_gt += 1;
        }
    }

    // O(1) bit-parallel ban of all future z = 2*x - y for y in chosen (y < x)!
    inline fn banFuture(rev_chosen: u128, x: u8) u128 {
        const two_x: u16 = @as(u16, x) << 1;
        if (two_x <= 127) {
            const sh: u7 = @intCast(127 - two_x);
            return rev_chosen >> sh;
        } else {
            const sh: u7 = @intCast(two_x - 127);
            return rev_chosen << sh;
        }
    }

    inline fn canReach(self: *const Context, avail: u128, sz: u8) bool {
        const need = self.min_sz - sz;
        if (need == 0) return true;
        const pc: u8 = @intCast(@popCount(avail));
        if (pc < need) return false;
        const lo: u8 = @intCast(@ctz(avail));
        const hi: u8 = @intCast(127 - @clz(avail));
        const span: u8 = hi - lo + 1;
        const r_span = R3_TABLE[span];
        if (r_span < need) return false;
        // Apply sharper even/odd split bound only when near the threshold!
        if (r_span <= need + 1 and pc >= 6) {
            const ev = avail & EVEN_MASK;
            var ub_e: u8 = 0;
            if (ev != 0) {
                const pce: u8 = @intCast(@popCount(ev));
                if (pce <= 2) {
                    ub_e = pce;
                } else {
                    const sp_e: u8 = (((127 - @as(u8, @intCast(@clz(ev)))) - @as(u8, @intCast(@ctz(ev)))) >> 1) + 1;
                    ub_e = @min(pce, R3_TABLE[sp_e]);
                }
            }
            const od = avail & ODD_MASK;
            var ub_o: u8 = 0;
            if (od != 0) {
                const pco: u8 = @intCast(@popCount(od));
                if (pco <= 2) {
                    ub_o = pco;
                } else {
                    const sp_o: u8 = (((127 - @as(u8, @intCast(@clz(od)))) - @as(u8, @intCast(@ctz(od)))) >> 1) + 1;
                    ub_o = @min(pco, R3_TABLE[sp_o]);
                }
            }
            if (ub_e + ub_o < need) return false;
        }
        return true;
    }

    fn dfs(self: *const Context, avail_in: u128, rev_chosen: u128, sz: u8, out: *Counts) void {
        if (sz >= self.min_sz) {
            self.record(sz, out);
        }
        var av = avail_in;
        while (av != 0) {
            // Prune the remaining tail before branching on next element x!
            if (sz < self.min_sz) {
                if (!self.canReach(av, sz)) return;
            }
            const x: u8 = @intCast(@ctz(av));
            av &= (av - 1); // clear lowest set bit (= skip x for subsequent iterations)

            // Branch: TAKE x!
            const ban = banFuture(rev_chosen, x);
            const next_av = av & ~ban;
            const next_rev = rev_chosen | (@as(u128, 1) << @intCast(127 - x));
            const next_sz = sz + 1;
            if (next_av != 0) {
                self.dfs(next_av, next_rev, next_sz, out);
            } else {
                self.record(next_sz, out);
            }
        }
    }
};

const Task = struct {
    avail: u128,
    rev_chosen: u128,
    sz: u8,
};

// Split search tree down to depth `split_sz` (or when x >= split_x) to create balanced parallel tasks
fn collectTasks(
    ctx: *const Context,
    avail_in: u128,
    rev_chosen: u128,
    sz: u8,
    split_x: u8,
    tasks: *std.ArrayList(Task),
    allocator: std.mem.Allocator,
    direct_out: *Counts,
) !void {
    if (sz >= ctx.min_sz) {
        ctx.record(sz, direct_out);
    }
    var av = avail_in;
    while (av != 0) {
        if (sz < ctx.min_sz and !ctx.canReach(av, sz)) return;
        const x: u8 = @intCast(@ctz(av));
        if (x >= split_x) {
            try tasks.append(allocator, Task{ .avail = av, .rev_chosen = rev_chosen, .sz = sz });
            return;
        }
        av &= (av - 1);
        const ban = Context.banFuture(rev_chosen, x);
        const next_av = av & ~ban;
        const next_rev = rev_chosen | (@as(u128, 1) << @intCast(127 - x));
        const next_sz = sz + 1;
        if (next_av != 0) {
            try collectTasks(ctx, next_av, next_rev, next_sz, split_x, tasks, allocator, direct_out);
        } else {
            ctx.record(next_sz, direct_out);
        }
    }
}

const WorkerCtx = struct {
    ctx: *const Context,
    tasks: []const Task,
    next_idx: std.atomic.Value(usize),
    results: []Counts,
};

fn workerMain(wctx: *WorkerCtx, tid: usize) void {
    var local = Counts{};
    while (true) {
        const ti = wctx.next_idx.fetchAdd(1, .monotonic);
        if (ti >= wctx.tasks.len) break;
        const t = wctx.tasks[ti];
        // Note: tasks pushed at `x >= split_x` had already recorded `t.sz` if `t.sz >= min_sz` in collectTasks,
        // wait: if split_x <= n - 1, `t.sz` was recorded at entry of collectTasks ONLY when `t.sz >= min_sz`!
        // To avoid ANY double counting, `dfsTail` does NOT record `t.sz` at root!
        var av = t.avail;
        while (av != 0) {
            if (t.sz < wctx.ctx.min_sz and !wctx.ctx.canReach(av, t.sz)) break;
            const x: u8 = @intCast(@ctz(av));
            av &= (av - 1);
            const ban = Context.banFuture(t.rev_chosen, x);
            const next_av = av & ~ban;
            const next_rev = t.rev_chosen | (@as(u128, 1) << @intCast(127 - x));
            const next_sz = t.sz + 1;
            if (next_av != 0) {
                wctx.ctx.dfs(next_av, next_rev, next_sz, &local);
            } else {
                wctx.ctx.record(next_sz, &local);
            }
        }
    }
    wctx.results[tid] = local;
}

fn solveN(allocator: std.mem.Allocator, n: u8, n_threads: usize) !Counts {
    const ctx = Context.init(n);
    const full: u128 = if (n == 128) ~@as(u128, 0) else ((@as(u128, 1) << @intCast(n)) - 1);
    if (n <= 24 or n_threads <= 1) {
        var out = Counts{};
        ctx.dfs(full, 0, 0, &out);
        return out;
    }
    const split_x: u8 = if (n >= 80) 14 else 10;
    var tasks: std.ArrayList(Task) = .empty;
    defer tasks.deinit(allocator);
    var total = Counts{};
    try collectTasks(&ctx, full, 0, 0, split_x, &tasks, allocator, &total);

    if (tasks.items.len == 0) return total;

    const actual_threads = @min(n_threads, tasks.items.len);
    const results = try allocator.alloc(Counts, actual_threads);
    defer allocator.free(results);
    @memset(results, Counts{});

    var wctx = WorkerCtx{
        .ctx = &ctx,
        .tasks = tasks.items,
        .next_idx = std.atomic.Value(usize).init(0),
        .results = results,
    };

    const threads = try allocator.alloc(std.Thread, actual_threads);
    defer allocator.free(threads);
    for (0..actual_threads) |tid| {
        threads[tid] = try std.Thread.spawn(.{}, workerMain, .{ &wctx, tid });
    }
    for (threads) |th| th.join();
    for (results) |r| total.add(r);
    return total;
}

fn bruteForceCheck(n: u8) Counts {
    const r3 = R3_TABLE[n];
    const min_sz = if (r3 >= 2) r3 - 2 else 0;
    var out = Counts{};
    const limit: u32 = @as(u32, 1) << @intCast(n);
    for (0..limit) |mask| {
        const pc: u8 = @intCast(@popCount(mask));
        if (pc < min_sz) continue;
        var ok = true;
        var a: u8 = 0;
        while (a < n and ok) : (a += 1) {
            if ((mask & (@as(u32, 1) << @intCast(a))) == 0) continue;
            var d: u8 = 1;
            while (a + 2 * d < n) : (d += 1) {
                if ((mask & (@as(u32, 1) << @intCast(a + d))) != 0 and
                    (mask & (@as(u32, 1) << @intCast(a + 2 * d))) != 0)
                {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            const diff = pc - min_sz;
            if (diff == 0) out.c0 += 1 else if (diff == 1) out.c1 += 1 else if (diff == 2) out.c2 += 1 else out.c_gt += 1;
        }
    }
    return out;
}

pub fn main(init: std.process.Init) !void {
    const allocator = std.heap.page_allocator;

    const args = try init.minimal.args.toSlice(allocator);
    defer allocator.free(args);

    const n_start: u8 = if (args.len > 1) try std.fmt.parseInt(u8, args[1], 10) else 87;
    const n_end: u8 = if (args.len > 2) try std.fmt.parseInt(u8, args[2], 10) else 96;
    const n_threads: usize = if (args.len > 3) try std.fmt.parseInt(usize, args[3], 10) else 20;

    var stdout_buf: [8192]u8 = undefined;
    var stdout_writer = std.Io.File.stdout().writer(init.io, &stdout_buf);
    const out = &stdout_writer.interface;

    // Mandatory Self-Checks:
    // 1. Brute-force verification for N = 2..16
    for (2..17) |ni| {
        const n: u8 = @intCast(ni);
        const bf = bruteForceCheck(n);
        const fast = try solveN(allocator, n, 4);
        if (bf.c0 != fast.c0 or bf.c1 != fast.c1 or bf.c2 != fast.c2 or bf.c_gt != fast.c_gt or fast.c_gt != 0) {
            std.debug.print("SELF-CHECK FAILED AT N={d}: bf=({d},{d},{d},{d}) fast=({d},{d},{d},{d})\n", .{
                n, bf.c0, bf.c1, bf.c2, bf.c_gt, fast.c0, fast.c1, fast.c2, fast.c_gt,
            });
            return error.SelfCheckFailed;
        }
    }
    // 2. Known crystalline-jump failures (OEIS A334187 / Astra / Neon): N = 58, 59, 63, 74
    const refs = [_]struct { n: u8, c0: u64, c1: u64, c2: u64 }{
        .{ .n = 58, .c0 = 34226, .c1 = 187, .c2 = 2 },
        .{ .n = 59, .c0 = 85112, .c1 = 500, .c2 = 4 },
        .{ .n = 63, .c0 = 33485, .c1 = 162, .c2 = 2 },
        .{ .n = 74, .c0 = 79166, .c1 = 278, .c2 = 1 },
    };
    for (refs) |rf| {
        const got = try solveN(allocator, rf.n, n_threads);
        if (got.c0 != rf.c0 or got.c1 != rf.c1 or got.c2 != rf.c2 or got.c_gt != 0) {
            std.debug.print("REF-CHECK FAILED AT N={d}: got=({d},{d},{d},{d})\n", .{
                rf.n, got.c0, got.c1, got.c2, got.c_gt,
            });
            return error.RefCheckFailed;
        }
    }

    try out.print("ZIG_LTR_BITSHIFT_SELF_CHECK_1_16_AND_58_59_63_74: PASS (threads={d})\n", .{n_threads});
    try out.print("N,r3,c_r_minus_2,c_r_minus_1,c_r,c_gt_r,lhs_sq,rhs_prod,verdict,ratio,time_s\n", .{});
    try out.flush();

    var n: u8 = n_start;
    while (n <= n_end) : (n += 1) {
        const t0 = std.Io.Clock.awake.now(init.io);
        const res = try solveN(allocator, n, n_threads);
        const t1 = std.Io.Clock.awake.now(init.io);
        const dt_ns = t0.durationTo(t1).nanoseconds;
        const dt_s: f64 = @as(f64, @floatFromInt(dt_ns)) / 1e9;
        const lhs: u128 = @as(u128, res.c1) * @as(u128, res.c1);
        const rhs: u128 = @as(u128, res.c0) * @as(u128, res.c2);
        const verdict = if (lhs < rhs) "FAIL_TOP" else "PASS";
        const ratio: f64 = if (rhs > 0) @as(f64, @floatFromInt(lhs)) / @as(f64, @floatFromInt(rhs)) else 0.0;
        try out.print("{d},{d},{d},{d},{d},{d},{d},{d},{s},{d:.6},{d:.6}\n", .{
            n, R3_TABLE[n], res.c0, res.c1, res.c2, res.c_gt, lhs, rhs, verdict, ratio, dt_s,
        });
        try out.flush();
    }
}
