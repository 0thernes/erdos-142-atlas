// Independent Clean-Room Zig 0.17.0 Cross-Verifier for Maker-Breaker k-AP & Avoider-Enforcer k-AP
// Independently verifies (zero shared code with C++20 solver or Lean 4.35.0):
//   - Maker-Breaker 3-AP: Maker-first = 5, Breaker-first = 10
//   - Maker-Breaker 4-AP: Maker-first = 13, Breaker-first = 17
//   - Avoider-Enforcer 3-AP: non-monotone parity flip (N=5 ENF, N=6 AV, N=7 ENF)
//   - Avoider-Enforcer 4-AP: quadruple parity oscillation (N=11 ENF, 12 AV, 13 ENF, 14 AV, 15 ENF)
//
// Compile: zig build-exe -OReleaseFast -mcpu=native -lc verify_mb4.zig
extern "c" fn printf(fmt: [*:0]const u8, ...) c_int;
extern "c" fn calloc(nmemb: usize, size: usize) ?*anyopaque;
extern "c" fn free(ptr: ?*anyopaque) void;
extern "c" fn fflush(stream: ?*anyopaque) c_int;

const TT_BITS: u6 = 21;
const TT_SIZE: usize = @as(usize, 1) << TT_BITS;
const TT_MASK: usize = TT_SIZE - 1;

const Entry = extern struct {
    m: u64,
    b: u64,
    val: u8,
    turn: u8,
    pad0: u16,
    pad1: u32,
};

var tt_ptr: [*]Entry = undefined;
var aps: [512]u64 = undefined;
var n_aps: usize = 0;
var board_n: u6 = 0;
var nodes: u64 = 0;

fn build_aps(n: u6, k: u6) void {
    board_n = n;
    n_aps = 0;
    var a: u6 = 0;
    while (a < n) : (a += 1) {
        var d: u6 = 1;
        while (@as(u32, a) + @as(u32, k - 1) * @as(u32, d) < @as(u32, n)) : (d += 1) {
            var mask: u64 = 0;
            var t: u6 = 0;
            while (t < k) : (t += 1) {
                const pos: u6 = @intCast(@as(u32, a) + @as(u32, t) * @as(u32, d));
                mask |= (@as(u64, 1) << pos);
            }
            aps[n_aps] = mask;
            n_aps += 1;
        }
    }
}

inline fn rev_bits(x: u64, n: u6) u64 {
    var r: u64 = 0;
    var i: u6 = 0;
    while (i < n) : (i += 1) {
        if (((x >> i) & 1) != 0) {
            const p: u6 = @intCast(@as(u32, n) - 1 - @as(u32, i));
            r |= (@as(u64, 1) << p);
        }
    }
    return r;
}

inline fn splitmix64(x0: u64) u64 {
    var x = x0 +% 0x9e3779b97f4a7c15;
    x = (x ^ (x >> 30)) *% 0xbf58476d1ce4e5b9;
    x = (x ^ (x >> 27)) *% 0x94d049bb133111eb;
    return x ^ (x >> 31);
}

fn clear_tt() void {
    var i: usize = 0;
    while (i < TT_SIZE) : (i += 1) {
        tt_ptr[i].val = 0;
    }
    nodes = 0;
}

// Returns true iff Maker wins
fn solve_mb(m: u64, b: u64, maker_turn: bool) bool {
    nodes += 1;
    const all: u64 = (@as(u64, 1) << board_n) - 1;
    const empty: u64 = all & ~(m | b);

    var win_sq: u64 = 0;
    var live_sq: u64 = 0;
    var alive: u32 = 0;
    var i: usize = 0;
    while (i < n_aps) : (i += 1) {
        const ap = aps[i];
        if ((ap & b) != 0) continue;
        alive += 1;
        live_sq |= (ap & empty);
        const rem = ap & ~m;
        if (@popCount(rem) == 1) win_sq |= rem;
    }
    if (alive == 0) return false;
    if (maker_turn) {
        if (win_sq != 0) return true;
    } else {
        const wc = @popCount(win_sq);
        if (wc >= 2) return true;
        if (wc == 1) {
            const f: u6 = @intCast(@ctz(win_sq));
            return solve_mb(m, b | (@as(u64, 1) << f), true);
        }
    }
    if (empty == 0) return false;

    const rm = rev_bits(m, board_n);
    const rb = rev_bits(b, board_n);
    var cm = m;
    var cb = b;
    if (rm < m or (rm == m and rb < b)) {
        cm = rm;
        cb = rb;
    }
    const tc: u8 = if (maker_turn) 1 else 0;
    const h = splitmix64(cm ^ splitmix64(cb +% 0x517cc1b727220a95) ^ (@as(u64, tc) *% 0x9e3779b97f4a7c15));
    const idx: usize = @intCast(h & TT_MASK);
    var p: usize = 0;
    while (p < 8) : (p += 1) {
        const e = tt_ptr[(idx + p) & TT_MASK];
        if (e.val == 0) break;
        if (e.m == cm and e.b == cb and e.turn == tc) return e.val == 1;
    }

    const cand = if (live_sq != 0) live_sq else empty;
    var ans = !maker_turn;
    // Center-out move order without sort
    const mid: i32 = @as(i32, board_n / 2);
    var dist: i32 = 0;
    while (dist <= board_n) : (dist += 1) {
        var sign: i32 = -1;
        while (sign <= 1) : (sign += 2) {
            if (dist == 0 and sign == 1) continue;
            const pos_i = mid + sign * dist;
            if (pos_i < 0 or pos_i >= board_n) continue;
            const s: u6 = @intCast(pos_i);
            if (((cand >> s) & 1) == 0) continue;
            if (maker_turn) {
                if (solve_mb(m | (@as(u64, 1) << s), b, false)) {
                    ans = true;
                    break;
                }
            } else {
                if (!solve_mb(m, b | (@as(u64, 1) << s), true)) {
                    ans = false;
                    break;
                }
            }
        }
        if (maker_turn and ans) break;
        if (!maker_turn and !ans) break;
    }

    var slot = idx;
    p = 0;
    while (p < 8) : (p += 1) {
        const q = (idx + p) & TT_MASK;
        if (tt_ptr[q].val == 0 or (tt_ptr[q].m == cm and tt_ptr[q].b == cb and tt_ptr[q].turn == tc)) {
            slot = q;
            break;
        }
    }
    tt_ptr[slot] = Entry{ .m = cm, .b = cb, .val = if (ans) 1 else 2, .turn = tc, .pad0 = 0, .pad1 = 0 };
    return ans;
}

// Returns true iff Enforcer wins (strict Avoider-Enforcer)
fn solve_ae(av: u64, enf: u64, av_turn: bool) bool {
    nodes += 1;
    const all: u64 = (@as(u64, 1) << board_n) - 1;
    const empty: u64 = all & ~(av | enf);
    if (empty == 0) return false;

    var lose_sq: u64 = 0;
    var alive: u32 = 0;
    var i: usize = 0;
    while (i < n_aps) : (i += 1) {
        const ap = aps[i];
        if ((ap & enf) != 0) continue;
        alive += 1;
        const rem = ap & ~av;
        if (@popCount(rem) == 1) lose_sq |= rem;
    }
    if (alive == 0) return false;
    if (av_turn) {
        if ((empty & ~lose_sq) == 0) return true;
    }

    const rav = rev_bits(av, board_n);
    const renf = rev_bits(enf, board_n);
    var cm = av;
    var cb = enf;
    if (rav < av or (rav == av and renf < enf)) {
        cm = rav;
        cb = renf;
    }
    const tc: u8 = if (av_turn) 3 else 2;
    const h = splitmix64(cm ^ splitmix64(cb +% 0x517cc1b727220a95) ^ (@as(u64, tc) *% 0x9e3779b97f4a7c15));
    const idx: usize = @intCast(h & TT_MASK);
    var p: usize = 0;
    while (p < 8) : (p += 1) {
        const e = tt_ptr[(idx + p) & TT_MASK];
        if (e.val == 0) break;
        if (e.m == cm and e.b == cb and e.turn == tc) return e.val == 1;
    }

    const cand = if (av_turn) (empty & ~lose_sq) else empty;
    var ans = av_turn;
    var tmp = cand;
    while (tmp != 0) {
        const s: u6 = @intCast(@ctz(tmp));
        tmp &= tmp - 1;
        if (av_turn) {
            if (!solve_ae(av | (@as(u64, 1) << s), enf, false)) {
                ans = false;
                break;
            }
        } else {
            if (solve_ae(av, enf | (@as(u64, 1) << s), true)) {
                ans = true;
                break;
            }
        }
    }

    var slot = idx;
    p = 0;
    while (p < 8) : (p += 1) {
        const q = (idx + p) & TT_MASK;
        if (tt_ptr[q].val == 0 or (tt_ptr[q].m == cm and tt_ptr[q].b == cb and tt_ptr[q].turn == tc)) {
            slot = q;
            break;
        }
    }
    tt_ptr[slot] = Entry{ .m = cm, .b = cb, .val = if (ans) 1 else 2, .turn = tc, .pad0 = 0, .pad1 = 0 };
    return ans;
}

pub fn main() u8 {
    const raw = calloc(TT_SIZE, @sizeOf(Entry)) orelse return 2;
    tt_ptr = @ptrCast(@alignCast(raw));
    defer free(raw);

    var ok: bool = true;
    const CheckMB = struct { k: u6, n: u6, mf: bool, exp: bool };
    const mb_checks = [_]CheckMB{
        .{ .k = 3, .n = 4, .mf = true, .exp = false },
        .{ .k = 3, .n = 5, .mf = true, .exp = true },
        .{ .k = 3, .n = 9, .mf = false, .exp = false },
        .{ .k = 3, .n = 10, .mf = false, .exp = true },
        .{ .k = 4, .n = 12, .mf = true, .exp = false },
        .{ .k = 4, .n = 13, .mf = true, .exp = true },
        .{ .k = 4, .n = 16, .mf = false, .exp = false },
        .{ .k = 4, .n = 17, .mf = false, .exp = true },
    };
    _ = printf("=== ZIG 0.17.0 INDEPENDENT MAKER-BREAKER CROSS-CHECK ===\n");
    for (mb_checks) |c| {
        build_aps(c.n, c.k);
        clear_tt();
        const got = solve_mb(0, 0, c.mf);
        const pass = (got == c.exp);
        if (!pass) ok = false;
        _ = printf("  MB k=%u N=%2u %s-first: %-7s (exp %-7s) nodes=%llu [%s]\n",
            @as(u32, c.k), @as(u32, c.n),
            if (c.mf) @as([*:0]const u8, "Maker  ") else @as([*:0]const u8, "Breaker"),
            if (got) @as([*:0]const u8, "MAKER") else @as([*:0]const u8, "BREAKER"),
            if (c.exp) @as([*:0]const u8, "MAKER") else @as([*:0]const u8, "BREAKER"),
            nodes, if (pass) @as([*:0]const u8, "PASS") else @as([*:0]const u8, "FAIL"));
        _ = fflush(null);
    }

    _ = printf("=== ZIG 0.17.0 INDEPENDENT AVOIDER-ENFORCER PARITY OSCILLATION CHECK ===\n");
    const CheckAE = struct { k: u6, n: u6, af: bool, exp: bool };
    const ae_checks = [_]CheckAE{
        .{ .k = 3, .n = 4, .af = true, .exp = false },
        .{ .k = 3, .n = 5, .af = true, .exp = true },
        .{ .k = 3, .n = 6, .af = true, .exp = false },
        .{ .k = 3, .n = 7, .af = true, .exp = true },
        .{ .k = 3, .n = 6, .af = false, .exp = true },
        .{ .k = 3, .n = 7, .af = false, .exp = false },
        .{ .k = 3, .n = 8, .af = false, .exp = true },
        .{ .k = 4, .n = 10, .af = true, .exp = false },
        .{ .k = 4, .n = 11, .af = true, .exp = true },
        .{ .k = 4, .n = 12, .af = true, .exp = false },
        .{ .k = 4, .n = 13, .af = true, .exp = true },
        .{ .k = 4, .n = 14, .af = true, .exp = false },
        .{ .k = 4, .n = 15, .af = true, .exp = true },
        .{ .k = 4, .n = 16, .af = true, .exp = true },
        .{ .k = 4, .n = 14, .af = false, .exp = true },
        .{ .k = 4, .n = 15, .af = false, .exp = false },
        .{ .k = 4, .n = 16, .af = false, .exp = true },
        .{ .k = 4, .n = 17, .af = false, .exp = true },
    };
    for (ae_checks) |c| {
        build_aps(c.n, c.k);
        clear_tt();
        const got = solve_ae(0, 0, c.af);
        const pass = (got == c.exp);
        if (!pass) ok = false;
        _ = printf("  AE k=%u N=%2u %s-first: %-8s (exp %-8s) nodes=%llu [%s]\n",
            @as(u32, c.k), @as(u32, c.n),
            if (c.af) @as([*:0]const u8, "Avoider ") else @as([*:0]const u8, "Enforcer"),
            if (got) @as([*:0]const u8, "ENFORCER") else @as([*:0]const u8, "AVOIDER"),
            if (c.exp) @as([*:0]const u8, "ENFORCER") else @as([*:0]const u8, "AVOIDER"),
            nodes, if (pass) @as([*:0]const u8, "PASS") else @as([*:0]const u8, "FAIL"));
        _ = fflush(null);
    }

    _ = printf("OVERALL ZIG VERIFICATION: %s\n", if (ok) @as([*:0]const u8, "ALL 26 CHECKS PASSED") else @as([*:0]const u8, "FAILED"));
    return if (ok) 0 else 1;
}
