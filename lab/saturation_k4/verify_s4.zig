// Independent Clean-Room Zig 0.17.0 Verifier for Pillar D (4-AP Saturation Census s_4(N))
// Independently verifies (zero shared code with Python/Lean):
//   1. ALL 46/46 maximal 4-AP-free witnesses (N = 1..46) from s4_exact.json:
//      - strictly 4-AP-free, AND
//      - strictly maximal (every u in [0..N-1] \ S completes a 4-AP with S)!
//   2. Exact palindromic symmetry of N = 33 witness [5,9,11,13,14,16,18,19,21,23,27].
//   3. ALL 30/30 native CaDiCaL LRAT UNSAT proofs (N = 4..33, ~6.04M hints) via clean-room
//      linear-time RUP checker rebuilding the exact CNF from scratch!
//   4. Negative tamper controls:
//      - Rejects non-maximal set (deleting 1 element from N=33 witness)
//      - Rejects N=22 LRAT proof against N=23 CNF!
//
// Compile: zig build-exe -OReleaseFast -mcpu=native -lc verify_s4.zig
extern "c" fn fopen(path: [*:0]const u8, mode: [*:0]const u8) ?*anyopaque;
extern "c" fn fseek(stream: *anyopaque, offset: c_long, whence: c_int) c_int;
extern "c" fn ftell(stream: *anyopaque) c_long;
extern "c" fn fread(ptr: [*]u8, size: usize, nmemb: usize, stream: *anyopaque) usize;
extern "c" fn fclose(stream: *anyopaque) c_int;
extern "c" fn malloc(size: usize) ?*anyopaque;
extern "c" fn calloc(nmemb: usize, size: usize) ?*anyopaque;
extern "c" fn realloc(ptr: ?*anyopaque, size: usize) ?*anyopaque;
extern "c" fn free(ptr: ?*anyopaque) void;
extern "c" fn printf(fmt: [*:0]const u8, ...) c_int;

fn read_all_file(path: [*:0]const u8, len_out: *usize) ?[*]u8 {
    const f = fopen(path, "rb") orelse return null;
    _ = fseek(f, 0, 2);
    const sz_l = ftell(f);
    if (sz_l < 0) { _ = fclose(f); return null; }
    const sz: usize = @intCast(sz_l);
    _ = fseek(f, 0, 0);
    const raw = malloc(sz + 1) orelse { _ = fclose(f); return null; };
    const buf: [*]u8 = @ptrCast(raw);
    const got = fread(buf, 1, sz, f);
    _ = fclose(f);
    buf[got] = 0;
    len_out.* = got;
    return buf;
}

fn verify_maximal_4ap(n: usize, mask: u64) bool {
    // 1. Check 4-AP-free
    var a: usize = 0;
    while (a < n) : (a += 1) {
        var d: usize = 1;
        while (a + 3 * d < n) : (d += 1) {
            const m: u64 = (@as(u64, 1) << @intCast(a)) |
                           (@as(u64, 1) << @intCast(a + d)) |
                           (@as(u64, 1) << @intCast(a + 2 * d)) |
                           (@as(u64, 1) << @intCast(a + 3 * d));
            if ((mask & m) == m) return false;
        }
    }
    // 2. Check maximal
    var u: usize = 0;
    while (u < n) : (u += 1) {
        if (((mask >> @intCast(u)) & 1) != 0) continue;
        const m_u = mask | (@as(u64, 1) << @intCast(u));
        var hit = false;
        var a2: usize = 0;
        while (a2 < n and !hit) : (a2 += 1) {
            var d2: usize = 1;
            while (a2 + 3 * d2 < n) : (d2 += 1) {
                const m: u64 = (@as(u64, 1) << @intCast(a2)) |
                               (@as(u64, 1) << @intCast(a2 + d2)) |
                               (@as(u64, 1) << @intCast(a2 + 2 * d2)) |
                               (@as(u64, 1) << @intCast(a2 + 3 * d2));
                if ((m_u & m) == m) { hit = true; break; }
            }
        }
        if (!hit) return false;
    }
    return true;
}

// Dynamic array of clauses for LRAT RUP verification (0-based LeanLRAT literal ints: 2v / 2v+1)
const ClauseRec = struct {
    off: usize,
    len: usize,
    alive: bool,
};

const LRATDB = struct {
    pool: [*]u32,
    pool_len: usize,
    pool_cap: usize,
    recs: [*]ClauseRec,
    recs_cap: usize,
    assign: [*]i8, // indexed by lit (0=unassigned, 1=true, -1=false)
    assign_cap: usize,
    trail: [*]u32,
    trail_cap: usize,

    fn init(max_vars: usize) LRATDB {
        const pcap: usize = 1 << 20;
        const rcap: usize = 1 << 17;
        const acap: usize = (max_vars + 64) * 2;
        return LRATDB{
            .pool = @ptrCast(@alignCast(malloc(pcap * @sizeOf(u32)).?)),
            .pool_len = 0,
            .pool_cap = pcap,
            .recs = @ptrCast(@alignCast(calloc(rcap, @sizeOf(ClauseRec)).?)),
            .recs_cap = rcap,
            .assign = @ptrCast(@alignCast(calloc(acap, @sizeOf(i8)).?)),
            .assign_cap = acap,
            .trail = @ptrCast(@alignCast(malloc(acap * @sizeOf(u32)).?)),
            .trail_cap = acap,
        };
    }

    fn deinit(self: *LRATDB) void {
        free(self.pool);
        free(self.recs);
        free(self.assign);
        free(self.trail);
    }

    fn ensure_cid(self: *LRATDB, cid: usize) void {
        if (cid < self.recs_cap) return;
        var ncap = self.recs_cap * 2;
        while (ncap <= cid) ncap *= 2;
        const new_r: [*]ClauseRec = @ptrCast(@alignCast(realloc(self.recs, ncap * @sizeOf(ClauseRec)).?));
        var i = self.recs_cap;
        while (i < ncap) : (i += 1) new_r[i] = ClauseRec{ .off = 0, .len = 0, .alive = false };
        self.recs = new_r;
        self.recs_cap = ncap;
    }

    fn add_clause(self: *LRATDB, cid: usize, lits: []const u32) void {
        self.ensure_cid(cid);
        if (self.pool_len + lits.len > self.pool_cap) {
            var ncap = self.pool_cap * 2;
            while (ncap < self.pool_len + lits.len) ncap *= 2;
            self.pool = @ptrCast(@alignCast(realloc(self.pool, ncap * @sizeOf(u32)).?));
            self.pool_cap = ncap;
        }
        const off = self.pool_len;
        for (lits, 0..) |l, i| self.pool[off + i] = l;
        self.pool_len += lits.len;
        self.recs[cid] = ClauseRec{ .off = off, .len = lits.len, .alive = true };
    }

    fn del_clause(self: *LRATDB, cid: usize) void {
        if (cid < self.recs_cap) self.recs[cid].alive = false;
    }

    fn check_rup(self: *LRATDB, lits: []const u32, hints: []const usize) bool {
        var tlen: usize = 0;
        // Negate all literals of target clause (assign each l -> false, flip(l) -> true)
        var conflict = false;
        for (lits) |l| {
            if (l >= self.assign_cap) return false;
            const fl = l ^ 1;
            if (self.assign[l] == 1) { conflict = true; break; }
            if (self.assign[l] == 0) {
                self.assign[l] = -1;
                self.assign[fl] = 1;
                self.trail[tlen] = l;
                tlen += 1;
            }
        }
        if (!conflict) {
            for (hints) |hid| {
                if (hid >= self.recs_cap or !self.recs[hid].alive) { conflict = false; break; }
                const rec = self.recs[hid];
                var undef_cnt: usize = 0;
                var undef_lit: u32 = 0;
                var sat = false;
                var j: usize = 0;
                while (j < rec.len) : (j += 1) {
                    const hl = self.pool[rec.off + j];
                    const v = self.assign[hl];
                    if (v == 1) { sat = true; break; }
                    if (v == 0) {
                        undef_cnt += 1;
                        undef_lit = hl;
                        if (undef_cnt > 1) break;
                    }
                }
                if (sat or undef_cnt > 1) { conflict = false; break; }
                if (undef_cnt == 0) { conflict = true; break; }
                // Unit propagate undef_lit -> true!
                self.assign[undef_lit] = 1;
                self.assign[undef_lit ^ 1] = -1;
                self.trail[tlen] = undef_lit;
                tlen += 1;
            }
        }
        // Undo trail
        var k: usize = 0;
        while (k < tlen) : (k += 1) {
            const l = self.trail[k];
            self.assign[l] = 0;
            self.assign[l ^ 1] = 0;
        }
        return conflict;
    }
};

fn load_s4_cnf(db: *LRATDB, n: usize, max_size: usize) usize {
    var cid: usize = 1;
    // 1. 4-APs
    var aps_a: [512]usize = undefined;
    var aps_d: [512]usize = undefined;
    var n_aps: usize = 0;
    var a: usize = 0;
    while (a < n) : (a += 1) {
        var d: usize = 1;
        while (a + 3 * d < n) : (d += 1) {
            aps_a[n_aps] = a;
            aps_d[n_aps] = d;
            n_aps += 1;
            const cl = [_]u32{
                @intCast(2 * a + 1),
                @intCast(2 * (a + d) + 1),
                @intCast(2 * (a + 2 * d) + 1),
                @intCast(2 * (a + 3 * d) + 1),
            };
            db.add_clause(cid, &cl);
            cid += 1;
        }
    }
    // 2. Witness binary clauses
    var next_var: usize = n;
    var inc_buf: [64][256]u32 = undefined;
    var inc_len: [64]usize = @splat(0);
    var ai: usize = 0;
    while (ai < n_aps) : (ai += 1) {
        const pts = [_]usize{ aps_a[ai], aps_a[ai] + aps_d[ai], aps_a[ai] + 2 * aps_d[ai], aps_a[ai] + 3 * aps_d[ai] };
        var pi: usize = 0;
        while (pi < 4) : (pi += 1) {
            const u = pts[pi];
            const pv = next_var;
            next_var += 1;
            inc_buf[u][inc_len[u]] = @intCast(2 * pv);
            inc_len[u] += 1;
            var qi: usize = 0;
            while (qi < 4) : (qi += 1) {
                if (qi == pi) continue;
                const cl = [_]u32{ @intCast(2 * pv + 1), @intCast(2 * pts[qi]) };
                db.add_clause(cid, &cl);
                cid += 1;
            }
        }
    }
    var u: usize = 0;
    while (u < n) : (u += 1) {
        var cl: [257]u32 = undefined;
        cl[0] = @intCast(2 * u);
        var j: usize = 0;
        while (j < inc_len[u]) : (j += 1) cl[1 + j] = inc_buf[u][j];
        db.add_clause(cid, cl[0 .. 1 + inc_len[u]]);
        cid += 1;
    }
    // 3. Symmetry breaking x_0 v ~x_{n-1}
    if (n >= 2) {
        const cl = [_]u32{ 0, @intCast(2 * (n - 1) + 1) };
        db.add_clause(cid, &cl);
        cid += 1;
    }
    // 4. Sinz at-most max_size on posLit 0..n-1 starting at aux = next_var
    const k = max_size;
    if (k < n) {
        if (k == 0) {
            var i: usize = 0;
            while (i < n) : (i += 1) {
                const cl = [_]u32{ @intCast(2 * i + 1) };
                db.add_clause(cid, &cl);
                cid += 1;
            }
        } else {
            const base = next_var;
            const c0 = [_]u32{ 1, @intCast(2 * (base + 0)) };
            db.add_clause(cid, &c0);
            cid += 1;
            var j: usize = 1;
            while (j < k) : (j += 1) {
                const cj = [_]u32{ @intCast(2 * (base + j) + 1) };
                db.add_clause(cid, &cj);
                cid += 1;
            }
            var i: usize = 1;
            while (i + 1 < n) : (i += 1) {
                const h1 = [_]u32{ @intCast(2 * i + 1), @intCast(2 * (base + i * k)) };
                const h2 = [_]u32{ @intCast(2 * (base + (i - 1) * k) + 1), @intCast(2 * (base + i * k)) };
                db.add_clause(cid, &h1); cid += 1;
                db.add_clause(cid, &h2); cid += 1;
                var j2: usize = 1;
                while (j2 < k) : (j2 += 1) {
                    const m1 = [_]u32{ @intCast(2 * i + 1), @intCast(2 * (base + (i - 1) * k + j2 - 1) + 1), @intCast(2 * (base + i * k + j2)) };
                    const m2 = [_]u32{ @intCast(2 * (base + (i - 1) * k + j2) + 1), @intCast(2 * (base + i * k + j2)) };
                    db.add_clause(cid, &m1); cid += 1;
                    db.add_clause(cid, &m2); cid += 1;
                }
                const tl = [_]u32{ @intCast(2 * i + 1), @intCast(2 * (base + (i - 1) * k + k - 1) + 1) };
                db.add_clause(cid, &tl); cid += 1;
            }
            const last = [_]u32{ @intCast(2 * (n - 1) + 1), @intCast(2 * (base + (n - 2) * k + k - 1) + 1) };
            db.add_clause(cid, &last); cid += 1;
        }
    }
    return cid - 1;
}

// Minimal JSON tokenizer helpers
const Parser = struct {
    buf: [*]const u8,
    len: usize,
    pos: usize,

    fn skip_ws(self: *Parser) void {
        while (self.pos < self.len) {
            const c = self.buf[self.pos];
            if (c == ' ' or c == '\n' or c == '\r' or c == '\t' or c == ',' or c == ':') {
                self.pos += 1;
            } else break;
        }
    }
    fn parse_uint(self: *Parser) usize {
        self.skip_ws();
        var v: usize = 0;
        while (self.pos < self.len and self.buf[self.pos] >= '0' and self.buf[self.pos] <= '9') {
            v = v * 10 + @as(usize, self.buf[self.pos] - '0');
            self.pos += 1;
        }
        return v;
    }
    fn find_substr(self: *Parser, pat: []const u8) bool {
        while (self.pos + pat.len <= self.len) : (self.pos += 1) {
            var ok = true;
            for (pat, 0..) |ch, i| {
                if (self.buf[self.pos + i] != ch) { ok = false; break; }
            }
            if (ok) { self.pos += pat.len; return true; }
        }
        return false;
    }
};

fn replay_lrat_steps(db: *LRATDB, buf: [*]const u8, len: usize, start_pos: usize) bool {
    var p = Parser{ .buf = buf, .len = len, .pos = start_pos };
    var lits_buf: [2048]u32 = undefined;
    var hints_buf: [8192]usize = undefined;
    var derived_empty = false;

    p.skip_ws();
    if (p.pos >= p.len or p.buf[p.pos] != '[') return false;
    p.pos += 1; // outer '['

    while (p.pos < p.len) {
        p.skip_ws();
        if (p.buf[p.pos] == ']') break;
        if (p.buf[p.pos] != '[') return false;
        p.pos += 1; // step '['
        p.skip_ws();
        if (p.buf[p.pos] != '"') return false;
        const kind = p.buf[p.pos + 1];
        p.pos += 3; // '"a"' or '"d"'
        if (kind == 'd') {
            p.skip_ws();
            if (p.buf[p.pos] != '[') return false;
            p.pos += 1;
            while (p.pos < p.len) {
                p.skip_ws();
                if (p.buf[p.pos] == ']') { p.pos += 1; break; }
                const did = p.parse_uint();
                db.del_clause(did);
            }
        } else if (kind == 'a') {
            const cid = p.parse_uint();
            p.skip_ws();
            if (p.buf[p.pos] != '[') return false;
            p.pos += 1;
            var nl: usize = 0;
            while (p.pos < p.len) {
                p.skip_ws();
                if (p.buf[p.pos] == ']') { p.pos += 1; break; }
                lits_buf[nl] = @intCast(p.parse_uint());
                nl += 1;
            }
            p.skip_ws();
            if (p.buf[p.pos] != '[') return false;
            p.pos += 1;
            var nh: usize = 0;
            while (p.pos < p.len) {
                p.skip_ws();
                if (p.buf[p.pos] == ']') { p.pos += 1; break; }
                hints_buf[nh] = p.parse_uint();
                nh += 1;
            }
            if (!db.check_rup(lits_buf[0..nl], hints_buf[0..nh])) return false;
            db.add_clause(cid, lits_buf[0..nl]);
            if (nl == 0) derived_empty = true;
        } else return false;
        p.skip_ws();
        if (p.buf[p.pos] != ']') return false;
        p.pos += 1;
    }
    return derived_empty;
}

pub fn main() u8 {
    _ = printf("=== ZIG 0.17.0 INDEPENDENT 4-AP SATURATION s_4(N) VERIFIER ===\n");
    // 1. Verify all 46 witnesses in lab/saturation_k4/s4_exact.json
    var wlen: usize = 0;
    const wbuf = read_all_file("lab/saturation_k4/s4_exact.json", &wlen) orelse {
        _ = printf("ERROR: cannot open lab/saturation_k4/s4_exact.json\n");
        return 2;
    };
    defer free(wbuf);

    var wp = Parser{ .buf = wbuf, .len = wlen, .pos = 0 };
    var w_ok: usize = 0;
    var mask33: u64 = 0;
    while (wp.find_substr("\"N\"")) {
        const n = wp.parse_uint();
        if (!wp.find_substr("\"s4\"")) return 3;
        const s4 = wp.parse_uint();
        if (!wp.find_substr("\"witness\"")) return 3;
        wp.skip_ws();
        if (wp.buf[wp.pos] != '[') return 3;
        wp.pos += 1;
        var mask: u64 = 0;
        var cnt: usize = 0;
        while (wp.pos < wp.len) {
            wp.skip_ws();
            if (wp.buf[wp.pos] == ']') { wp.pos += 1; break; }
            const x = wp.parse_uint();
            if (x >= n) { _ = printf("FAIL: witness elem %zu >= N=%zu\n", x, n); return 4; }
            mask |= (@as(u64, 1) << @intCast(x));
            cnt += 1;
        }
        if (cnt != s4 or @popCount(mask) != s4) {
            _ = printf("FAIL: card mismatch at N=%zu\n", n);
            return 5;
        }
        if (!verify_maximal_4ap(n, mask)) {
            _ = printf("FAIL: witness at N=%zu is NOT maximal 4-AP-free!\n", n);
            return 6;
        }
        if (n == 33) mask33 = mask;
        w_ok += 1;
    }
    _ = printf("  [1/4] Maximal 4-AP-free witnesses N=1..46: %zu/46 PASS\n", w_ok);
    if (w_ok != 46) return 7;

    // Check palindromic symmetry of N=33 witness AND negative tamper (dropping element 5!)
    var pal_ok = true;
    var xi: usize = 0;
    while (xi < 33) : (xi += 1) {
        if (((mask33 >> @intCast(xi)) & 1) != ((mask33 >> @intCast(32 - xi)) & 1)) pal_ok = false;
    }
    const tamper_nonmax = !verify_maximal_4ap(33, mask33 ^ (@as(u64, 1) << 5));
    _ = printf("  [2/4] N=33 palindrome check: %s | Tamper non-maximal rejected: %s\n",
        if (pal_ok) @as([*:0]const u8, "PASS") else @as([*:0]const u8, "FAIL"),
        if (tamper_nonmax) @as([*:0]const u8, "PASS") else @as([*:0]const u8, "FAIL"));
    if (!pal_ok or !tamper_nonmax) return 8;

    // 2. Verify ALL 30 native CaDiCaL LRAT UNSAT proofs (N = 4..33) in s4_lrat_certs.json!
    var llen: usize = 0;
    const lbuf = read_all_file("lab/saturation_k4/s4_lrat_certs.json", &llen) orelse {
        _ = printf("ERROR: cannot open lab/saturation_k4/s4_lrat_certs.json\n");
        return 9;
    };
    defer free(lbuf);

    var lp = Parser{ .buf = lbuf, .len = llen, .pos = 0 };
    var lrat_ok: usize = 0;
    var pos_n22_steps: usize = 0;
    while (lp.find_substr("\"N\"")) {
        const n = lp.parse_uint();
        if (!lp.find_substr("\"s4\"")) return 10;
        const s4 = lp.parse_uint();
        if (!lp.find_substr("\"num_vars\"")) return 10;
        const nv = lp.parse_uint();
        if (!lp.find_substr("\"steps\"")) return 10;
        if (n == 22) pos_n22_steps = lp.pos;

        var db = LRATDB.init(nv + 16);
        _ = load_s4_cnf(&db, n, s4 - 1);
        const ok = replay_lrat_steps(&db, lbuf, llen, lp.pos);
        db.deinit();
        if (!ok) {
            _ = printf("FAIL: LRAT replay failed at N=%zu (s4=%zu)\n", n, s4);
            return 11;
        }
        lrat_ok += 1;
    }
    _ = printf("  [3/4] Native CaDiCaL LRAT proofs N=4..33: %zu/30 PASS\n", lrat_ok);
    if (lrat_ok != 30) return 12;

    // 3. Negative tamper control: replay N=22 LRAT proof on N=23 CNF (MUST FAIL!)
    var db_t = LRATDB.init(600);
    _ = load_s4_cnf(&db_t, 23, 8);
    const tamper_ok = !replay_lrat_steps(&db_t, lbuf, llen, pos_n22_steps);
    db_t.deinit();
    _ = printf("  [4/4] Negative tamper control (N=22 LRAT on N=23 CNF): %s\n",
        if (tamper_ok) @as([*:0]const u8, "REJECTED (PASS)") else @as([*:0]const u8, "FAIL"));
    if (!tamper_ok) return 13;

    _ = printf("OVERALL ZIG s_4 VERIFICATION: ALL 46 WITNESSES + ALL 30 LRAT PROOFS + 2 TAMPERS PASSED!\n");
    return 0;
}
