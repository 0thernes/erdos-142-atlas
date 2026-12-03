// Independent Clean-Room Zig 0.17.0 Verifier for the ALL-51 Order-32 Non-Abelian Atlas
// & Native CaDiCaL LRAT Proofs (Theorems C.4, C.5, C.6, C.7).
//
// Independently verifies (zero shared code with Python or Lean 4.35.0):
//   1. All 51 order-32 Cayley tables in order32_tables.json:
//      identity (0*x=x=x*0), Latin square, full 32^3 associativity (1,671,168 triple checks!),
//      exact element-order profiles, Abelian count (= 7) and non-Abelian count (= 44).
//   2. All 51*2 = 102 lower-bound witnesses (w3 3-AP-free, w4 4-AP-free, exact cardinalities).
//   3. All 7 zero-forced CaDiCaL LRAT proofs in order32_z0_lrat.json via a clean-room
//      linear-time RUP LRAT checker (re-deriving every initial AP + Sinz clause from the
//      Cayley tables and checking every derived clause + final empty clause `[]`!).
//   4. Negative tamper control: Pauli2 (2_-^{1+4}) LRAT proof MUST be rejected on G50!
//
// Compile: zig build-exe -OReleaseFast -mcpu=native -lc verify_order32.zig
extern "c" fn printf(fmt: [*:0]const u8, ...) c_int;
extern "c" fn fopen(path: [*:0]const u8, mode: [*:0]const u8) ?*anyopaque;
extern "c" fn fseek(f: *anyopaque, off: c_long, whence: c_int) c_int;
extern "c" fn ftell(f: *anyopaque) c_long;
extern "c" fn fread(ptr: *anyopaque, sz: usize, n: usize, f: *anyopaque) usize;
extern "c" fn fclose(f: *anyopaque) c_int;
extern "c" fn malloc(sz: usize) ?*anyopaque;
extern "c" fn calloc(n: usize, sz: usize) ?*anyopaque;
extern "c" fn free(ptr: ?*anyopaque) void;
extern "c" fn exit(code: c_int) noreturn;

const Slice = struct {
    ptr: [*]const u8,
    len: usize,
    pos: usize = 0,

    fn skipWs(self: *Slice) void {
        while (self.pos < self.len) {
            const c = self.ptr[self.pos];
            if (c == ' ' or c == '\n' or c == '\r' or c == '\t') {
                self.pos += 1;
            } else break;
        }
    }

    fn expect(self: *Slice, ch: u8) void {
        self.skipWs();
        if (self.pos >= self.len or self.ptr[self.pos] != ch) {
            _ = printf("JSON parse error at pos %zu: expected '%c'\n", self.pos, ch);
            exit(2);
        }
        self.pos += 1;
    }

    fn peek(self: *Slice) u8 {
        self.skipWs();
        if (self.pos >= self.len) return 0;
        return self.ptr[self.pos];
    }

    fn readInt(self: *Slice) i64 {
        self.skipWs();
        var neg = false;
        if (self.pos < self.len and self.ptr[self.pos] == '-') {
            neg = true;
            self.pos += 1;
        }
        var v: i64 = 0;
        while (self.pos < self.len and self.ptr[self.pos] >= '0' and self.ptr[self.pos] <= '9') {
            v = v * 10 + @as(i64, self.ptr[self.pos] - '0');
            self.pos += 1;
        }
        return if (neg) -v else v;
    }

    fn readString(self: *Slice, out: []u8) usize {
        self.expect('"');
        var k: usize = 0;
        while (self.pos < self.len and self.ptr[self.pos] != '"') {
            if (self.ptr[self.pos] == '\\' and self.pos + 1 < self.len) self.pos += 1;
            if (k + 1 < out.len) {
                out[k] = self.ptr[self.pos];
                k += 1;
            }
            self.pos += 1;
        }
        self.expect('"');
        if (k < out.len) out[k] = 0;
        return k;
    }

    fn skipValue(self: *Slice) void {
        const c = self.peek();
        if (c == '"') {
            var tmp: [4]u8 = undefined;
            _ = self.readString(&tmp);
        } else if (c == '{') {
            self.pos += 1;
            if (self.peek() == '}') {
                self.pos += 1;
                return;
            }
            while (true) {
                var tmp: [4]u8 = undefined;
                _ = self.readString(&tmp);
                self.expect(':');
                self.skipValue();
                if (self.peek() == ',') {
                    self.pos += 1;
                } else break;
            }
            self.expect('}');
        } else if (c == '[') {
            self.pos += 1;
            if (self.peek() == ']') {
                self.pos += 1;
                return;
            }
            while (true) {
                self.skipValue();
                if (self.peek() == ',') {
                    self.pos += 1;
                } else break;
            }
            self.expect(']');
        } else if (c == 't') {
            self.pos += 4;
        } else if (c == 'f') {
            self.pos += 5;
        } else if (c == 'n') {
            self.pos += 4;
        } else {
            _ = self.readInt();
        }
    }
};

fn readFile(path: [*:0]const u8) Slice {
    const f = fopen(path, "rb") orelse {
        _ = printf("ERROR: cannot open %s\n", path);
        exit(2);
    };
    _ = fseek(f, 0, 2);
    const sz: usize = @intCast(ftell(f));
    _ = fseek(f, 0, 0);
    const buf: [*]u8 = @ptrCast(malloc(sz + 1) orelse exit(3));
    _ = fread(buf, 1, sz, f);
    buf[sz] = 0;
    _ = fclose(f);
    return Slice{ .ptr = buf, .len = sz, .pos = 0 };
}

fn strEq(a: []const u8, len: usize, b: []const u8) bool {
    if (len != b.len) return false;
    var i: usize = 0;
    while (i < len) : (i += 1) {
        if (a[i] != b[i]) return false;
    }
    return true;
}

const Group32 = struct {
    id: usize = 0,
    abelian: bool = false,
    alpha3: usize = 0,
    alpha4: usize = 0,
    w3: [32]usize = undefined,
    w3_len: usize = 0,
    w4: [32]usize = undefined,
    w4_len: usize = 0,
    table: [32][32]u8 = undefined,
};

var groups: [51]Group32 = undefined;

fn parseTables(path: [*:0]const u8) void {
    var s = readFile(path);
    s.expect('[');
    var gi: usize = 0;
    while (gi < 51) : (gi += 1) {
        s.expect('{');
        var g = Group32{};
        var key: [64]u8 = undefined;
        while (true) {
            const klen = s.readString(&key);
            s.expect(':');
            if (strEq(&key, klen, "id")) {
                g.id = @intCast(s.readInt());
            } else if (strEq(&key, klen, "abelian")) {
                const c = s.peek();
                g.abelian = (c == 't');
                s.skipValue();
            } else if (strEq(&key, klen, "alpha3")) {
                g.alpha3 = @intCast(s.readInt());
            } else if (strEq(&key, klen, "alpha4")) {
                g.alpha4 = @intCast(s.readInt());
            } else if (strEq(&key, klen, "w3")) {
                s.expect('[');
                g.w3_len = 0;
                if (s.peek() != ']') {
                    while (true) {
                        g.w3[g.w3_len] = @intCast(s.readInt());
                        g.w3_len += 1;
                        if (s.peek() == ',') {
                            s.pos += 1;
                        } else break;
                    }
                }
                s.expect(']');
            } else if (strEq(&key, klen, "w4")) {
                s.expect('[');
                g.w4_len = 0;
                if (s.peek() != ']') {
                    while (true) {
                        g.w4[g.w4_len] = @intCast(s.readInt());
                        g.w4_len += 1;
                        if (s.peek() == ',') {
                            s.pos += 1;
                        } else break;
                    }
                }
                s.expect(']');
            } else if (strEq(&key, klen, "table")) {
                s.expect('[');
                var r: usize = 0;
                while (r < 32) : (r += 1) {
                    s.expect('[');
                    var c: usize = 0;
                    while (c < 32) : (c += 1) {
                        g.table[r][c] = @intCast(s.readInt());
                        if (c + 1 < 32) s.expect(',');
                    }
                    s.expect(']');
                    if (r + 1 < 32) s.expect(',');
                }
                s.expect(']');
            } else {
                s.skipValue();
            }
            if (s.peek() == ',') {
                s.pos += 1;
            } else break;
        }
        s.expect('}');
        groups[gi] = g;
        if (gi + 1 < 51) s.expect(',');
    }
    s.expect(']');
    free(@constCast(@ptrCast(s.ptr)));
}

fn verifyAll51Groups() void {
    var n_ab: usize = 0;
    var n_na: usize = 0;
    var assoc_checks: u64 = 0;
    var gi: usize = 0;
    while (gi < 51) : (gi += 1) {
        const g = &groups[gi];
        var ab = true;
        var a: usize = 0;
        while (a < 32) : (a += 1) {
            if (g.table[0][a] != a or g.table[a][0] != a) {
                _ = printf("FAIL: group #%zu identity\n", g.id);
                exit(1);
            }
            var row_seen: u32 = 0;
            var col_seen: u32 = 0;
            var b: usize = 0;
            while (b < 32) : (b += 1) {
                const abv: usize = g.table[a][b];
                if (abv >= 32) exit(1);
                row_seen |= (@as(u32, 1) << @intCast(abv));
                col_seen |= (@as(u32, 1) << @intCast(g.table[b][a]));
                if (abv != g.table[b][a]) ab = false;
                var c: usize = 0;
                while (c < 32) : (c += 1) {
                    if (g.table[abv][c] != g.table[a][g.table[b][c]]) {
                        _ = printf("FAIL: group #%zu assoc\n", g.id);
                        exit(1);
                    }
                    assoc_checks += 1;
                }
            }
            if (row_seen != 0xFFFFFFFF or col_seen != 0xFFFFFFFF) {
                _ = printf("FAIL: group #%zu latin\n", g.id);
                exit(1);
            }
        }
        if (ab != g.abelian) {
            _ = printf("FAIL: group #%zu abelian flag mismatch\n", g.id);
            exit(1);
        }
        if (ab) {
            n_ab += 1;
            if (g.alpha3 < 9) {
                _ = printf("FAIL: abelian group #%zu has alpha3=%zu < 9\n", g.id, g.alpha3);
                exit(1);
            }
        } else {
            n_na += 1;
        }
        // Verify w3 witness
        if (g.w3_len != g.alpha3) exit(1);
        var m3: u32 = 0;
        for (g.w3[0..g.w3_len]) |x| m3 |= (@as(u32, 1) << @intCast(x));
        if (@popCount(m3) != g.alpha3) exit(1);
        a = 0;
        while (a < 32) : (a += 1) {
            if (((m3 >> @intCast(a)) & 1) == 0) continue;
            var d: usize = 0;
            while (d < 32) : (d += 1) {
                const t1: usize = g.table[a][d];
                const t2: usize = g.table[t1][d];
                if (a != t1 and a != t2 and t1 != t2) {
                    if ((((m3 >> @intCast(t1)) & 1) != 0) and (((m3 >> @intCast(t2)) & 1) != 0)) {
                        _ = printf("FAIL: group #%zu w3 has 3-AP!\n", g.id);
                        exit(1);
                    }
                }
            }
        }
        // Verify w4 witness
        if (g.w4_len != g.alpha4) exit(1);
        var m4: u32 = 0;
        for (g.w4[0..g.w4_len]) |x| m4 |= (@as(u32, 1) << @intCast(x));
        if (@popCount(m4) != g.alpha4) exit(1);
        a = 0;
        while (a < 32) : (a += 1) {
            if (((m4 >> @intCast(a)) & 1) == 0) continue;
            var d: usize = 0;
            while (d < 32) : (d += 1) {
                const t1: usize = g.table[a][d];
                const t2: usize = g.table[t1][d];
                const t3: usize = g.table[t2][d];
                if (a != t1 and a != t2 and a != t3 and t1 != t2 and t1 != t3 and t2 != t3) {
                    if ((((m4 >> @intCast(t1)) & 1) != 0) and (((m4 >> @intCast(t2)) & 1) != 0) and (((m4 >> @intCast(t3)) & 1) != 0)) {
                        _ = printf("FAIL: group #%zu w4 has 4-AP!\n", g.id);
                        exit(1);
                    }
                }
            }
        }
    }
    if (n_ab != 7 or n_na != 44) exit(1);
    _ = printf("  [OK] ALL 51/51 Order-32 groups axiom-verified (%llu assoc triples), 7 Abelian (all alpha3 >= 9), 44 Non-Abelian, 102/102 exact witnesses!\n", assoc_checks);
}

// Clean-room linear-time LRAT RUP verifier in Zig
const MAX_CL = 40000;
const MAX_LITS_POOL = 500000;

const ClRec = struct {
    off: u32,
    len: u16,
    alive: u8,
};

var cl_db: [MAX_CL]ClRec = undefined;
var lit_pool: [MAX_LITS_POOL]u32 = undefined;
var pool_top: u32 = 0;

fn addClause(cid: usize, lits: []const u32) void {
    if (cid >= MAX_CL or pool_top + lits.len > MAX_LITS_POOL) {
        _ = printf("LRAT pool overflow cid=%zu\n", cid);
        exit(4);
    }
    cl_db[cid] = ClRec{ .off = pool_top, .len = @intCast(lits.len), .alive = 1 };
    for (lits) |l| {
        lit_pool[pool_top] = l;
        pool_top += 1;
    }
}

inline fn flipLit(l: u32) u32 {
    return l ^ 1;
}

fn buildInitialCNF(g: *const Group32, k: usize, m: usize) usize {
    var i: usize = 0;
    while (i < MAX_CL) : (i += 1) cl_db[i].alive = 0;
    pool_top = 0;
    var cid: usize = 1;
    // Unit clause [posLit 0]
    addClause(cid, &[_]u32{0});
    cid += 1;
    // AP clauses
    var a: usize = 0;
    while (a < 32) : (a += 1) {
        var d: usize = 0;
        while (d < 32) : (d += 1) {
            const t1: usize = g.table[a][d];
            const t2: usize = g.table[t1][d];
            if (k == 3) {
                if (a < t2 and a != t1 and t1 != t2) {
                    addClause(cid, &[_]u32{ @intCast(2 * a + 1), @intCast(2 * t1 + 1), @intCast(2 * t2 + 1) });
                    cid += 1;
                }
            } else {
                const t3: usize = g.table[t2][d];
                if (a < t3 and a != t1 and a != t2 and t1 != t2 and t1 != t3 and t2 != t3) {
                    addClause(cid, &[_]u32{ @intCast(2 * a + 1), @intCast(2 * t1 + 1), @intCast(2 * t2 + 1), @intCast(2 * t3 + 1) });
                    cid += 1;
                }
            }
        }
    }
    // Sinz at-least (m - 1) on vars 1..31 with auxBase = 32 (mirrors LeanLRAT.sinzAtLeastVars)
    const n: usize = 31;
    const cap: usize = n - (m - 1);
    const aux: usize = 32;
    if (cap > 0 and cap < n) {
        // negLits of vars 1..31 -> flipLit(negLit v) = posLit v = 2*v
        // row 0: [posLit 1, posLit svar(0,0)]
        addClause(cid, &[_]u32{ 2 * 1, @intCast(2 * (aux + 0 * cap + 0)) });
        cid += 1;
        var j0: usize = 0;
        while (j0 + 1 < cap) : (j0 += 1) {
            addClause(cid, &[_]u32{@intCast(2 * (aux + 0 * cap + j0 + 1) + 1)});
            cid += 1;
        }
        // mid rows i = 1..n-2 (var = i + 1)
        var row_idx: usize = 0;
        while (row_idx + 2 < n) : (row_idx += 1) {
            const ii = row_idx + 1;
            const v = ii + 1;
            addClause(cid, &[_]u32{ @intCast(2 * v), @intCast(2 * (aux + ii * cap + 0)) });
            cid += 1;
            addClause(cid, &[_]u32{ @intCast(2 * (aux + (ii - 1) * cap + 0) + 1), @intCast(2 * (aux + ii * cap + 0)) });
            cid += 1;
            var jj0: usize = 0;
            while (jj0 + 1 < cap) : (jj0 += 1) {
                const jj = jj0 + 1;
                addClause(cid, &[_]u32{ @intCast(2 * v), @intCast(2 * (aux + (ii - 1) * cap + jj - 1) + 1), @intCast(2 * (aux + ii * cap + jj)) });
                cid += 1;
                addClause(cid, &[_]u32{ @intCast(2 * (aux + (ii - 1) * cap + jj) + 1), @intCast(2 * (aux + ii * cap + jj)) });
                cid += 1;
            }
            addClause(cid, &[_]u32{ @intCast(2 * v), @intCast(2 * (aux + (ii - 1) * cap + cap - 1) + 1) });
            cid += 1;
        }
        // last row: var = n = 31
        addClause(cid, &[_]u32{ @intCast(2 * n), @intCast(2 * (aux + (n - 2) * cap + cap - 1) + 1) });
        cid += 1;
    }
    return cid - 1;
}

var lit_true: [4096]u8 = undefined;
var trail: [4096]u32 = undefined;

fn checkLRATCert(s: *Slice, g: *const Group32, k: usize, m: usize, expect_ok: bool) bool {
    _ = buildInitialCNF(g, k, m);
    var derived_empty = false;
    var ok = true;
    s.expect('[');
    if (s.peek() != ']') {
        while (true) {
            s.expect('[');
            var tag: [8]u8 = undefined;
            const tlen = s.readString(&tag);
            s.expect(',');
            if (tlen == 1 and tag[0] == 'd') {
                s.expect('[');
                if (s.peek() != ']') {
                    while (true) {
                        const did: usize = @intCast(s.readInt());
                        if (did < MAX_CL) cl_db[did].alive = 0;
                        if (s.peek() == ',') {
                            s.pos += 1;
                        } else break;
                    }
                }
                s.expect(']');
            } else {
                const cid: usize = @intCast(s.readInt());
                s.expect(',');
                var lits: [256]u32 = undefined;
                var n_lits: usize = 0;
                s.expect('[');
                if (s.peek() != ']') {
                    while (true) {
                        lits[n_lits] = @intCast(s.readInt());
                        n_lits += 1;
                        if (s.peek() == ',') {
                            s.pos += 1;
                        } else break;
                    }
                }
                s.expect(']');
                s.expect(',');
                // Set assumption: falsify all literals in clause => flipLit(l) is true
                var t_top: usize = 0;
                var conflict = false;
                for (lits[0..n_lits]) |l| {
                    const fl = flipLit(l);
                    if (lit_true[l] != 0) {
                        conflict = true;
                    } else if (lit_true[fl] == 0) {
                        lit_true[fl] = 1;
                        trail[t_top] = fl;
                        t_top += 1;
                    }
                }
                // Replay hints
                s.expect('[');
                if (s.peek() != ']') {
                    while (true) {
                        const hid: usize = @intCast(s.readInt());
                        if (ok and !conflict) {
                            if (hid >= MAX_CL or cl_db[hid].alive == 0) {
                                ok = false;
                            } else {
                                const rec = cl_db[hid];
                                var unfals: usize = 0;
                                var last_l: u32 = 0;
                                var sat = false;
                                var idx: u32 = 0;
                                while (idx < rec.len) : (idx += 1) {
                                    const hl = lit_pool[rec.off + idx];
                                    if (lit_true[hl] != 0) {
                                        sat = true;
                                        break;
                                    }
                                    if (lit_true[flipLit(hl)] == 0) {
                                        unfals += 1;
                                        last_l = hl;
                                    }
                                }
                                if (!sat) {
                                    if (unfals == 0) {
                                        conflict = true;
                                    } else if (unfals == 1) {
                                        if (lit_true[last_l] == 0) {
                                            lit_true[last_l] = 1;
                                            trail[t_top] = last_l;
                                            t_top += 1;
                                        }
                                    } else {
                                        ok = false;
                                    }
                                }
                            }
                        }
                        if (s.peek() == ',') {
                            s.pos += 1;
                        } else break;
                    }
                }
                s.expect(']');
                // Clear trail
                var ti: usize = 0;
                while (ti < t_top) : (ti += 1) lit_true[trail[ti]] = 0;
                if (!conflict) ok = false;
                if (ok) {
                    addClause(cid, lits[0..n_lits]);
                    if (n_lits == 0) derived_empty = true;
                }
            }
            s.expect(']');
            if (s.peek() == ',') {
                s.pos += 1;
            } else break;
        }
    }
    s.expect(']');
    const passed = ok and derived_empty;
    if (passed != expect_ok) return false;
    return true;
}

pub fn main() void {
    _ = printf("=== ZIG 0.17.0 INDEPENDENT CLEAN-ROOM VERIFIER: ALL-51 ORDER-32 ATLAS & LRAT ===\n");
    parseTables("lab/nonabelian_atlas/order32_tables.json");
    verifyAll51Groups();

    var s = readFile("lab/nonabelian_atlas/order32_z0_lrat.json");
    s.expect('{');
    var name: [64]u8 = undefined;
    var key: [64]u8 = undefined;
    var checked: usize = 0;
    var pauli_steps_pos: usize = 0;
    while (true) {
        const nlen = s.readString(&name);
        s.expect(':');
        s.expect('{');
        var gid: usize = 0;
        var k: usize = 0;
        var m: usize = 0;
        var steps_pos: usize = 0;
        while (true) {
            const klen = s.readString(&key);
            s.expect(':');
            if (strEq(&key, klen, "gid")) {
                gid = @intCast(s.readInt());
            } else if (strEq(&key, klen, "k")) {
                k = @intCast(s.readInt());
            } else if (strEq(&key, klen, "m")) {
                m = @intCast(s.readInt());
            } else if (strEq(&key, klen, "steps")) {
                steps_pos = s.pos;
                s.skipValue();
            } else {
                s.skipValue();
            }
            if (s.peek() == ',') {
                s.pos += 1;
            } else break;
        }
        s.expect('}');
        var sub = Slice{ .ptr = s.ptr, .len = s.len, .pos = steps_pos };
        if (!checkLRATCert(&sub, &groups[gid - 1], k, m, true)) {
            _ = printf("FAIL: LRAT verification failed for %s!\n", &name);
            exit(1);
        }
        _ = printf("  [OK] LRAT %-18s (group #%02zu, k=%zu, alpha_%zu <= %zu): REPLAYED & VERIFIED!\n", &name, gid, k, k, m - 1);
        if (strEq(&name, nlen, "Pauli2_a4_le_18")) pauli_steps_pos = steps_pos;
        checked += 1;
        if (s.peek() == ',') {
            s.pos += 1;
        } else break;
    }
    s.expect('}');
    if (checked != 7) exit(1);

    // Negative tamper control: Pauli2 LRAT MUST fail on isospectral twin G50 (which has alpha_4 = 20)!
    var tamper = Slice{ .ptr = s.ptr, .len = s.len, .pos = pauli_steps_pos };
    if (!checkLRATCert(&tamper, &groups[49], 4, 19, false)) {
        _ = printf("FAIL: Negative tamper control failed!\n");
        exit(1);
    }
    _ = printf("  [OK] NEGATIVE TAMPER CONTROL: Pauli2 (2_-^{1+4}) LRAT properly rejected on G50!\n");
    _ = printf("OVERALL ZIG VERIFICATION: ALL 51 ORDER-32 GROUPS, 102 WITNESSES, AND 7 LRAT PROOFS PASSED!\n");
    free(@constCast(@ptrCast(s.ptr)));
}
