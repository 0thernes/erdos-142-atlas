// SPDX-License-Identifier: Apache-2.0
// Fast standalone zero-dependency LRAT (RUP + RAT) UNSAT proof verifier.
// Parses DIMACS CNF and ASCII LRAT with raw pointer scanning (zero istringstream overhead).
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

struct Clause {
    std::vector<int> lits;
    bool active = false;
};

static inline void skip_ws(const char*& p, const char* end) {
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) ++p;
}

static void malformed(const char* why) {
    std::cerr << "malformed input: " << why << '\n';
    std::exit(1);
}

static void line_end(const char*& p, const char* end) {
    while (p < end && (*p == ' ' || *p == '\t')) ++p;
    if (p < end && *p != '\n' && *p != '\r') malformed("unexpected trailing data");
}

static inline bool read_ll(const char*& p, const char* end, long long& out) {
    while (p < end && (*p == ' ' || *p == '\t')) ++p;
    if (p >= end || *p == '\n' || *p == '\r') return false;
    bool neg = false;
    if (*p == '-') {
        neg = true;
        ++p;
    } else if (*p == '+') {
        ++p;
    }
    if (p >= end || *p < '0' || *p > '9') malformed("expected integer");
    long long v = 0;
    while (p < end && *p >= '0' && *p <= '9') {
        int digit = *p - '0';
        if (v > (INT_MAX - 1 - digit) / 10) malformed("integer out of range");
        v = v * 10 + digit;
        ++p;
    }
    if (p < end && *p != ' ' && *p != '\t' && *p != '\r' && *p != '\n')
        malformed("missing token separator");
    out = neg ? -v : v;
    return true;
}

static std::string slurp(const char* path) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) return {};
    auto sz = ifs.tellg();
    if (sz < 0) return {};
    std::string buf(static_cast<size_t>(sz), '\0');
    ifs.seekg(0);
    if (sz > 0 && !ifs.read(&buf[0], sz)) return {};
    return buf;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: lrat_check <cnf> <lrat>\n";
        return 2;
    }
    std::string cnf_buf = slurp(argv[1]);
    if (cnf_buf.empty()) {
        std::cerr << "cannot open or empty cnf\n";
        return 2;
    }
    int nvars = 0, nclauses = 0;
    bool header = false;
    std::vector<Clause> db(1);
    const char* p = cnf_buf.data();
    const char* end = p + cnf_buf.size();
    std::vector<int> cur;
    while (p < end) {
        skip_ws(p, end);
        if (p >= end) break;
        if (*p == 'c' || *p == 'p') {
            if (*p == 'p') {
                if (header) malformed("duplicate DIMACS header");
                ++p;
                if (p == end || (*p != ' ' && *p != '\t')) malformed("DIMACS header");
                while (p < end && (*p == ' ' || *p == '\t')) ++p;
                if (end - p < 4 || std::string(p, 3) != "cnf" || (p[3] != ' ' && p[3] != '\t'))
                    malformed("expected p cnf");
                p += 3;
                long long nv = 0, nc = 0;
                if (!read_ll(p, end, nv) || !read_ll(p, end, nc) || nv < 0 || nc < 0)
                    malformed("DIMACS dimensions");
                line_end(p, end);
                nvars = static_cast<int>(nv);
                nclauses = static_cast<int>(nc);
                header = true;
            }
            while (p < end && *p != '\n') ++p;
            continue;
        }
        if (!header) malformed("missing DIMACS header");
        long long lit = 0;
        while (read_ll(p, end, lit)) {
            if (lit == 0) {
                db.push_back({cur, true});
                cur.clear();
            } else {
                int al = static_cast<int>(lit < 0 ? -lit : lit);
                if (al > nvars) malformed("literal exceeds DIMACS variable count");
                cur.push_back(static_cast<int>(lit));
            }
        }
        if (p < end && (*p == '\n' || *p == '\r')) ++p;
    }
    int loaded_orig = static_cast<int>(db.size()) - 1;
    if (!header || !cur.empty() || loaded_orig != nclauses) malformed("DIMACS clause count or terminator");
    long long last_id = loaded_orig;

    std::string lrat_buf = slurp(argv[2]);
    if (lrat_buf.empty()) {
        std::cerr << "cannot open or empty lrat\n";
        return 2;
    }

    std::vector<int8_t> assign(nvars + 1, 0);
    std::vector<int> trail;
    trail.reserve(static_cast<size_t>(nvars) + 64);
    auto lit_val = [&](int lit) -> int8_t {
        int v = lit < 0 ? -lit : lit;
        if (v > nvars) return 0;
        return lit > 0 ? assign[v] : static_cast<int8_t>(-assign[v]);
    };
    auto set_lit = [&](int lit) {
        int v = lit < 0 ? -lit : lit;
        if (v > nvars) {
            nvars = v;
            assign.resize(nvars + 1, 0);
        }
        assign[v] = (lit > 0 ? 1 : -1);
        trail.push_back(v);
    };
    auto backtrack = [&](size_t mark) {
        while (trail.size() > mark) {
            assign[trail.back()] = 0;
            trail.pop_back();
        }
    };

    bool proved_empty = false;
    uint64_t rup_cnt = 0, rat_cnt = 0, del_cnt = 0;
    const char* lp = lrat_buf.data();
    const char* lend = lp + lrat_buf.size();
    std::vector<int> cl;
    std::vector<long long> hints;
    cl.reserve(64);
    hints.reserve(64);

    while (lp < lend) {
        skip_ws(lp, lend);
        if (lp >= lend) break;
        if (*lp == 'c') {
            while (lp < lend && *lp != '\n') ++lp;
            continue;
        }
        long long id = 0;
        if (!read_ll(lp, lend, id) || id <= 0) {
            std::cerr << "malformed line id\n";
            return 1;
        }
        while (lp < lend && (*lp == ' ' || *lp == '\t')) ++lp;
        if (lp >= lend || *lp == '\n' || *lp == '\r') {
            std::cerr << "malformed line id=" << id << "\n";
            return 1;
        }
        if (*lp == 'd') {
            ++lp;
            if (lp == lend || (*lp != ' ' && *lp != '\t')) malformed("deletion separator");
            long long did = 0;
            for (;;) {
                if (!read_ll(lp, lend, did)) malformed("missing deletion terminator");
                if (!did) break;
                if (did <= 0 || static_cast<size_t>(did) >= db.size() || !db[did].active) {
                    std::cerr << "invalid delete id=" << did << "\n";
                    return 1;
                }
                db[did].active = false;
                db[did].lits.clear();
                ++del_cnt;
            }
            line_end(lp, lend);
            continue;
        }
        if (proved_empty || id <= last_id) malformed("out-of-order or post-refutation addition");
        last_id = id;
        cl.clear();
        long long lit = 0;
        for (;;) {
            if (!read_ll(lp, lend, lit)) malformed("missing clause terminator");
            if (!lit) break;
            cl.push_back(static_cast<int>(lit));
        }
        hints.clear();
        long long h = 0;
        for (;;) {
            if (!read_ll(lp, lend, h)) malformed("missing hint terminator");
            if (!h) break;
            hints.push_back(h);
        }
        line_end(lp, lend);

        size_t base_mark = trail.size();
        bool taut = false;
        for (int l : cl) {
            int8_t v = lit_val(-l);
            if (v == -1) {
                taut = true;
                break;
            }
            if (v == 0) set_lit(-l);
        }
        if (taut) {
            backtrack(base_mark);
            std::cerr << "tautology clause id=" << id << "\n";
            return 1;
        }

        size_t pos = 0;
        bool conflict = false;
        while (pos < hints.size() && hints[pos] > 0) {
            long long cid = hints[pos++];
            if (cid <= 0 || static_cast<size_t>(cid) >= db.size() || !db[cid].active) {
                backtrack(base_mark);
                std::cerr << "inactive hint " << cid << " at id=" << id << "\n";
                return 1;
            }
            int unit = 0, unset = 0;
            bool sat = false;
            for (int l : db[cid].lits) {
                int8_t v = lit_val(l);
                if (v == 1) {
                    sat = true;
                    break;
                }
                if (v == 0) {
                    unit = l;
                    ++unset;
                }
            }
            if (sat) {
                backtrack(base_mark);
                std::cerr << "satisfied hint " << cid << " at id=" << id << "\n";
                return 1;
            }
            if (unset == 0) {
                conflict = true;
                break;
            }
            if (unset == 1) {
                set_lit(unit);
            } else {
                backtrack(base_mark);
                std::cerr << "non-unit hint " << cid << " (unset=" << unset << ") at id=" << id << "\n";
                return 1;
            }
        }
        if (conflict) {
            if (pos != hints.size()) malformed("unused hints after RUP conflict");
            ++rup_cnt;
        } else {
            if (cl.empty()) {
                backtrack(base_mark);
                std::cerr << "empty clause not RUP at id=" << id << "\n";
                return 1;
            }
            int pivot = cl[0];
            std::unordered_map<long long, std::vector<long long>> rat_map;
            while (pos < hints.size()) {
                if (hints[pos] >= 0) {
                    backtrack(base_mark);
                    std::cerr << "expected neg RAT hint at id=" << id << "\n";
                    return 1;
                }
                long long rcid = -hints[pos++];
                if (static_cast<size_t>(rcid) >= db.size() || !db[rcid].active ||
                    std::find(db[rcid].lits.begin(), db[rcid].lits.end(), -pivot) == db[rcid].lits.end() ||
                    rat_map.count(rcid)) malformed("invalid RAT candidate");
                std::vector<long long> sub;
                while (pos < hints.size() && hints[pos] > 0) sub.push_back(hints[pos++]);
                rat_map[rcid] = std::move(sub);
            }
            for (size_t cid = 1; cid < db.size(); ++cid) {
                if (!db[cid].active) continue;
                bool has_neg_piv = false;
                for (int l : db[cid].lits)
                    if (l == -pivot) {
                        has_neg_piv = true;
                        break;
                    }
                if (!has_neg_piv) continue;
                auto it = rat_map.find(static_cast<long long>(cid));
                if (it == rat_map.end()) {
                    bool blocked = false;
                    for (int l : db[cid].lits)
                        if (l != -pivot && lit_val(l) == 1) {
                            blocked = true;
                            break;
                        }
                    if (!blocked) {
                        backtrack(base_mark);
                        std::cerr << "missing RAT witness for clause " << cid << " at id=" << id << "\n";
                        return 1;
                    }
                    continue;
                }
                size_t rat_mark = trail.size();
                bool rconflict = false;
                for (int l : db[cid].lits) {
                    if (l == -pivot) continue;
                    int8_t v = lit_val(-l);
                    if (v == -1) {
                        rconflict = true;
                        break;
                    }
                    if (v == 0) set_lit(-l);
                }
                for (long long hid : it->second) {
                    if (rconflict) malformed("unused hints after RAT conflict");
                    if (hid <= 0 || static_cast<size_t>(hid) >= db.size() || !db[hid].active) {
                        backtrack(base_mark);
                        std::cerr << "inactive RAT sub-hint " << hid << "\n";
                        return 1;
                    }
                    int unit = 0, unset = 0;
                    bool sat = false;
                    for (int l : db[hid].lits) {
                        int8_t v = lit_val(l);
                        if (v == 1) {
                            sat = true;
                            break;
                        }
                        if (v == 0) {
                            unit = l;
                            ++unset;
                        }
                    }
                    if (sat) {
                        backtrack(base_mark);
                        std::cerr << "sat RAT sub-hint\n";
                        return 1;
                    }
                    if (unset == 0) {
                        rconflict = true;
                        // Any remaining hint for this candidate must reach the guard above.
                        continue;
                    }
                    if (unset == 1)
                        set_lit(unit);
                    else {
                        backtrack(base_mark);
                        std::cerr << "non-unit RAT sub-hint\n";
                        return 1;
                    }
                }
                backtrack(rat_mark);
                if (!rconflict) {
                    backtrack(base_mark);
                    std::cerr << "RAT branch did not conflict at id=" << id << " cid=" << cid << "\n";
                    return 1;
                }
            }
            ++rat_cnt;
        }
        backtrack(base_mark);
        if (static_cast<size_t>(id) >= db.size()) db.resize(static_cast<size_t>(id) + 1);
        db[id].lits = cl;
        db[id].active = true;
        if (cl.empty()) {
            proved_empty = true;
        }
    }
    if (!proved_empty) {
        std::cerr << "LRAT proof did not derive empty clause\n";
        return 1;
    }
    std::cout << "LRAT_VERIFIED_UNSAT orig=" << loaded_orig << " rup=" << rup_cnt
              << " rat=" << rat_cnt << " del=" << del_cnt << "\n";
    return 0;
}
