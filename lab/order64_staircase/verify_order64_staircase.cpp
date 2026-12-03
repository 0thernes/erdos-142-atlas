// SPDX-License-Identifier: Apache-2.0
// Independent C++20/x86-64 Verifier (zero external dependencies) for:
//   1. Infinite Extraspecial 2-Group Half-Density Escape E_d^+, E_d^- (d = 1, 2, 3)
//   2. Order-64 Commutator Rigidity Staircase: Z_4^3 (36), H_4^(2) (36), Twist2 (34), H_4 (32)
//   3. Full-RUP LRAT proof verification + live negative tamper control (B06)
//
// Build: g++ -O3 -std=c++20 -mbmi2 -mpopcnt lab/order64_staircase/verify_order64_staircase.cpp -o .tmp/verify_order64_staircase_cpp.exe

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

struct Group64 {
    const char* name;
    uint8_t kind;
    std::array<uint32_t, 4> expected_spec;
    size_t expected_ap4;
    uint32_t expected_comm;
    uint32_t expected_alpha4;
};

static inline uint32_t enc64(uint32_t x, uint32_t y, uint32_t z) {
    return ((x & 3u) << 4) | ((y & 3u) << 2) | (z & 3u);
}

static inline uint32_t q8_mul(uint32_t u, uint32_t v) {
    uint32_t u1 = (u >> 1u) & 1u, u2 = (u >> 2u) & 1u;
    uint32_t v1 = (v >> 1u) & 1u, v2 = (v >> 2u) & 1u;
    return (u ^ v) ^ (((u1 & v2) ^ (u1 & v1) ^ (u2 & v2)) & 1u);
}

static inline uint32_t mul64(uint8_t kind, uint32_t a, uint32_t b) {
    uint32_t xa = (a >> 4) & 3u, ya = (a >> 2) & 3u, za = a & 3u;
    uint32_t xb = (b >> 4) & 3u, yb = (b >> 2) & 3u, zb = b & 3u;
    switch (kind) {
        case 0: return enc64(xa + xb, ya + yb, za + zb);
        case 1: return enc64(xa + xb, ya + yb, za + zb + 2u * xa * yb);
        case 2: return enc64(xa + xb, ya + yb + 2u * xa * zb, za + zb + 2u * xa * yb);
        case 3: return enc64(xa + xb, ya + yb, za + zb + xa * yb);
        case 4: return (((a >> 5u) ^ (b >> 5u)) << 5u) | (q8_mul((a & 31u) >> 2u, (b & 31u) >> 2u) << 2u) | ((a + b) & 3u);
        case 5: return (q8_mul(a >> 3u, b >> 3u) << 3u) | q8_mul(a & 7u, b & 7u);
        default: return 0;
    }
}

static bool verify_group64(const Group64& g) {
    std::array<uint32_t, 64> inv{};
    for (uint32_t a = 0; a < 64; ++a) {
        if (mul64(g.kind, 0, a) != a || mul64(g.kind, a, 0) != a) return false;
        bool ok = false;
        for (uint32_t b = 0; b < 64; ++b) {
            if (mul64(g.kind, a, b) == 0 && mul64(g.kind, b, a) == 0) {
                inv[a] = b;
                ok = true;
                break;
            }
        }
        if (!ok) return false;
    }
    for (uint32_t a = 0; a < 64; ++a) {
        for (uint32_t b = 0; b < 64; ++b) {
            uint32_t ab = mul64(g.kind, a, b);
            for (uint32_t c = 0; c < 64; ++c) {
                if (mul64(g.kind, ab, c) != mul64(g.kind, a, mul64(g.kind, b, c))) return false;
            }
        }
    }
    std::array<uint32_t, 4> spec{0, 0, 0, 0};
    for (uint32_t a = 0; a < 64; ++a) {
        uint32_t cur = a, ord = 1;
        while (cur != 0) {
            cur = mul64(g.kind, cur, a);
            if (++ord > 64) return false;
        }
        if (ord == 1) ++spec[0];
        else if (ord == 2) ++spec[1];
        else if (ord == 4) ++spec[2];
        else if (ord == 8) ++spec[3];
        else return false;
    }
    if (spec != g.expected_spec) return false;

    uint64_t comm_mask = 1ULL;
    for (uint32_t a = 0; a < 64; ++a) {
        for (uint32_t b = 0; b < 64; ++b) {
            uint32_t c = mul64(g.kind, mul64(g.kind, inv[a], inv[b]), mul64(g.kind, a, b));
            comm_mask |= (1ULL << c);
        }
    }
    for (bool changed = true; changed;) {
        changed = false;
        for (uint32_t a = 0; a < 64; ++a) {
            if (!((comm_mask >> a) & 1ULL)) continue;
            for (uint32_t b = 0; b < 64; ++b) {
                if (!((comm_mask >> b) & 1ULL)) continue;
                uint32_t p = mul64(g.kind, a, b);
                if (!((comm_mask >> p) & 1ULL)) {
                    comm_mask |= (1ULL << p);
                    changed = true;
                }
            }
        }
    }
    uint32_t comm_sz = static_cast<uint32_t>(std::popcount(comm_mask));
    if (comm_sz != g.expected_comm) return false;

    std::set<std::array<uint32_t, 4>> ap4;
    for (uint32_t t0 = 0; t0 < 64; ++t0) {
        for (uint32_t s = 0; s < 64; ++s) {
            uint32_t t1 = mul64(g.kind, t0, s);
            uint32_t t2 = mul64(g.kind, t1, s);
            uint32_t t3 = mul64(g.kind, t2, s);
            if (t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3) {
                std::array<uint32_t, 4> q{t0, t1, t2, t3};
                std::sort(q.begin(), q.end());
                ap4.insert(q);
            }
        }
    }
    if (ap4.size() != g.expected_ap4) return false;

    std::cout << "CPP20_GROUP64_OK " << g.name << ": axioms=262144 spec=("
              << spec[0] << "," << spec[1] << "," << spec[2] << "," << spec[3]
              << ") |G'|=" << comm_sz << " ap4_edges=" << ap4.size()
              << " target_alpha4=" << g.expected_alpha4 << "\n";
    return true;
}

static inline uint32_t es_cocycle(uint32_t d, bool is_minus, uint32_t u, uint32_t v) {
    uint32_t acc = 0;
    for (uint32_t i = 0; i < d; ++i) {
        acc ^= ((u >> (2u * i + 1u)) & 1u) & ((v >> (2u * i + 2u)) & 1u);
    }
    if (is_minus && d >= 1) {
        acc ^= (((u >> 1u) & 1u) & ((v >> 1u) & 1u)) ^ (((u >> 2u) & 1u) & ((v >> 2u) & 1u));
    }
    return acc & 1u;
}

static inline uint32_t es_mul(uint32_t d, bool is_minus, uint32_t u, uint32_t v) {
    return (u ^ v) ^ es_cocycle(d, is_minus, u, v);
}

static bool verify_extraspecial(uint32_t d, bool is_minus) {
    uint32_t n = 1u << (2u * d + 1u);
    for (uint32_t a = 0; a < n; ++a) {
        uint32_t a2 = es_mul(d, is_minus, a, a);
        if (a2 != 0 && a2 != 1) return false;
        for (uint32_t b = 0; b < n; ++b) {
            uint32_t ab = es_mul(d, is_minus, a, b);
            for (uint32_t c = 0; c < n; ++c) {
                if (es_mul(d, is_minus, ab, c) != es_mul(d, is_minus, a, es_mul(d, is_minus, b, c))) {
                    return false;
                }
            }
        }
    }
    if (es_mul(d, is_minus, 2, 4) == es_mul(d, is_minus, 4, 2)) return false;
    uint32_t card = 0;
    for (uint32_t a = 0; a < n; ++a) {
        if ((a & 1u) == 0) ++card;
        for (uint32_t g = 0; g < n; ++g) {
            uint32_t t0 = a;
            uint32_t t1 = es_mul(d, is_minus, t0, g);
            uint32_t t2 = es_mul(d, is_minus, t1, g);
            if (t0 != t1 && t0 != t2 && t1 != t2 && !(t0 & 1u) && !(t1 & 1u) && !(t2 & 1u)) return false;
            uint32_t t3 = es_mul(d, is_minus, t2, g);
            if (t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3 &&
                !(t0 & 1u) && !(t1 & 1u) && !(t2 & 1u) && !(t3 & 1u)) {
                return false;
            }
        }
    }
    if (card != (n >> 1)) return false;
    std::cout << "CPP20_EXTRASPECIAL_OK E_" << d << (is_minus ? "-" : "+")
              << " (order=" << n << "): assoc=" << (uint64_t(n) * n * n)
              << " unique_sq=OK |S|=" << card << " AP3Free=OK AP4Free=OK\n";
    return true;
}

struct Clause {
    std::vector<int32_t> lits;
    bool active = true;
};

static int64_t verify_lrat_pair(const std::string& cnf_path, const std::string& lrat_path, bool tamper) {
    std::ifstream cf(cnf_path);
    std::ifstream lf(lrat_path);
    if (!cf || !lf) return -1;

    size_t num_vars = 0, cid = 0;
    std::unordered_map<size_t, Clause> db;
    std::string line;
    while (std::getline(cf, line)) {
        if (line.empty() || line[0] == 'c') continue;
        std::istringstream iss(line);
        if (line[0] == 'p') {
            std::string p, cnf;
            iss >> p >> cnf >> num_vars;
            continue;
        }
        Clause cl;
        int32_t lit = 0;
        while (iss >> lit && lit != 0) cl.lits.push_back(lit);
        db[++cid] = std::move(cl);
    }

    std::vector<int8_t> assign(num_vars + 1, 0);
    std::vector<size_t> trail;
    bool derived_empty = false;
    int64_t steps = 0;

    while (std::getline(lf, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        size_t step_id = 0;
        std::string tok;
        if (!(iss >> step_id >> tok)) continue;
        if (tok == "d") {
            size_t did = 0;
            while (iss >> did && did != 0) {
                auto it = db.find(did);
                if (it != db.end()) it->second.active = false;
            }
            continue;
        }
        std::vector<int32_t> lits;
        int32_t v = std::stoi(tok);
        while (v != 0) {
            lits.push_back(v);
            if (!(iss >> v)) break;
        }
        std::vector<int64_t> hints;
        int64_t h = 0;
        while (iss >> h && h != 0) hints.push_back(h);
        if (tamper && steps == 0 && !hints.empty()) hints.pop_back();

        trail.clear();
        bool conflict = false;
        for (int32_t l : lits) {
            size_t var = static_cast<size_t>(std::abs(l));
            int8_t nv = (l > 0) ? -1 : 1;
            if (assign[var] == 0) {
                assign[var] = nv;
                trail.push_back(var);
            } else if (assign[var] != nv) {
                conflict = true;
            }
        }
        if (!conflict) {
            for (int64_t hid : hints) {
                if (hid < 0) { for (size_t tv : trail) assign[tv] = 0; return -2; }
                auto it = db.find(static_cast<size_t>(hid));
                if (it == db.end() || !it->second.active) { for (size_t tv : trail) assign[tv] = 0; return -3; }
                bool sat = false;
                int32_t ulit = 0;
                size_t unass = 0;
                for (int32_t l : it->second.lits) {
                    size_t var = static_cast<size_t>(std::abs(l));
                    int8_t val = assign[var];
                    if (val == 0) { ++unass; ulit = l; }
                    else if ((l > 0 && val == 1) || (l < 0 && val == -1)) { sat = true; break; }
                }
                if (sat) continue;
                if (unass == 0) { conflict = true; break; }
                if (unass == 1) {
                    size_t uvar = static_cast<size_t>(std::abs(ulit));
                    assign[uvar] = (ulit > 0) ? 1 : -1;
                    trail.push_back(uvar);
                } else {
                    for (size_t tv : trail) assign[tv] = 0;
                    return -4;
                }
            }
        }
        for (size_t tv : trail) assign[tv] = 0;
        if (!conflict) return -5;
        if (lits.empty()) derived_empty = true;
        db[step_id] = Clause{std::move(lits), true};
        ++steps;
    }
    return derived_empty ? steps : -6;
}

int main(int argc, char** argv) {
    const Group64 groups[] = {
        {"Z_4^3", 0, {1, 7, 56, 0}, 448, 1, 36},
        {"H_4^(2)", 1, {1, 7, 56, 0}, 448, 2, 36},
        {"Z_2xQ_8xZ_4", 4, {1, 7, 56, 0}, 448, 2, 36},
        {"Twist2", 2, {1, 7, 56, 0}, 448, 4, 34},
        {"H_4", 3, {1, 7, 40, 16}, 832, 4, 32},
        {"Q_8xQ_8", 5, {1, 3, 60, 0}, 480, 4, 28},
    };
    for (const auto& g : groups) {
        if (!verify_group64(g)) return 1;
    }
    for (uint32_t d : {1u, 2u, 3u}) {
        if (!verify_extraspecial(d, false)) return 1;
        if (!verify_extraspecial(d, true)) return 1;
    }
    if ((argc - 1) % 2 != 0) return 2;
    int64_t total_steps = 0;
    bool tamper_tested = false;
    for (int i = 1; i + 1 < argc; i += 2) {
        int64_t st = verify_lrat_pair(argv[i], argv[i + 1], false);
        if (st < 0) {
            std::cerr << "CPP20_LRAT_FAIL rc=" << st << " on " << argv[i + 1] << "\n";
            return 1;
        }
        total_steps += st;
        if (!tamper_tested) {
            int64_t ts = verify_lrat_pair(argv[i], argv[i + 1], true);
            if (ts >= 0) {
                std::cerr << "CPP20_TAMPER_FAIL: should have rejected!\n";
                return 1;
            }
            std::cout << "CPP20_TAMPER_REJECTED_OK (rc=" << ts << ") on " << argv[i + 1] << "\n";
            tamper_tested = true;
        }
    }
    if (argc > 1) {
        std::cout << "CPP20_LRAT_ALL_OK pairs=" << ((argc - 1) / 2)
                  << " total_steps_verified=" << total_steps << "\n";
    }
    return 0;
}
