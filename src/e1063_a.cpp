// Engine A for Erdos #1063: Ultra-fast Meet-in-the-Middle Additive-CRT (__uint128_t).
// Finds exact certified minimum n_k >= 2k where at least k-1 of {n, n-1, ..., n-k+1} divide C(n, k).
// Method: For each exception index e in 0..k-1 (ordered by descending density to shrink UB fast),
// builds exact necessary prime-power congruences for all p <= k, selects optimal MITM prefix minimizing
// |A| + |B| + expected_hits, balances |A| and |B| via descending-size greedy partition, generates A
// via additive CRT basis weights, streams B via DFS with zero heap alloc, rejects hits in O(1) via
// bitmask/range checks on remaining primes, and verifies survivors via exact zero-shortcut Kummer.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using u128 = __uint128_t;

static std::string u128_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back((char)('0' + (int)(x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static u128 str_u128(const char* s) {
    u128 x = 0;
    while (*s >= '0' && *s <= '9') { x = x * 10 + (u32)(*s - '0'); ++s; }
    return x;
}

static inline int vp_u64(u64 x, u32 p) {
    int c = 0;
    while (x > 0 && x % p == 0) { x /= p; ++c; }
    return c;
}
static inline int vp_u128(u128 x, u32 p) {
    int c = 0;
    while (x > 0 && x % p == 0) { x /= p; ++c; }
    return c;
}
static inline int vfact(int k, u32 p) {
    int s = 0;
    while (k >= (int)p) { k /= (int)p; s += k; }
    return s;
}

static u64 egcd_inv64(u64 a, u64 m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (u64)t;
}

static inline u128 add_mod(u128 a, u128 b, u128 m) {
    u128 s = a + b;
    return (s >= m) ? (s - m) : s;
}

struct PrimeCond {
    u32 p;
    u64 mod;
    std::vector<u64> res;
    std::vector<uint8_t> allowed; // O(1) lookup when mod <= 4096
    bool is_range_plus_e = false; // fast check: r < rk || r == ep
    u32 rk = 0, ep = 0;
    double density;
};

static std::vector<u32> get_primes(int k) {
    std::vector<u32> ps;
    for (int x = 2; x <= k; ++x) {
        bool ok = true;
        for (u32 p : ps) { if (p * p > (u32)x) break; if (x % p == 0) { ok = false; break; } }
        if (ok) ps.push_back((u32)x);
    }
    return ps;
}

static PrimeCond build_cond(int k, int e, u32 p) {
    PrimeCond pc;
    pc.p = p;
    if ((u64)p * p > (u64)k) {
        u32 rk = (u32)(k % (int)p);
        u32 ep = (u32)(e % (int)p);
        if (p > (u32)(k / 2)) {
            pc.mod = p;
            pc.is_range_plus_e = true;
            pc.rk = rk; pc.ep = ep;
            for (u32 r = 0; r < rk; ++r) pc.res.push_back(r);
            if (ep >= rk) pc.res.push_back(ep);
        } else {
            if (rk == 0) {
                pc.mod = (u64)p * p;
                pc.res.push_back((u64)(e % (int)pc.mod));
            } else {
                pc.mod = p;
                pc.is_range_plus_e = true;
                pc.rk = rk; pc.ep = ep;
                for (u32 r = 0; r < rk; ++r) pc.res.push_back(r);
                if (ep >= rk) pc.res.push_back(ep);
            }
        }
    } else {
        int t = 1;
        u64 P = p;
        while (P < (u64)k) { P *= p; ++t; }
        int K = vfact(k, p);
        std::vector<u64> valid_r;
        int e_extra = -1;
        for (u64 r = 0; r < P; ++r) {
            if (r >= (u64)k) {
                int S = 0, mx = 0;
                for (int j = 0; j < k; ++j) {
                    u64 diff = (r + P - (u64)j) % P;
                    int v = vp_u64(diff, p);
                    S += v;
                    if (j != e && v > mx) mx = v;
                }
                if (S - mx >= K) valid_r.push_back(r);
            } else {
                int istar = (int)r;
                int S = t, B = 0;
                for (int j = 0; j < k; ++j) {
                    if (j == istar) continue;
                    u64 diff = (r + P - (u64)j) % P;
                    int v = vp_u64(diff, p);
                    S += v;
                    if (v > B) B = v;
                }
                if (e != istar) {
                    if (S - t >= K) valid_r.push_back(r);
                } else {
                    int extra = std::max(0, K + B - S);
                    valid_r.push_back(r);
                    e_extra = extra;
                }
            }
        }
        if (valid_r.size() == 1 && valid_r[0] == (u64)e && e_extra > 0) {
            u64 Pbig = P;
            for (int c = 0; c < e_extra; ++c) {
                if (Pbig > (1ULL << 58) / p) break;
                Pbig *= p;
            }
            pc.mod = Pbig;
            pc.res.push_back((u64)e % Pbig);
        } else {
            pc.mod = P;
            pc.res = std::move(valid_r);
            if (P <= 4096) {
                pc.allowed.assign((size_t)P, 0);
                for (u64 r : pc.res) pc.allowed[(size_t)r] = 1;
            }
        }
    }
    pc.density = (double)pc.res.size() / (double)pc.mod;
    return pc;
}

static bool check_exact_kummer(u128 n, int k, int e, const std::vector<u32>& primes) {
    if (n < (u128)(2 * k)) return false;
    for (u32 p : primes) {
        int K = vfact(k, p);
        int V = 0, mx = 0;
        for (int j = 0; j < k; ++j) {
            int v = vp_u128(n - (u128)j, p);
            V += v;
            if (j != e && v > mx) mx = v;
        }
        if (V - mx < K) return false;
    }
    return true;
}

static inline bool check_fast_then_exact(u128 n, int k, int e, const std::vector<u32>& primes,
                                         const std::vector<PrimeCond>& extra_conds) {
    if (n < (u128)(2 * k)) return false;
    for (const auto& c : extra_conds) {
        u64 r = (u64)(n % c.mod);
        if (c.is_range_plus_e) {
            if (r >= c.rk && r != c.ep) return false;
        } else if (!c.allowed.empty()) {
            if (!c.allowed[(size_t)r]) return false;
        } else {
            if (r != c.res[0]) return false;
        }
    }
    return check_exact_kummer(n, k, e, primes);
}

int main(int argc, char** argv) {
    int k = (argc >= 2) ? std::atoi(argv[1]) : 150;
    u128 cur_limit = (argc >= 3) ? str_u128(argv[2]) : str_u128("10000000000000000000"); // 10^19
    bool auto_grow = (argc >= 4 && std::string(argv[3]) == "auto");
    auto t0 = std::chrono::steady_clock::now();

    std::vector<u32> primes = get_primes(k);
    std::vector<std::pair<double, int>> e_order;
    std::vector<std::vector<PrimeCond>> all_conds(k);
    for (int e = 0; e < k; ++e) {
        double prob = 1.0;
        for (u32 p : primes) {
            PrimeCond pc = build_cond(k, e, p);
            double true_d = pc.density;
            if ((u64)p * p > (u64)k && p <= (u32)(k / 2) && (k % (int)p) != 0 && (e % (int)p) >= (k % (int)p)) {
                true_d = ((double)(k % (int)p) * p + 1.0) / ((double)p * p);
            }
            prob *= true_d;
            all_conds[e].push_back(std::move(pc));
        }
        e_order.push_back({prob, e});
    }
    std::sort(e_order.begin(), e_order.end(), [](auto& a, auto& b){ return a.first > b.first; });

    static constexpr u128 MAX_MTOT = ((u128)1 << 124);
    u128 best_n = cur_limit;
    int best_e = -1;
    u64 grand_hits = 0, grand_b = 0;

    while (true) {
        std::mutex best_mtx;
        best_n = cur_limit;
        best_e = -1;
        std::atomic<size_t> next_idx{0};
        std::atomic<u64> total_hits{0};
        std::atomic<u64> total_b{0};

    auto worker = [&](int tid) {
        (void)tid;
        std::vector<u128> A;
        A.reserve(2000000);
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= e_order.size()) break;
            int e = e_order[idx].second;

            u128 cur_ub;
            { std::lock_guard<std::mutex> lk(best_mtx); cur_ub = best_n; }

            auto conds = all_conds[e];
            std::sort(conds.begin(), conds.end(), [](const PrimeCond& a, const PrimeCond& b){
                if (a.res.size() == 1 && b.res.size() != 1) return true;
                if (b.res.size() == 1 && a.res.size() != 1) return false;
                return a.density < b.density;
            });

            // Choose optimal prefix minimizing balanced MITM cost: 2*sqrt(R)*8 + R*(cur_ub/Mtot)
            bool impossible = false;
            for (const auto& c : conds) if (c.res.empty()) { impossible = true; break; }
            if (impossible) continue;

            // Evaluate every valid prefix length P_cnt where Mtot <= MAX_MTOT and sqrt(R) <= 4,000,000
            size_t best_pref = 0;
            long double best_cost = 1e99L;
            u128 M_run = 1;
            long double R_run = 1.0L;
            for (size_t i = 0; i < conds.size(); ++i) {
                if (M_run > MAX_MTOT / conds[i].mod) break;
                M_run *= conds[i].mod;
                R_run *= (long double)conds[i].res.size();
                long double sqR = std::sqrt(R_run);
                if (sqR > 3000000.0L) break;
                long double exp_hits = R_run * ((long double)cur_ub / (long double)M_run);
                long double cost = 2.0L * sqR * 4.0L + exp_hits * 6.0L;
                if (cost < best_cost) { best_cost = cost; best_pref = i + 1; }
            }
            if (best_pref == 0) best_pref = 1;

            std::vector<PrimeCond> chosen(conds.begin(), conds.begin() + best_pref);
            std::vector<PrimeCond> extra(conds.begin() + best_pref, conds.end());
            // Sort extra by tightest density first so 99% of hits reject on the very first prime!
            std::sort(extra.begin(), extra.end(), [](const PrimeCond& a, const PrimeCond& b){
                return a.density < b.density;
            });

            // Balance |A| and |B| by assigning chosen primes in descending res.size() order!
            std::sort(chosen.begin(), chosen.end(), [](const PrimeCond& a, const PrimeCond& b){
                return a.res.size() > b.res.size();
            });
            std::vector<PrimeCond> left_c, right_c;
            size_t szA = 1, szB = 1;
            u128 Mtot = 1;
            for (const auto& c : chosen) {
                Mtot *= c.mod;
                if (szA <= szB) { left_c.push_back(c); szA *= c.res.size(); }
                else { right_c.push_back(c); szB *= c.res.size(); }
            }
            // Keep A as the smaller-or-equal list (smaller sorted array = better L2/L3 cache!)
            if (szA > szB) { std::swap(left_c, right_c); std::swap(szA, szB); }

            auto make_terms = [&](const std::vector<PrimeCond>& cs) {
                std::vector<std::vector<u128>> terms;
                terms.reserve(cs.size());
                for (const auto& c : cs) {
                    u128 Q = Mtot / c.mod;
                    u64 inv = egcd_inv64((u64)(Q % c.mod), c.mod);
                    std::vector<u128> ts;
                    ts.reserve(c.res.size());
                    for (u64 r : c.res) {
                        u64 mult = (u64)(((u128)r * inv) % c.mod);
                        ts.push_back(Q * mult);
                    }
                    terms.push_back(std::move(ts));
                }
                return terms;
            };

            auto termsA = make_terms(left_c);
            auto termsB = make_terms(right_c);

            A.clear();
            A.push_back(0);
            for (const auto& ts : termsA) {
                size_t old_sz = A.size();
                size_t k_r = ts.size();
                if (k_r == 1) {
                    u128 t0 = ts[0];
                    if (t0 != 0) for (size_t i = 0; i < old_sz; ++i) A[i] = add_mod(A[i], t0, Mtot);
                } else {
                    A.resize(old_sz * k_r);
                    for (size_t j = k_r; j-- > 1;) {
                        u128 tj = ts[j];
                        for (size_t i = 0; i < old_sz; ++i) A[j * old_sz + i] = add_mod(A[i], tj, Mtot);
                    }
                    u128 t0 = ts[0];
                    if (t0 != 0) for (size_t i = 0; i < old_sz; ++i) A[i] = add_mod(A[i], t0, Mtot);
                }
            }
            std::sort(A.begin(), A.end());

            u64 local_hits = 0, local_b = 0;
            const u128* Ap = A.data();
            const size_t nA = A.size();

            auto check_leaf = [&](u128 b) {
                ++local_b;
                if ((local_b & 8191ULL) == 0) {
                    std::lock_guard<std::mutex> lk(best_mtx);
                    cur_ub = best_n;
                }
                if (Mtot > cur_ub) {
                    if (b < cur_ub) {
                        u128 hi = cur_ub - b;
                        for (size_t i = 0; i < nA && Ap[i] < hi; ++i) {
                            u128 cand = Ap[i] + b;
                            ++local_hits;
                            if (cand < cur_ub && check_fast_then_exact(cand, k, e, primes, extra)) {
                                std::lock_guard<std::mutex> lk(best_mtx);
                                if (cand < best_n) { best_n = cand; best_e = e; cur_ub = best_n; }
                            }
                        }
                    }
                    if (b > 0) {
                        u128 lo = Mtot - b;
                        const u128* it = std::lower_bound(Ap, Ap + nA, lo);
                        while (it < Ap + nA) {
                            u128 cand = *it - lo;
                            if (cand >= cur_ub) break;
                            ++local_hits;
                            if (check_fast_then_exact(cand, k, e, primes, extra)) {
                                std::lock_guard<std::mutex> lk(best_mtx);
                                if (cand < best_n) { best_n = cand; best_e = e; cur_ub = best_n; }
                            }
                            ++it;
                        }
                    }
                } else {
                    for (size_t i = 0; i < nA; ++i) {
                        u128 r = add_mod(Ap[i], b, Mtot);
                        for (u128 cand = r; cand < cur_ub; cand += Mtot) {
                            ++local_hits;
                            if (check_fast_then_exact(cand, k, e, primes, extra)) {
                                std::lock_guard<std::mutex> lk(best_mtx);
                                if (cand < best_n) { best_n = cand; best_e = e; cur_ub = best_n; }
                            }
                        }
                    }
                }
            };

            auto dfsB = [&](auto&& self, size_t d, u128 acc) -> void {
                if (d == termsB.size()) { check_leaf(acc); return; }
                for (u128 t : termsB[d]) self(self, d + 1, add_mod(acc, t, Mtot));
            };
            dfsB(dfsB, 0, 0);

            total_hits.fetch_add(local_hits);
            total_b.fetch_add(local_b);
        }
    };

        std::thread t1(worker, 0), t2(worker, 1);
        t1.join(); t2.join();
        grand_hits += total_hits.load();
        grand_b += total_b.load();
        if (best_e >= 0 || !auto_grow || cur_limit > (MAX_MTOT / 100)) break;
        cur_limit *= 4;
    }
    auto t1_end = std::chrono::steady_clock::now();
    std::printf("A_RES k=%d found=%d n_k=%s e=%d hits=%llu B_tot=%llu time_s=%.3f\n",
                k, best_e >= 0 ? 1 : 0, u128_str(best_n).c_str(), best_e,
                (unsigned long long)grand_hits,
                (unsigned long long)grand_b,
                std::chrono::duration<double>(t1_end - t0).count());
    return 0;
}
