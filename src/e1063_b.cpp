// Engine B for Erdos #1063: COMPLETELY INDEPENDENT Meet-in-the-Middle CRT (__uint128_t).
// Differences from Engine A:
// 1. Traverses exception index e in reverse natural order (k-1 down to 0) instead of density order.
// 2. Uses a different MITM prime-prefix balance rule (even/odd index split in prime-value order,
//    plus different prefix cost weighting) and iterative B generation + A/B swap.
// 3. Verifies every surviving candidate using Legendre's formula v_p(n!) - v_p((n-k)!) - v_p(k!)
//    and independent trial valuation of (n - j) for j != e (no shared Kummer helper with Engine A).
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
static inline u128 legendre128(u128 n, u32 p) {
    u128 s = 0;
    while (n >= p) { n /= p; s += n; }
    return s;
}

static u64 inv_mod64(u64 a, u64 m) {
    int64_t r0 = (int64_t)m, r1 = (int64_t)(a % m);
    int64_t t0 = 0, t1 = 1;
    while (r1 != 0) {
        int64_t q = r0 / r1;
        int64_t r2 = r0 - q * r1; r0 = r1; r1 = r2;
        int64_t t2 = t0 - q * t1; t0 = t1; t1 = t2;
    }
    if (t0 < 0) t0 += (int64_t)m;
    return (u64)t0;
}

static inline u128 add_mod(u128 a, u128 b, u128 m) {
    u128 s = a + b;
    return (s >= m) ? (s - m) : s;
}

struct CondB {
    u32 p;
    u64 mod;
    std::vector<u64> res;
    std::vector<uint8_t> tab;
    double dens;
};

static std::vector<u32> sieve_primes(int k) {
    std::vector<uint8_t> comp(k + 1, 0);
    std::vector<u32> ps;
    for (int i = 2; i <= k; ++i) {
        if (!comp[i]) {
            ps.push_back((u32)i);
            for (int j = i * i; j <= k; j += i) comp[j] = 1;
        }
    }
    return ps;
}

// Independent residue builder: computes exact valid residues mod p^t for small p,
// and exact necessary residues mod p (or p^2 when p | k and p <= k/2) for p > sqrt(k).
static CondB make_cond_b(int k, int e, u32 p) {
    CondB c;
    c.p = p;
    if ((u64)p * p > (u64)k) {
        u32 rk = (u32)(k % (int)p);
        u32 ep = (u32)(e % (int)p);
        if (p <= (u32)(k / 2) && rk == 0) {
            c.mod = (u64)p * p;
            c.res.push_back((u64)(e % (int)c.mod));
        } else {
            c.mod = p;
            for (u32 r = 0; r < rk; ++r) c.res.push_back(r);
            if (ep >= rk) c.res.push_back(ep);
        }
    } else {
        int t = 1;
        u64 P = p;
        while (P < (u64)k) { P *= p; ++t; }
        int K = (int)legendre128((u128)k, p);
        int e_extra = 0;
        for (u64 r = 0; r < P; ++r) {
            if (r >= (u64)k) {
                int S = 0, mx = 0;
                for (int j = 0; j < k; ++j) {
                    int v = vp_u64((r + P - (u64)j) % P, p);
                    S += v;
                    if (j != e && v > mx) mx = v;
                }
                if (S - mx >= K) c.res.push_back(r);
            } else {
                int ist = (int)r;
                int S = t, B = 0;
                for (int j = 0; j < k; ++j) {
                    if (j == ist) continue;
                    int v = vp_u64((r + P - (u64)j) % P, p);
                    S += v;
                    if (v > B) B = v;
                }
                if (e != ist) {
                    if (S - t >= K) c.res.push_back(r);
                } else {
                    e_extra = std::max(0, K + B - S);
                    c.res.push_back(r);
                }
            }
        }
        if (c.res.size() == 1 && c.res[0] == (u64)e && e_extra > 0) {
            u64 Pbig = P;
            for (int s = 0; s < e_extra; ++s) {
                if (Pbig > (1ULL << 58) / p) break;
                Pbig *= p;
            }
            c.mod = Pbig;
            c.res[0] = (u64)e % Pbig;
        } else {
            c.mod = P;
        }
    }
    if (c.mod <= 8192) {
        c.tab.assign((size_t)c.mod, 0);
        for (u64 r : c.res) c.tab[(size_t)r] = 1;
    }
    c.dens = (double)c.res.size() / (double)c.mod;
    return c;
}

// Completely independent Legendre-based exact divisibility verifier:
// Checks v_p(n - j) <= v_p(n!) - v_p((n-k)!) - v_p(k!) for all j != e and all primes p <= k!
static bool check_legendre_exact(u128 n, int k, int e, const std::vector<u32>& primes) {
    if (n < (u128)(2 * k)) return false;
    u128 nk = n - (u128)k;
    for (u32 p : primes) {
        u128 v_binom = legendre128(n, p) - legendre128(nk, p) - legendre128((u128)k, p);
        for (int j = 0; j < k; ++j) {
            if (j == e) continue;
            if ((u128)vp_u128(n - (u128)j, p) > v_binom) return false;
        }
    }
    return true;
}

static inline bool fast_filter_b(u128 n, int k, int e, const std::vector<u32>& primes,
                                 const std::vector<CondB>& extra) {
    if (n < (u128)(2 * k)) return false;
    for (const auto& c : extra) {
        u64 r = (u64)(n % c.mod);
        if (!c.tab.empty()) {
            if (!c.tab[(size_t)r]) return false;
        } else {
            if (r != c.res[0]) return false;
        }
    }
    return check_legendre_exact(n, k, e, primes);
}

int main(int argc, char** argv) {
    int k = (argc >= 2) ? std::atoi(argv[1]) : 150;
    u128 cur_limit = (argc >= 3) ? str_u128(argv[2]) : str_u128("30000000000000000000"); // 3*10^19
    bool auto_grow = (argc >= 4 && std::string(argv[3]) == "auto");
    auto t0 = std::chrono::steady_clock::now();

    std::vector<u32> primes = sieve_primes(k);
    static constexpr u128 MAX_MTOT = ((u128)1 << 123);
    u128 best_n = cur_limit;
    int best_e = -1;
    u64 grand_hits = 0, grand_b = 0;

    while (true) {
        std::mutex mtx;
        best_n = cur_limit;
        best_e = -1;
        std::atomic<int> next_e{k - 1}; // Reverse order k-1 down to 0!
        std::atomic<u64> tot_hits{0}, tot_b{0};

    auto worker = [&](int tid) {
        (void)tid;
        std::vector<u128> A;
        A.reserve(2000000);
        while (true) {
            int e = next_e.fetch_sub(1);
            if (e < 0) break;

            u128 cur_ub;
            { std::lock_guard<std::mutex> lk(mtx); cur_ub = best_n; }

            std::vector<CondB> conds;
            conds.reserve(primes.size());
            bool imp = false;
            for (u32 p : primes) {
                CondB cb = make_cond_b(k, e, p);
                if (cb.res.empty()) { imp = true; break; }
                conds.push_back(std::move(cb));
            }
            if (imp) continue;

            std::sort(conds.begin(), conds.end(), [](const CondB& a, const CondB& b){
                if (a.res.size() == 1 && b.res.size() != 1) return true;
                if (b.res.size() == 1 && a.res.size() != 1) return false;
                return a.dens < b.dens;
            });

            // Independent cost weighting (heavier weight on hits)
            size_t best_pref = 0;
            long double best_cost = 1e99L;
            u128 M_run = 1;
            long double R_run = 1.0L;
            for (size_t i = 0; i < conds.size(); ++i) {
                if (M_run > MAX_MTOT / conds[i].mod) break;
                M_run *= conds[i].mod;
                R_run *= (long double)conds[i].res.size();
                long double sqR = std::sqrt(R_run);
                if (sqR > 3500000.0L) break;
                long double exp_hits = R_run * ((long double)cur_ub / (long double)M_run);
                long double cost = 2.0L * sqR * 5.0L + exp_hits * 6.0L;
                if (cost < best_cost) { best_cost = cost; best_pref = i + 1; }
            }
            if (best_pref == 0) best_pref = 1;

            std::vector<CondB> chosen(conds.begin(), conds.begin() + best_pref);
            std::vector<CondB> extra(conds.begin() + best_pref, conds.end());

            // Different A/B partition: sort chosen by prime value ascending, alternate into L/R
            // while preventing extreme imbalance!
            std::sort(chosen.begin(), chosen.end(), [](const CondB& a, const CondB& b){
                return a.p < b.p;
            });
            std::vector<CondB> left_c, right_c;
            size_t szA = 1, szB = 1;
            u128 Mtot = 1;
            for (size_t i = 0; i < chosen.size(); ++i) {
                const auto& c = chosen[i];
                Mtot *= c.mod;
                bool want_l = ((i % 2) == 0);
                if (want_l && szA * c.res.size() <= 4500000ULL && szA <= szB * 8ULL) {
                    left_c.push_back(c); szA *= c.res.size();
                } else if (!want_l && szB * c.res.size() <= 4500000ULL && szB <= szA * 8ULL) {
                    right_c.push_back(c); szB *= c.res.size();
                } else if (szA <= szB) {
                    left_c.push_back(c); szA *= c.res.size();
                } else {
                    right_c.push_back(c); szB *= c.res.size();
                }
            }
            if (szA > szB) { std::swap(left_c, right_c); std::swap(szA, szB); }

            auto make_terms = [&](const std::vector<CondB>& cs) {
                std::vector<std::vector<u128>> terms;
                for (const auto& c : cs) {
                    u128 Q = Mtot / c.mod;
                    u64 inv = inv_mod64((u64)(Q % c.mod), c.mod);
                    std::vector<u128> ts;
                    for (u64 r : c.res) ts.push_back(Q * (u64)(((u128)r * inv) % c.mod));
                    terms.push_back(std::move(ts));
                }
                return terms;
            };
            auto termsA = make_terms(left_c);
            auto termsB = make_terms(right_c);

            A.clear();
            auto dfsA = [&](auto&& self, size_t d, u128 acc) -> void {
                if (d == termsA.size()) { A.push_back(acc); return; }
                for (u128 t : termsA[d]) self(self, d + 1, add_mod(acc, t, Mtot));
            };
            dfsA(dfsA, 0, 0);
            std::sort(A.begin(), A.end());

            const u128* Ap = A.data();
            const size_t nA = A.size();
            u64 l_hits = 0, l_b = 0;

            auto check_b = [&](u128 b) {
                ++l_b;
                if ((l_b & 8191ULL) == 0) {
                    std::lock_guard<std::mutex> lk(mtx);
                    cur_ub = best_n;
                }
                if (Mtot > cur_ub) {
                    if (b < cur_ub) {
                        u128 hi = cur_ub - b;
                        for (size_t i = 0; i < nA && Ap[i] < hi; ++i) {
                            u128 cand = Ap[i] + b;
                            ++l_hits;
                            if (cand < cur_ub && fast_filter_b(cand, k, e, primes, extra)) {
                                std::lock_guard<std::mutex> lk(mtx);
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
                            ++l_hits;
                            if (fast_filter_b(cand, k, e, primes, extra)) {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (cand < best_n) { best_n = cand; best_e = e; cur_ub = best_n; }
                            }
                            ++it;
                        }
                    }
                } else {
                    for (size_t i = 0; i < nA; ++i) {
                        u128 r = add_mod(Ap[i], b, Mtot);
                        for (u128 cand = r; cand < cur_ub; cand += Mtot) {
                            ++l_hits;
                            if (fast_filter_b(cand, k, e, primes, extra)) {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (cand < best_n) { best_n = cand; best_e = e; cur_ub = best_n; }
                            }
                        }
                    }
                }
            };

            auto dfsB = [&](auto&& self, size_t d, u128 acc) -> void {
                if (d == termsB.size()) { check_b(acc); return; }
                for (u128 t : termsB[d]) self(self, d + 1, add_mod(acc, t, Mtot));
            };
            dfsB(dfsB, 0, 0);
            tot_hits.fetch_add(l_hits);
            tot_b.fetch_add(l_b);
        }
    };

        std::thread t1(worker, 0), t2(worker, 1);
        t1.join(); t2.join();
        grand_hits += tot_hits.load();
        grand_b += tot_b.load();
        if (best_e >= 0 || !auto_grow || cur_limit > (MAX_MTOT / 100)) break;
        cur_limit *= 5;
    }
    auto t1_end = std::chrono::steady_clock::now();
    std::printf("B_RES k=%d found=%d n_k=%s e=%d hits=%llu B_tot=%llu time_s=%.3f\n",
                k, best_e >= 0 ? 1 : 0, u128_str(best_n).c_str(), best_e,
                (unsigned long long)grand_hits,
                (unsigned long long)grand_b,
                std::chrono::duration<double>(t1_end - t0).count());
    return 0;
}
