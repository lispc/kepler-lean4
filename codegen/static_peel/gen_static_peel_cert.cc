// gen_static_peel_cert.cc
// Pure-kernel Route B2 (`StaticPeel` + `StaticCert`) Iso-DAG certificate generator.
// Emits zero-Mathlib Lean 4 certificate shards matching `Kepler.Graphs.StaticCert.Checker` 1-to-1.
// ZERO hardcoded local paths: all paths are passed via CLI flags.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <cassert>
#include <vector>
#include <array>
#include <string>
#include <sstream>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <unordered_map>
#include <set>
#include <unordered_set>
#include <filesystem>
#include <glpk.h>

using namespace std;

static const int TGT = 15410;

// ---- Mode flags (auto-selected from --family unless overridden on CLI) ----
static bool g_use_s7a = false;     // Strong-prune CheckerS7A (A1a+A1b+A1d+A1e+tag0) for Quad/Hex/Pent
static bool g_use_pair_eff = true; // A1e disjoint pair witness (veff, veff2-1) inside CheckerS7A
static string g_bmode = "baseline";// Dart selection: baseline (Tri), hmin_deg_1ply (Quad), hsum_deg_1ply (Hex/Pent)
static int g_work_cap_override = 0;// Optional work_cap override for tuning (0 = family default)
static int g_kill_div = 6;         // Weight divisor for O(1)-killed specs in S7A mark_cuts
static int g_inline_words = -1;    // -1 = auto (10 for S7A, 0 otherwise)
static int g_inline_cost = 0;      // 0 = no cross_refs*words cap
static bool g_use_azim_tau = false;// S2b open-hole azim_tau + y,e,r Euler disk Farkas LP (tag 5, D=0)
static int g_azim_min_closed = 1;  // Min closed vertices to try azim_tau LP on open states (0 = all)
static int g_azim_max_holes = 99;  // Max holes to try azim_tau LP on open states
static int g_azim_work = 6;        // Pass1Graph self_work weight for emitted azim_tau words
static long long g_azim_calls = 0, g_azim_hits = 0, g_azim_cache_hits = 0;
static long long g_azim_max_nnz = 0, g_azim_max_D = 0, g_azim_max_acc = 0, g_azim_max_bits = 0;
static long long g_azim_open_hits = 0, g_azim_closed_hits = 0;
static unordered_map<string, string> g_azim_cache;
static bool g_azim_use_dualp = false;
static int g_azim_sparse = 2;      // Reweighted L1 sparse dual LP + greedy drop + gcd scaling (0 = off)
static unordered_set<string> g_surv_tag7;

// ---- Tiny BigUint for arbitrary-precision Lean Nat literals ----
struct BigUint {
    vector<uint32_t> d; // base 10^9, little-endian
    BigUint(uint64_t v = 0) {
        while (v > 0) { d.push_back((uint32_t)(v % 1000000000ULL)); v /= 1000000000ULL; }
    }
    void mul_add(uint64_t m, uint64_t a) {
        unsigned __int128 carry = a;
        for (size_t i = 0; i < d.size(); ++i) {
            unsigned __int128 cur = (unsigned __int128)d[i] * (unsigned __int128)m + carry;
            d[i] = (uint32_t)(cur % 1000000000ULL);
            carry = cur / 1000000000ULL;
        }
        while (carry > 0) {
            d.push_back((uint32_t)(carry % 1000000000ULL));
            carry /= 1000000000ULL;
        }
    }
    string to_dec() const {
        if (d.empty()) return "0";
        string s = to_string(d.back());
        char buf[16];
        for (int i = (int)d.size() - 2; i >= 0; --i) {
            snprintf(buf, sizeof(buf), "%09u", d[i]);
            s += buf;
        }
        return s;
    }
};

// Pack fields least-significant first: pairs of (val, base)
static BigUint pack_fields(const vector<pair<uint64_t, uint64_t>>& fields) {
    BigUint res(0);
    for (int i = (int)fields.size() - 1; i >= 0; --i) {
        res.mul_add(fields[i].second, fields[i].first);
    }
    return res;
}

// ---- Exact tables matching `Kepler.Graphs.StaticCert.Defs` ----
static int faceW(int n) {
    if (n == 3) return 0;
    if (n == 4) return 2058;
    if (n == 5) return 4819;
    if (n == 6) return 7120;
    return TGT;
}

static int legV(int p, int q) {
    if (q == 0) { if (p == 5) return 395; if (p == 4) return 3466; if (p == 6) return 6854; if (p == 7) return 14493; return TGT; }
    if (q == 1) { if (p == 3) return 3106; if (p == 4) return 3655; if (p == 2) return 7967; if (p == 5) return 11354; return TGT; }
    if (q == 2) { if (p == 2) return 4116; if (p == 1) return 6557; if (p == 3) return 8165; return TGT; }
    if (q == 3) { if (p == 1) return 6176; if (p == 0) return 6177; if (p == 2) return 12846; return TGT; }
    if (q == 4 && p == 0) return 9696;
    return TGT;
}

static int s7V(int t, int q, int r5, int r6) {
    int r = r5 + r6, deg = t + q + r;
    if (r == 0) return legV(t, q);
    if (deg < 3 || deg > 6) return TGT;
    if (deg == 6 && !(t == 5 && q == 0 && r == 1)) return TGT;
    if (t == 5 && q == 0 && r5 == 1 && r6 == 0) return 12160;
    if (t == 5 && q == 0 && r5 == 0 && r6 == 1) return 13415;
    if (t == 2 && q == 0 && r5 == 1 && r6 == 0) return 6553;
    if (t == 2 && q == 0 && r5 == 0 && r6 == 1) return 8854;
    if (t == 3 && q == 1 && r5 == 1 && r6 == 0) return 8963;
    if (t == 3 && q == 1 && r5 == 0 && r6 == 1) return 10284;
    if (t == 2 && q == 2 && r5 == 1 && r6 == 0) return 13466;
    if (t == 2 && q == 2 && r5 == 0 && r6 == 1) return 14787;
    if (t == 2 && q == 1 && r5 == 2 && r6 == 0) return 14392;
    if (t == 2 && q == 1 && r5 == 1 && r6 == 1) return TGT;
    if (t == 2 && q == 1 && r5 == 0 && r6 == 2) return TGT;
    if (t == 1 && q == 3 && r == 1) return TGT;
    if (t == 4 && q == 0 && r5 == 1 && r6 == 0) return 5915;
    if (t == 4 && q == 0 && r5 == 0 && r6 == 1) return 7655;
    if (t == 3 && q == 0 && r5 == 2 && r6 == 0) return 11819;
    if (t == 2 && q == 0 && r5 == 2 && r6 == 0) return 9916;
    if (t == 2 && q == 0 && r5 == 3 && r6 == 0) return TGT;
    if (t == 3 && q == 0 && r5 == 1 && r6 == 1) return 12714;
    if (t == 0 && q == 3 && r5 == 1 && r6 == 0) return 11555;
    return 2058 * q + 4819 * r5 + 7120 * r6;
}

// Exact mirror of `CheckerS7.lean`'s `minVertexWeightS7` (and `Checker.lean` for tri/quad)!
static int eff_split_max_face_s7(int maxFace, int fsq) {
    if (maxFace >= 4 && fsq + 2058 >= TGT) return 3;
    if (maxFace >= 5 && fsq + 4819 >= TGT) return 4;
    if (maxFace >= 6 && fsq + 7120 >= TGT) return 5;
    return maxFace;
}

static int min_vertex_weight(int effMaxFace, int t, int q, int r5, int r6, int hOcc) {
    int deg0 = t + q + r5 + r6;
    if (deg0 + hOcc > 7) return TGT;
    if (r5 + r6 > 0 && deg0 + hOcc > 6) return TGT;
    if (hOcc == 0) return s7V(t, q, r5, r6);
    int minDeg = deg0 + hOcc;
    int best = TGT;
    int qMax = (effMaxFace >= 4) ? 7 : q;
    int r5Max = (effMaxFace >= 5) ? 3 : r5;
    int r6Max = (effMaxFace >= 6) ? 2 : r6;
    if (r6 > r6Max || r5 > r5Max) return TGT;
    for (int r62 = r6; r62 <= r6Max && t + q + r5 + r62 <= 7; ++r62)
        for (int r52 = r5; r52 <= r5Max && t + q + r52 + r62 <= 7; ++r52)
            for (int q2 = q; q2 <= qMax && t + q2 + r52 + r62 <= 7; ++q2)
                for (int t2 = t; t2 + q2 + r52 + r62 <= 7; ++t2) {
                    int d = t2 + q2 + r52 + r62;
                    if (d >= 3 && d <= 7 && d >= minDeg)
                        best = min(best, s7V(t2, q2, r52, r62));
                }
    return best;
}

struct PeelState {
    int nv = 0;
    vector<vector<int>> finals;
    vector<vector<int>> holes;
    uint8_t height[16] = {0}; // heuristic only

    bool has_edge(int u, int v) const {
        for (const auto& f : finals) {
            int k = (int)f.size();
            for (int i = 0; i < k; ++i) {
                int a = f[i], b = f[(i + 1) % k];
                if ((a == u && b == v) || (a == v && b == u)) return true;
            }
        }
        return false;
    }

    int face_sq_sum() const {
        int s = 0;
        for (const auto& f : finals) s += faceW((int)f.size());
        return s;
    }
};

struct VStats {
    int t[16] = {0}, q[16] = {0}, r5[16] = {0}, r6[16] = {0}, hOcc[16] = {0};
    int placedFS[16] = {0};
    int minW[16] = {0};
    int fsq = 0;
    bool noMoreQuads = false;
};

static VStats compute_stats(const PeelState& P, int maxFace) {
    VStats st;
    st.fsq = P.face_sq_sum();
    st.noMoreQuads = (st.fsq + 2058 >= TGT);
    for (const auto& f : P.finals) {
        int k = (int)f.size();
        for (int v : f) {
            if (k == 3) st.t[v]++;
            else if (k == 4) st.q[v]++;
            else if (k == 5) st.r5[v]++;
            else if (k == 6) st.r6[v]++;
        }
    }
    for (const auto& h : P.holes)
        for (int v : h) st.hOcc[v]++;
    int effMaxF = eff_split_max_face_s7(maxFace, st.fsq);
    for (int v = 0; v < P.nv; ++v) {
        st.placedFS[v] = 2058 * st.q[v] + 4819 * st.r5[v] + 7120 * st.r6[v];
        st.minW[v] = min_vertex_weight(effMaxF, st.t[v], st.q[v], st.r5[v], st.r6[v], st.hOcc[v]);
    }
    return st;
}

static bool fast_prunable_s7a(const PeelState& P, int maxFace) {
    VStats st = compute_stats(P, maxFace);
    if (st.fsq >= TGT) return true;
    if (P.holes.empty() && (P.nv < 13 || P.nv > 15)) return true;
    for (int v = 0; v < P.nv; ++v)
        if (st.fsq + st.minW[v] >= TGT + st.placedFS[v]) return true;
    uint32_t fmask[16] = {0}, hmask[16] = {0};
    for (size_t fi = 0; fi < P.finals.size(); ++fi)
        for (int v : P.finals[fi]) fmask[v] |= (1u << fi);
    for (size_t hi = 0; hi < P.holes.size(); ++hi)
        for (int v : P.holes[hi]) hmask[v] |= (1u << hi);
    for (int u = 0; u < P.nv; ++u) {
        if (st.minW[u] <= st.placedFS[u]) continue;
        for (int v = u + 1; v < P.nv; ++v) {
            if (st.minW[v] <= st.placedFS[v]) continue;
            if ((fmask[u] & fmask[v]) == 0 && (hmask[u] & hmask[v]) == 0) {
                if (st.fsq + st.minW[u] + st.minW[v] >= TGT + st.placedFS[u] + st.placedFS[v])
                    return true;
            }
        }
    }
    return false;
}

struct DualEntry {
    int kind; // 0 = all faces + holes, 1 = tri only (closed v), 2 = tq only (closed v)
    int v;
    uint64_t y;
};

static int tri_excess_s7(int t, int q, int r5, int r6) {
    int r = r5 + r6;
    if (t == 5 && q == 0 && r == 1) return 6295;
    if (t == 2 && q == 0 && r == 1) return 1734;
    if (t == 4 && q == 0 && r == 1) return 535;
    return 0;
}

static int tq_excess_s7(int t, int q, int r5, int r6) {
    int r = r5 + r6;
    if (t == 3 && q == 1 && r == 1) return 3164;
    if (t == 2 && q == 2 && r == 1) return 7667;
    if (t == 2 && q == 1 && r == 2) return 2664;
    return 0;
}

static bool verify_farkas(const PeelState& P, const VStats& st, int D, const vector<DualEntry>& duals) {
    if (D <= 0) return false;
    uint64_t rhs = 0;
    for (const auto& de : duals) {
        if (de.v < 0 || de.v >= P.nv) return false;
        if (de.kind == 0) {
            rhs += de.y * (uint64_t)st.minW[de.v];
        } else if (de.kind == 1) {
            if (st.hOcc[de.v] != 0) return false;
            rhs += de.y * (uint64_t)tri_excess_s7(st.t[de.v], st.q[de.v], st.r5[de.v], st.r6[de.v]);
        } else if (de.kind == 2) {
            if (st.hOcc[de.v] != 0) return false;
            rhs += de.y * (uint64_t)tq_excess_s7(st.t[de.v], st.q[de.v], st.r5[de.v], st.r6[de.v]);
        } else return false;
    }
    for (const auto& f : P.finals) {
        int flen = (int)f.size();
        uint64_t cs = 0;
        for (const auto& de : duals) {
            if (de.kind == 1 && flen != 3) continue;
            if (de.kind == 2 && flen > 4) continue;
            if (find(f.begin(), f.end(), de.v) != f.end()) cs += de.y;
        }
        if (cs > (uint64_t)D) return false;
        rhs += ((uint64_t)D - cs) * (uint64_t)faceW(flen);
    }
    for (const auto& h : P.holes) {
        uint64_t cs = 0;
        for (const auto& de : duals) {
            if (de.kind != 0) continue;
            if (find(h.begin(), h.end(), de.v) != h.end()) cs += de.y;
        }
        if (cs > (uint64_t)D) return false;
    }
    return rhs >= (uint64_t)TGT * (uint64_t)D;
}

// Exact mirror of Lean's v3 pre-build `c0`/`c1` pruning (`pushSpecsPrePruned` / `pushSpecsPrePrunedS7`):
// computes `(fsqP, cnt0, cnt1)` and `(hRest0, hRest1)` once per split, precomputes `k_kill` booleans
// for `c0`/`c1` closed/open across `k ∈ {3..maxFace}`, and skips `apply_peel_spec` for doomed specs!
static inline bool check_prune_known(int maxFace, int fsq, int t, int q, int r5, int r6, int hOcc) {
    int eff = eff_split_max_face_s7(maxFace, fsq);
    int minW = min_vertex_weight(eff, t, q, r5, r6, hOcc);
    int placed = 2058 * q + 4819 * r5 + 7120 * r6;
    return fsq + minW >= TGT + placed;
}

// Try to produce a valid prune word (tag 2/3/4/5), or return empty string if state survives!
// ---- S2b: Open-Hole `azim_tau + y,e,r` Euler Disk Exact Integer-Scaled Farkas LP (`tag = 5, D = 0`) ----
static const int64_t AZ_SC = 1000000LL;
static const int64_t AZ_TWO_PI_LO = 6283185LL;
static const int64_t AZ_TWO_PI_HI = 6283186LL;
static const int64_t AZ_PI_S0_LO = 3692878LL;
static const int64_t AZ_PI_S0_HI = 3692879LL;
static const int64_t AZ_TWO_S0_HI = 1102572LL;
static const int64_t AZ_TGT_SC = 1540659LL;

struct AzTerm { int col; int64_t coef; };
struct AzRow { int kind; int arg; vector<AzTerm> tm; int64_t rhs; };

static inline uint64_t az_gcd(uint64_t a, uint64_t b) {
    while (b != 0) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static inline int az_eidx(int u, int v) {
    if (u > v) swap(u, v);
    return (v * (v - 1)) / 2 + u;
}

static bool az_verify_farkas_exact(int ncols, const vector<int64_t>& lo, const vector<int64_t>& hi,
                                   const vector<uint8_t>& has_hi, const vector<uint8_t>& is_tau,
                                   const vector<AzRow>& rows, uint64_t D, const vector<uint64_t>& y,
                                   int64_t& out_max_acc) {
    vector<__int128> pos(ncols, 0), neg(ncols, 0);
    __int128 gp = 0, gn = 0;
    for (size_t i = 0; i < rows.size(); ++i) {
        if (y[i] == 0) continue;
        __int128 yi = y[i];
        for (const auto& t : rows[i].tm) {
            if (t.coef > 0) pos[t.col] += yi * t.coef;
            else neg[t.col] += yi * (-t.coef);
        }
        if (rows[i].rhs > 0) gp += yi * rows[i].rhs * AZ_SC;
        else gn += yi * (-rows[i].rhs) * AZ_SC;
    }
    const __int128 LIM64 = (__int128)18446744073709551615ULL;
    __int128 macc = 0, totP = 0, totN = 0;
    for (int c = 0; c < ncols; ++c) {
        totP += pos[c];
        totN += neg[c];
        if (totP > LIM64 || totN > LIM64) return false;
        if (is_tau[c]) neg[c] += (__int128)D * AZ_SC;
        if (pos[c] > LIM64 || neg[c] > LIM64) return false;
        if (pos[c] > macc) macc = pos[c];
        if (neg[c] > macc) macc = neg[c];
        if (neg[c] >= pos[c]) {
            gp += (neg[c] - pos[c]) * lo[c];
        } else {
            if (!has_hi[c]) return false;
            gn += (pos[c] - neg[c]) * hi[c];
        }
    }
    if (totP > macc) macc = totP;
    if (totN > macc) macc = totN;
    out_max_acc = (int64_t)macc;
    return gp >= gn + (__int128)AZ_TGT_SC * (__int128)D * AZ_SC;
}

static string az_state_key(const PeelState& P, int maxFace) {
    string k;
    k.reserve(128);
    k.push_back((char)maxFace);
    k.push_back((char)P.nv);
    k.push_back((char)P.finals.size());
    for (const auto& f : P.finals) {
        k.push_back((char)f.size());
        for (int v : f) k.push_back((char)v);
    }
    k.push_back((char)P.holes.size());
    for (const auto& h : P.holes) {
        k.push_back((char)h.size());
        for (int v : h) k.push_back((char)v);
    }
    return k;
}

static string try_prune_azim_tau(const PeelState& P, const VStats& st, int maxFace, bool is_complete) {
    if (!g_use_azim_tau) return "";
    int nv = P.nv, nf = (int)P.finals.size(), nh = (int)P.holes.size();
    if (nv <= 0 || nv > 15 || nf > 31 || nh > 15) return "";
    if (!is_complete && nh > g_azim_max_holes) return "";
    for (const auto& f : P.finals) {
        if (f.size() < 3 || f.size() > 6) return "";
        for (size_t j = 0; j < f.size(); ++j) {
            if (f[j] < 0 || f[j] >= nv) return "";
            if (f[j] == f[(j + 1) % f.size()]) return "";
        }
    }
    for (const auto& h : P.holes) {
        if (h.size() < 2 || h.size() > 15) return "";
        for (int v : h) if (v < 0 || v >= nv) return "";
    }
    if (!is_complete) {
        int nclosed = 0;
        for (int v = 0; v < nv; ++v) if (st.hOcc[v] == 0) nclosed++;
        if (nclosed < g_azim_min_closed) return "";
    }
    string ckey = az_state_key(P, maxFace);
    auto cit = g_azim_cache.find(ckey);
    if (cit != g_azim_cache.end()) {
        g_azim_cache_hits++;
        return cit->second;
    }
    g_azim_calls++;

    vector<int> fOff(nf, 0), hOff(nh, 0);
    int nd = 0, nhv = 0;
    for (int fi = 0; fi < nf; ++fi) { fOff[fi] = nd; nd += (int)P.finals[fi].size(); }
    for (int hi = 0; hi < nh; ++hi) { hOff[hi] = nhv; nhv += (int)P.holes[hi].size(); }
    int ne = nv * (nv - 1) / 2;
    int khBase = nf + nh;
    int yBase = khBase + nh;
    int eBase = yBase + nv;
    int afBase = eBase + ne;
    int rfBase = afBase + nd;
    int ahBase = rfBase + nd;
    int rhBase = ahBase + nhv;
    int ncols = rhBase + nhv;

    vector<int64_t> lo(ncols, 0), hi(ncols, 0);
    vector<uint8_t> has_hi(ncols, 0), is_tau(ncols, 0);
    for (int fi = 0; fi < nf; ++fi) {
        int k = (int)P.finals[fi].size();
        lo[fi] = (k == 4) ? 205800 : (k == 5) ? 481900 : (k == 6) ? 712000 : 0;
        hi[fi] = AZ_TGT_SC; has_hi[fi] = 1; is_tau[fi] = 1;
        for (int j = 0; j < k; ++j) {
            int afc = afBase + fOff[fi] + j, rfc = rfBase + fOff[fi] + j;
            lo[afc] = (k == 3) ? 852000 : 1150000;
            hi[afc] = (k == 3) ? 1893000 : 3141593;
            has_hi[afc] = 1;
            lo[rfc] = (k == 3) ? 852000 : 1150000;
            hi[rfc] = (k == 3) ? 2226000 : 3693000;
            has_hi[rfc] = 1;
        }
    }
    for (int hi_i = 0; hi_i < nh; ++hi_i) {
        lo[nf + hi_i] = 0; hi[nf + hi_i] = AZ_TGT_SC; has_hi[nf + hi_i] = 1; is_tau[nf + hi_i] = 1;
        lo[khBase + hi_i] = 0; has_hi[khBase + hi_i] = 0;
        for (size_t j = 0; j < P.holes[hi_i].size(); ++j) {
            int ahc = ahBase + hOff[hi_i] + (int)j, rhc = rhBase + hOff[hi_i] + (int)j;
            lo[ahc] = 852000; hi[ahc] = AZ_TWO_PI_HI; has_hi[ahc] = 1;
            lo[rhc] = 852000; hi[rhc] = 7386000; has_hi[rhc] = 1;
        }
    }
    for (int v = 0; v < nv; ++v) { lo[yBase + v] = 2000000; hi[yBase + v] = 2520000; has_hi[yBase + v] = 1; }
    for (int e = 0; e < ne; ++e) { lo[eBase + e] = 2000000; hi[eBase + e] = 2520000; has_hi[eBase + e] = 1; }

    vector<AzRow> rows;
    auto add = [&](int kind, int arg, vector<AzTerm> tm, int64_t rhs) {
        rows.push_back({kind, arg, std::move(tm), rhs});
    };

    for (int v = 0; v < nv; ++v) {
        vector<AzTerm> atm, rtm, ftm, tritm, tqtm;
        for (int fi = 0; fi < nf; ++fi) {
            int k = (int)P.finals[fi].size();
            for (int j = 0; j < k; ++j) if (P.finals[fi][j] == v) {
                atm.push_back({afBase + fOff[fi] + j, AZ_SC});
                rtm.push_back({rfBase + fOff[fi] + j, AZ_SC});
                ftm.push_back({fi, AZ_SC});
                if (k == 3) tritm.push_back({fi, AZ_SC});
                if (k <= 4) tqtm.push_back({fi, AZ_SC});
            }
        }
        for (int hi_i = 0; hi_i < nh; ++hi_i) {
            for (size_t j = 0; j < P.holes[hi_i].size(); ++j) if (P.holes[hi_i][j] == v) {
                atm.push_back({ahBase + hOff[hi_i] + (int)j, AZ_SC});
                rtm.push_back({rhBase + hOff[hi_i] + (int)j, AZ_SC});
                ftm.push_back({nf + hi_i, AZ_SC});
            }
        }
        if (!atm.empty()) {
            add(0, v, atm, AZ_TWO_PI_LO);
            vector<AzTerm> natm = atm; for (auto& t : natm) t.coef = -t.coef;
            add(1, v, natm, -AZ_TWO_PI_HI);
            vector<AzTerm> rlo = rtm; rlo.push_back({yBase + v, -2120329});
            add(2, v, rlo, 6283185LL - 2LL * 2120329LL);
            vector<AzTerm> rhi = rtm; for (auto& t : rhi) t.coef = -t.coef; rhi.push_back({yBase + v, 2120330});
            add(3, v, rhi, -6283186LL + 2LL * 2120330LL);
        }
        if (st.minW[v] > st.placedFS[v]) {
            add(4, v, ftm, (int64_t)st.minW[v] * 100LL);
        }
        if (maxFace >= 5 && st.hOcc[v] == 0 && (st.r5[v] + st.r6[v] > 0)) {
            int te = tri_excess_s7(st.t[v], st.q[v], st.r5[v], st.r6[v]);
            if (te > 0 && !tritm.empty()) add(5, v, tritm, (int64_t)te * 100LL);
            int tqe = tq_excess_s7(st.t[v], st.q[v], st.r5[v], st.r6[v]);
            if (tqe > 0 && !tqtm.empty()) add(6, v, tqtm, (int64_t)tqe * 100LL);
        }
    }

    for (int fi = 0; fi < nf; ++fi) {
        const auto& f = P.finals[fi];
        int k = (int)f.size();
        vector<AzTerm> tlo, thi;
        tlo.push_back({fi, AZ_SC}); thi.push_back({fi, -AZ_SC});
        for (int j = 0; j < k; ++j) {
            int rc = rfBase + fOff[fi] + j;
            tlo.push_back({rc, -AZ_SC}); thi.push_back({rc, AZ_SC});
        }
        add(7, fi, tlo, -(int64_t)(k - 2) * AZ_PI_S0_HI);
        add(8, fi, thi, (int64_t)(k - 2) * AZ_PI_S0_LO);
        for (int j = 0; j < k; ++j) {
            int v = f[j], vn = f[(j + 1) % k], vp = f[(j + k - 1) % k];
            int ac = afBase + fOff[fi] + j, rc = rfBase + fOff[fi] + j;
            int e1 = eBase + az_eidx(v, vn), e2 = eBase + az_eidx(v, vp);
            int darg = fi * 8 + j;
            if (k == 3) {
                add(9, darg, {{fi, AZ_SC}, {ac, 626000}}, 770000);
                add(10, darg, {{fi, AZ_SC}, {ac, -259000}}, -320000);
                add(11, darg, {{fi, AZ_SC}, {ac, -507000}}, -724000);
                add(12, darg, {{fi, AZ_SC}, {yBase + v, -180000}, {yBase + vn, -180000}, {yBase + vp, -180000}, {e1, -125000}, {e2, -125000}}, -1581000);
                add(13, darg, {{rc, AZ_SC}, {yBase + vn, 363900}, {yBase + vp, 363900}, {e1, 363900}, {e2, 363900}, {yBase + v, -600000}}, 2942000);
                add(14, darg, {{rc, AZ_SC}, {ac, -AZ_SC}, {yBase + v, -287515}}, -575030);
                add(15, darg, {{rc, -AZ_SC}, {ac, AZ_SC}, {yBase + v, 638816}}, 1277632);
            } else {
                if (k == 4) {
                    add(16, darg, {{fi, AZ_SC}, {ac, 757300}}, 1433000);
                    add(17, darg, {{fi, AZ_SC}, {ac, -453000}}, -777000);
                }
                add(18, darg, {{ac, AZ_SC}, {yBase + vn, 402000}, {yBase + vp, 402000}, {e1, 402000}, {e2, 402000}, {yBase + v, -315000}}, 4215000);
                add(14, darg, {{rc, AZ_SC}, {ac, -AZ_SC}, {yBase + v, -388079}}, -776158);
                add(15, darg, {{rc, -AZ_SC}, {ac, AZ_SC}, {yBase + v, 1060169}}, 2120338);
            }
        }
    }

    for (int hi_i = 0; hi_i < nh; ++hi_i) {
        const auto& h = P.holes[hi_i];
        int lh = (int)h.size();
        vector<AzTerm> htm;
        htm.push_back({nf + hi_i, AZ_SC});
        htm.push_back({khBase + hi_i, AZ_TWO_S0_HI});
        for (int j = 0; j < lh; ++j) {
            int ac = ahBase + hOff[hi_i] + j, rc = rhBase + hOff[hi_i] + j;
            int v = h[j];
            htm.push_back({rc, -AZ_SC});
            int harg = hi_i * 16 + j;
            add(20, harg, {{rc, AZ_SC}, {ac, -AZ_SC}, {yBase + v, -287515}}, -575030);
            add(21, harg, {{rc, -AZ_SC}, {ac, AZ_SC}, {yBase + v, 2120330}}, 4240660);
        }
        add(19, hi_i, htm, -(int64_t)(lh - 2) * AZ_PI_S0_HI);
    }
    if (nh > 0 && nv <= 15) {
        vector<AzTerm> ktm;
        for (int hi_i = 0; hi_i < nh; ++hi_i) ktm.push_back({khBase + hi_i, -AZ_SC});
        add(22, 0, ktm, -(int64_t)(15 - nv) * AZ_SC);
    }
    if (rows.empty()) return "";

    glp_prob* lp = glp_create_prob();
    glp_set_obj_dir(lp, GLP_MIN);
    glp_add_cols(lp, ncols);
    for (int c = 0; c < ncols; ++c) {
        if (has_hi[c]) glp_set_col_bnds(lp, c + 1, GLP_DB, (double)lo[c] / 1e6, (double)hi[c] / 1e6);
        else glp_set_col_bnds(lp, c + 1, GLP_LO, (double)lo[c] / 1e6, 0.0);
        glp_set_obj_coef(lp, c + 1, is_tau[c] ? 1.0 : 0.0);
    }
    glp_add_rows(lp, (int)rows.size());
    vector<int> ia(1), ja(1); vector<double> ar(1);
    for (size_t i = 0; i < rows.size(); ++i) {
        glp_set_row_bnds(lp, (int)i + 1, GLP_LO, (double)rows[i].rhs / 1e6, 0.0);
        for (const auto& t : rows[i].tm) {
            ia.push_back((int)i + 1); ja.push_back(t.col + 1); ar.push_back((double)t.coef / 1e6);
        }
    }
    glp_load_matrix(lp, (int)ia.size() - 1, ia.data(), ja.data(), ar.data());
    glp_smcp parm; glp_init_smcp(&parm); parm.msg_lev = GLP_MSG_OFF;
    if (g_azim_use_dualp) parm.meth = GLP_DUALP;
    int rc = glp_simplex(lp, &parm);
    int gst = glp_get_status(lp);
    double opt_val = (rc == 0 && (gst == GLP_OPT || gst == GLP_FEAS)) ? glp_get_obj_val(lp) : 0.0;
    bool opt_ok = (rc == 0 && (gst == GLP_OPT || gst == GLP_FEAS) && opt_val >= 1.540659 + 1e-7);
    bool infeas = (gst == GLP_NOFEAS || gst == GLP_INFEAS);
    if (!opt_ok && !infeas) { glp_delete_prob(lp); g_azim_cache.emplace(ckey, ""); return ""; }
    vector<double> rdual(rows.size(), 0.0);
    if (opt_ok) {
        for (size_t i = 0; i < rows.size(); ++i) rdual[i] = max(0.0, glp_get_row_dual(lp, (int)i + 1));
    }
    glp_delete_prob(lp);

    auto az_row_cost = [&](int kind) -> int {
        if (kind == 12 || kind == 13 || kind == 18) return 6;
        if (kind == 14 || kind == 15) return 3;
        if (kind == 7 || kind == 8) return 5;
        if (kind == 0 || kind == 1 || kind == 2 || kind == 3 || kind == 4) return 4;
        return 2;
    };
    auto solve_sparse_dual = [&](bool feas_only) -> vector<double> {
        int nr = (int)rows.size();
        double target = feas_only ? 1.6 : (opt_val > 1.542 ? min(1.540659 + 0.008, 1.540659 + 0.25 * (opt_val - 1.540659)) : 1.540665);
        vector<double> w(nr);
        for (int i = 0; i < nr; ++i) w[i] = (double)az_row_cost(rows[i].kind);
        vector<vector<pair<int, double>>> col_rows(ncols);
        for (int i = 0; i < nr; ++i)
            for (const auto& t : rows[i].tm)
                col_rows[t.col].push_back({i, (double)t.coef / 1e6});
        vector<double> best_y;
        double best_sc = 1e18;
        int rounds = (g_azim_sparse >= 2) ? 4 : 1;
        for (int round = 0; round < rounds; ++round) {
            glp_prob* dlp = glp_create_prob();
            glp_set_obj_dir(dlp, GLP_MIN);
            glp_add_cols(dlp, nr + 2 * ncols);
            for (int i = 0; i < nr; ++i) {
                glp_set_col_bnds(dlp, i + 1, GLP_LO, 0.0, 0.0);
                glp_set_obj_coef(dlp, i + 1, w[i]);
            }
            for (int c = 0; c < ncols; ++c) {
                glp_set_col_bnds(dlp, nr + c + 1, GLP_LO, 0.0, 0.0);
                glp_set_obj_coef(dlp, nr + c + 1, 0.0);
                if (has_hi[c]) glp_set_col_bnds(dlp, nr + ncols + c + 1, GLP_LO, 0.0, 0.0);
                else glp_set_col_bnds(dlp, nr + ncols + c + 1, GLP_FX, 0.0, 0.0);
                glp_set_obj_coef(dlp, nr + ncols + c + 1, 0.0);
            }
            glp_add_rows(dlp, ncols + 1);
            vector<int> dia(1), dja(1); vector<double> dar(1);
            for (int c = 0; c < ncols; ++c) {
                double rhs = (!feas_only && is_tau[c]) ? 1.0 : 0.0;
                glp_set_row_bnds(dlp, c + 1, GLP_FX, rhs, rhs);
                for (auto [ri, cf] : col_rows[c]) {
                    dia.push_back(c + 1); dja.push_back(ri + 1); dar.push_back(cf);
                }
                dia.push_back(c + 1); dja.push_back(nr + c + 1); dar.push_back(1.0);
                if (has_hi[c]) {
                    dia.push_back(c + 1); dja.push_back(nr + ncols + c + 1); dar.push_back(-1.0);
                }
            }
            int ri_obj = ncols + 1;
            glp_set_row_bnds(dlp, ri_obj, GLP_LO, target, 0.0);
            for (int i = 0; i < nr; ++i) {
                dia.push_back(ri_obj); dja.push_back(i + 1); dar.push_back((double)rows[i].rhs / 1e6);
            }
            for (int c = 0; c < ncols; ++c) {
                dia.push_back(ri_obj); dja.push_back(nr + c + 1); dar.push_back((double)lo[c] / 1e6);
                if (has_hi[c]) {
                    dia.push_back(ri_obj); dja.push_back(nr + ncols + c + 1); dar.push_back(-(double)hi[c] / 1e6);
                }
            }
            glp_load_matrix(dlp, (int)dia.size() - 1, dia.data(), dja.data(), dar.data());
            glp_smcp dp; glp_init_smcp(&dp); dp.msg_lev = GLP_MSG_OFF;
            dp.meth = GLP_DUALP;
            int drc = glp_simplex(dlp, &dp);
            int dst = glp_get_status(dlp);
            if (drc != 0 || (dst != GLP_OPT && dst != GLP_FEAS)) { glp_delete_prob(dlp); break; }
            vector<double> cur(nr, 0.0);
            double sc = 0.0;
            for (int i = 0; i < nr; ++i) {
                cur[i] = max(0.0, glp_get_col_prim(dlp, i + 1));
                if (cur[i] > 1e-6) sc += (double)az_row_cost(rows[i].kind);
            }
            glp_delete_prob(dlp);
            if (sc < best_sc) { best_sc = sc; best_y = cur; }
            for (int i = 0; i < nr; ++i) w[i] = (double)az_row_cost(rows[i].kind) / (cur[i] + 0.03);
        }
        return best_y;
    };

    auto encode_cand = [&](uint64_t D, vector<uint64_t> y, int& out_nnz, long long& out_bits, int64_t& out_macc, long long& out_slots) -> string {
        if (g_azim_sparse >= 2) {
            vector<int> idx;
            for (size_t i = 0; i < rows.size(); ++i) if (y[i] > 0) idx.push_back((int)i);
            sort(idx.begin(), idx.end(), [&](int a, int b) {
                int ca = az_row_cost(rows[a].kind), cb = az_row_cost(rows[b].kind);
                if (ca != cb) return ca > cb;
                return y[a] < y[b];
            });
            for (int i : idx) {
                uint64_t old = y[i]; y[i] = 0;
                int64_t tmp_acc = 0;
                if (!az_verify_farkas_exact(ncols, lo, hi, has_hi, is_tau, rows, D, y, tmp_acc)) y[i] = old;
            }
        }
        uint64_t g = D;
        for (uint64_t v : y) if (v > 0) g = az_gcd(g, v);
        if (g > 1) { D /= g; for (uint64_t& v : y) v /= g; }
        int64_t macc = 0;
        if (!az_verify_farkas_exact(ncols, lo, hi, has_hi, is_tau, rows, D, y, macc)) return "";
        uint64_t max_y = 0; int nnz = 0; long long slots = 0;
        for (size_t i = 0; i < rows.size(); ++i) if (y[i] > 0) {
            nnz++; if (y[i] > max_y) max_y = y[i];
            slots += (long long)rows[i].tm.size();
        }
        if (nnz == 0) return "";
        int mb = 1;
        while (mb < 32 && (1ULL << mb) <= max_y) mb++;
        if ((1ULL << mb) <= max_y) return "";
        uint64_t mbase = 1ULL << mb;
        vector<pair<uint64_t, uint64_t>> flds;
        flds.push_back({5, 8});
        flds.push_back({0, 4294967296ULL});
        flds.push_back({D, 4294967296ULL});
        flds.push_back({(uint64_t)mb, 64ULL});
        long long bits = 3 + 32 + 32 + 6 + (long long)nnz * (5 + 8 + mb);
        for (size_t i = 0; i < rows.size(); ++i) {
            if (y[i] == 0) continue;
            flds.push_back({(uint64_t)rows[i].kind, 32ULL});
            flds.push_back({(uint64_t)rows[i].arg, 256ULL});
            flds.push_back({y[i], mbase});
        }
        out_nnz = nnz; out_bits = bits; out_macc = macc; out_slots = slots;
        return pack_fields(flds).to_dec();
    };

    auto try_pack_best = [&](const vector<double>& dv, long long& best_score, string& best_s,
                             int& best_nnz, long long& best_bits, uint64_t& best_D, int64_t& best_acc) {
        static const uint64_t cand_D[] = {1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 30, 40, 50, 60, 100, 200, 500, 1000, 10000, 100000, 1000000, 10000000};
        for (uint64_t D : cand_D) {
            vector<uint64_t> y(rows.size(), 0);
            int nnz = 0;
            for (size_t i = 0; i < rows.size(); ++i) {
                double v = dv[i] * (double)D;
                if (v > 0.5 && v < 1e12) { y[i] = (uint64_t)llround(v); if (y[i] > 0) nnz++; }
            }
            if (nnz == 0) continue;
            int64_t macc = 0;
            if (az_verify_farkas_exact(ncols, lo, hi, has_hi, is_tau, rows, D, y, macc)) {
                int on = 0; long long ob = 0, os = 0; int64_t oa = 0;
                string s = encode_cand(D, std::move(y), on, ob, oa, os);
                if (!s.empty()) {
                    long long sc = on * 16 + os * 4 + ob / 64;
                    if (sc < best_score) { best_score = sc; best_s = std::move(s); best_nnz = on; best_bits = ob; best_D = D; best_acc = oa; }
                    break;
                }
            }
        }
    };

    auto try_pack = [&](const vector<double>& dv) -> string {
        static const uint64_t cand_D[] = {10, 100, 1000, 10000, 100000, 1000000, 10000000};
        for (uint64_t D : cand_D) {
            vector<uint64_t> y(rows.size(), 0);
            uint64_t max_y = 0; int nnz = 0;
            for (size_t i = 0; i < rows.size(); ++i) {
                double v = dv[i] * (double)D;
                if (v > 0.5 && v < 1e12) {
                    y[i] = (uint64_t)llround(v);
                    if (y[i] > 0) { nnz++; if (y[i] > max_y) max_y = y[i]; }
                }
            }
            if (nnz == 0) continue;
            int64_t macc = 0;
            if (az_verify_farkas_exact(ncols, lo, hi, has_hi, is_tau, rows, D, y, macc)) {
                int mb = 1;
                while (mb < 32 && (1ULL << mb) <= max_y) mb++;
                if ((1ULL << mb) <= max_y) continue;
                uint64_t mbase = 1ULL << mb;
                vector<pair<uint64_t, uint64_t>> flds;
                flds.push_back({5, 8});
                flds.push_back({0, 4294967296ULL});
                flds.push_back({D, 4294967296ULL});
                flds.push_back({(uint64_t)mb, 64ULL});
                long long bits = 3 + 32 + 32 + 6 + (long long)nnz * (5 + 8 + mb);
                for (size_t i = 0; i < rows.size(); ++i) {
                    if (y[i] == 0) continue;
                    flds.push_back({(uint64_t)rows[i].kind, 32ULL});
                    flds.push_back({(uint64_t)rows[i].arg, 256ULL});
                    flds.push_back({y[i], mbase});
                }
                g_azim_hits++;
                if (is_complete) g_azim_closed_hits++; else g_azim_open_hits++;
                g_azim_max_nnz = max(g_azim_max_nnz, (long long)nnz);
                g_azim_max_D = max(g_azim_max_D, (long long)D);
                g_azim_max_acc = max(g_azim_max_acc, (long long)macc);
                g_azim_max_bits = max(g_azim_max_bits, bits);
                return pack_fields(flds).to_dec();
            }
        }
        return "";
    };

    if (g_azim_sparse > 0 && (opt_ok || infeas)) {
        long long best_sc = (1LL << 60), best_bits = 0;
        string best_s; int best_nnz = 0; uint64_t best_D = 0; int64_t best_acc = 0;
        if (opt_ok) try_pack_best(rdual, best_sc, best_s, best_nnz, best_bits, best_D, best_acc);
        auto sy = solve_sparse_dual(!opt_ok);
        if (!sy.empty()) try_pack_best(sy, best_sc, best_s, best_nnz, best_bits, best_D, best_acc);
        if (!best_s.empty()) {
            g_azim_hits++;
            if (is_complete) g_azim_closed_hits++; else g_azim_open_hits++;
            g_azim_max_nnz = max(g_azim_max_nnz, (long long)best_nnz);
            g_azim_max_D = max(g_azim_max_D, (long long)best_D);
            g_azim_max_acc = max(g_azim_max_acc, (long long)best_acc);
            g_azim_max_bits = max(g_azim_max_bits, best_bits);
            g_azim_cache.emplace(ckey, best_s);
            return best_s;
        }
    } else if (opt_ok) {
        string s = try_pack(rdual);
        if (!s.empty()) { g_azim_cache.emplace(ckey, s); return s; }
    }
    glp_prob* lp2 = glp_create_prob();
    glp_set_obj_dir(lp2, GLP_MIN);
    glp_add_cols(lp2, ncols + 1);
    for (int c = 0; c < ncols; ++c) {
        if (has_hi[c]) glp_set_col_bnds(lp2, c + 1, GLP_DB, (double)lo[c] / 1e6, (double)hi[c] / 1e6);
        else glp_set_col_bnds(lp2, c + 1, GLP_LO, (double)lo[c] / 1e6, 0.0);
        glp_set_obj_coef(lp2, c + 1, 0.0);
    }
    glp_set_col_bnds(lp2, ncols + 1, GLP_LO, 0.0, 0.0);
    glp_set_obj_coef(lp2, ncols + 1, 1.0);
    glp_add_rows(lp2, (int)rows.size() + 1);
    vector<int> ia2(1), ja2(1); vector<double> ar2(1);
    for (size_t i = 0; i < rows.size(); ++i) {
        glp_set_row_bnds(lp2, (int)i + 1, GLP_LO, (double)rows[i].rhs / 1e6, 0.0);
        for (const auto& t : rows[i].tm) {
            ia2.push_back((int)i + 1); ja2.push_back(t.col + 1); ar2.push_back((double)t.coef / 1e6);
        }
        ia2.push_back((int)i + 1); ja2.push_back(ncols + 1); ar2.push_back(1.0);
    }
    int ri = (int)rows.size() + 1;
    glp_set_row_bnds(lp2, ri, GLP_LO, -(double)AZ_TGT_SC / 1e6, 0.0);
    for (int c = 0; c < ncols; ++c) if (is_tau[c]) { ia2.push_back(ri); ja2.push_back(c + 1); ar2.push_back(-1.0); }
    ia2.push_back(ri); ja2.push_back(ncols + 1); ar2.push_back(1.0);
    glp_load_matrix(lp2, (int)ia2.size() - 1, ia2.data(), ja2.data(), ar2.data());
    glp_smcp parm2; glp_init_smcp(&parm2); parm2.msg_lev = GLP_MSG_OFF;
    if (g_azim_use_dualp) parm2.meth = GLP_DUALP;
    int rc2 = glp_simplex(lp2, &parm2);
    int st2 = glp_get_status(lp2);
    if (rc2 == 0 && (st2 == GLP_OPT || st2 == GLP_FEAS) && glp_get_obj_val(lp2) > 1e-7) {
        double wt = max(0.0, glp_get_row_dual(lp2, ri));
        if (wt > 1e-12) {
            vector<double> dnorm(rows.size());
            for (size_t i = 0; i < rows.size(); ++i) dnorm[i] = max(0.0, glp_get_row_dual(lp2, (int)i + 1)) / wt;
            glp_delete_prob(lp2);
            string s = try_pack(dnorm);
            g_azim_cache.emplace(ckey, s);
            return s;
        }
    }
    glp_delete_prob(lp2);
    g_azim_cache.emplace(ckey, "");
    return "";
}

static string try_prune_word(const PeelState& P, int maxFace, bool is_complete) {
    VStats st = compute_stats(P, maxFace);
    // 1. Face squander >= 15410 -> tag 2, sub 0
    if (st.fsq >= TGT) {
        return to_string(2 + 8 * 0);
    }
    // 2. Closed nv < 13 or nv > 15 -> tag 2, sub 1
    if (P.holes.empty() && (P.nv < 13 || P.nv > 15)) {
        return to_string(2 + 8 * 1);
    }
    // 3. Single vertex -> tag 2, sub 2
    for (int v = 0; v < P.nv; ++v) {
        if (st.fsq + st.minW[v] >= TGT + st.placedFS[v]) {
            uint64_t word = 2 + 8 * (2 + 4 * (uint64_t)v);
            return to_string(word);
        }
    }
    // 4. Disjoint pair -> tag 2, sub 3
    uint32_t fmask[16] = {0};
    uint32_t hmask[16] = {0};
    for (size_t fi = 0; fi < P.finals.size(); ++fi)
        for (int v : P.finals[fi]) fmask[v] |= (1u << fi);
    for (size_t hi = 0; hi < P.holes.size(); ++hi)
        for (int v : P.holes[hi]) hmask[v] |= (1u << hi);
    for (int u = 0; u < P.nv; ++u) {
        if (st.minW[u] <= st.placedFS[u]) continue;
        for (int v = u + 1; v < P.nv; ++v) {
            if (st.minW[v] <= st.placedFS[v]) continue;
            if ((fmask[u] & fmask[v]) == 0 && (hmask[u] & hmask[v]) == 0) {
                if (st.fsq + st.minW[u] + st.minW[v] >= TGT + st.placedFS[u] + st.placedFS[v]) {
                    uint64_t word = 2 + 8 * (3 + 4 * ((uint64_t)u + 16 * (uint64_t)v));
                    return to_string(word);
                }
            }
        }
    }
    // 5. Greedy independent set -> tag 3 (D=1 mask)!
    int order[16];
    for (int i = 0; i < P.nv; ++i) order[i] = i;
    sort(order, order + P.nv, [&](int a, int b) {
        return (st.minW[a] - st.placedFS[a]) > (st.minW[b] - st.placedFS[b]);
    });
    uint32_t uf = 0, uh = 0, mask = 0;
    int is_sum = st.fsq;
    vector<DualEntry> is_duals;
    for (int i = 0; i < P.nv; ++i) {
        int v = order[i];
        int add = st.minW[v] - st.placedFS[v];
        if (add <= 0) break;
        if ((uf & fmask[v]) == 0 && (uh & hmask[v]) == 0) {
            uf |= fmask[v]; uh |= hmask[v];
            is_sum += add;
            mask |= (1u << v);
            is_duals.push_back({0, v, 1});
            if (is_sum >= TGT) {
                assert(verify_farkas(P, st, 1, is_duals));
                return to_string(3 + 8 * (uint64_t)mask);
            }
        }
    }
    // Quick skip before LP if sum of all positive adds < TGT
    int nclosed = 0;
    long long sum_add = 0;
    for (int v = 0; v < P.nv; ++v) {
        if (st.hOcc[v] == 0) {
            nclosed++;
            int te = tri_excess_s7(st.t[v], st.q[v], st.r5[v], st.r6[v]);
            if (te > 0) sum_add += te;
            int tqe = tq_excess_s7(st.t[v], st.q[v], st.r5[v], st.r6[v]);
            if (tqe > 2058 * st.q[v]) sum_add += (tqe - 2058 * st.q[v]);
        }
        if (st.minW[v] > st.placedFS[v]) sum_add += (st.minW[v] - st.placedFS[v]);
    }
    if (!is_complete && (nclosed == 0 || st.fsq + sum_add < TGT)) return try_prune_azim_tau(P, st, maxFace, is_complete);

    // 6. Full Unified Open-Hole + Closed-Vertex (All + Tri + TQ) Farkas LP via GLPK!
    int nf = (int)P.finals.size(), nh = (int)P.holes.size();
    vector<int> row_kind;
    vector<int> row_v;
    vector<vector<int>> row_cols;
    vector<int> row_rhs;
    for (int v = 0; v < P.nv; ++v) {
        if (st.minW[v] > st.placedFS[v]) {
            vector<int> cols;
            for (int fi = 0; fi < nf; ++fi)
                if (find(P.finals[fi].begin(), P.finals[fi].end(), v) != P.finals[fi].end())
                    cols.push_back(fi);
            for (int hi = 0; hi < nh; ++hi)
                if (find(P.holes[hi].begin(), P.holes[hi].end(), v) != P.holes[hi].end())
                    cols.push_back(nf + hi);
            row_kind.push_back(0);
            row_v.push_back(v);
            row_cols.push_back(std::move(cols));
            row_rhs.push_back(st.minW[v]);
        }
        if (maxFace >= 5 && st.hOcc[v] == 0 && (st.r5[v] + st.r6[v] > 0)) {
            int te = tri_excess_s7(st.t[v], st.q[v], st.r5[v], st.r6[v]);
            if (te > 0) {
                vector<int> cols;
                for (int fi = 0; fi < nf; ++fi)
                    if (P.finals[fi].size() == 3 &&
                        find(P.finals[fi].begin(), P.finals[fi].end(), v) != P.finals[fi].end())
                        cols.push_back(fi);
                row_kind.push_back(1);
                row_v.push_back(v);
                row_cols.push_back(std::move(cols));
                row_rhs.push_back(te);
            }
            int tqe = tq_excess_s7(st.t[v], st.q[v], st.r5[v], st.r6[v]);
            if (tqe > 0) {
                vector<int> cols;
                for (int fi = 0; fi < nf; ++fi)
                    if (P.finals[fi].size() <= 4 &&
                        find(P.finals[fi].begin(), P.finals[fi].end(), v) != P.finals[fi].end())
                        cols.push_back(fi);
                row_kind.push_back(2);
                row_v.push_back(v);
                row_cols.push_back(std::move(cols));
                row_rhs.push_back(tqe);
            }
        }
    }
    if (row_v.empty()) return try_prune_azim_tau(P, st, maxFace, is_complete);

    glp_prob* lp = glp_create_prob();
    glp_set_obj_dir(lp, GLP_MIN);
    glp_add_cols(lp, nf + nh);
    for (int f = 0; f < nf; ++f) {
        glp_set_col_bnds(lp, f + 1, GLP_LO, (double)faceW((int)P.finals[f].size()), 0.0);
        glp_set_obj_coef(lp, f + 1, 1.0);
    }
    for (int h = 0; h < nh; ++h) {
        glp_set_col_bnds(lp, nf + h + 1, GLP_LO, 0.0, 0.0);
        glp_set_obj_coef(lp, nf + h + 1, 1.0);
    }
    glp_add_rows(lp, (int)row_v.size());
    vector<int> ia(1), ja(1);
    vector<double> ar(1);
    for (size_t ri = 0; ri < row_v.size(); ++ri) {
        glp_set_row_bnds(lp, (int)ri + 1, GLP_LO, (double)row_rhs[ri], 0.0);
        for (int ci : row_cols[ri]) {
            ia.push_back((int)ri + 1);
            ja.push_back(ci + 1);
            ar.push_back(1.0);
        }
    }
    glp_load_matrix(lp, (int)ia.size() - 1, ia.data(), ja.data(), ar.data());
    glp_smcp parm; glp_init_smcp(&parm); parm.msg_lev = GLP_MSG_OFF;
    glp_simplex(lp, &parm);
    double opt = glp_get_obj_val(lp);
    if (opt < TGT - 1e-6) {
        glp_delete_prob(lp);
        return try_prune_azim_tau(P, st, maxFace, is_complete);
    }
    if (opt < TGT + 1e-4) {
        glp_exact(lp, &parm);
        opt = glp_get_obj_val(lp);
        if (opt < TGT - 1e-9) {
            glp_delete_prob(lp);
            return try_prune_azim_tau(P, st, maxFace, is_complete);
        }
    }
    vector<double> rdual(row_v.size());
    for (size_t ri = 0; ri < row_v.size(); ++ri)
        rdual[ri] = max(0.0, glp_get_row_dual(lp, (int)ri + 1));
    glp_delete_prob(lp);

    // Try exact rational scaling `D` from smallest to largest!
    static const int cand_D[] = {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120, 360, 1000, 10000, 100000, 1000000};
    for (int D : cand_D) {
        vector<DualEntry> duals;
        for (size_t ri = 0; ri < row_v.size(); ++ri) {
            uint64_t y = (uint64_t)llround(rdual[ri] * D);
            if (y > 0) duals.push_back({row_kind[ri], row_v[ri], y});
        }
        // If column overflow due to rounding, floor instead of round:
        if (!verify_farkas(P, st, D, duals)) {
            duals.clear();
            for (size_t ri = 0; ri < row_v.size(); ++ri) {
                uint64_t y = (uint64_t)floor(rdual[ri] * D + 1e-12);
                if (y > 0) duals.push_back({row_kind[ri], row_v[ri], y});
            }
        }
        if (verify_farkas(P, st, D, duals)) {
            // Pack as tag 3 (D=1 unit, all kind=0), tag 4 (D<64, all y<256), or tag 5 (large)!
            bool all_unit = (D == 1);
            bool all_small = (D < 64);
            for (const auto& de : duals) {
                if (de.y != 1 || de.kind != 0) all_unit = false;
                if (de.y >= 256) all_small = false;
            }
            if (all_unit) {
                uint64_t m = 0;
                for (const auto& de : duals) m |= (1ULL << de.v);
                return to_string(3 + 8 * m);
            } else if (all_small) {
                vector<pair<uint64_t, uint64_t>> flds;
                flds.push_back({4, 8});
                flds.push_back({(uint64_t)D, 64});
                if (maxFace >= 5 || g_use_s7a) {
                    for (const auto& de : duals)
                        flds.push_back({(uint64_t)de.v + 16ULL * (uint64_t)de.kind + 64ULL * de.y, 16384ULL});
                } else {
                    for (const auto& de : duals)
                        flds.push_back({(uint64_t)de.v + 16ULL * de.y, 4096ULL});
                }
                return pack_fields(flds).to_dec();
            } else {
                vector<pair<uint64_t, uint64_t>> flds;
                flds.push_back({5, 8});
                flds.push_back({(uint64_t)D, 4294967296ULL});
                if (maxFace >= 5 || g_use_s7a) {
                    for (const auto& de : duals)
                        flds.push_back({(uint64_t)de.v + 16ULL * (uint64_t)de.kind + 64ULL * de.y, 274877906944ULL});
                } else {
                    for (const auto& de : duals)
                        flds.push_back({(uint64_t)de.v + 16ULL * de.y, 68719476736ULL});
                }
                return pack_fields(flds).to_dec();
            }
        }
    }
    return try_prune_azim_tau(P, st, maxFace, is_complete);
}

// ---- Exact `staticPeelSuccs` matching `Defs.lean` ORDER FOR ORDER ----
static vector<int> rotate_vec(const vector<int>& l, int k) {
    int n = (int)l.size();
    if (n == 0) return {};
    k %= n;
    vector<int> out(n);
    for (int i = 0; i < n; ++i) out[i] = l[(k + i) % n];
    return out;
}

static vector<int> arc_slice(const vector<int>& C, int iStart, int iEnd) {
    int m = (int)C.size();
    vector<int> out;
    for (int idx = iStart; idx <= iEnd; ++idx) out.push_back(C[idx % m]);
    return out;
}

struct PeelSpec {
    vector<pair<int, int>> contacts; // (ci, p)
    int pClose = 0;
};

static void gen_specs_aux(int maxFace, int maxVerts, const PeelState& P, const vector<int>& C,
                          int m, int fuel, int lastCi, int curLen, int curFresh,
                          vector<pair<int, int>>& curContacts, vector<PeelSpec>& out) {
    if (fuel == 0) return;
    // 1. closeSpecs FIRST (exact match to `validPeelSpecsAux`!)
    if (curLen <= maxFace && P.nv + curFresh <= maxVerts) {
        int minP = (curLen < 3) ? (3 - curLen) : 0;
        int remF = maxFace - curLen;
        int remV = maxVerts - (P.nv + curFresh);
        int maxP = min(remF, remV);
        if (minP <= maxP) {
            for (int p = minP; p <= maxP; ++p) {
                if (p == 0 && lastCi + 1 < m && P.has_edge(C[lastCi], C[0])) continue;
                out.push_back({curContacts, p});
            }
        }
    }
    // 2. contSpecs SECOND (exact match to `validPeelSpecsAux`!)
    if (curLen + 1 <= maxFace && P.nv + curFresh <= maxVerts && lastCi + 1 < m) {
        for (int nextCi = lastCi + 1; nextCi < m; ++nextCi) {
            int remF2 = maxFace - (curLen + 1);
            int remV2 = maxVerts - (P.nv + curFresh);
            int maxP2 = min(remF2, remV2);
            for (int p = 0; p <= maxP2; ++p) {
                if (p == 0 && lastCi + 1 < nextCi && P.has_edge(C[lastCi], C[nextCi])) continue;
                curContacts.push_back({nextCi, p});
                gen_specs_aux(maxFace, maxVerts, P, C, m, fuel - 1, nextCi, curLen + p + 1, curFresh + p, curContacts, out);
                curContacts.pop_back();
            }
        }
    }
}

static PeelState apply_peel_spec(const PeelState& P, int holeIdx, int rot, const PeelSpec& sp) {
    vector<int> C = rotate_vec(P.holes[holeIdx], rot);
    int m = (int)C.size();
    PeelState ch;
    ch.finals = P.finals;
    ch.holes = P.holes;
    ch.holes.erase(ch.holes.begin() + holeIdx);
    memcpy(ch.height, P.height, sizeof(ch.height));

    int lastCi = 1, nextV = P.nv;
    vector<int> faceAcc = {C[0], C[1]};
    vector<vector<int>> subHoles;
    for (auto [ci, p] : sp.contacts) {
        int h_start = P.height[C[lastCi]], h_end = P.height[C[ci]];
        vector<int> fresh;
        for (int r = 0; r < p; ++r) {
            int vid = nextV + r;
            ch.height[vid] = (uint8_t)min(h_start + r + 1, h_end + (p - r));
            fresh.push_back(vid);
            faceAcc.push_back(vid);
        }
        faceAcc.push_back(C[ci]);
        if (!(p == 0 && ci == lastCi + 1)) {
            vector<int> sh = arc_slice(C, lastCi, ci);
            for (int r = p - 1; r >= 0; --r) sh.push_back(fresh[r]);
            subHoles.push_back(std::move(sh));
        }
        lastCi = ci;
        nextV += p;
    }
    int h_start = P.height[C[lastCi]], h_end = P.height[C[0]];
    vector<int> freshClose;
    for (int r = 0; r < sp.pClose; ++r) {
        int vid = nextV + r;
        ch.height[vid] = (uint8_t)min(h_start + r + 1, h_end + (sp.pClose - r));
        freshClose.push_back(vid);
        faceAcc.push_back(vid);
    }
    if (!(sp.pClose == 0 && m == lastCi + 1)) {
        vector<int> sh = arc_slice(C, lastCi, m);
        for (int r = sp.pClose - 1; r >= 0; --r) sh.push_back(freshClose[r]);
        subHoles.push_back(std::move(sh));
    }
    ch.nv = nextV + sp.pClose;
    // Exact match to `Defs.lean:91`: `newFace :: P.finals`!
    ch.finals.insert(ch.finals.begin(), std::move(faceAcc));
    for (auto& sh : subHoles) ch.holes.push_back(std::move(sh));
    return ch;
}

struct WitnessS7A {
    int vcl = 16;   // 0..15 active closed witness outside C; 16 = unused
    int veff = 16;  // 0..15 active non-C witness; 16 = unused
    int veff2 = 0;  // 0 = unused; u2+1 = active disjoint partner for veff (A1e)
};

static WitnessS7A pick_witnesses_s7a(int maxFace, const PeelState& P, int holeIdx, int rot) {
    vector<int> C = rotate_vec(P.holes[holeIdx], rot);
    bool inC[16] = {false};
    for (int v : C) if (v < 16) inC[v] = true;
    VStats pst = compute_stats(P, maxFace);
    int effMaxF = eff_split_max_face_s7(maxFace, pst.fsq);

    // 1. Best closed witness vcl (hOcc == 0, not in C, max s7V - placedFS > 0)
    int best_vcl = 16, best_vcl_exc = 0;
    for (int v = 0; v < P.nv; ++v) {
        if (inC[v] || pst.hOcc[v] != 0) continue;
        int ex = s7V(pst.t[v], pst.q[v], pst.r5[v], pst.r6[v]) - pst.placedFS[v];
        if (ex > best_vcl_exc) { best_vcl_exc = ex; best_vcl = v; }
    }
    int vcl_killed_k = 99;
    if (best_vcl < 16) {
        for (int k = 4; k <= effMaxF; ++k) {
            if (pst.fsq + faceW(k) + best_vcl_exc >= TGT) { vcl_killed_k = k; break; }
        }
    }

    // 2. Best single non-C witness veff (prefer killing smallest k >= 4)
    int best_veff = 16, best_k_killed = 99, best_veff_exc = 0;
    for (int v = 0; v < P.nv; ++v) {
        if (inC[v] || v == best_vcl) continue;
        int killed_k = 99;
        for (int k = 4; k <= effMaxF; ++k) {
            int fsqk = pst.fsq + faceW(k);
            int effk = eff_split_max_face_s7(maxFace, fsqk);
            int mw = min_vertex_weight(effk, pst.t[v], pst.q[v], pst.r5[v], pst.r6[v], pst.hOcc[v]);
            if (fsqk + mw >= TGT + pst.placedFS[v]) { killed_k = k; break; }
        }
        if (killed_k < 99) {
            int ex = pst.minW[v] - pst.placedFS[v];
            if (killed_k < best_k_killed || (killed_k == best_k_killed && ex > best_veff_exc)) {
                best_k_killed = killed_k; best_veff_exc = ex; best_veff = v;
            }
        }
    }

    // 3. Optional A1e: disjoint pair (u1, u2) outside C, ONLY if it kills a strictly smaller k than vcl & best_veff!
    int single_best_k = min(vcl_killed_k, best_k_killed);
    int best_pair_k = single_best_k;
    int pair_u1 = -1, pair_u2 = -1;
    if (g_use_pair_eff && effMaxF >= 4 && single_best_k > 4) {
        uint32_t fmask[16] = {0}, hmask[16] = {0};
        for (size_t fi = 0; fi < P.finals.size(); ++fi)
            for (int v : P.finals[fi]) fmask[v] |= (1u << fi);
        for (size_t hi = 0; hi < P.holes.size(); ++hi) {
            if ((int)hi == holeIdx) continue;
            for (int v : P.holes[hi]) hmask[v] |= (1u << hi);
        }
        for (int k = 4; k < best_pair_k && k <= effMaxF; ++k) {
            int fsqk = pst.fsq + faceW(k);
            int effk = eff_split_max_face_s7(maxFace, fsqk);
            int mwk[16];
            for (int v = 0; v < P.nv; ++v) {
                mwk[v] = inC[v] ? 0 : min_vertex_weight(effk, pst.t[v], pst.q[v], pst.r5[v], pst.r6[v], pst.hOcc[v]);
            }
            bool found = false;
            for (int u = 0; u < P.nv && !found; ++u) {
                if (inC[u] || mwk[u] <= pst.placedFS[u]) continue;
                for (int v = u + 1; v < P.nv; ++v) {
                    if (inC[v] || mwk[v] <= pst.placedFS[v]) continue;
                    if ((fmask[u] & fmask[v]) || (hmask[u] & hmask[v])) continue;
                    if (fsqk + mwk[u] + mwk[v] >= TGT + pst.placedFS[u] + pst.placedFS[v]) {
                        best_pair_k = k; pair_u1 = u; pair_u2 = v; found = true; break;
                    }
                }
            }
            if (found) break;
        }
    }
    if (pair_u1 >= 0) {
        return {best_vcl, pair_u1, pair_u2 + 1};
    }
    // If vcl already kills everything best_veff kills, skip veff (16) to save work in Lean!
    if (vcl_killed_k <= best_k_killed) best_veff = 16;
    return {best_vcl, best_veff, 0};
}

static vector<PeelState> static_peel_succs_prepruned(int maxFace, const PeelState& P, int holeIdx, int rot,
                                                     int& raw_spec_count, const WitnessS7A* wit_override = nullptr) {
    vector<int> C = rotate_vec(P.holes[holeIdx], rot);
    int m = (int)C.size();
    int c0 = (m > 0) ? C[0] : 0;
    int c1 = (m > 1) ? C[1] : 0;

    if (!g_use_s7a) {
        // Legacy exact match to `Checker.lean` / `CheckerS7.lean` (keeps Tri 100% bit-exact!)
        int fsqP = 0;
        int t0 = 0, q0 = 0, r50 = 0, r60 = 0;
        int t1 = 0, q1 = 0, r51 = 0, r61 = 0;
        for (const auto& f : P.finals) {
            int k = (int)f.size();
            fsqP += faceW(k);
            bool b0 = (find(f.begin(), f.end(), c0) != f.end());
            bool b1 = (find(f.begin(), f.end(), c1) != f.end());
            if (k == 3) { if (b0) t0++; if (b1) t1++; }
            else if (k == 4) { if (b0) q0++; if (b1) q1++; }
            else if (k == 5) { if (b0) r50++; if (b1) r51++; }
            else if (k == 6) { if (b0) r60++; if (b1) r61++; }
        }
        int effMaxF = eff_split_max_face_s7(maxFace, fsqP);

        bool c0Ok = (c0 < P.nv);
        bool c1Ok = (c1 < P.nv);
        int hRest0 = 0, hRest1 = 0;
        for (int hi = 0; hi < (int)P.holes.size(); ++hi) {
            if (hi == holeIdx) continue;
            const auto& h = P.holes[hi];
            if (find(h.begin(), h.end(), c0) != h.end()) hRest0++;
            if (find(h.begin(), h.end(), c1) != h.end()) hRest1++;
        }

        bool k_kill[7][2][2] = {{{false}}};
        int kCap = min(effMaxF, (maxFace >= 5) ? 6 : 4);
        for (int k = 3; k <= kCap; ++k) {
            int fsqk = fsqP + faceW(k);
            int nt0 = t0 + (k == 3), nq0 = q0 + (k == 4), nr50 = r50 + (k == 5), nr60 = r60 + (k == 6);
            int nt1 = t1 + (k == 3), nq1 = q1 + (k == 4), nr51 = r51 + (k == 5), nr61 = r61 + (k == 6);
            k_kill[k][0][0] = c0Ok && check_prune_known(maxFace, fsqk, nt0, nq0, nr50, nr60, hRest0);
            k_kill[k][0][1] = c0Ok && check_prune_known(maxFace, fsqk, nt0, nq0, nr50, nr60, hRest0 + 1);
            k_kill[k][1][0] = c1Ok && check_prune_known(maxFace, fsqk, nt1, nq1, nr51, nr61, hRest1);
            k_kill[k][1][1] = c1Ok && check_prune_known(maxFace, fsqk, nt1, nq1, nr51, nr61, hRest1 + 1);
        }

        auto killAll = [&](int k) {
            return (k_kill[k][0][0] && k_kill[k][0][1]) || (k_kill[k][1][0] && k_kill[k][1][1]);
        };
        int effClamped = effMaxF;
        if (maxFace >= 5) {
            if (effClamped == 6 && killAll(6)) effClamped = 5;
            if (effClamped == 5 && killAll(5)) effClamped = 4;
            if (effClamped == 4 && killAll(4)) effClamped = 3;
        } else {
            if (effClamped == 4 && killAll(4)) effClamped = 3;
        }
        if (effClamped == 3 && killAll(3)) {
            raw_spec_count = 0;
            return {};
        }

        vector<pair<int, int>> tmp;
        vector<PeelSpec> specs;
        gen_specs_aux(effClamped, 15, P, C, m, effClamped, 1, 2, 0, tmp, specs);
        raw_spec_count = (int)specs.size();

        vector<PeelState> res;
        res.reserve(specs.size());
        for (const auto& sp : specs) {
            int lastCi = 1, extraLen = 0;
            for (auto [ci, p] : sp.contacts) {
                lastCi = ci;
                extraLen += p + 1;
            }
            int k = 2 + extraLen + sp.pClose;
            bool c0Open = !(sp.pClose == 0 && m == lastCi + 1);
            bool c1Open = true;
            if (!sp.contacts.empty()) {
                if (sp.contacts[0].first == 2 && sp.contacts[0].second == 0) c1Open = false;
            } else {
                c1Open = !(sp.pClose == 0 && m == 2);
            }
            bool killed = false;
            if (k >= 3 && k <= kCap) {
                killed = k_kill[k][0][c0Open ? 1 : 0] || k_kill[k][1][c1Open ? 1 : 0];
            }
            if (killed) continue;
            PeelState child = apply_peel_spec(P, holeIdx, rot, sp);
            if (child.holes.empty() && (child.nv < 13 || child.nv > 15)) continue;
            res.push_back(std::move(child));
        }
        return res;
    }

    // ---- CheckerS7A exact 1-to-1 mirror (`runSplitS7A` in CheckerS7ASpec.lean) ----
    VStats pst = compute_stats(P, maxFace);
    int fsqP = pst.fsq;
    int effMaxF = eff_split_max_face_s7(maxFace, fsqP);

    bool inC[16] = {false};
    for (int v : C) if (v < 16) inC[v] = true;

    int hRest[16] = {0};
    uint32_t fmask[16] = {0}, hmask[16] = {0};
    for (size_t fi = 0; fi < P.finals.size(); ++fi)
        for (int v : P.finals[fi]) fmask[v] |= (1u << fi);
    for (int hi = 0; hi < (int)P.holes.size(); ++hi) {
        if (hi == holeIdx) continue;
        for (int v : P.holes[hi]) {
            if (v < 16) { hRest[v]++; hmask[v] |= (1u << hi); }
        }
    }

    WitnessS7A wit = wit_override ? *wit_override : pick_witnesses_s7a(maxFace, P, holeIdx, rot);
    bool vclOk = (wit.vcl < P.nv) && !inC[wit.vcl] && (hRest[wit.vcl] == 0);
    int vclExc = vclOk ? max(0, s7V(pst.t[wit.vcl], pst.q[wit.vcl], pst.r5[wit.vcl], pst.r6[wit.vcl]) - pst.placedFS[wit.vcl]) : 0;
    bool veffOk = (wit.veff < P.nv) && !inC[wit.veff];
    int u2 = (wit.veff2 > 0) ? (wit.veff2 - 1) : 16;
    bool pairOk = (wit.veff2 > 0) && veffOk && (u2 < P.nv) && (wit.veff != u2) && !inC[u2]
                  && ((fmask[wit.veff] & fmask[u2]) == 0) && ((hmask[wit.veff] & hmask[u2]) == 0);

    auto outKill = [&](int k) -> bool {
        int fsqk = fsqP + faceW(k);
        int effk = eff_split_max_face_s7(maxFace, fsqk);
        int w1 = veffOk ? min_vertex_weight(effk, pst.t[wit.veff], pst.q[wit.veff], pst.r5[wit.veff], pst.r6[wit.veff], hRest[wit.veff]) : 0;
        if (vclOk && fsqk + vclExc >= TGT) return true;
        if (veffOk && fsqk + w1 >= TGT + pst.placedFS[wit.veff]) return true;
        if (pairOk) {
            int w2 = min_vertex_weight(effk, pst.t[u2], pst.q[u2], pst.r5[u2], pst.r6[u2], hRest[u2]);
            if (fsqk + w1 + w2 >= TGT + pst.placedFS[wit.veff] + pst.placedFS[u2]) return true;
        }
        return false;
    };

    bool c0Ok = (c0 < P.nv), c1Ok = (c1 < P.nv);
    int hRest0 = (c0 < 16) ? hRest[c0] : 0;
    int hRest1 = (c1 < 16) ? hRest[c1] : 0;
    int b0 = (vclOk && c0 < 16 && (fmask[c0] & fmask[wit.vcl]) == 0) ? vclExc : 0;
    int b1 = (vclOk && c1 < 16 && (fmask[c1] & fmask[wit.vcl]) == 0) ? vclExc : 0;

    bool k_kill[7][2][2] = {{{false}}};
    bool outK[7] = {false};
    int kCap = min(effMaxF, 6);
    for (int k = 3; k <= kCap; ++k) {
        if (k >= 4 && outKill(k)) {
            outK[k] = true;
            k_kill[k][0][0] = k_kill[k][0][1] = k_kill[k][1][0] = k_kill[k][1][1] = true;
            continue;
        }
        int fsqk = fsqP + faceW(k);
        int effk = eff_split_max_face_s7(maxFace, fsqk);
        int nt0 = pst.t[c0] + (k == 3), nq0 = pst.q[c0] + (k == 4), nr50 = pst.r5[c0] + (k == 5), nr60 = pst.r6[c0] + (k == 6);
        int nt1 = pst.t[c1] + (k == 3), nq1 = pst.q[c1] + (k == 4), nr51 = pst.r5[c1] + (k == 5), nr61 = pst.r6[c1] + (k == 6);
        auto chk = [&](int boost, int nt, int nq, int nr5, int nr6, int ho) {
            int mw = min_vertex_weight(effk, nt, nq, nr5, nr6, ho);
            int pl = 2058 * nq + 4819 * nr5 + 7120 * nr6;
            return fsqk + boost + mw >= TGT + pl;
        };
        k_kill[k][0][0] = c0Ok && chk(b0, nt0, nq0, nr50, nr60, hRest0);
        k_kill[k][0][1] = c0Ok && chk(b0, nt0, nq0, nr50, nr60, hRest0 + 1);
        k_kill[k][1][0] = c1Ok && chk(b1, nt1, nq1, nr51, nr61, hRest1);
        k_kill[k][1][1] = c1Ok && chk(b1, nt1, nq1, nr51, nr61, hRest1 + 1);
    }

    auto killAll = [&](int k) {
        return outK[k] || (k_kill[k][0][0] && k_kill[k][0][1]) || (k_kill[k][1][0] && k_kill[k][1][1]);
    };
    int effClamped = effMaxF;
    if (effClamped == 6 && killAll(6)) effClamped = 5;
    if (effClamped == 5 && killAll(5)) effClamped = 4;
    if (effClamped == 4 && killAll(4)) effClamped = 3;
    if (effClamped == 3 && ((k_kill[3][0][0] && k_kill[3][0][1]) || (k_kill[3][1][0] && k_kill[3][1][1]))) {
        raw_spec_count = 0;
        return {};
    }

    vector<pair<int, int>> tmp;
    vector<PeelSpec> specs;
    gen_specs_aux(effClamped, 15, P, C, m, effClamped, 1, 2, 0, tmp, specs);
    raw_spec_count = (int)specs.size();

    vector<PeelState> res;
    res.reserve(specs.size());
    for (const auto& sp : specs) {
        int lastCi = 1, extraLen = 0;
        for (auto [ci, p] : sp.contacts) {
            lastCi = ci;
            extraLen += p + 1;
        }
        int k = 2 + extraLen + sp.pClose;
        bool c0Open = !(sp.pClose == 0 && m == lastCi + 1);
        bool c1Open = true;
        if (!sp.contacts.empty()) {
            if (sp.contacts[0].first == 2 && sp.contacts[0].second == 0) c1Open = false;
        } else {
            c1Open = !(sp.pClose == 0 && m == 2);
        }
        bool killed = false;
        if (k >= 3 && k <= kCap) {
            killed = k_kill[k][0][c0Open ? 1 : 0] || k_kill[k][1][c1Open ? 1 : 0];
        }
        if (killed) continue;
        // A1a: intermediate contact pre-prune (with A1d vcl boost if disjoint!)
        if (!sp.contacts.empty()) {
            int fsqk = fsqP + faceW(k);
            int effk = eff_split_max_face_s7(maxFace, fsqk);
            int prevCi = 1;
            int ncs = (int)sp.contacts.size();
            for (int j = 0; j < ncs; ++j) {
                int ci = sp.contacts[j].first;
                int p = sp.contacts[j].second;
                int nextCi = (j + 1 < ncs) ? sp.contacts[j + 1].first : m;
                int nextP = (j + 1 < ncs) ? sp.contacts[j + 1].second : sp.pClose;
                bool leftOpen = !(p == 0 && ci == prevCi + 1);
                bool rightOpen = !(nextP == 0 && nextCi == ci + 1);
                int v = C[ci];
                if (v < P.nv) {
                    int newH = hRest[v] + (leftOpen ? 1 : 0) + (rightOpen ? 1 : 0);
                    int nt = pst.t[v] + (k == 3), nq = pst.q[v] + (k == 4), nr5 = pst.r5[v] + (k == 5), nr6 = pst.r6[v] + (k == 6);
                    int mw = min_vertex_weight(effk, nt, nq, nr5, nr6, newH);
                    int pl = 2058 * nq + 4819 * nr5 + 7120 * nr6;
                    int boost = (vclOk && (fmask[v] & fmask[wit.vcl]) == 0) ? vclExc : 0;
                    if (fsqk + boost + mw >= TGT + pl) { killed = true; break; }
                }
                prevCi = ci;
            }
            if (killed) continue;
        }
        PeelState child = apply_peel_spec(P, holeIdx, rot, sp);
        if (child.holes.empty() && (child.nv < 13 || child.nv > 15)) continue;
        res.push_back(std::move(child));
    }
    return res;
}

// ---- Canonicalization & Exact Isomorphism Witness Finder ----
static bool is_rot_eq(const vector<int>& a, const vector<int>& b) {
    int n = (int)a.size();
    if (n != (int)b.size()) return false;
    if (n == 0) return true;
    for (int r = 0; r < n; ++r) {
        bool ok = true;
        for (int i = 0; i < n; ++i)
            if (a[i] != b[(r + i) % n]) { ok = false; break; }
        if (ok) return true;
    }
    return false;
}

// Returns `(canonical_key, canon_vmap, canon_mir)` where `canon_vmap[v] = canon_id`
struct CanonInfo {
    string key;
    array<int, 16> vmap; // v -> canon_id
    bool mir = false;
};

static CanonInfo compute_canon(const vector<vector<int>>& finals, const vector<vector<int>>& holes, int nv) {
    int max_fl = 0;
    for (const auto& f : finals) max_fl = max(max_fl, (int)f.size());
    int dart_f[16][16];
    memset(dart_f, -1, sizeof(dart_f));
    int nf = (int)finals.size(), nh = (int)holes.size(), ntot = nf + nh;
    vector<const vector<int>*> allf;
    allf.reserve(ntot);
    for (const auto& f : finals) allf.push_back(&f);
    for (const auto& h : holes) allf.push_back(&h);
    for (int fi = 0; fi < ntot; ++fi) {
        const auto& f = *allf[fi];
        int k = (int)f.size();
        for (int i = 0; i < k; ++i) dart_f[f[i]][f[(i + 1) % k]] = fi;
    }
    CanonInfo best;
    best.vmap.fill(-1);
    auto encode_from = [&](int start_fi, int start_pos, bool rev) {
        array<int, 16> vmap; vmap.fill(-1);
        int next_v = 0;
        vector<uint8_t> fseen(ntot, 0);
        vector<int> fq; fq.push_back(start_fi); fseen[start_fi] = 1;
        const auto& sf = *allf[start_fi];
        int sk = (int)sf.size();
        for (int t = 0; t < sk; ++t) {
            int idx = rev ? (start_pos - t + sk) % sk : (start_pos + t) % sk;
            if (vmap[sf[idx]] == -1) vmap[sf[idx]] = next_v++;
        }
        string out; out.reserve(160);
        size_t head = 0;
        while (head < fq.size()) {
            int fi = fq[head++];
            const auto& f = *allf[fi];
            int k = (int)f.size();
            int best_rot = (fi == start_fi) ? start_pos : 0;
            if (fi != start_fi) {
                int min_mv = 999;
                for (int i = 0; i < k; ++i) {
                    int mv = vmap[f[i]];
                    if (mv != -1 && mv < min_mv) { min_mv = mv; best_rot = i; }
                }
            }
            out.push_back(fi < nf ? 'F' : 'H');
            out.push_back((char)('0' + k));
            for (int t = 0; t < k; ++t) {
                int idx = rev ? (best_rot - t + k) % k : (best_rot + t) % k;
                int v = f[idx];
                if (vmap[v] == -1) vmap[v] = next_v++;
                out.push_back((char)('A' + vmap[v]));
            }
            for (int t = 0; t < k; ++t) {
                int idx1 = rev ? (best_rot - t + k) % k : (best_rot + t) % k;
                int idx2 = rev ? (best_rot - t - 1 + 2 * k) % k : (best_rot + t + 1) % k;
                int opp_fi = rev ? dart_f[f[idx1]][f[idx2]] : dart_f[f[idx2]][f[idx1]];
                if (opp_fi != -1 && !fseen[opp_fi]) { fseen[opp_fi] = 1; fq.push_back(opp_fi); }
            }
        }
        if (next_v == nv && (best.key.empty() || out < best.key)) {
            best.key = std::move(out);
            best.vmap = vmap;
            best.mir = rev;
        }
    };
    for (int fi = 0; fi < nf; ++fi) {
        if ((int)finals[fi].size() != max_fl) continue;
        for (int pos = 0; pos < max_fl; ++pos) {
            encode_from(fi, pos, false);
            encode_from(fi, pos, true);
        }
    }
    return best;
}

// Given two states with the SAME `CanonInfo.key`, reconstruct exact `(perm, fmF, fmH, mir)`
// satisfying `checkPeelIso P1 P2 perm fmF fmH mir = true`!
static bool build_iso_witness(const vector<vector<int>>& F1, const vector<vector<int>>& H1, int nv1, const CanonInfo& c1,
                              const vector<vector<int>>& F2, const vector<vector<int>>& H2, int nv2, const CanonInfo& c2,
                              vector<int>& perm, vector<int>& fmF, vector<int>& fmH, bool& mir) {
    if (nv1 != nv2 || F1.size() != F2.size() || H1.size() != H2.size()) return false;
    mir = (c1.mir != c2.mir);
    // c1.vmap[u] == c2.vmap[v] -> perm[u] = v!
    int inv2[16]; memset(inv2, -1, sizeof(inv2));
    for (int v = 0; v < nv2; ++v) {
        if (c2.vmap[v] < 0 || c2.vmap[v] >= nv2) return false;
        inv2[c2.vmap[v]] = v;
    }
    perm.assign(nv1, 0);
    for (int u = 0; u < nv1; ++u) {
        if (c1.vmap[u] < 0 || c1.vmap[u] >= nv1 || inv2[c1.vmap[u]] < 0) return false;
        perm[u] = inv2[c1.vmap[u]];
    }
    auto match_faces = [&](const vector<vector<int>>& A, const vector<vector<int>>& B, vector<int>& fm) -> bool {
        int n = (int)A.size();
        fm.assign(n, -1);
        vector<uint8_t> used(n, 0);
        for (int i = 0; i < n; ++i) {
            vector<int> mp(A[i].size());
            for (size_t k = 0; k < A[i].size(); ++k) mp[k] = perm[A[i][k]];
            bool found = false;
            for (int j = 0; j < n; ++j) {
                if (used[j]) continue;
                vector<int> tgt = B[j];
                if (mir) reverse(tgt.begin(), tgt.end());
                if (is_rot_eq(mp, tgt)) {
                    used[j] = 1; fm[i] = j; found = true; break;
                }
            }
            if (!found) return false;
        }
        return true;
    };
    return match_faces(F1, F2, fmF) && match_faces(H1, H2, fmH);
}

// ---- Parse compact JSON seeds (`*_s2b.json`) or legacy `ArchiveData/*.lean` ----
static void parse_archive_text(const string& s, const string& label, vector<vector<vector<int>>>& arch, bool is_json = false) {
    size_t pos = 0;
    if (!is_json) {
        pos = s.find(":= [");
        if (pos == string::npos) { fprintf(stderr, "ERROR: missing ':= [' in %s\n", label.c_str()); exit(1); }
        pos += 3;
    } else {
        pos = s.find('[');
        if (pos == string::npos) { fprintf(stderr, "ERROR: missing '[' in %s\n", label.c_str()); exit(1); }
    }
    int depth = 0;
    vector<vector<int>> curG;
    vector<int> curF;
    int num = -1;
    for (; pos < s.size(); ++pos) {
        char c = s[pos];
        if (c >= '0' && c <= '9') {
            if (num < 0) num = 0;
            num = num * 10 + (c - '0');
        } else {
            if (num >= 0) { curF.push_back(num); num = -1; }
            if (c == '[') {
                depth++;
                if (depth == 2) curG.clear();
                else if (depth == 3) curF.clear();
            } else if (c == ']') {
                if (depth == 3) curG.push_back(curF);
                else if (depth == 2) arch.push_back(curG);
                depth--;
                if (depth == 0) break;
            }
        }
    }
}

static vector<vector<vector<int>>> parse_archive_lean(const string& path) {
    ifstream in(path);
    if (!in) { fprintf(stderr, "ERROR: cannot open archive %s\n", path.c_str()); exit(1); }
    string s((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
    vector<vector<vector<int>>> arch;
    if (path.size() >= 5 && path.substr(path.size() - 5) == ".json") {
        parse_archive_text(s, path, arch, true);
        return arch;
    }
    if (s.find(":= [") != string::npos) {
        parse_archive_text(s, path, arch, false);
        return arch;
    }
    // Chunked archive support (e.g. `Pent.lean` delegating to `PentChunks/Chunk00..15.lean`)
    namespace fs = std::filesystem;
    fs::path p(path);
    fs::path chunk_dir = p.parent_path() / (p.stem().string() + "Chunks");
    if (!fs::is_directory(chunk_dir)) {
        fprintf(stderr, "ERROR: missing ':= [' in %s and no chunk dir %s\n",
                path.c_str(), chunk_dir.string().c_str());
        exit(1);
    }
    vector<fs::path> chunks;
    for (const auto& entry : fs::directory_iterator(chunk_dir)) {
        if (!entry.is_regular_file()) continue;
        string fn = entry.path().filename().string();
        if (fn.rfind("Chunk", 0) == 0 && entry.path().extension() == ".lean") {
            chunks.push_back(entry.path());
        }
    }
    sort(chunks.begin(), chunks.end());
    if (chunks.empty()) {
        fprintf(stderr, "ERROR: no Chunk*.lean files found in %s\n", chunk_dir.string().c_str());
        exit(1);
    }
    for (const auto& cp : chunks) {
        ifstream cin_f(cp);
        if (!cin_f) { fprintf(stderr, "ERROR: cannot open chunk %s\n", cp.string().c_str()); exit(1); }
        string cs((istreambuf_iterator<char>(cin_f)), istreambuf_iterator<char>());
        parse_archive_text(cs, cp.string(), arch);
    }
    return arch;
}

// ---- Heuristic Dart Selector ----
// For `maxFace <= 4` (`Tri`/`Quad`), uses the exact `minH -> maxDeg -> minHoleLen` heuristic.
// For `maxFace >= 5` (`Pent`/`Hex`), uses `H2` (`minHoleLen -> maxExc -> maxDeg -> minH`),
// which cuts `Hex S7` words 2.23x (3.16M -> 1.42M) and `Pent S7` words 1.69x (6.34M -> 3.75M)
// with ZERO extra proof obligation (since `staticPeel_step` holds for ANY `(holeIdx, rot)`).
static pair<int, int> choose_hole_rot(const PeelState& P, int maxFace = 4) {
    int deg[16] = {0}, exc[16] = {0};
    for (const auto& f : P.finals) {
        int k = (int)f.size();
        for (int v : f) { deg[v]++; if (k >= 5) exc[v]++; }
    }
    if (g_bmode == "baseline") {
        if (maxFace >= 5) {
            int best_hi = 0, best_rot = 0, best_score = 1e9;
            for (int hi = 0; hi < (int)P.holes.size(); ++hi) {
                const auto& h = P.holes[hi];
                int hm = (int)h.size();
                for (int pos = 0; pos < hm; ++pos) {
                    int v0 = h[pos], v1 = h[(pos + 1) % hm];
                    int dmax = max(deg[v0], deg[v1]);
                    int dsum = deg[v0] + deg[v1];
                    int hsum = P.height[v0] + P.height[v1];
                    int sc = (maxFace == 6)
                        ? (hm * 10000 - dmax * 1000 - (exc[v0] + exc[v1]) * 400 - dsum * 50 + hsum * 10)
                        : (hm * 10000 - (exc[v0] + exc[v1]) * 1000 - dmax * 200 - dsum * 30 + hsum * 10);
                    if (sc < best_score) { best_score = sc; best_hi = hi; best_rot = pos; }
                }
            }
            return {best_hi, best_rot};
        }
        int best_hi = 0, best_rot = 0;
        int best_h = 999, best_deg = -1, best_hlen = 999;
        for (int hi = 0; hi < (int)P.holes.size(); ++hi) {
            const auto& h = P.holes[hi];
            int hm = (int)h.size();
            for (int pos = 0; pos < hm; ++pos) {
                int v = h[pos];
                int hv = P.height[v];
                int dv = deg[v];
                if (hv < best_h || (hv == best_h && (dv > best_deg || (dv == best_deg && hm < best_hlen)))) {
                    best_h = hv; best_deg = dv; best_hlen = hm;
                    best_hi = hi; best_rot = pos;
                }
            }
        }
        return {best_hi, best_rot};
    }

    // Axis B lookahead dart selector (`hmin_deg_1ply` on Quad, `hsum_deg_1ply` on Hex/Pent)
    struct DE { int hi, pos, hm, surv, raw, hmin, hsum, dmax; vector<PeelState> ch; };
    vector<DE> ev;
    int best_zero = -1, best_zero_raw = 1e9;
    int best_unit = -1;
    tuple<int, int, int, int> best_unit_k = {1e9, 1e9, 1e9, 1e9};

    for (int hi = 0; hi < (int)P.holes.size(); ++hi) {
        const auto& h = P.holes[hi];
        int hm = (int)h.size();
        for (int pos = 0; pos < hm; ++pos) {
            int raw_specs = 0;
            vector<PeelState> ch = static_peel_succs_prepruned(maxFace, P, hi, pos, raw_specs);
            int surv = (int)ch.size();
            int v0 = h[pos], v1 = h[(pos + 1) % hm];
            int h0 = P.height[v0], h1 = P.height[v1];
            int hmin = min(h0, h1), hsum = h0 + h1;
            int dmax = max(deg[v0], deg[v1]);
            if (surv == 0 && raw_specs < best_zero_raw) {
                best_zero_raw = raw_specs; best_zero = (int)ev.size();
            }
            if (surv == 1) {
                auto uk = make_tuple(hsum, hm, raw_specs, -dmax);
                if (uk < best_unit_k) { best_unit_k = uk; best_unit = (int)ev.size(); }
            }
            ev.push_back({hi, pos, hm, surv, raw_specs, hmin, hsum, dmax, std::move(ch)});
        }
    }
    if (best_zero >= 0) return {ev[best_zero].hi, ev[best_zero].pos};

    // 1-ply dead-end check (surv <= 3, all open children immediately fast-prunable!)
    if (g_bmode.find("1ply") != string::npos) {
        int best_d = -1;
        pair<int, int> best_dk = {1e9, 1e9};
        for (int i = 0; i < (int)ev.size(); ++i) {
            if (ev[i].surv > 3) continue;
            bool ok = true;
            for (const auto& c : ev[i].ch)
                if (!fast_prunable_s7a(c, maxFace) && !c.holes.empty()) { ok = false; break; }
            if (ok) {
                pair<int, int> dk = {ev[i].surv, ev[i].raw};
                if (dk < best_dk) { best_dk = dk; best_d = i; }
            }
        }
        if (best_d >= 0) return {ev[best_d].hi, ev[best_d].pos};
    }

    if (best_unit >= 0) return {ev[best_unit].hi, ev[best_unit].pos};

    int best = 0;
    if (g_bmode == "hmin_deg_1ply") {
        for (int i = 1; i < (int)ev.size(); ++i) {
            auto ka = make_tuple(ev[i].hmin, -ev[i].dmax, ev[i].surv, ev[i].hm, ev[i].raw);
            auto kb = make_tuple(ev[best].hmin, -ev[best].dmax, ev[best].surv, ev[best].hm, ev[best].raw);
            if (ka < kb) best = i;
        }
    } else {
        // Default Axis B: hsum_deg_1ply
        for (int i = 1; i < (int)ev.size(); ++i) {
            auto ka = make_tuple(ev[i].hsum, -ev[i].dmax, ev[i].surv, ev[i].hm, ev[i].raw);
            auto kb = make_tuple(ev[best].hsum, -ev[best].dmax, ev[best].surv, ev[best].hm, ev[best].raw);
            if (ka < kb) best = i;
        }
    }
    return {ev[best].hi, ev[best].pos};
}

// ---- Emit Lean PeelState literal ----
static string lean_peel_state(const PeelState& P) {
    ostringstream os;
    os << "{ nv := " << P.nv << ", finals := [";
    for (size_t i = 0; i < P.finals.size(); ++i) {
        if (i) os << ", ";
        os << "[";
        for (size_t j = 0; j < P.finals[i].size(); ++j) {
            if (j) os << ", ";
            os << P.finals[i][j];
        }
        os << "]";
    }
    os << "], holes := [";
    for (size_t i = 0; i < P.holes.size(); ++i) {
        if (i) os << ", ";
        os << "[";
        for (size_t j = 0; j < P.holes[i].size(); ++j) {
            if (j) os << ", ";
            os << P.holes[i][j];
        }
        os << "]";
    }
    os << "] }";
    return os.str();
}

// ---- Subtree Certificate Generator (Independent Iso-DAG per shard!) ----
struct ArchEntry {
    int idx;
    int nv;
    vector<vector<int>> faces;
    CanonInfo canon;
};

static inline int eff_split_max_face(int maxFace, const PeelState& P) {
    return eff_split_max_face_s7(maxFace, P.face_sq_sum());
}

// ---- 2-Pass Topological Sub-DAG Cutter (Strict Per-Theorem Word Cap -> Peak RSS <= 2.2 GiB!) ----

struct Pass1Node {
    PeelState state;
    CanonInfo canon;
    bool is_split = false;
    int hi = 0, rot = 0;
    vector<int> children;
    int merge_target = -1; // Pass-1 node ID if merged
    int merge_refs = 0;    // How many later nodes merge into this node
    long long raw_words = 1;
    long long self_work = 1; // Unfused kernel work weight for RSS-capped cutting
    bool cut = false;
};

struct Pass1Graph {
    int maxFace;
    const unordered_map<string, ArchEntry>* archMap;
    vector<Pass1Node> nodes;
    unordered_map<string, int> committed; // canon.key -> Pass1 node ID
    long long dag_nodes = 0, merges = 0, prunes = 0, leaves = 0;

    int dfs(const PeelState& P) {
        int id = (int)nodes.size();
        nodes.push_back({});
        nodes[id].state = P;
        string pw = try_prune_word(P, maxFace, P.holes.empty());
        if (!pw.empty()) {
            prunes++;
            nodes[id].raw_words = 1;
            // Weight Farkas words (tag 3/4/5) at 2, azim_tau at g_azim_work, simple tag 2 prunes at 1
            int last_digit = pw.back() - '0';
            nodes[id].self_work = ((last_digit & 1) == 0 && pw.size() <= 4) ? 1 : (pw.size() > 80 ? g_azim_work : 2);
            return id;
        }
        if (P.holes.empty()) {
            leaves++;
            nodes[id].raw_words = 1;
            nodes[id].self_work = 2;
            return id;
        }
        CanonInfo c = compute_canon(P.finals, P.holes, P.nv);
        nodes[id].canon = c;
        auto it = committed.find(c.key);
        if (it != committed.end()) {
            int tgt = it->second;
            vector<int> perm, fmF, fmH;
            bool mir = false;
            if (build_iso_witness(P.finals, P.holes, P.nv, c,
                                  nodes[tgt].state.finals, nodes[tgt].state.holes, nodes[tgt].state.nv, nodes[tgt].canon,
                                  perm, fmF, fmH, mir)) {
                merges++;
                nodes[id].merge_target = tgt;
                nodes[tgt].merge_refs++;
                nodes[id].raw_words = 1;
                nodes[id].self_work = 2;
                return id;
            }
        }
        dag_nodes++;
        nodes[id].is_split = true;
        auto [hi, rot] = choose_hole_rot(P, maxFace);
        nodes[id].hi = hi;
        nodes[id].rot = rot;
        int raw_specs = 0;
        vector<PeelState> ch = static_peel_succs_prepruned(maxFace, P, hi, rot, raw_specs);
        int killed_specs = max(0, raw_specs - (int)ch.size());
        nodes[id].self_work = g_use_s7a ? (2 + killed_specs / g_kill_div) : (2 + killed_specs);
        long long w = 1;
        vector<int> cids;
        cids.reserve(ch.size());
        for (const auto& child : ch) {
            int cid = dfs(child);
            cids.push_back(cid);
            w += nodes[cid].raw_words;
        }
        nodes[id].children = std::move(cids);
        nodes[id].raw_words = w;
        committed[c.key] = id;
        return id;
    }

    // Exact fixed-point bottom-up cutting (work-weighted so every `theorem ok_i` stays <= 1.8 GiB RSS!):
    // 1. Cut subtrees so every theorem has <= work_cap kernel work units.
    // 2. Promote any Pass-1 merge target `tgt` referenced from OUTSIDE its own cut-theorem!
    // Repeat until 0 cross-theorem un-cut targets remain -> guarantees Pass 2 == Pass 1 EXACTLY!
    void mark_cuts(int max_thm_words, int /*min_hub_words*/, vector<int>& cut_postorder) {
        int N = (int)nodes.size();
        int work_cap = (g_work_cap_override > 0)
            ? g_work_cap_override
            : (g_use_s7a ? max(max_thm_words, 900)
                         : ((maxFace == 6) ? min(max_thm_words, 320) : min(max_thm_words, 450)));
        vector<long long> prev_rem(N, 1);
        vector<int> prev_owner(N, 0);
        for (int i = 0; i < N; ++i) prev_rem[i] = nodes[i].self_work;
        int inline_words = (g_inline_words >= 0) ? g_inline_words : (g_use_s7a ? 10 : 0);
        for (int iter = 0; iter < 16; ++iter) {
            vector<long long> rem(N, 1);
            auto cut_size = [&](auto& self, int u) -> void {
                if (!nodes[u].is_split) {
                    int tgt = nodes[u].merge_target;
                    if (iter > 0 && tgt >= 0 && !nodes[tgt].cut && prev_owner[tgt] != prev_owner[u]) {
                        rem[u] = prev_rem[tgt];
                    } else {
                        rem[u] = nodes[u].self_work;
                    }
                    return;
                }
                for (int c : nodes[u].children) self(self, c);
                long long sum = nodes[u].self_work;
                for (int c : nodes[u].children) sum += nodes[c].cut ? 2 : rem[c];
                while (sum > work_cap) {
                    int best_c = -1;
                    long long best_w = 2;
                    for (int c : nodes[u].children) {
                        if (nodes[c].is_split && !nodes[c].cut && rem[c] > best_w) {
                            best_w = rem[c];
                            best_c = c;
                        }
                    }
                    if (best_c < 0) break;
                    nodes[best_c].cut = true;
                    sum -= (best_w - 2);
                }
                rem[u] = sum;
            };
            cut_size(cut_size, 0);
            nodes[0].cut = true;

            // Compute owning cut-root for every node!
            vector<int> owner(N, 0);
            auto assign_owner = [&](auto& self, int u, int cur_owner) -> void {
                int o = nodes[u].cut ? u : cur_owner;
                owner[u] = o;
                for (int c : nodes[u].children) self(self, c, o);
            };
            assign_owner(assign_owner, 0, 0);

            vector<int> cross_refs(N, 0);
            for (int u = 0; u < N; ++u) {
                int tgt = nodes[u].merge_target;
                if (tgt >= 0 && owner[tgt] != owner[u]) cross_refs[tgt]++;
            }
            vector<uint8_t> has_uncut_merge(N, 0);
            if (inline_words > 0) {
                for (int u = N - 1; u >= 0; --u) {
                    if (nodes[u].cut) continue;
                    uint8_t h = 0;
                    int tgt = nodes[u].merge_target;
                    if (tgt >= 0 && !nodes[tgt].cut) h = 1;
                    for (int c : nodes[u].children) {
                        if (!nodes[c].cut && has_uncut_merge[c]) { h = 1; break; }
                    }
                    has_uncut_merge[u] = h;
                }
            }
            int promoted = 0;
            for (int u = 0; u < N; ++u) {
                int tgt = nodes[u].merge_target;
                if (tgt >= 0 && owner[tgt] != owner[u] && !nodes[tgt].cut) {
                    bool allow_inline = false;
                    if (inline_words > 0 && nodes[tgt].raw_words <= inline_words && !has_uncut_merge[tgt]) {
                        allow_inline = (g_inline_cost <= 0) || (1LL * cross_refs[tgt] * nodes[tgt].raw_words <= g_inline_cost);
                    }
                    if (!allow_inline) {
                        nodes[tgt].cut = true;
                        promoted++;
                    }
                }
            }
            prev_rem = rem;
            prev_owner = owner;
            if (promoted == 0 && iter > 0) break;
        }
        // Emit all CUT nodes in exact Pass-1 post-order (children before parents, earlier branches before later branches)!
        cut_postorder.clear();
        auto collect = [&](auto& self, int u) -> void {
            for (int c : nodes[u].children) self(self, c);
            if (nodes[u].cut) cut_postorder.push_back(u);
        };
        collect(collect, 0);
    }
};

struct SubThm {
    int id;
    PeelState root;
    CanonInfo canon;
    vector<pair<int, int>> seeds; // (local_slot, global_thm_id)
    vector<string> words;
    long long dag_nodes = 0, merges = 0, prunes = 0, leaves = 0;
};

struct SubDagEmitter {
    int maxFace;
    const unordered_map<string, ArchEntry>* archMap;
    const unordered_map<string, pair<int, int>>* p1_choices = nullptr;
    const unordered_set<string>* p1_needs_commit = nullptr;
    struct GlobalEntry {
        int thm_id;
        PeelState state;
        CanonInfo canon;
    };
    unordered_map<string, GlobalEntry> global_exported;
    vector<SubThm> thms;

    // Emit one standalone theorem rooted at `P`, reusing any previously exported theorem in `global_exported`!
    void emit_cut(const PeelState& rootP, const CanonInfo& rootCanon, int max_thm_words) {
        // Note: if `rootP` is ALREADY isomorphic to an exported theorem, skip!
        if (global_exported.count(rootCanon.key)) return;

        // First collect words with placeholder slots: global refs use negative slots `-(thm_id + 1)`,
        // local commits use non-negative slots `0, 1, ...`! Then remap to `[0..S-1]` (seeds) and `[S..]` (local)!
        struct PendingWord {
            int kind; // 0 = raw string, 1 = split (tag 0/1), 2 = tag6 merge(mir, raw_slot, perm, fmH, fmF)
            string raw;
            int hi = 0, rot = 0, slot = 0, vcl = 16, veff = 16, veff2 = 0;
            bool need_commit = true;
            bool mir = false;
            vector<int> perm, fmH, fmF;
        };
        vector<PendingWord> pwords;
        struct LocalEntry {
            int local_slot;
            PeelState state;
            CanonInfo canon;
        };
        unordered_map<string, LocalEntry> local_committed;
        unordered_map<int, int> used_global_to_seed_slot;
        vector<pair<int, int>> seeds; // (seed_slot, global_thm_id)
        int next_local_slot = 0;
        long long d_nodes = 0, d_merges = 0, d_prunes = 0, d_leaves = 0;

        auto get_seed_slot = [&](int gid) -> int {
            auto it = used_global_to_seed_slot.find(gid);
            if (it != used_global_to_seed_slot.end()) return it->second;
            int s = (int)seeds.size();
            used_global_to_seed_slot[gid] = s;
            seeds.push_back({s, gid});
            return s;
        };

        auto dfs = [&](auto& self, const PeelState& P, bool is_root) -> void {
            string pw = try_prune_word(P, maxFace, P.holes.empty());
            if (!pw.empty()) {
                pwords.push_back({0, std::move(pw)});
                d_prunes++;
                return;
            }
            if (P.holes.empty()) {
                CanonInfo c = compute_canon(P.finals, {}, P.nv);
                auto it = archMap->find(c.key);
                if (it == archMap->end()) {
                    fprintf(stderr, "FATAL: closed tame graph NOT found in archive! nv=%d faces=%zu\n", P.nv, P.finals.size());
                    exit(2);
                }
                const ArchEntry& ae = it->second;
                vector<int> perm, fmF, fmH;
                bool mir = false;
                bool ok = build_iso_witness(P.finals, {}, P.nv, c, ae.faces, {}, ae.nv, ae.canon, perm, fmF, fmH, mir);
                if (!ok) { fprintf(stderr, "FATAL: archive iso witness failed!\n"); exit(3); }
                vector<pair<uint64_t, uint64_t>> flds;
                flds.push_back({7, 8});
                flds.push_back({mir ? 1ULL : 0ULL, 2});
                flds.push_back({(uint64_t)ae.idx, (maxFace >= 5 || g_use_s7a) ? 16384ULL : 4096ULL});
                for (int v : perm) flds.push_back({(uint64_t)v, 16});
                for (int f : fmF) flds.push_back({(uint64_t)f, 32});
                pwords.push_back({0, pack_fields(flds).to_dec()});
                g_surv_tag7.insert(c.key);
                d_leaves++;
                return;
            }
            CanonInfo c = compute_canon(P.finals, P.holes, P.nv);
            if (!is_root) {
                // Check global exported first!
                auto git = global_exported.find(c.key);
                if (git != global_exported.end()) {
                    vector<int> perm, fmF, fmH;
                    bool mir = false;
                    if (build_iso_witness(P.finals, P.holes, P.nv, c,
                                          git->second.state.finals, git->second.state.holes, git->second.state.nv, git->second.canon,
                                          perm, fmF, fmH, mir)) {
                        int sslot = get_seed_slot(git->second.thm_id);
                        PendingWord w;
                        w.kind = 2; w.mir = mir; w.slot = -(sslot + 1);
                        w.perm = std::move(perm); w.fmH = std::move(fmH); w.fmF = std::move(fmF);
                        pwords.push_back(std::move(w));
                        d_merges++;
                        return;
                    }
                }
                // Check local committed!
                auto lit = local_committed.find(c.key);
                if (lit != local_committed.end()) {
                    vector<int> perm, fmF, fmH;
                    bool mir = false;
                    if (build_iso_witness(P.finals, P.holes, P.nv, c,
                                          lit->second.state.finals, lit->second.state.holes, lit->second.state.nv, lit->second.canon,
                                          perm, fmF, fmH, mir)) {
                        PendingWord w;
                        w.kind = 2; w.mir = mir; w.slot = lit->second.local_slot;
                        w.perm = std::move(perm); w.fmH = std::move(fmH); w.fmF = std::move(fmF);
                        pwords.push_back(std::move(w));
                        d_merges++;
                        return;
                    }
                }
            }
            d_nodes++;
            pair<int, int> hr;
            if (p1_choices) {
                auto cit = p1_choices->find(c.key);
                if (cit != p1_choices->end() && cit->second.first < (int)P.holes.size() &&
                    cit->second.second < (int)P.holes[cit->second.first].size()) {
                    hr = cit->second;
                } else {
                    hr = choose_hole_rot(P, maxFace);
                }
            } else {
                hr = choose_hole_rot(P, maxFace);
            }
            int hi = hr.first, rot = hr.second;
            assert(hi < 16 && rot < 16);
            bool need_commit = !g_use_s7a || !p1_needs_commit || (p1_needs_commit->count(c.key) > 0);
            int lslot = need_commit ? (next_local_slot++) : 0;
            WitnessS7A wit = g_use_s7a ? pick_witnesses_s7a(maxFace, P, hi, rot) : WitnessS7A{};
            PendingWord sw;
            sw.kind = 1; sw.hi = hi; sw.rot = rot; sw.slot = lslot;
            sw.vcl = wit.vcl; sw.veff = wit.veff; sw.veff2 = wit.veff2; sw.need_commit = need_commit;
            pwords.push_back(std::move(sw));
            int raw_specs = 0;
            vector<PeelState> ch = static_peel_succs_prepruned(maxFace, P, hi, rot, raw_specs, g_use_s7a ? &wit : nullptr);
            for (const auto& child : ch) {
                self(self, child, false);
            }
            if (need_commit) local_committed[c.key] = {lslot, P, c};
        };

        dfs(dfs, rootP, true);

        int S = (int)seeds.size();
        vector<string> final_words;
        final_words.reserve(pwords.size());
        for (const auto& pw : pwords) {
            if (pw.kind == 0) {
                final_words.push_back(pw.raw);
            } else if (pw.kind == 1) {
                if (g_use_s7a) {
                    if (!pw.need_commit) {
                        uint64_t body = (uint64_t)pw.hi + 16ULL * ((uint64_t)pw.rot + 16ULL * ((uint64_t)pw.vcl + 32ULL * ((uint64_t)pw.veff + 32ULL * (uint64_t)pw.veff2)));
                        final_words.push_back(to_string(0 + 8 * body));
                    } else {
                        int actual_slot = S + pw.slot;
                        uint64_t body = (uint64_t)pw.hi + 16ULL * ((uint64_t)pw.rot + 16ULL * ((uint64_t)pw.vcl + 32ULL * ((uint64_t)pw.veff + 32ULL * ((uint64_t)pw.veff2 + 32ULL * (uint64_t)actual_slot))));
                        final_words.push_back(to_string(1 + 8 * body));
                    }
                } else {
                    int actual_slot = S + pw.slot;
                    uint64_t w = 1 + 8 * ((uint64_t)pw.hi + 16ULL * ((uint64_t)pw.rot + 16ULL * (uint64_t)actual_slot));
                    final_words.push_back(to_string(w));
                }
            } else {
                int actual_slot = (pw.slot < 0) ? (-(pw.slot + 1)) : (S + pw.slot);
                vector<pair<uint64_t, uint64_t>> flds;
                flds.push_back({6, 8});
                flds.push_back({pw.mir ? 1ULL : 0ULL, 2});
                flds.push_back({(uint64_t)actual_slot, 1048576});
                for (int v : pw.perm) flds.push_back({(uint64_t)v, 16});
                for (int h : pw.fmH) flds.push_back({(uint64_t)h, 16});
                for (int f : pw.fmF) flds.push_back({(uint64_t)f, 32});
                final_words.push_back(pack_fields(flds).to_dec());
            }
        }
        if ((int)final_words.size() > max_thm_words * 3) {
            fprintf(stderr, "WARN: thm %zu exceeded soft word cap: %zu words (cap %d)\n",
                    thms.size(), final_words.size(), max_thm_words);
        }
        int tid = (int)thms.size();
        SubThm st;
        st.id = tid;
        st.root = rootP;
        st.canon = rootCanon;
        st.seeds = std::move(seeds);
        st.words = std::move(final_words);
        st.dag_nodes = d_nodes;
        st.merges = d_merges;
        st.prunes = d_prunes;
        st.leaves = d_leaves;
        global_exported[rootCanon.key] = {tid, rootP, rootCanon};
        thms.push_back(std::move(st));
    }
};

static PeelState make_seed(int maxFace) {
    PeelState root;
    root.nv = maxFace;
    vector<int> f0(maxFace), h0(maxFace);
    for (int i = 0; i < maxFace; ++i) {
        f0[i] = i;
        h0[i] = maxFace - 1 - i;
    }
    root.finals.push_back(f0);
    root.holes.push_back(h0);
    return root;
}

static void write_subdag_lean_files(const string& out_dir, const string& family, const string& famCap,
                                    int maxFace, const string& archName, const string& archDepthName,
                                    const vector<SubThm>& thms, int maxShardWords) {
    int M = (int)thms.size();
    // 1. Emit Roots files (<= 1200 roots per file so every file is <= 1,220 LOC!)
    const int ROOTS_PER_FILE = 1200;
    int nRootFiles = (M + ROOTS_PER_FILE - 1) / ROOTS_PER_FILE;
    auto rootModOf = [&](int id) {
        char buf[64];
        snprintf(buf, sizeof(buf), "%sCertRoots%02d", famCap.c_str(), id / ROOTS_PER_FILE);
        return string(buf);
    };
    for (int rf = 0; rf < nRootFiles; ++rf) {
        int lo = rf * ROOTS_PER_FILE, hi = min(M, lo + ROOTS_PER_FILE);
        char modBuf[64];
        snprintf(modBuf, sizeof(modBuf), "%sCertRoots%02d", famCap.c_str(), rf);
        string rpath = out_dir + "/" + string(modBuf) + ".lean";
        ofstream out(rpath);
        out << "/-\n  Auto-generated zero-Mathlib StaticPeel cut-root definitions (`" << modBuf << "`).\n";
        out << "  Generated by `codegen/static_peel/gen_static_peel_cert.cc`.\n-/\n";
        out << "module\n\n";
        out << "public import Kepler.Graphs.StaticCert.Defs\n\n";
        out << "@[expose] public section\n\n";
        out << "namespace Kepler.Graphs.StaticCert." << famCap << "Roots\n\n";
        for (int i = lo; i < hi; ++i) {
            out << "noncomputable def r" << i << " : PeelState := " << lean_peel_state(thms[i].root) << "\n";
        }
        out << "\nend Kepler.Graphs.StaticCert." << famCap << "Roots\n";
    }

    // 2. Pack SubThms into ~4x coarser Shard files (each `ok_i` is RSS-capped independently,
    // so packing up to `effShardWords` words & <= 1,900 LOC per shard cuts module count ~4x
    // without raising per-theorem peak RSS!)
    long long effShardWords = (long long)maxShardWords * 3 / 2;
    vector<pair<int, int>> shardRanges; // [lo, hi)
    int cur = 0;
    while (cur < M) {
        int lo = cur;
        long long sw = 0;
        int lines = 25;
        while (cur < M) {
            long long tw = (long long)thms[cur].words.size();
            int tlines = 8 + (int)((tw + 15) / 16) + (int)(thms[cur].seeds.size() / 8 + 1);
            if (cur > lo && (sw + tw > effShardWords || lines + tlines > 1900)) break;
            sw += tw;
            lines += tlines;
            cur++;
        }
        shardRanges.push_back({lo, cur});
    }

    int nShards = (int)shardRanges.size();
    auto shardModName = [&](int si) {
        char buf[64];
        if (nShards >= 1000) snprintf(buf, sizeof(buf), "%sCertShard%04d", famCap.c_str(), si);
        else if (nShards >= 100) snprintf(buf, sizeof(buf), "%sCertShard%03d", famCap.c_str(), si);
        else snprintf(buf, sizeof(buf), "%sCertShard%02d", famCap.c_str(), si);
        return string(buf);
    };
    for (int si = 0; si < nShards; ++si) {
        int lo = shardRanges[si].first, hi = shardRanges[si].second;
        string modStr = shardModName(si);
        string spath = out_dir + "/" + modStr + ".lean";
        // Find which root files this shard references
        set<int> neededRootFiles;
        for (int i = lo; i < hi; ++i) {
            neededRootFiles.insert(i / ROOTS_PER_FILE);
            for (auto [sl, gid] : thms[i].seeds) neededRootFiles.insert(gid / ROOTS_PER_FILE);
        }
        ofstream out(spath);
        out << "/-\n  Auto-generated zero-Mathlib StaticPeel certificate shard (`" << modStr << "`).\n";
        out << "  Generated by `codegen/static_peel/gen_static_peel_cert.cc`.\n-/\n";
        out << "module\n\n";
        if (g_use_s7a) {
            out << "public import Kepler.Graphs.StaticCert.CheckerS7A\n";
            out << "public import Kepler.Graphs.StaticCert." << famCap << "CertArchTree\n";
        } else if (maxFace >= 5) {
            out << "public import Kepler.Graphs.StaticCert.CheckerS7\n";
            out << "public import Kepler.Graphs.StaticCert." << famCap << "CertArchTree\n";
        } else if (maxFace == 4) {
            out << "public import Kepler.Graphs.StaticCert.Checker\n";
            out << "public import Kepler.Graphs.StaticCert." << famCap << "CertArchTree\n";
        } else {
            out << "public import Kepler.Graphs.StaticCert.Checker\n";
        }
        for (int rf : neededRootFiles) {
            char rbuf[64];
            snprintf(rbuf, sizeof(rbuf), "%sCertRoots%02d", famCap.c_str(), rf);
            out << "public import Kepler.Graphs.StaticCert." << rbuf << "\n";
        }
        out << "\npublic section\n\n";
        out << "namespace Kepler.Graphs.StaticCert." << famCap << "Cert\n";
        out << "open Kepler.Graphs.StaticCert." << famCap << "Roots\n";
        if (maxFace >= 5 || g_use_s7a) {
            out << "open Kepler.Graphs.StaticCert." << famCap << "ArchTree\n";
        }
        out << "\nset_option maxRecDepth 2000000\n\n";
        string checkFn = g_use_s7a ? "checkPackedStaticDagS7A"
                       : ((maxFace >= 5) ? "checkPackedStaticDagS7" : "checkPackedStaticDag");
        for (int i = lo; i < hi; ++i) {
            const auto& t = thms[i];
            out << "@[expose] noncomputable def seeds_" << i << " : List (Nat × PeelState) := [";
            for (size_t k = 0; k < t.seeds.size(); ++k) {
                if (k > 0) out << ", ";
                out << "(" << t.seeds[k].first << ", r" << t.seeds[k].second << ")";
            }
            out << "]\n";
            out << "noncomputable def words_" << i << " : List Nat := [\n";
            for (size_t k = 0; k < t.words.size(); ++k) {
                if (k % 16 == 0) out << "  ";
                out << t.words[k];
                if (k + 1 < t.words.size()) out << ((k % 16 == 15) ? ",\n" : ", ");
                else out << "\n";
            }
            out << "]\n";
            out << "set_option maxHeartbeats 0 in\n";
            out << "theorem ok_" << i << " : " << checkFn << " " << maxFace << " "
                << archName << " " << archDepthName << " seeds_" << i << " r" << i
                << " words_" << i << " = true := by decide +kernel\n\n";
        }
        out << "end Kepler.Graphs.StaticCert." << famCap << "Cert\n";
    }

    // 3. Emit term-mode Chain file(s) combining all `ok_0 .. ok_{M-1}` via `checkPackedStaticDag_sound_arch`!
    // Each theorem is 1 line, so CHAIN_BLOCK = 1500 keeps every file <= 1,600 LOC!
    const int CHAIN_BLOCK = 1500;
    int nChainBlocks = (M + CHAIN_BLOCK - 1) / CHAIN_BLOCK;
    for (int cb = 0; cb < nChainBlocks; ++cb) {
        int lo = cb * CHAIN_BLOCK, hi = min(M, lo + CHAIN_BLOCK);
        bool isLast = (cb + 1 == nChainBlocks);
        string modName = isLast ? (famCap + "CertChain") : (famCap + "CertChain" + (cb < 10 ? "0" : "") + to_string(cb));
        string cpath = out_dir + "/" + modName + ".lean";
        // Find shards overlapping [lo, hi)
        set<int> neededShards;
        for (int si = 0; si < nShards; ++si) {
            if (shardRanges[si].second > lo && shardRanges[si].first < hi) neededShards.insert(si);
        }
        ofstream out(cpath);
        out << "/-\n  Auto-generated StaticPeel Soundness Chain (`" << modName << "`).\n";
        out << "  Generated by `codegen/static_peel/gen_static_peel_cert.cc`.\n-/\n";
        out << "module\n\n";
        if (g_use_s7a) {
            out << "public import Kepler.Graphs.StaticCert.SoundS7A\n";
            out << "public import Kepler.Graphs.StaticCert." << famCap << "CertArchTree\n";
        } else if (maxFace >= 5) {
            out << "public import Kepler.Graphs.StaticCert.SoundS7\n";
            out << "public import Kepler.Graphs.StaticCert." << famCap << "CertArchTree\n";
        } else {
            out << "public import Kepler.Graphs.StaticCert.Sound\n";
        }
        if (cb > 0) {
            string prevMod = famCap + "CertChain" + ((cb - 1) < 10 ? "0" : "") + to_string(cb - 1);
            out << "public import Kepler.Graphs.StaticCert." << prevMod << "\n";
        }
        for (int si : neededShards) {
            out << "public import Kepler.Graphs.StaticCert." << shardModName(si) << "\n";
        }
        out << "\n@[expose] public section\n\n";
        out << "namespace Kepler.Graphs.StaticCert." << famCap << "Cert\n";
        out << "open Kepler.Graphs.StaticCert." << famCap << "Roots\n";
        if (maxFace >= 5 || g_use_s7a) {
            out << "open Kepler.Graphs.StaticCert." << famCap << "ArchTree\n";
            out << "set_option maxRecDepth 8192\n";
        }
        out << "\n";
        string archList = "(Kepler.Graphs.StaticCert." + famCap + "ArchTree." + archName + ".toListAux [])";
        string archThm = "rfl";
        string certPred = (g_use_s7a || g_use_azim_tau) ? "CertifiedS7Azim"
                        : ((maxFace >= 5) ? "CertifiedS7" : "Certified");
        string soundFn = g_use_s7a ? "checkPackedStaticDagS7A_sound_arch"
                       : ((maxFace >= 5) ? "checkPackedStaticDagS7_sound_arch" : "checkPackedStaticDag_sound_arch");
        string nilFn = (g_use_s7a || g_use_azim_tau) ? "forall_seedsS7Azim_nil"
                     : ((maxFace >= 5) ? "forall_seedsS7_nil" : "forall_seeds_nil");
        string consFn = (g_use_s7a || g_use_azim_tau) ? "forall_seedsS7Azim_cons"
                      : ((maxFace >= 5) ? "forall_seedsS7_cons" : "forall_seeds_cons");
        for (int i = lo; i < hi; ++i) {
            const auto& t = thms[i];
            out << "theorem cert_" << i << " : " << certPred << " " << maxFace << " " << archList << " r" << i
                << " := " << soundFn << " " << archThm << " ";
            if (t.seeds.empty()) {
                out << nilFn;
            } else {
                for (size_t k = 0; k < t.seeds.size(); ++k) {
                    out << "(" << consFn << " cert_" << t.seeds[k].second << " ";
                }
                out << nilFn;
                for (size_t k = 0; k < t.seeds.size(); ++k) out << ")";
            }
            out << " ok_" << i << "\n";
        }
        if (isLast) {
            out << "\ntheorem certified_" << family << "_seed : " << certPred << " " << maxFace << " "
                << archList << " (seedState " << maxFace << ") := cert_" << (M - 1) << "\n";
        }
        out << "\nend Kepler.Graphs.StaticCert." << famCap << "Cert\n";
    }
    printf("Emitted %d root file(s), %d shard file(s), %d chain file(s) for %d sub-theorems!\n",
           nRootFiles, nShards, nChainBlocks, M);
}

int main(int argc, char** argv) {
    glp_term_out(GLP_OFF);
    string family, archive_path, out_dir;
    int max_thm_words = 1000;
    int max_shard_words = 12000;
    int min_hub_words = 50;
    bool dry_run = false;
    bool cli_s7a_set = false, cli_bmode_set = false;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--family" && i + 1 < argc) family = argv[++i];
        else if (a == "--archive" && i + 1 < argc) archive_path = argv[++i];
        else if (a == "--out-dir" && i + 1 < argc) out_dir = argv[++i];
        else if (a == "--max-thm-words" && i + 1 < argc) max_thm_words = atoi(argv[++i]);
        else if (a == "--max-shard-words" && i + 1 < argc) max_shard_words = atoi(argv[++i]);
        else if (a == "--min-hub-words" && i + 1 < argc) min_hub_words = atoi(argv[++i]);
        else if (a == "--dry-run") dry_run = true;
        else if (a == "--s7a") { g_use_s7a = true; cli_s7a_set = true; }
        else if (a == "--no-s7a") { g_use_s7a = false; cli_s7a_set = true; }
        else if (a == "--no-pair-eff") { g_use_pair_eff = false; }
        else if (a == "--bmode" && i + 1 < argc) { g_bmode = argv[++i]; cli_bmode_set = true; }
        else if (a == "--work-cap" && i + 1 < argc) { g_work_cap_override = atoi(argv[++i]); }
        else if (a == "--kill-div" && i + 1 < argc) { g_kill_div = max(1, atoi(argv[++i])); }
        else if (a == "--inline-words" && i + 1 < argc) { g_inline_words = atoi(argv[++i]); }
        else if (a == "--inline-cost" && i + 1 < argc) { g_inline_cost = atoi(argv[++i]); }
        else if (a == "--azim-tau") { g_use_azim_tau = true; }
        else if (a == "--no-azim-tau") { g_use_azim_tau = false; }
        else if (a == "--azim-min-closed" && i + 1 < argc) { g_azim_min_closed = atoi(argv[++i]); }
        else if (a == "--azim-max-holes" && i + 1 < argc) { g_azim_max_holes = atoi(argv[++i]); }
        else if (a == "--azim-dualp") { g_azim_use_dualp = true; }
        else if (a == "--no-azim-sparse") { g_azim_sparse = 0; }
        else if (a == "--azim-sparse" && i + 1 < argc) { g_azim_sparse = atoi(argv[++i]); }
        else if (a == "--azim-work" && i + 1 < argc) { g_azim_work = max(1, atoi(argv[++i])); }
    }
    if ((family != "tri" && family != "quad" && family != "pent" && family != "hex") || archive_path.empty() || (!dry_run && out_dir.empty())) {
        fprintf(stderr, "Usage: %s --family tri|quad|pent|hex --archive <Tri|Quad|Pent|Hex.lean> --out-dir <dir> [--max-thm-words N] [--max-shard-words N] [--dry-run]\n", argv[0]);
        return 1;
    }
    if (!cli_s7a_set) g_use_s7a = true;
    if (!cli_bmode_set) {
        if (family == "tri") g_bmode = "baseline";
        else if (family == "quad") g_bmode = "hmin_deg_1ply";
        else g_bmode = "hsum_deg_1ply";
    }
    int maxFace = (family == "tri") ? 3 : (family == "quad") ? 4 : (family == "pent") ? 5 : 6;
    string famCap = (family == "tri") ? "Tri" : (family == "quad") ? "Quad" : (family == "pent") ? "Pent" : "Hex";
    string archName = (family == "tri") ? "triArchTree"
                    : (family == "quad") ? "quadArchTree"
                    : (family == "pent") ? "pentArchTree"
                    : "hexArchTree";
    string archDepthName = (family == "tri") ? "triArchDepth"
                         : (family == "quad") ? "quadArchDepth"
                         : (family == "pent") ? "pentArchDepth"
                         : "hexArchDepth";

    auto t0 = chrono::steady_clock::now();
    auto rawArch = parse_archive_lean(archive_path);
    unordered_map<string, ArchEntry> archMap;
    for (int idx = 0; idx < (int)rawArch.size(); ++idx) {
        int maxV = -1;
        for (const auto& f : rawArch[idx]) for (int v : f) maxV = max(maxV, v);
        int nv = maxV + 1;
        CanonInfo c = compute_canon(rawArch[idx], {}, nv);
        archMap[c.key] = {idx, nv, rawArch[idx], c};
    }
    printf("Loaded %zu archive graphs from %s (unique canon=%zu)\n", rawArch.size(), archive_path.c_str(), archMap.size());

    PeelState root = make_seed(maxFace);
    Pass1Graph p1;
    p1.maxFace = maxFace;
    p1.archMap = &archMap;
    p1.dfs(root);
    double t1 = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("Pass 1 (%s): dag_nodes=%lld merges=%lld prunes=%lld leaves=%lld raw_words=%lld (%.2fs)\n",
           famCap.c_str(), p1.dag_nodes, p1.merges, p1.prunes, p1.leaves, p1.nodes[0].raw_words, t1);

    vector<int> cut_order;
    p1.mark_cuts(max_thm_words, min_hub_words, cut_order);

    unordered_map<string, pair<int, int>> p1_choices;
    unordered_set<string> p1_needs_commit;
    if (g_use_s7a) {
        for (const auto& nd : p1.nodes) {
            if (nd.is_split && !nd.canon.key.empty()) {
                p1_choices[nd.canon.key] = {nd.hi, nd.rot};
                if (nd.merge_refs > 0) p1_needs_commit.insert(nd.canon.key);
            }
        }
    }
    SubDagEmitter em;
    em.maxFace = maxFace;
    em.archMap = &archMap;
    if (g_use_s7a) {
        em.p1_choices = &p1_choices;
        em.p1_needs_commit = &p1_needs_commit;
    }
    for (int u : cut_order) {
        em.emit_cut(p1.nodes[u].state, p1.nodes[u].canon, max_thm_words);
    }
    long long tot_nodes = 0, tot_merges = 0, tot_prunes = 0, tot_leaves = 0, tot_words = 0, max_w = 0;
    for (const auto& t : em.thms) {
        tot_nodes += t.dag_nodes;
        tot_merges += t.merges;
        tot_prunes += t.prunes;
        tot_leaves += t.leaves;
        tot_words += (long long)t.words.size();
        max_w = max(max_w, (long long)t.words.size());
    }
    double t2 = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("Pass 2 (%s): sub_thms=%zu dag_nodes=%lld merges=%lld prunes=%lld leaves=%lld words=%lld max_thm_words=%lld (%.2fs)\n",
           famCap.c_str(), em.thms.size(), tot_nodes, tot_merges, tot_prunes, tot_leaves, tot_words, max_w, t2);
    printf("AzimTau (%s): calls=%lld cache_hits=%lld hits=%lld (open=%lld closed=%lld) distinct_tag7=%zu max_nnz=%lld maxD=%lld maxAcc=%lld maxBits=%lld\n",
           famCap.c_str(), g_azim_calls, g_azim_cache_hits, g_azim_hits, g_azim_open_hits, g_azim_closed_hits,
           g_surv_tag7.size(), g_azim_max_nnz, g_azim_max_D, g_azim_max_acc, g_azim_max_bits);

    if (!dry_run) {
        write_subdag_lean_files(out_dir, family, famCap, maxFace, archName, archDepthName, em.thms, max_shard_words);
    }
    return 0;
}
