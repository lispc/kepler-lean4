// gen_pent_opt.cc — Production Pent M4 (p=2) Optimized Iso-DAG Certificate Generator
// Supports:
//   --mode A : 100% ZERO-edit ProdCert v1 compatible!
//              + Exact LP UB acceleration (exact match to baseline)
//              + Redundant-polyDual elimination + B1-before-B2 on final non-archive + min-card D=1 B2 duals
//              + Exact post-expansion word-capped root partitioning (strict Peak RSS <= 5.2 GiB!)
//              + Cascade-aware shared-node promotion + cohesive 3,600-split sharding
//              + Shard-local `localArch` (eliminates 329 MB Pent.olean import & 8,065-step listGetOpt!)
//   --mode B : Minimal pure-kernel ProdCert v2 (~380 Lean lines, 0 sorry, 0 native_decide, Std 3):
//              + All Mode A optimizations
//              + M2_simple vertex tie-breaker (minH -> maxDeg; 25 Lean lines via peel_any_edge_complete)
//              + enhPre (finV_deg<3 + tame12o pre-filter in projDegExceeds; 70 Lean lines)
//              + strongB2 (g.n==15 forced 3-gons + per-vertex noNewExc + maxDeg<=4 cap; 155 Lean lines)
//              + b2SingleFast (tag 1, 4-bit v, 66% of B2) + b2PairFast (tag 1b, 8-bit u,v, 32% of B2; 130 Lean lines)
//
// Emits exact plan TSV + binary certificate bundle for 100% independent mirror verification!

#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <cmath>
#include <cassert>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <queue>
#include <chrono>
#include <functional>
#include <glpk.h>

using namespace std;

static const int MAXF = 40, MAXV = 24, MAXLEN = 24;
static const int SQUANDER_TARGET = 15410;
static const int EXCESS_TCOUNT = 6295;

struct BigNat {
    vector<uint32_t> d;
    BigNat() {}
    explicit BigNat(uint64_t v) {
        if (v) { d.push_back((uint32_t)(v & 0xFFFFFFFFULL)); if (v >> 32) d.push_back((uint32_t)(v >> 32)); }
    }
    void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
    bool isZero() const { return d.empty(); }
    string toDec() const {
        if (d.empty()) return "0";
        vector<uint32_t> tmp = d;
        string s;
        while (!tmp.empty()) {
            uint64_t rem = 0;
            for (int i = (int)tmp.size() - 1; i >= 0; --i) {
                uint64_t cur = (rem << 32) | tmp[i];
                tmp[i] = (uint32_t)(cur / 1000000000ULL);
                rem = cur % 1000000000ULL;
            }
            while (!tmp.empty() && tmp.back() == 0) tmp.pop_back();
            char buf[16];
            if (tmp.empty()) snprintf(buf, sizeof(buf), "%llu", (unsigned long long)rem);
            else snprintf(buf, sizeof(buf), "%09llu", (unsigned long long)rem);
            s = string(buf) + s;
        }
        return s;
    }
    void add_u64(uint64_t v) {
        uint64_t carry = v;
        for (size_t i = 0; carry && i < d.size(); ++i) {
            uint64_t cur = (uint64_t)d[i] + carry;
            d[i] = (uint32_t)(cur & 0xFFFFFFFFULL); carry = cur >> 32;
        }
        while (carry) { d.push_back((uint32_t)(carry & 0xFFFFFFFFULL)); carry >>= 32; }
    }
    void shl(int bits) {
        if (d.empty() || bits == 0) return;
        int words = bits / 32, rem = bits % 32;
        if (rem) {
            uint64_t carry = 0;
            for (size_t i = 0; i < d.size(); ++i) {
                uint64_t cur = ((uint64_t)d[i] << rem) | carry;
                d[i] = (uint32_t)(cur & 0xFFFFFFFFULL); carry = cur >> 32;
            }
            if (carry) d.push_back((uint32_t)carry);
        }
        if (words) d.insert(d.begin(), words, 0);
    }
    void shl_add(int bits, uint64_t val) { shl(bits); add_u64(val); }
};

struct Graph {
    uint8_t n, nf;
    uint8_t fl[MAXF];
    uint8_t fv[MAXF][MAXLEN];
    uint8_t fin[MAXF];
    uint8_t atn[MAXV];
    uint8_t at[MAXV][MAXF];
    uint8_t h[MAXV];
};

static bool graphEq(const Graph& a, const Graph& b) {
    if (a.n != b.n || a.nf != b.nf) return false;
    for (int v = 0; v < a.n; ++v) if (a.h[v] != b.h[v]) return false;
    for (int f = 0; f < a.nf; ++f) {
        if (a.fin[f] != b.fin[f] || a.fl[f] != b.fl[f]) return false;
        for (int i = 0; i < a.fl[f]; ++i) if (a.fv[f][i] != b.fv[f][i]) return false;
    }
    for (int v = 0; v < a.n; ++v) {
        if (a.atn[v] != b.atn[v]) return false;
        for (int i = 0; i < a.atn[v]; ++i) if (a.at[v][i] != b.at[v][i]) return false;
    }
    return true;
}

static bool g_modeB = false; // false = Mode A (0-Lean-edit), true = Mode B (Scheme B)
static bool g_useM2 = false;
static bool g_useEnhPre = false;
static bool g_useStrongB2 = false;
static int g_maxN = 0, g_maxNf = 0, g_maxFaceLen = 0, g_maxAtN = 0;
static uint64_t g_sumOrigArchIdx = 0, g_sumLocalArchIdx = 0;
static uint64_t g_cntNf3Rule = 0, g_cntMaxDeg4Rule = 0, g_cntVNoNewExcRule = 0;
static inline void recordGraphBounds(const Graph& g) {
    if (g.n > g_maxN) g_maxN = g.n;
    if (g.nf > g_maxNf) g_maxNf = g.nf;
    for (int f = 0; f < g.nf; ++f) if (g.fl[f] > g_maxFaceLen) g_maxFaceLen = g.fl[f];
    for (int v = 0; v < g.n; ++v) if (g.atn[v] > g_maxAtN) g_maxAtN = g.atn[v];
}

static inline int maxGon(int p) { return p + 3; }
static inline uint8_t nextElem(const uint8_t* xs, int m, uint8_t base, uint8_t x) {
    for (int i = 0; i < m; ++i) if (xs[i] == x) return (i + 1 < m) ? xs[i + 1] : base;
    return base;
}
static inline uint8_t nextVertex(const Graph& g, int f, uint8_t v) { return nextElem(g.fv[f], g.fl[f], g.fv[f][0], v); }
static inline int betweenBuf(const uint8_t* vs, int m, uint8_t a, uint8_t b, uint8_t* out) {
    int ia = 0; while (ia < m && vs[ia] != a) ++ia;
    int cnt = 0;
    for (int j = ia + 1; j < m; ++j) { if (vs[j] == b) return cnt; out[cnt++] = vs[j]; }
    for (int j = 0; j < ia; ++j) { if (vs[j] == b) return cnt; out[cnt++] = vs[j]; }
    return cnt;
}
static inline bool finalGraph(const Graph& g) {
    for (int f = 0; f < g.nf; ++f) if (!g.fin[f]) return false;
    return true;
}

static vector<pair<vector<uint8_t>, int>> ENUM_CACHE[7][MAXLEN + 1];
static vector<vector<uint8_t>> computeEnumerator(int inner, int outer) {
    int k = inner - 2; vector<vector<uint8_t>> cur = {{0}};
    for (int step = 0; step < k; ++step) {
        vector<vector<uint8_t>> nxt;
        for (auto& xs : cur) {
            uint8_t last = xs.back();
            for (int v = last; v < outer - 1; ++v) {
                vector<uint8_t> ys = xs; ys.push_back((uint8_t)v); nxt.push_back(std::move(ys));
            }
        }
        cur = std::move(nxt);
    }
    for (auto& xs : cur) xs.push_back((uint8_t)(outer - 1));
    return cur;
}
static void initEnumCache() {
    for (int inner = 3; inner <= 6; ++inner)
        for (int outer = 3; outer <= MAXLEN; ++outer) {
            auto raw = computeEnumerator(inner, outer);
            for (auto& is_ : raw) {
                int add = 0; for (size_t i = 1; i < is_.size(); ++i) if (is_[i] == is_[i - 1]) ++add;
                ENUM_CACHE[inner][outer].push_back({std::move(is_), add});
            }
        }
}

static inline pair<int, int> splitFaceFast(Graph& g, uint8_t ram1, uint8_t ram2, int ofi, int nNew) {
    uint8_t vs1[MAXLEN], vs2[MAXLEN];
    int l1 = betweenBuf(g.fv[ofi], g.fl[ofi], ram1, ram2, vs1);
    int l2 = betweenBuf(g.fv[ofi], g.fl[ofi], ram2, ram1, vs2);
    uint8_t f1[MAXLEN], f2[MAXLEN]; int nf1 = 0, nf2 = 0;
    for (int i = nNew - 1; i >= 0; --i) f1[nf1++] = (uint8_t)(g.n + i);
    f1[nf1++] = ram1; for (int i = 0; i < l1; ++i) f1[nf1++] = vs1[i]; f1[nf1++] = ram2;
    f2[nf2++] = ram2; for (int i = 0; i < l2; ++i) f2[nf2++] = vs2[i]; f2[nf2++] = ram1;
    for (int i = 0; i < nNew; ++i) f2[nf2++] = (uint8_t)(g.n + i);
    int newi = g.nf;
    for (int i = 0; i < l1; ++i) {
        uint8_t v = vs1[i];
        for (int j = 0; j < g.atn[v]; ++j) if (g.at[v][j] == ofi) { g.at[v][j] = (uint8_t)newi; break; }
    }
    for (int j = 0; j < g.atn[ram1]; ++j) {
        if (g.at[ram1][j] == ofi) {
            for (int k = g.atn[ram1]; k > j; --k) g.at[ram1][k] = g.at[ram1][k - 1];
            g.at[ram1][j + 1] = (uint8_t)newi; g.atn[ram1]++; break;
        }
    }
    for (int j = 0; j < g.atn[ram2]; ++j) {
        if (g.at[ram2][j] == ofi) {
            for (int k = g.atn[ram2]; k > j; --k) g.at[ram2][k] = g.at[ram2][k - 1];
            g.at[ram2][j] = (uint8_t)newi; g.atn[ram2]++; break;
        }
    }
    for (int t = 0; t < nNew; ++t) {
        uint8_t nv = (uint8_t)(g.n + t);
        g.atn[nv] = 2; g.at[nv][0] = (uint8_t)newi; g.at[nv][1] = (uint8_t)ofi;
        g.h[nv] = (uint8_t)min<int>(g.h[ram1] + t + 1, g.h[ram2] + nNew - t);
    }
    g.fl[ofi] = (uint8_t)nf2; memcpy(g.fv[ofi], f2, nf2); g.fin[ofi] = 0;
    g.fl[newi] = (uint8_t)nf1; memcpy(g.fv[newi], f1, nf1); g.fin[newi] = 0;
    g.nf++; g.n = (uint8_t)(g.n + nNew);
    return {newi, ofi};
}
static inline void subdivFaceFast(Graph& g, int fidx, const uint8_t* bvs, const vector<uint8_t>& is_) {
    if (is_.empty()) return;
    uint8_t u = bvs[is_[0]]; int prevIdx = is_[0]; int nNew = 0;
    for (size_t t = 1; t < is_.size(); ++t) {
        int k = is_[t];
        if (k == prevIdx) nNew++;
        else {
            uint8_t w = bvs[k];
            if (nNew == 0 && prevIdx + 1 == k) { u = w; prevIdx = k; nNew = 0; }
            else { auto fr = splitFaceFast(g, u, w, fidx, nNew); fidx = fr.second; u = w; prevIdx = k; nNew = 0; }
        }
    }
    g.fin[fidx] = 1;
}

struct Squander {
    static inline int faceW(int n) {
        if (n == 3) return 0; if (n == 4) return 2058; if (n == 5) return 4819; if (n == 6) return 7120;
        return SQUANDER_TARGET;
    }
    static inline int vertW(int p, int q) {
        if (q == 0) { if (p==5) return 395; if (p==4) return 3466; if (p==6) return 6854; if (p==7) return 14493; return SQUANDER_TARGET; }
        if (q == 1) { if (p==3) return 3106; if (p==4) return 3655; if (p==2) return 7967; if (p==5) return 11354; return SQUANDER_TARGET; }
        if (q == 2) { if (p==2) return 4116; if (p==1) return 6557; if (p==3) return 8165; return SQUANDER_TARGET; }
        if (q == 3) { if (p==1) return 6176; if (p==0) return 6177; if (p==2) return 12846; return SQUANDER_TARGET; }
        if (q == 4 && p == 0) return 9696;
        return SQUANDER_TARGET;
    }
};
static inline int faceSquanderLowerBound(const Graph& g) {
    int s = 0; for (int f = 0; f < g.nf; ++f) if (g.fin[f]) s += Squander::faceW(g.fl[f]); return s;
}
static inline int maxDegOfFsq(int fsq) { return (fsq >= 9115) ? 5 : (fsq >= 917 ? 6 : 7); }
static inline int minBTriFast(int t, int d) {
    if (t<=5 && d<=5) return 395; if (t<=6 && d<=6) return 6854; if (t<=7 && d<=7) return 14493; return SQUANDER_TARGET;
}
static inline int minBGenFast(int t, int q, int d) {
    if (q == 0) return minBTriFast(t, d);
    if (q == 1) { if (t<=3 && d<=4) return 3106; if (t<=4 && d<=5) return 3655; if (t<=5 && d<=6) return 11354; return SQUANDER_TARGET; }
    if (q == 2) { if (t<=2 && d<=4) return 4116; if (t<=3 && d<=5) return 8165; return SQUANDER_TARGET; }
    if (q == 3) { if (t<=1 && d<=4) return 6176; if (t<=2 && d<=5) return 12846; return SQUANDER_TARGET; }
    if (q == 4) { if (t==0 && d<=4) return 9696; return SQUANDER_TARGET; }
    return SQUANDER_TARGET;
}
static int g_curP = 2;
static inline int squanderVertexS7Fast(int t, int q, int r5, int r6) {
    int r = r5 + r6;
    int deg = t + q + r;
    if (r == 0) return Squander::vertW(t, q);
    if (deg < 3 || deg > 6) return SQUANDER_TARGET;
    if (deg == 6 && !(t == 5 && q == 0 && r == 1)) return SQUANDER_TARGET;
    if (t == 5 && q == 0 && r5 == 1 && r6 == 0) return 12160;
    if (t == 5 && q == 0 && r5 == 0 && r6 == 1) return 13415;
    if (t == 2 && q == 0 && r5 == 1 && r6 == 0) return 6553;
    if (t == 2 && q == 0 && r5 == 0 && r6 == 1) return 8854;
    if (t == 3 && q == 1 && r5 == 1 && r6 == 0) return 8963;
    if (t == 3 && q == 1 && r5 == 0 && r6 == 1) return 10284;
    if (t == 2 && q == 2 && r5 == 1 && r6 == 0) return 13466;
    if (t == 2 && q == 2 && r5 == 0 && r6 == 1) return 14787;
    if (t == 2 && q == 1 && r5 == 2 && r6 == 0) return 14392;
    if (t == 2 && q == 1 && r5 == 1 && r6 == 1) return SQUANDER_TARGET;
    if (t == 2 && q == 1 && r5 == 0 && r6 == 2) return SQUANDER_TARGET;
    if (t == 1 && q == 3 && r == 1) return SQUANDER_TARGET;
    if (t == 4 && q == 0 && r5 == 1 && r6 == 0) return 5915;
    if (t == 4 && q == 0 && r5 == 0 && r6 == 1) return 7655;
    if (t == 3 && q == 0 && r5 == 2 && r6 == 0) return 11819;
    if (t == 2 && q == 0 && r5 == 2 && r6 == 0) return 9916;
    if (t == 2 && q == 0 && r5 == 3 && r6 == 0) return SQUANDER_TARGET;
    if (t == 3 && q == 0 && r5 == 1 && r6 == 1) return 12714;
    if (t == 0 && q == 3 && r5 == 1 && r6 == 0) return 11555;
    return 2058 * q + 4819 * r5 + 7120 * r6;
}

static int g_minBS7Table[8][8][8][8][8][8][2]; // [t][q][r5][r6][deg][hiDeg][vNoNewExc]

static inline int minBS7Exact(int p, int t, int q, int r5, int r6, int deg, int hiDeg, bool vNoNewExc) {
    int loD = max(3, deg);
    if (hiDeg < loD || hiDeg < t + q + r5 + r6) return SQUANDER_TARGET;
    bool allow5 = (!vNoNewExc) && (p >= 2);
    bool allow6 = (!vNoNewExc) && (p >= 3);
    int best = SQUANDER_TARGET;
    for (int t2 = t; t2 <= hiDeg; ++t2) {
        if (t2 + q + r5 + r6 > hiDeg) break;
        for (int q2 = q; q2 <= hiDeg - t2; ++q2) {
            if (t2 + q2 + r5 + r6 > hiDeg) break;
            int r5max = allow5 ? (hiDeg - t2 - q2) : r5;
            for (int r5_2 = r5; r5_2 <= r5max; ++r5_2) {
                if (t2 + q2 + r5_2 + r6 > hiDeg) break;
                int r6max = allow6 ? (hiDeg - t2 - q2 - r5_2) : r6;
                for (int r6_2 = r6; r6_2 <= r6max; ++r6_2) {
                    int d2 = t2 + q2 + r5_2 + r6_2;
                    if (d2 >= loD && d2 <= hiDeg) {
                        int w = squanderVertexS7Fast(t2, q2, r5_2, r6_2);
                        if (w < best) best = w;
                    }
                }
            }
        }
    }
    return best;
}

static void initTightTableS7(int p) {
    for (int t = 0; t <= 7; ++t)
      for (int q = 0; q <= 7; ++q)
        for (int r5 = 0; r5 <= 7; ++r5)
          for (int r6 = 0; r6 <= 7; ++r6)
            for (int deg = 0; deg <= 7; ++deg)
              for (int hiDeg = 0; hiDeg <= 7; ++hiDeg)
                for (int nne = 0; nne < 2; ++nne)
                  g_minBS7Table[t][q][r5][r6][deg][hiDeg][nne] =
                      (t + q + r5 + r6 <= hiDeg) ? minBS7Exact(p, t, q, r5, r6, deg, hiDeg, nne != 0) : SQUANDER_TARGET;
}

static inline bool isTameFastV2b(const Graph& g) {
    if (g.n < 13 || g.n > 15) return false;
    for (int v = 0; v < g.n; ++v) {
        int deg = g.atn[v]; if (deg < 3) return false;
        int t = 0, q = 0, r5 = 0, r6 = 0, e = 0;
        for (int i = 0; i < deg; ++i) {
            int f = g.at[v][i];
            if (g.fin[f]) {
                if (g.fl[f] == 3) t++;
                else if (g.fl[f] == 4) q++;
                else if (g.fl[f] == 5) { r5++; e++; }
                else if (g.fl[f] == 6) { r6++; e++; }
                else if (g.fl[f] >= 7) e++;
            }
        }
        if (e > 0 && deg == 6 && (q > 0 || e >= 2)) return false;
        if (e > 0 && (r5 + r6 == e) && squanderVertexS7Fast(t, q, r5, r6) >= SQUANDER_TARGET) return false;
    }
    return true;
}

static inline bool pruneB1Fast(const Graph& g) {
    if (g.n > 15) return true;
    int fsq = faceSquanderLowerBound(g);
    if (fsq >= SQUANDER_TARGET) return true;
    int maxDegGlobal = maxDegOfFsq(fsq);
    for (int v = 0; v < g.n; ++v) {
        int deg = g.atn[v], t = 0, q = 0, r5 = 0, r6 = 0, e = 0; bool finV = true;
        for (int i = 0; i < deg; ++i) {
            int f = g.at[v][i];
            if (!g.fin[f]) finV = false;
            else if (g.fl[f] == 3) t++;
            else if (g.fl[f] == 4) q++;
            else if (g.fl[f] == 5) { r5++; e++; }
            else if (g.fl[f] == 6) { r6++; e++; }
            else if (g.fl[f] >= 7) e++;
        }
        int lim = (e == 0) ? maxDegGlobal : min(6, maxDegGlobal);
        if (deg > lim) return true;
        if (e != 0 && deg == 6 && (q != 0 || e >= 2)) return true;
        if (finV) {
            if (deg < 3 ||
                (e == 0 && Squander::vertW(t, q) >= SQUANDER_TARGET) ||
                (e != 0 && deg == 6 && !(t == 5 && q == 0 && e == 1)) ||
                (e != 0 && (r5 + r6 == e) && squanderVertexS7Fast(t, q, r5, r6) >= SQUANDER_TARGET))
                return true;
        }
    }
    return false;
}

struct B2Row { int mode = 0, rhs = 0; };
static inline B2Row b2RowInfoFast(int maxDeg, bool noNewExc, const Graph& g, int v) {
    int deg = g.atn[v], t = 0, q = 0, r5 = 0, r6 = 0, e = 0; bool finV = true;
    int maxNfLen = 0, nNf3 = 0, maxDegInc = 0;
    for (int i = 0; i < deg; ++i) {
        int f = g.at[v][i];
        if (!g.fin[f]) {
            finV = false;
            if (g.fl[f] > maxNfLen) maxNfLen = g.fl[f];
            if (g.fl[f] == 3) nNf3++;
            maxDegInc += max(0, (int)g.fl[f] - 3);
        } else if (g.fl[f] == 3) t++;
        else if (g.fl[f] == 4) q++;
        else if (g.fl[f] == 5) { r5++; e++; }
        else if (g.fl[f] == 6) { r6++; e++; }
        else if (g.fl[f] >= 7) e++;
    }
    if (g.n == 15 && !finV) {
        int nfRem = (deg - t - q - e) - nNf3;
        if (nNf3 > 0) g_cntNf3Rule++;
        t += nNf3;
        if (nfRem == 0) finV = true;
    }
    if (finV) {
        if (e == 0) return {1, Squander::vertW(t, q)};
        if (deg == 6 && t == 5 && q == 0 && e == 1) {
            if (r5 == 1 && r6 == 0) return {1, 12160};
            return {2, EXCESS_TCOUNT};
        }
        if (t == 2 && q == 0 && e == 1) return {2, 1734};
        if (t == 3 && q == 1 && e == 1) {
            if (r5 == 1 && r6 == 0) return {1, 8963};
            return {3, 3164};
        }
        if (t == 2 && q == 2 && e == 1) {
            if (r5 == 1 && r6 == 0) return {1, 13466};
            return {3, 7667};
        }
        if (t == 2 && q == 1 && e == 2) {
            if (r5 == 2 && r6 == 0) return {1, 14392};
            return {3, 2664};
        }
        if (t == 4 && q == 0 && e == 1) {
            if (r5 == 1 && r6 == 0) return {1, 5915};
            return {2, 535};
        }
        if (r5 + r6 == e) {
            int totW = squanderVertexS7Fast(t, q, r5, r6);
            int base = 2058 * q + 4819 * r5 + 7120 * r6;
            if (base < totW) return {1, totW};
            return {0, 0};
        }
        return {0, 0};
    }
    if (deg == 6 && q == 0 && e == 1) return {2, EXCESS_TCOUNT};
    if (r5 + r6 == e) {
        bool vNoNewExc = noNewExc || (maxNfLen + (15 - g.n) < 5);
        if (!noNewExc && vNoNewExc) g_cntVNoNewExcRule++;
        int hiDeg = maxDeg;
        if (g.n == 15 && deg + maxDegInc < maxDeg) hiDeg = deg + maxDegInc;
        int rhs = (t <= 7 && q <= 7 && r5 <= 7 && r6 <= 7 && deg <= 7 && hiDeg <= 7)
                  ? g_minBS7Table[t][q][r5][r6][deg][hiDeg][vNoNewExc ? 1 : 0]
                  : minBS7Exact(g_curP, t, q, r5, r6, deg, hiDeg, vNoNewExc);
        int base = 2058 * q + 4819 * r5 + 7120 * r6;
        if (base < rhs) return {1, rhs};
        return {0, 0};
    }
    return {0, 0};
}

static inline bool countsFaceS7(int mode, const Graph& g, int f) {
    if (!g.fin[f]) return true;
    if (mode == 1) return true;
    if (mode == 2) return g.fl[f] == 3;
    return g.fl[f] <= 4;
}

struct FarkasDual { bool ok = false; uint64_t D = 0; vector<pair<int, uint64_t>> duals; };
static bool verifyFarkasInt(int p, const Graph& g, int extraFace, int extraW,
                            uint64_t D, const vector<pair<int, uint64_t>>& duals) {
    if (!D) return false;
    int fsq = faceSquanderLowerBound(g), maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    B2Row rows[MAXV]; for (int v = 0; v < g.n; ++v) rows[v] = b2RowInfoFast(maxDeg, noNewExc, g, v);
    uint64_t yAll[MAXV] = {0}, yTri[MAXV] = {0}, yTQ[MAXV] = {0}; __int128 lhs = 0;
    for (auto& pr : duals) {
        int v = pr.first; uint64_t y = pr.second;
        if (v < 0 || v >= g.n) return false;
        if (rows[v].mode == 1) { yAll[v] += y; lhs += (__int128)y * rows[v].rhs; }
        else if (rows[v].mode == 2) { yTri[v] += y; lhs += (__int128)y * rows[v].rhs; }
        else if (rows[v].mode == 3) { yTQ[v] += y; lhs += (__int128)y * rows[v].rhs; }
    }
    for (int f = 0; f < g.nf; ++f) {
        uint64_t cf = 0; bool isTriOrNf = (!g.fin[f] || g.fl[f] == 3); bool isTQOrNf = (!g.fin[f] || g.fl[f] <= 4);
        for (int j = 0; j < g.fl[f]; ++j) {
            uint8_t v = g.fv[f][j];
            cf += yAll[v];
            if (isTriOrNf) cf += yTri[v];
            if (isTQOrNf) cf += yTQ[v];
        }
        if (cf > D) return false;
        if (g.fin[f]) lhs += (__int128)(D - cf) * Squander::faceW(g.fl[f]);
        else if (f == extraFace && extraW > 0) lhs += (__int128)(D - cf) * extraW;
    }
    return lhs >= (__int128)SQUANDER_TARGET * D;
}
static uint64_t gcd_u64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
static glp_prob* g_lp = nullptr;

static int tryMinCardD1Dual(int p, const Graph& g, int extraFace, int extraW, FarkasDual& out) {
    int fsq = faceSquanderLowerBound(g);
    int base = fsq + (extraFace >= 0 ? extraW : 0);
    if (base >= SQUANDER_TARGET) { out.ok = true; out.D = 1; out.duals.clear(); return 1; }
    int maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    int fW[MAXF]; for (int f = 0; f < g.nf; ++f) fW[f] = g.fin[f] ? Squander::faceW(g.fl[f]) : (f == extraFace ? extraW : 0);
    struct Cand { int v, gain, mode; uint64_t fmask; };
    Cand cands[MAXV]; int nc = 0, sumPos = 0; bool allNE = true;
    for (int v = 0; v < g.n; ++v) {
        B2Row br = b2RowInfoFast(maxDeg, noNewExc, g, v);
        if (!br.mode || br.rhs <= 0) continue;
        int sub = 0; uint64_t fmask = 0;
        for (int i = 0; i < g.atn[v]; ++i) {
            int f = g.at[v][i];
            if (!countsFaceS7(br.mode, g, f)) continue;
            fmask |= (1ULL << f); sub += fW[f];
        }
        int gain = br.rhs - sub;
        if (gain > 0) { cands[nc++] = {v, gain, br.mode, fmask}; sumPos += gain; if (!fmask) allNE = false; }
    }
    if (allNE && base + sumPos < SQUANDER_TARGET) return 0;
    for (int i = 0; i < nc; ++i)
        if (base + cands[i].gain >= SQUANDER_TARGET) { out.ok = true; out.D = 1; out.duals = {{cands[i].v, 1}}; return 1; }
    if (nc <= 1) return 0;
    sort(cands, cands + nc, [](const Cand& a, const Cand& b) { return a.gain != b.gain ? a.gain > b.gain : a.v < b.v; });
    for (int i = 0; i < nc; ++i) {
        if (base + cands[i].gain * 2 < SQUANDER_TARGET) break;
        for (int j = i + 1; j < nc; ++j) {
            if (base + cands[i].gain + cands[j].gain < SQUANDER_TARGET) break;
            if ((cands[i].fmask & cands[j].fmask) == 0) {
                int u = cands[i].v, w = cands[j].v; if (u > w) swap(u, w);
                out.ok = true; out.D = 1; out.duals = {{u, 1}, {w, 1}}; return 1;
            }
        }
    }
    uint64_t used = 0; int total = base; vector<pair<int, uint64_t>> ds;
    for (int i = 0; i < nc; ++i) if ((used & cands[i].fmask) == 0) {
        used |= cands[i].fmask; total += cands[i].gain; ds.push_back({cands[i].v, 1});
        if (total >= SQUANDER_TARGET) { sort(ds.begin(), ds.end()); out.ok = true; out.D = 1; out.duals = std::move(ds); return 1; }
    }
    return -1;
}

static bool extractIntDual(int p, const Graph& g, int extraFace, int extraW,
                           const vector<int>& rowVert, const vector<double>& uvec, FarkasDual& out) {
    static const uint64_t cands[] = {1,2,3,4,5,6,8,10,12,15,20,24,30,60,120,240,360,720,1000,2520,10000};
    int fsq = faceSquanderLowerBound(g), maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    B2Row rows[MAXV]; for (int v = 0; v < g.n; ++v) rows[v] = b2RowInfoFast(maxDeg, noNewExc, g, v);
    for (uint64_t D0 : cands) for (int mode = 0; mode < 2; ++mode) {
        vector<pair<int, uint64_t>> ds; uint64_t yAll[MAXV] = {0}, yTri[MAXV] = {0}, yTQ[MAXV] = {0};
        for (size_t i = 0; i < rowVert.size(); ++i) {
            double val = uvec[i] * (double)D0; if (val <= 1e-12) continue;
            uint64_t yi = (mode == 0) ? (uint64_t)llround(val) : (uint64_t)floor(val + 1e-12);
            if (!yi) continue;
            int v = rowVert[i]; ds.push_back({v, yi});
            if (rows[v].mode == 1) yAll[v] += yi; else if (rows[v].mode == 2) yTri[v] += yi; else if (rows[v].mode == 3) yTQ[v] += yi;
        }
        uint64_t maxC = 0;
        for (int f = 0; f < g.nf; ++f) {
            uint64_t cf = 0; bool isT = (!g.fin[f] || g.fl[f] == 3); bool isTQ = (!g.fin[f] || g.fl[f] <= 4);
            for (int j = 0; j < g.fl[f]; ++j) { uint8_t v = g.fv[f][j]; cf += yAll[v]; if (isT) cf += yTri[v]; if (isTQ) cf += yTQ[v]; }
            maxC = max(maxC, cf);
        }
        vector<uint64_t> tryDs; if (maxC <= D0) tryDs.push_back(D0); if (maxC > 0 && maxC != D0) tryDs.push_back(maxC);
        for (uint64_t Dtry : tryDs) if (verifyFarkasInt(p, g, extraFace, extraW, Dtry, ds)) {
            uint64_t g0 = Dtry; for (auto& pr : ds) g0 = gcd_u64(g0, pr.second);
            if (g0 > 1) { Dtry /= g0; for (auto& pr : ds) pr.second /= g0; }
            sort(ds.begin(), ds.end()); out.ok = true; out.D = Dtry; out.duals = std::move(ds); return true;
        }
    }
    return false;
}

static FarkasDual solveB2Dual(int p, const Graph& g, int extraFace = -1, int extraW = 0) {
    FarkasDual res; if (g.n > 15) return res;
    int r = tryMinCardD1Dual(p, g, extraFace, extraW, res); if (r >= 0) return res;
    if (!g_lp) g_lp = glp_create_prob(); else glp_erase_prob(g_lp);
    glp_set_obj_dir(g_lp, GLP_MIN); glp_add_cols(g_lp, g.nf);
    for (int f = 0; f < g.nf; ++f) {
        double lb = g.fin[f] ? (double)Squander::faceW(g.fl[f]) : (f == extraFace ? (double)extraW : 0.0);
        glp_set_col_bnds(g_lp, f + 1, GLP_LO, lb, 0.0); glp_set_obj_coef(g_lp, f + 1, 1.0);
    }
    int fsq = faceSquanderLowerBound(g), maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    vector<int> ia(1,0), ja(1,0), rowVert; vector<double> ar(1,0.0), rowLb; int nRows = 0;
    for (int v = 0; v < g.n; ++v) {
        B2Row br = b2RowInfoFast(maxDeg, noNewExc, g, v);
        if (!br.mode || br.rhs <= 0) continue;
        vector<int> incF;
        for (int f = 0; f < g.nf; ++f) {
            bool hasV = false; for (int j = 0; j < g.fl[f]; ++j) if (g.fv[f][j] == v) { hasV = true; break; }
            if (!hasV) continue;
            if (!countsFaceS7(br.mode, g, f)) continue;
            incF.push_back(f);
        }
        if (incF.empty()) continue;
        nRows++; rowVert.push_back(v); rowLb.push_back((double)br.rhs);
        for (int f : incF) { ia.push_back(nRows); ja.push_back(f + 1); ar.push_back(1.0); }
    }
    if (nRows > 0) {
        glp_add_rows(g_lp, nRows);
        for (int r = 1; r <= nRows; ++r) glp_set_row_bnds(g_lp, r, GLP_LO, rowLb[r - 1], 0.0);
        glp_load_matrix(g_lp, (int)ia.size() - 1, ia.data(), ja.data(), ar.data());
    }
    glp_smcp parm; glp_init_smcp(&parm); parm.msg_lev = GLP_MSG_OFF; parm.meth = GLP_DUALP; parm.presolve = GLP_OFF;
    int rc = glp_simplex(g_lp, &parm); int st = (rc == 0) ? glp_get_status(g_lp) : GLP_UNDEF;
    if (st != GLP_OPT) { parm.presolve = GLP_ON; rc = glp_simplex(g_lp, &parm); st = (rc == 0) ? glp_get_status(g_lp) : GLP_UNDEF; }
    if (st == GLP_OPT && glp_get_obj_val(g_lp) >= 15409.99) {
        vector<double> uvec(nRows); for (int r = 1; r <= nRows; ++r) uvec[r - 1] = max(0.0, glp_get_row_dual(g_lp, r));
        if (!extractIntDual(p, g, extraFace, extraW, rowVert, uvec, res)) {
            glp_smcp eparm; glp_init_smcp(&eparm); eparm.msg_lev = GLP_MSG_OFF;
            if (glp_exact(g_lp, &eparm) == 0 && glp_get_status(g_lp) == GLP_OPT) {
                for (int r = 1; r <= nRows; ++r) uvec[r - 1] = max(0.0, glp_get_row_dual(g_lp, r));
                extractIntDual(p, g, extraFace, extraW, rowVert, uvec, res);
            }
        }
    }
    return res;
}

// ============================================================================
// Canonicalizer & Iso witness
// ============================================================================
struct FaceCode { uint8_t flag, len, lab[MAXLEN]; };
struct CanonInfo { string code; bool mirrored = false; vector<int> label; };
static CanonInfo canonCodeRawInfo(const Graph& g) {
    CanonInfo best; if (g.n > 15) return best;
    int16_t dartFace[256], dartPos[256]; for (int i = 0; i < 256; ++i) { dartFace[i] = -1; dartPos[i] = -1; }
    int ndarts = 0;
    for (int f = 0; f < g.nf; ++f) {
        int m = g.fl[f];
        for (int i = 0; i < m; ++i) {
            int d = (g.fv[f][i] << 4) | g.fv[f][(i + 1) % m];
            if (dartFace[d] >= 0) return best;
            dartFace[d] = (int16_t)f; dartPos[d] = (int16_t)i; ndarts++;
        }
    }
    bool have = false;
    for (int d0 = 0; d0 < 256; ++d0) {
        if (dartFace[d0] < 0) continue;
        int label[16]; for (int i = 0; i < 16; ++i) label[i] = -1;
        label[d0 >> 4] = 0; label[d0 & 15] = 1; int nxt = 2;
        bool vis[256] = {false}; int q[256], qh = 0, qt = 0;
        vis[d0] = true; q[qt++] = d0; int seen = 0;
        while (qh < qt) {
            int d = q[qh++]; seen++;
            int a = d >> 4, b = d & 15, f = dartFace[d], i = dartPos[d], m = g.fl[f];
            int gens[2][2] = {{g.fv[f][(i + 1) % m], g.fv[f][(i + 2) % m]}, {b, a}};
            for (int t = 0; t < 2; ++t) {
                int x = gens[t][0], y = gens[t][1];
                if (label[x] < 0) label[x] = nxt++; if (label[y] < 0) label[y] = nxt++;
                int dd = (x << 4) | y; if (!vis[dd]) { vis[dd] = true; q[qt++] = dd; }
            }
        }
        if (seen != ndarts) continue;
        FaceCode fc[MAXF];
        for (int f = 0; f < g.nf; ++f) {
            int m = g.fl[f], mn = 99, mnp = 0; uint8_t labs[MAXLEN];
            for (int i = 0; i < m; ++i) { labs[i] = (uint8_t)label[g.fv[f][i]]; if (labs[i] < mn) { mn = labs[i]; mnp = i; } }
            fc[f].flag = g.fin[f]; fc[f].len = (uint8_t)m;
            for (int i = 0; i < m; ++i) fc[f].lab[i] = labs[(mnp + i) % m];
        }
        sort(fc, fc + g.nf, [](const FaceCode& x, const FaceCode& y) {
            if (x.flag != y.flag) return x.flag < y.flag;
            for (int i = 0; i < x.len && i < y.len; ++i) if (x.lab[i] != y.lab[i]) return x.lab[i] < y.lab[i];
            return x.len < y.len;
        });
        string code; code.reserve(2 + g.nf * 6); code.push_back((char)g.n); code.push_back((char)g.nf);
        for (int f = 0; f < g.nf; ++f) {
            code.push_back((char)fc[f].flag); code.push_back((char)fc[f].len);
            for (int i = 0; i < fc[f].len; ++i) code.push_back((char)fc[f].lab[i]);
        }
        if (!have || code < best.code) { best.code = std::move(code); best.label.assign(label, label + g.n); have = true; }
    }
    return best;
}
static CanonInfo canonInfo(const Graph& g) {
    CanonInfo a = canonCodeRawInfo(g); a.mirrored = false;
    Graph gm = g;
    for (int f = 0; f < g.nf; ++f) { int m = g.fl[f]; for (int i = 0; i < m; ++i) gm.fv[f][i] = g.fv[f][m - 1 - i]; }
    CanonInfo b = canonCodeRawInfo(gm); b.mirrored = true;
    if (b.code.empty()) return a; if (a.code.empty()) return b; return (a.code <= b.code) ? a : b;
}
static bool buildIsoWitness(const Graph& g1, const CanonInfo& c1, const Graph& g2, const CanonInfo& c2,
                            vector<int>& perm, vector<pair<int, int>>& faceMap, bool& mirror) {
    if (g1.n != g2.n || g1.nf != g2.nf || c1.code != c2.code || c1.code.empty()) return false;
    vector<int> inv2(g2.n, -1); for (int u = 0; u < g2.n; ++u) inv2[c2.label[u]] = u;
    perm.resize(g1.n); for (int v = 0; v < g1.n; ++v) perm[v] = inv2[c1.label[v]];
    mirror = (c1.mirrored != c2.mirrored);
    faceMap.clear(); faceMap.reserve(g1.nf);
    vector<bool> used(g2.nf, false);
    for (int f = 0; f < g1.nf; ++f) {
        int m = g1.fl[f], mf[MAXLEN]; for (int k = 0; k < m; ++k) mf[k] = perm[g1.fv[f][k]];
        bool found = false;
        for (int j = 0; j < g2.nf && !found; ++j) {
            if (used[j] || g2.fin[j] != g1.fin[f] || g2.fl[j] != m) continue;
            int tg[MAXLEN]; for (int k = 0; k < m; ++k) tg[k] = mirror ? g2.fv[j][m - 1 - k] : g2.fv[j][k];
            for (int rot = 0; rot < m; ++rot) {
                bool ok = true; for (int k = 0; k < m; ++k) if (mf[k] != tg[(rot + k) % m]) { ok = false; break; }
                if (ok) { used[j] = true; faceMap.push_back({j, rot}); found = true; break; }
            }
        }
        if (!found) return false;
    }
    return (int)faceMap.size() == g2.nf;
}

static vector<Graph> loadArchiveML(const string& path) {
    FILE* fp = fopen(path.c_str(), "rb"); assert(fp);
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    string buf(sz, '\0'); size_t nr = fread(&buf[0], 1, sz, fp); (void)nr; fclose(fp);
    vector<Graph> res; size_t pos = buf.find('='); pos = buf.find('[', pos); pos++;
    int depth = 1, curFaceLen = 0, maxV = -1; Graph cur; bool inG = false, inF = false;
    while (pos < buf.size() && depth > 0) {
        char c = buf[pos];
        if (c == '[') { depth++; if (depth == 2) { memset(&cur, 0, sizeof(cur)); inG = true; maxV = -1; } else if (depth == 3) { inF = true; curFaceLen = 0; } pos++; }
        else if (c == ']') {
            if (depth == 3 && inF) { cur.fl[cur.nf] = (uint8_t)curFaceLen; cur.fin[cur.nf] = 1; cur.nf++; inF = false; }
            else if (depth == 2 && inG) { cur.n = (uint8_t)(maxV + 1); res.push_back(cur); inG = false; }
            depth--; pos++;
        } else if (c >= '0' && c <= '9') {
            int val = 0; while (pos < buf.size() && buf[pos] >= '0' && buf[pos] <= '9') { val = val * 10 + (buf[pos] - '0'); pos++; }
            if (inF) { cur.fv[cur.nf][curFaceLen++] = (uint8_t)val; if (val > maxV) maxV = val; }
        } else pos++;
    }
    return res;
}

static string g_archiveDir = "reference/afp-flyspeck-tame/Archives";
struct ArchiveIndex {
    vector<Graph> graphs; vector<CanonInfo> canons; unordered_map<string, int> byCode;
    void load(int p) {
        static const char* names[] = {"Tri.ML", "Quad.ML", "Pent.ML", "Hex.ML"};
        graphs = loadArchiveML(g_archiveDir + "/" + names[p]);
        canons.resize(graphs.size());
        for (size_t i = 0; i < graphs.size(); ++i) { canons[i] = canonInfo(graphs[i]); byCode[canons[i].code] = (int)i; }
    }
    bool findWitness(const Graph& g, int& archIdx, vector<int>& perm, vector<pair<int, int>>& fm, bool& mir) const {
        CanonInfo cg = canonInfo(g); auto it = byCode.find(cg.code);
        if (it == byCode.end()) return false;
        archIdx = it->second;
        return buildIsoWitness(g, cg, graphs[archIdx], canons[archIdx], perm, fm, mir);
    }
};

static Graph makeSeed(int p) {
    Graph g; memset(&g, 0, sizeof(g)); int n = maxGon(p); g.n = (uint8_t)n; g.nf = 2;
    g.fl[0] = (uint8_t)n; for (int i = 0; i < n; ++i) g.fv[0][i] = (uint8_t)i; g.fin[0] = 1;
    g.fl[1] = (uint8_t)n; for (int i = 0; i < n; ++i) g.fv[1][i] = (uint8_t)(n - 1 - i); g.fin[1] = 0;
    for (int v = 0; v < n; ++v) { g.atn[v] = 2; g.at[v][0] = 0; g.at[v][1] = 1; g.h[v] = 0; }
    return g;
}

static inline int findMinimalNonFinal(const Graph& g) {
    int best = -1;
    for (int x = 0; x < g.nf; ++x) if (!g.fin[x] && (best < 0 || g.fl[x] < g.fl[best])) best = x;
    return best;
}
static inline uint8_t chooseSplitVertex(const Graph& g, int f) {
    uint8_t best = g.fv[f][0];
    for (int i = 1; i < g.fl[f]; ++i) {
        uint8_t u = g.fv[f][i];
        if (!g_useM2) {
            if (g.h[u] < g.h[best]) best = u;
        } else {
            // M2_simple: minH, tie-break by maxDeg!
            if (g.h[u] < g.h[best] || (g.h[u] == g.h[best] && g.atn[u] > g.atn[best])) best = u;
        }
    }
    return best;
}

struct SplitContext {
    int f, m, fsq, maxAdd; uint8_t v;
    uint8_t bvs[MAXLEN]; uint32_t nbrMask[MAXLEN];
    int bdDeg[MAXLEN], bdQ[MAXLEN], bdE[MAXLEN];
    bool bdOnly1Nf[MAXLEN];
};
static inline void initSplitContext(const Graph& g, SplitContext& ctx) {
    ctx.f = findMinimalNonFinal(g); ctx.v = chooseSplitVertex(g, ctx.f);
    ctx.m = g.fl[ctx.f]; ctx.fsq = faceSquanderLowerBound(g); ctx.maxAdd = 15 - g.n;
    int iv = 0; while (iv < ctx.m && g.fv[ctx.f][iv] != ctx.v) ++iv;
    for (int i = 0; i < ctx.m; ++i) ctx.bvs[i] = g.fv[ctx.f][(iv + i) % ctx.m];
    for (int i = 0; i < ctx.m; ++i) {
        uint8_t u = ctx.bvs[i]; uint32_t mask = 0; int q = 0, e = 0, nNf = 0;
        for (int j = 0; j < g.atn[u]; ++j) {
            int fj = g.at[u][j]; uint8_t nxt = nextVertex(g, fj, u);
            if (nxt < 32) mask |= (1U << nxt);
            if (!g.fin[fj]) nNf++;
            else if (g.fl[fj] == 4) q++;
            else if (g.fl[fj] >= 5) e++;
        }
        ctx.nbrMask[i] = mask; ctx.bdDeg[i] = g.atn[u]; ctx.bdQ[i] = q; ctx.bdE[i] = e;
        ctx.bdOnly1Nf[i] = (nNf == 1);
    }
}
static inline bool dupEdgeFast(const SplitContext& ctx, int i, int j) {
    return (i + 2 <= j) && (j + 2 <= i + ctx.m) && ((ctx.nbrMask[i] >> ctx.bvs[j]) & 1U);
}
static inline bool containsDupEdgeFast(const SplitContext& ctx, const vector<uint8_t>& is_) {
    if (is_.size() < 2) return false;
    if (is_[0] < is_[1] && dupEdgeFast(ctx, is_[0], is_[1])) return true;
    for (size_t t = 1; t + 1 < is_.size(); ++t)
        if (is_[t - 1] < is_[t] && is_[t] < is_[t + 1] && dupEdgeFast(ctx, is_[t], is_[t + 1])) return true;
    return false;
}
static inline bool projDegExceedsFast(const SplitContext& ctx, int md, int polySize, const vector<uint8_t>& is_) {
    if (is_.empty()) return false;
    auto checkAdd = [&](int pos, int add) -> bool {
        int newDeg = ctx.bdDeg[pos] + add;
        int newE = ctx.bdE[pos] + (polySize >= 5 ? 1 : 0);
        int newQ = ctx.bdQ[pos] + (polySize == 4 ? 1 : 0);
        int lim = (ctx.bdE[pos] > 0 || (g_useEnhPre && newE > 0)) ? min(6, md) : md;
        if (newDeg > lim) return true;
        if (g_useEnhPre) {
            if (newE > 0 && newDeg == 6 && (newQ > 0 || newE >= 2)) return true;
            if (add == 0 && newDeg < 3 && ctx.bdOnly1Nf[pos]) return true;
        }
        return false;
    };
    int prev = is_[0]; bool hasGap = false; int prevAdd = 0;
    for (size_t t = 1; t < is_.size(); ++t) {
        int cur = is_[t];
        if (cur == prev) hasGap = true;
        else {
            bool isSplit = hasGap || (prev + 1 != cur);
            int prevAdd2 = isSplit ? (prevAdd + 1) : prevAdd;
            if (checkAdd(prev, prevAdd2)) return true;
            int curAdd = isSplit ? 1 : 0;
            if (t + 1 == is_.size()) return checkAdd(cur, curAdd);
            prev = cur; hasGap = false; prevAdd = curAdd;
        }
    }
    return false;
}

struct ChildWithEdge { Graph g; int polySize, candIdx; };
static void expandSplitFastChildren(int p, const Graph& g, const SplitContext& ctx, int maxPoly, vector<ChildWithEdge>& out) {
    out.clear(); if (g.n > 15) return;
    int hi = min(maxPoly, maxGon(p));
    for (int i = 3; i <= hi; ++i) {
        int fsq2 = ctx.fsq + Squander::faceW(i);
        if (fsq2 >= SQUANDER_TARGET) continue;
        int md = maxDegOfFsq(fsq2);
        const auto& cands = ENUM_CACHE[i][ctx.m];
        for (int ci = 0; ci < (int)cands.size(); ++ci) {
            if (cands[ci].second > ctx.maxAdd) continue;
            if (containsDupEdgeFast(ctx, cands[ci].first)) continue;
            if (projDegExceedsFast(ctx, md, i, cands[ci].first)) continue;
            Graph h = g; subdivFaceFast(h, ctx.f, ctx.bvs, cands[ci].first);
            if (finalGraph(h) && !isTameFastV2b(h)) continue;
            out.push_back({h, i, ci});
        }
    }
}

// ============================================================================
// PackedGraph + Step Packing (exact ProdCert v1 for Mode A, ProdCert v2 for Mode B!)
// ============================================================================
struct PackedGraph { uint64_t heightsW = 0; vector<uint64_t> faceWs, atWs; };
static PackedGraph packGraph(const Graph& g) {
    PackedGraph pg; assert(g.n <= 15);
    assert(g.nf <= 32);
    uint64_t hw = 0; for (int v = g.n - 1; v >= 0; --v) { assert(g.h[v] < 15); hw = (hw << 4) | (uint64_t)(g.h[v] + 1); }
    pg.heightsW = hw; pg.faceWs.resize(g.nf);
    for (int f = 0; f < g.nf; ++f) {
        assert(g.fl[f] <= 15);
        uint64_t fw = 0; for (int i = g.fl[f] - 1; i >= 0; --i) { assert(g.fv[f][i] < 15); fw = (fw << 4) | (uint64_t)(g.fv[f][i] + 1); }
        pg.faceWs[f] = (fw << 1) | (uint64_t)(g.fin[f] ? 1 : 0);
    }
    pg.atWs.resize(g.n);
    for (int v = 0; v < g.n; ++v) {
        assert(g.atn[v] <= 10);
        uint64_t aw = 0; for (int i = g.atn[v] - 1; i >= 0; --i) { assert(g.at[v][i] < 63); aw = (aw << 6) | (uint64_t)(g.at[v][i] + 1); }
        pg.atWs[v] = aw;
    }
    return pg;
}

struct ProdStep {
    enum Kind { B1, B2, Final, IsoMerge, Split, SplitCache, Commit } kind;
    int maxPoly = 99; bool hasPolyDual = false; uint64_t D = 1;
    vector<pair<int, uint64_t>> duals;
    int idx = 0; vector<int> perm; vector<pair<int, int>> faceMap; bool mirror = false;
    int localNodeId = -1;
};

static BigNat packSmallDuals(const vector<pair<int, uint64_t>>& duals) {
    BigNat bn; for (int i = (int)duals.size() - 1; i >= 0; --i) bn.shl_add(8, (uint64_t)duals[i].first + 16ULL * duals[i].second);
    return bn;
}
static BigNat packLargeDuals(const vector<pair<int, uint64_t>>& duals) {
    BigNat bn; for (int i = (int)duals.size() - 1; i >= 0; --i) bn.shl_add(36, (uint64_t)duals[i].first + 16ULL * duals[i].second);
    return bn;
}
static bool isMaskDual(uint64_t D, const vector<pair<int, uint64_t>>& duals, uint64_t& maskOut) {
    if (D != 1) return false;
    uint64_t m = 0;
    for (auto& pr : duals) {
        if (pr.second != 1 || pr.first >= 16 || (m & (1ULL << pr.first))) return false;
        m |= (1ULL << pr.first);
    }
    maskOut = m; return true;
}
static bool isSmallDual(uint64_t D, const vector<pair<int, uint64_t>>& duals) {
    if (D >= 16) return false;
    for (auto& pr : duals) if (pr.first >= 16 || pr.second == 0 || pr.second >= 16) return false;
    return true;
}
static BigNat packPermAndFaceMap(const vector<int>& perm, const vector<pair<int, int>>& fm) {
    BigNat bn;
    for (int i = (int)fm.size() - 1; i >= 0; --i) bn.shl_add(10, (uint64_t)(fm[i].first + 1) + 64ULL * (uint64_t)fm[i].second);
    uint64_t pw = 0;
    for (int i = (int)perm.size() - 1; i >= 0; --i) pw = (pw << 4) | (uint64_t)(perm[i] + 1);
    bn.shl_add(60, pw); return bn;
}

// Mode A uses 100% EXACT ProdCert/Checker.lean encoding!
// Mode B adds fast B2-single (tag=1, sub=0, 4-bit v) & B2-pair (tag=1, sub=1, 8-bit u+16*v) & fallback mask (tag=1, sub=2)!
static vector<BigNat> packProdSteps(const vector<ProdStep>& steps, bool modeB) {
    vector<BigNat> words;
    vector<int> simpleBatch;
    auto flushSimple = [&]() {
        if (simpleBatch.empty()) return;
        for (size_t off = 0; off < simpleBatch.size(); off += 19) {
            size_t cnt = min<size_t>(19, simpleBatch.size() - off);
            uint64_t body = 0;
            for (int i = (int)cnt - 1; i >= 0; --i) body = (body << 3) | (uint64_t)simpleBatch[off + i];
            words.push_back(BigNat((body << 3) | 0ULL));
        }
        simpleBatch.clear();
    };
    for (const auto& s : steps) {
        if (s.kind == ProdStep::B1) { simpleBatch.push_back(2); continue; }
        if (s.kind == ProdStep::Commit) { simpleBatch.push_back(4); continue; }
        if (s.kind == ProdStep::Split && !s.hasPolyDual) {
            if (s.maxPoly >= 6) { simpleBatch.push_back(1); continue; }
            if (s.maxPoly == 3) { simpleBatch.push_back(5); continue; }
            if (s.maxPoly == 4) { simpleBatch.push_back(6); continue; }
            if (s.maxPoly == 5) { simpleBatch.push_back(7); continue; }
        }
        flushSimple();
        if (s.kind == ProdStep::B2) {
            uint64_t mask = 0;
            if (modeB && s.D == 1 && s.duals.size() == 1 && s.duals[0].second == 1) {
                // tag=1, sub=0 (2 bits): 4-bit single vertex!
                uint64_t body = ((uint64_t)s.duals[0].first << 2) | 0ULL;
                words.push_back(BigNat((body << 3) | 1ULL));
            } else if (modeB && s.D == 1 && s.duals.size() == 2 && s.duals[0].second == 1 && s.duals[1].second == 1) {
                // tag=1, sub=1 (2 bits): 8-bit pair (u, v)!
                uint64_t uv = (uint64_t)s.duals[0].first | ((uint64_t)s.duals[1].first << 4);
                uint64_t body = (uv << 2) | 1ULL;
                words.push_back(BigNat((body << 3) | 1ULL));
            } else if (isMaskDual(s.D, s.duals, mask)) {
                if (modeB) {
                    uint64_t body = (mask << 2) | 2ULL;
                    words.push_back(BigNat((body << 3) | 1ULL));
                } else {
                    words.push_back(BigNat((mask << 3) | 1ULL));
                }
            } else if (isSmallDual(s.D, s.duals)) {
                BigNat bn = packSmallDuals(s.duals); bn.shl_add(4, s.D); bn.shl_add(3, 2ULL);
                words.push_back(std::move(bn));
            } else {
                BigNat bn = packLargeDuals(s.duals); bn.shl_add(32, s.D); bn.shl_add(2, 0ULL); bn.shl_add(3, 7ULL);
                words.push_back(std::move(bn));
            }
        } else if (s.kind == ProdStep::Split) {
            if (!s.hasPolyDual) {
                uint64_t w = (((uint64_t)s.maxPoly << 2) | 2ULL) << 3 | 7ULL;
                words.push_back(BigNat(w));
            } else {
                uint64_t mask = 0;
                if (isMaskDual(s.D, s.duals, mask)) {
                    uint64_t body = (mask << 4) | (0ULL << 3) | (uint64_t)s.maxPoly;
                    words.push_back(BigNat((body << 3) | 3ULL));
                } else if (isSmallDual(s.D, s.duals)) {
                    BigNat bn = packSmallDuals(s.duals); bn.shl_add(4, s.D); bn.shl_add(1, 1ULL);
                    bn.shl_add(3, (uint64_t)s.maxPoly); bn.shl_add(3, 3ULL);
                    words.push_back(std::move(bn));
                } else {
                    BigNat bn = packLargeDuals(s.duals); bn.shl_add(32, s.D);
                    bn.shl_add(3, (uint64_t)s.maxPoly); bn.shl_add(2, 1ULL); bn.shl_add(3, 7ULL);
                    words.push_back(std::move(bn));
                }
            }
        } else if (s.kind == ProdStep::SplitCache) {
            uint64_t mpEnc = (s.maxPoly >= 7) ? 7ULL : (uint64_t)s.maxPoly;
            uint64_t slot = (uint64_t)s.idx;
            if (!s.hasPolyDual) {
                BigNat bn(slot); bn.shl_add(2, 0ULL); bn.shl_add(3, mpEnc); bn.shl_add(3, 4ULL);
                words.push_back(std::move(bn));
            } else {
                uint64_t mask = 0;
                if (isMaskDual(s.D, s.duals, mask)) {
                    BigNat bn(mask); bn.shl_add(16, slot); bn.shl_add(2, 1ULL); bn.shl_add(3, mpEnc); bn.shl_add(3, 4ULL);
                    words.push_back(std::move(bn));
                } else if (isSmallDual(s.D, s.duals)) {
                    BigNat bn = packSmallDuals(s.duals); bn.shl_add(4, s.D); bn.shl_add(16, slot);
                    bn.shl_add(2, 2ULL); bn.shl_add(3, mpEnc); bn.shl_add(3, 4ULL);
                    words.push_back(std::move(bn));
                } else {
                    BigNat bn = packLargeDuals(s.duals); bn.shl_add(32, s.D); bn.shl_add(16, slot);
                    bn.shl_add(2, 3ULL); bn.shl_add(3, mpEnc); bn.shl_add(3, 4ULL);
                    words.push_back(std::move(bn));
                }
            }
        } else if (s.kind == ProdStep::IsoMerge) {
            BigNat bn = packPermAndFaceMap(s.perm, s.faceMap);
            bn.shl_add(16, (uint64_t)s.idx); bn.shl_add(1, s.mirror ? 1ULL : 0ULL); bn.shl_add(3, 5ULL);
            words.push_back(std::move(bn));
        } else if (s.kind == ProdStep::Final) {
            BigNat bn = packPermAndFaceMap(s.perm, s.faceMap);
            bn.shl_add(15, (uint64_t)s.idx); bn.shl_add(1, s.mirror ? 1ULL : 0ULL); bn.shl_add(3, 6ULL);
            words.push_back(std::move(bn));
        }
    }
    flushSimple();
    return words;
}

// ============================================================================
// Global DAG + Exact Post-Expansion Partitioning + Binary Bundle Emission
// ============================================================================
struct SplitNode {
    Graph g;
    CanonInfo canon;
    int parentId = -1;
    pair<int, int> parentEdge = {0, 0};
    int maxPoly = 3;
    bool hasPolyDual = false;
    FarkasDual polyDual;
    uint16_t localB1 = 0, localB2 = 0, localFin = 0, localWordsEst = 0;
    vector<int> treeChildren;
    vector<int> children; // all split children (tree + merge) in LIFO order
    vector<int> mergeTargets;
    int postOrder = -1;
};

struct GlobalDag {
    int p;
    ArchiveIndex arch;
    vector<SplitNode> splits;
    unordered_map<string, int> doneByCode;
    vector<int> postOrder;
    uint64_t statSplits = 0, statB1 = 0, statB2 = 0, statFin = 0, statMrg = 0, statPD = 0, statPDSkip = 0;
    unordered_set<int> hitArch;

    int dfs(const Graph& g, int parentId, pair<int, int> edge) {
        recordGraphBounds(g);
        if (finalGraph(g)) {
            int aidx = -1; vector<int> perm; vector<pair<int, int>> fm; bool mir = false;
            if (arch.findWitness(g, aidx, perm, fm, mir)) {
                statFin++; hitArch.insert(aidx);
                if (parentId >= 0) splits[parentId].localFin++;
                return -1;
            }
            if (pruneB1Fast(g)) {
                statB1++; if (parentId >= 0) splits[parentId].localB1++;
                return -1;
            }
            FarkasDual fd = solveB2Dual(p, g); assert(fd.ok);
            statB2++; if (parentId >= 0) splits[parentId].localB2++;
            return -1;
        }
        if (pruneB1Fast(g)) { statB1++; if (parentId >= 0) splits[parentId].localB1++; return -1; }
        { FarkasDual fd = solveB2Dual(p, g); if (fd.ok) { statB2++; if (parentId >= 0) splits[parentId].localB2++; return -1; } }

        CanonInfo ci = canonInfo(g);
        auto it = doneByCode.find(ci.code);
        if (it != doneByCode.end()) {
            statMrg++;
            int tid = it->second;
            if (parentId >= 0) { splits[parentId].mergeTargets.push_back(tid); splits[parentId].children.push_back(tid); }
            return -2;
        }

        int myId = (int)splits.size();
        splits.emplace_back();
        splits[myId].g = g; splits[myId].canon = std::move(ci);
        splits[myId].parentId = parentId; splits[myId].parentEdge = edge;
        if (parentId >= 0) { splits[parentId].treeChildren.push_back(myId); splits[parentId].children.push_back(myId); }

        SplitContext ctx; initSplitContext(g, ctx);
        int maxPoly = maxGon(p); bool hasPD = false; FarkasDual pd;
        if (p > 0) {
            for (int tryMax = 3; tryMax < maxGon(p); ++tryMax) {
                int extraW = Squander::faceW(tryMax + 1);
                if (ctx.fsq + extraW >= SQUANDER_TARGET) { maxPoly = tryMax; hasPD = false; break; }
                FarkasDual cand = solveB2Dual(p, g, ctx.f, extraW);
                if (cand.ok) {
                    bool anySaved = false;
                    for (int i = tryMax + 1; i <= maxGon(p) && !anySaved; ++i) {
                        int fsq2 = ctx.fsq + Squander::faceW(i); if (fsq2 >= SQUANDER_TARGET) continue;
                        int md = maxDegOfFsq(fsq2);
                        for (const auto& pr : ENUM_CACHE[i][ctx.m]) {
                            if (pr.second > ctx.maxAdd) continue;
                            if (containsDupEdgeFast(ctx, pr.first)) continue;
                            if (projDegExceedsFast(ctx, md, i, pr.first)) continue;
                            anySaved = true; break;
                        }
                    }
                    if (anySaved) { maxPoly = tryMax; hasPD = true; pd = std::move(cand); }
                    else { maxPoly = maxGon(p); hasPD = false; statPDSkip++; }
                    break;
                }
            }
        }
        splits[myId].maxPoly = maxPoly; splits[myId].hasPolyDual = hasPD;
        if (hasPD) { splits[myId].polyDual = std::move(pd); statPD++; }

        vector<ChildWithEdge> ch;
        expandSplitFastChildren(p, g, ctx, maxPoly, ch);
        statSplits++;
        for (int i = (int)ch.size() - 1; i >= 0; --i) dfs(ch[i].g, myId, {ch[i].polySize, ch[i].candIdx});

        splits[myId].postOrder = (int)postOrder.size();
        postOrder.push_back(myId);
        doneByCode[splits[myId].canon.code] = myId;
        splits[myId].localWordsEst = (uint16_t)(splits[myId].localB2 + splits[myId].localFin +
                                     (hasPD ? 1 : 0) + (1 + splits[myId].localB1 + 2) / 3);
        return myId;
    }

    vector<pair<int, int>> getRootPath(int sid) const {
        vector<pair<int, int>> path;
        int cur = sid;
        while (cur > 0) { path.push_back(splits[cur].parentEdge); cur = splits[cur].parentId; }
        reverse(path.begin(), path.end());
        return path;
    }
};

struct RootCertData {
    int rootIdx = 0, splitId = 0, wave = 1;
    vector<int> extDeps;
    vector<int> localArchOrigIdxs; // original PentData indices used in this root's shard!
    vector<ProdStep> finalSteps;   // pre-remapped (Final.idx = original archIdx)
    vector<BigNat> words;          // packed AFTER shard-local arch remapping!
    int nSplits = 0, nMergesExt = 0, nMergesLoc = 0, nB1 = 0, nB2 = 0, nB2k1 = 0, nB2k2 = 0, nFin = 0, nPD = 0;
    int maxLiveSlots = 0;
};

static RootCertData buildRootCertSteps(const GlobalDag& dag, const vector<int>& promotedRoots,
                                       const unordered_map<string, int>& promotedByCode, int myRootIdx) {
    int mySplitId = promotedRoots[myRootIdx];
    int myPO = dag.splits[mySplitId].postOrder;
    struct LocalNode { Graph g; CanonInfo canon; int mergeCount = 0; int lastConsumerIdx = -1; };
    vector<LocalNode> localNodes;
    unordered_map<string, int> localDoneByCode;
    vector<ProdStep> rawSteps;
    unordered_map<int, int> extRootToSlot;
    vector<int> extDeps;
    RootCertData res; res.rootIdx = myRootIdx; res.splitId = mySplitId;

    auto getExtSlot = [&](int extRIdx) -> int {
        auto it = extRootToSlot.find(extRIdx);
        if (it != extRootToSlot.end()) return it->second;
        int s = (int)extDeps.size(); extDeps.push_back(extRIdx); extRootToSlot[extRIdx] = s; return s;
    };

    function<void(const Graph&, bool)> dfsLocal = [&](const Graph& g, bool isSelf) {
        if (finalGraph(g)) {
            int aidx = -1; vector<int> perm; vector<pair<int, int>> fm; bool mir = false;
            if (dag.arch.findWitness(g, aidx, perm, fm, mir)) {
                ProdStep s; s.kind = ProdStep::Final; s.idx = aidx;
                s.perm = std::move(perm); s.faceMap = std::move(fm); s.mirror = mir;
                rawSteps.push_back(std::move(s)); res.nFin++; return;
            }
            if (pruneB1Fast(g)) { ProdStep s; s.kind = ProdStep::B1; rawSteps.push_back(std::move(s)); res.nB1++; return; }
            FarkasDual fd = solveB2Dual(dag.p, g); assert(fd.ok);
            ProdStep s; s.kind = ProdStep::B2; s.D = fd.D; s.duals = std::move(fd.duals);
            if (s.D == 1 && s.duals.size() <= 1) res.nB2k1++; else if (s.D == 1 && s.duals.size() == 2) res.nB2k2++;
            rawSteps.push_back(std::move(s)); res.nB2++; return;
        }
        if (pruneB1Fast(g)) { ProdStep s; s.kind = ProdStep::B1; rawSteps.push_back(std::move(s)); res.nB1++; return; }
        {
            FarkasDual fd = solveB2Dual(dag.p, g);
            if (fd.ok) {
                ProdStep s; s.kind = ProdStep::B2; s.D = fd.D; s.duals = std::move(fd.duals);
                if (s.D == 1 && s.duals.size() <= 1) res.nB2k1++; else if (s.D == 1 && s.duals.size() == 2) res.nB2k2++;
                rawSteps.push_back(std::move(s)); res.nB2++; return;
            }
        }
        CanonInfo ci = canonInfo(g);
        if (!isSelf) {
            auto itExt = promotedByCode.find(ci.code);
            if (itExt != promotedByCode.end()) {
                int extRIdx = itExt->second, extSid = promotedRoots[extRIdx];
                if (dag.splits[extSid].postOrder < myPO) {
                    int slot = getExtSlot(extRIdx);
                    ProdStep s; s.kind = ProdStep::IsoMerge; s.idx = slot;
                    bool ok = buildIsoWitness(g, ci, dag.splits[extSid].g, dag.splits[extSid].canon, s.perm, s.faceMap, s.mirror);
                    assert(ok);
                    rawSteps.push_back(std::move(s)); res.nMergesExt++; return;
                }
            }
            auto itLoc = localDoneByCode.find(ci.code);
            if (itLoc != localDoneByCode.end()) {
                int locId = itLoc->second; localNodes[locId].mergeCount++;
                ProdStep s; s.kind = ProdStep::IsoMerge; s.idx = -1; s.localNodeId = locId;
                bool ok = buildIsoWitness(g, ci, localNodes[locId].g, localNodes[locId].canon, s.perm, s.faceMap, s.mirror);
                assert(ok);
                localNodes[locId].lastConsumerIdx = (int)rawSteps.size();
                rawSteps.push_back(std::move(s)); res.nMergesLoc++; return;
            }
        }

        int locId = (int)localNodes.size();
        localNodes.push_back({g, std::move(ci), 0, -1});
        SplitContext ctx; initSplitContext(g, ctx);
        int maxPoly = maxGon(dag.p); bool hasPD = false; FarkasDual pd;
        auto itG = dag.doneByCode.find(localNodes[locId].canon.code);
        if (itG != dag.doneByCode.end() && graphEq(dag.splits[itG->second].g, g)) {
            maxPoly = dag.splits[itG->second].maxPoly; hasPD = dag.splits[itG->second].hasPolyDual; pd = dag.splits[itG->second].polyDual;
        } else {
            for (int tryMax = 3; tryMax < maxGon(dag.p); ++tryMax) {
                int extraW = Squander::faceW(tryMax + 1);
                if (ctx.fsq + extraW >= SQUANDER_TARGET) { maxPoly = tryMax; hasPD = false; break; }
                FarkasDual cand = solveB2Dual(dag.p, g, ctx.f, extraW);
                if (cand.ok) {
                    bool anySaved = false;
                    for (int i = tryMax + 1; i <= maxGon(dag.p) && !anySaved; ++i) {
                        int fsq2 = ctx.fsq + Squander::faceW(i); if (fsq2 >= SQUANDER_TARGET) continue;
                        int md = maxDegOfFsq(fsq2);
                        for (const auto& pr : ENUM_CACHE[i][ctx.m]) {
                            if (pr.second > ctx.maxAdd) continue;
                            if (containsDupEdgeFast(ctx, pr.first)) continue;
                            if (projDegExceedsFast(ctx, md, i, pr.first)) continue;
                            anySaved = true; break;
                        }
                    }
                    if (anySaved) { maxPoly = tryMax; hasPD = true; pd = std::move(cand); }
                    break;
                }
            }
        }
        if (hasPD) res.nPD++;
        ProdStep sp; sp.kind = ProdStep::Split; sp.maxPoly = maxPoly; sp.hasPolyDual = hasPD;
        if (hasPD) { sp.D = pd.D; sp.duals = pd.duals; }
        sp.localNodeId = locId;
        rawSteps.push_back(std::move(sp)); res.nSplits++;

        vector<ChildWithEdge> ch;
        expandSplitFastChildren(dag.p, g, ctx, maxPoly, ch);
        for (int i = (int)ch.size() - 1; i >= 0; --i) dfsLocal(ch[i].g, false);

        ProdStep cm; cm.kind = ProdStep::Commit; cm.localNodeId = locId;
        rawSteps.push_back(std::move(cm));
        localDoneByCode[localNodes[locId].canon.code] = locId;
    };

    dfsLocal(dag.splits[mySplitId].g, true);

    // Live-range slot recycling
    int baseSlot = (int)extDeps.size();
    priority_queue<int, vector<int>, greater<int>> freeSlots;
    int nextFreshSlot = baseSlot;
    vector<int> assignedSlot(localNodes.size(), -1);
    res.finalSteps.reserve(rawSteps.size());
    for (int i = 0; i < (int)rawSteps.size(); ++i) {
        ProdStep& s = rawSteps[i];
        if (s.kind == ProdStep::Split) {
            int locId = s.localNodeId;
            if (localNodes[locId].mergeCount > 0) {
                int slot = freeSlots.empty() ? nextFreshSlot++ : (freeSlots.top());
                if (!freeSlots.empty()) freeSlots.pop();
                assignedSlot[locId] = slot; s.kind = ProdStep::SplitCache; s.idx = slot;
            }
            res.finalSteps.push_back(std::move(s));
        } else if (s.kind == ProdStep::Commit) {
            if (localNodes[s.localNodeId].mergeCount > 0) res.finalSteps.push_back(std::move(s));
        } else if (s.kind == ProdStep::IsoMerge && s.localNodeId >= 0) {
            int locId = s.localNodeId; s.idx = assignedSlot[locId];
            res.finalSteps.push_back(std::move(s));
            if (i == localNodes[locId].lastConsumerIdx) freeSlots.push(s.idx);
        } else {
            res.finalSteps.push_back(std::move(s));
        }
    }
    res.extDeps = std::move(extDeps);
    res.maxLiveSlots = nextFreshSlot;
    return res;
}

// Binary writers for bundle
static void wr_u32(FILE* fp, uint32_t v) { fwrite(&v, 4, 1, fp); }
static void wr_u64(FILE* fp, uint64_t v) { fwrite(&v, 8, 1, fp); }


// ============================================================================

// ============================================================================
// Independent C++ Mirror of Kepler.Graphs.TameTight.CheckerS7 (BigNat decoder +
// exact b2SingleFastS7 / b2PairFastS7 / b2FarkasCheckS7 / pruneB1S7 / iso)
// ============================================================================
static inline uint64_t bnLow64(const BigNat& bn) {
    uint64_t lo = bn.d.empty() ? 0ULL : (uint64_t)bn.d[0];
    uint64_t hi = (bn.d.size() > 1) ? (uint64_t)bn.d[1] : 0ULL;
    return lo | (hi << 32);
}
static inline uint64_t bnDivModPow2(BigNat& bn, int bits) {
    uint64_t mask = (bits == 64) ? ~0ULL : ((1ULL << bits) - 1ULL);
    uint64_t rem = bnLow64(bn) & mask;
    if (bn.d.empty()) return 0ULL;
    int wordShift = bits / 32;
    int bitShift = bits % 32;
    if (wordShift > 0) {
        if ((size_t)wordShift >= bn.d.size()) { bn.d.clear(); return rem; }
        bn.d.erase(bn.d.begin(), bn.d.begin() + wordShift);
    }
    if (bitShift > 0) {
        for (size_t i = 0; i < bn.d.size(); ++i) {
            uint64_t hi = (i + 1 < bn.d.size()) ? (uint64_t)bn.d[i + 1] : 0ULL;
            bn.d[i] = (uint32_t)(((uint64_t)bn.d[i] >> bitShift) | (hi << (32 - bitShift)));
        }
    }
    bn.trim();
    return rem;
}

static bool mirrorB2SingleS7(int p, const Graph& g, int v) {
    if (v < 0 || v >= g.n) return false;
    int fsq = faceSquanderLowerBound(g), maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    B2Row br = b2RowInfoFast(maxDeg, noNewExc, g, v);
    if (br.mode == 0) return false;
    int q = 0, r5 = 0, r6 = 0;
    for (int i = 0; i < g.atn[v]; ++i) {
        int f = g.at[v][i];
        if (g.fin[f]) { if (g.fl[f] == 4) q++; else if (g.fl[f] == 5) r5++; else if (g.fl[f] == 6) r6++; }
    }
    int sub = (br.mode == 1) ? (2058 * q + 4819 * r5 + 7120 * r6) : (br.mode == 3 ? 2058 * q : 0);
    return fsq + br.rhs >= SQUANDER_TARGET + sub;
}

static bool mirrorB2PairS7(int p, const Graph& g, int u, int v) {
    if (u < 0 || u >= g.n || v < 0 || v >= g.n || u == v) return false;
    int fsq = faceSquanderLowerBound(g), maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    B2Row b1 = b2RowInfoFast(maxDeg, noNewExc, g, u);
    B2Row b2 = b2RowInfoFast(maxDeg, noNewExc, g, v);
    if (b1.mode == 0 || b2.mode == 0) return false;
    for (int i = 0; i < g.atn[u]; ++i) {
        int f = g.at[u][i];
        if (!countsFaceS7(b1.mode, g, f) || !countsFaceS7(b2.mode, g, f)) continue;
        for (int j = 0; j < g.fl[f]; ++j) if (g.fv[f][j] == v) return false;
    }
    auto rowSub = [&](int mode, int vert) {
        int q = 0, r5 = 0, r6 = 0;
        for (int i = 0; i < g.atn[vert]; ++i) {
            int f = g.at[vert][i];
            if (g.fin[f]) { if (g.fl[f] == 4) q++; else if (g.fl[f] == 5) r5++; else if (g.fl[f] == 6) r6++; }
        }
        return (mode == 1) ? (2058 * q + 4819 * r5 + 7120 * r6) : (mode == 3 ? 2058 * q : 0);
    };
    return fsq + b1.rhs + b2.rhs >= SQUANDER_TARGET + rowSub(b1.mode, u) + rowSub(b2.mode, v);
}

static bool mirrorCheckIsoFinal(const Graph& g, const Graph& a,
                                const vector<int>& perm, const vector<pair<int,int>>& fm, bool mir) {
    if (!finalGraph(g) || g.nf != a.nf || (int)fm.size() != g.nf) return false;
    vector<uint8_t> used(a.nf, 0);
    for (int f = 0; f < g.nf; ++f) {
        int af = fm[f].first, rot = fm[f].second;
        if (af < 0 || af >= a.nf || used[af]) return false;
        used[af] = 1;
        int len = g.fl[f];
        if (a.fl[af] != len || rot < 0 || rot >= len) return false;
        for (int j = 0; j < len; ++j) {
            int gv = g.fv[f][j];
            if (gv < 0 || gv >= (int)perm.size()) return false;
            int idx2 = (j + rot) % len;
            int av = a.fv[af][mir ? (len - 1 - idx2) : idx2];
            if (perm[gv] != av) return false;
        }
    }
    return true;
}

static bool mirrorCheckPartialIso(const Graph& g, const Graph& target,
                                  const vector<int>& perm, const vector<pair<int,int>>& fm, bool mir) {
    if (g.n != target.n || g.nf != target.nf || (int)perm.size() < g.n || (int)fm.size() != g.nf) return false;
    vector<uint8_t> usedV(target.n, 0), usedF(target.nf, 0);
    for (int v = 0; v < g.n; ++v) {
        int pv = perm[v];
        if (pv < 0 || pv >= target.n || usedV[pv]) return false;
        usedV[pv] = 1;
    }
    for (int f = 0; f < g.nf; ++f) {
        int tf = fm[f].first, rot = fm[f].second;
        if (tf < 0 || tf >= target.nf || usedF[tf] || g.fin[f] != target.fin[tf]) return false;
        usedF[tf] = 1;
        int len = g.fl[f];
        if (target.fl[tf] != len || rot < 0 || rot >= len) return false;
        for (int j = 0; j < len; ++j) {
            int gv = g.fv[f][j];
            int idx2 = (j + rot) % len;
            int tv = target.fv[tf][mir ? (len - 1 - idx2) : idx2];
            if (perm[gv] != tv) return false;
        }
    }
    return true;
}

static bool mirrorVerifyPackedS7(int p, const vector<Graph>& localArch,
                                 const vector<Graph>& seedGraphs, const Graph& root,
                                 const vector<BigNat>& words) {
    struct Frame { bool isCommit; int slot; Graph g; };
    vector<Frame> st;
    st.push_back({false, -1, root});
    unordered_map<int, Graph> tbl;
    for (size_t i = 0; i < seedGraphs.size(); ++i) tbl[(int)i] = seedGraphs[i];

    auto doSplit = [&](const Graph& g, int maxPoly, bool hasPD, uint64_t D,
                       const vector<pair<int,uint64_t>>& duals, bool cache, int slot) -> bool {
        int f = findMinimalNonFinal(g);
        if (f < 0) return false;
        int fsq = faceSquanderLowerBound(g);
        if (maxPoly < maxGon(p)) {
            if (maxPoly < 2) return false;
            int extraW = Squander::faceW(maxPoly + 1);
            if (fsq + extraW < SQUANDER_TARGET) {
                if (!hasPD || !verifyFarkasInt(p, g, f, extraW, D, duals)) return false;
            }
        }
        if (cache) st.push_back({true, slot, g});
        if (g.n > 15) return true;
        int hi = min(maxPoly, maxGon(p));
        if (hi < 3) return true;
        SplitContext ctx; initSplitContext(g, ctx);
        vector<ChildWithEdge> ch;
        expandSplitFastChildren(p, g, ctx, hi, ch);
        for (size_t i = 0; i < ch.size(); ++i) st.push_back({false, -1, ch[i].g});
        return true;
    };

    auto unpackMask = [&](uint64_t mask) {
        vector<pair<int,uint64_t>> ds;
        for (int i = 0; i < 20; ++i) if ((mask >> i) & 1ULL) ds.push_back({i, 1});
        return ds;
    };
    auto unpackSmall = [&](BigNat rem) {
        vector<pair<int,uint64_t>> ds;
        for (int i = 0; i < 20 && !rem.d.empty(); ++i) {
            uint64_t b = bnDivModPow2(rem, 8);
            if (b == 0) break;
            ds.push_back({(int)(b & 15ULL), b >> 4});
        }
        return ds;
    };
    auto unpackLarge = [&](BigNat rem) {
        vector<pair<int,uint64_t>> ds;
        for (int i = 0; i < 20 && !rem.d.empty(); ++i) {
            uint64_t b = bnDivModPow2(rem, 36);
            if (b == 0) break;
            ds.push_back({(int)(b & 15ULL), b >> 4});
        }
        return ds;
    };
    auto unpackPF = [&](BigNat rem, vector<int>& perm, vector<pair<int,int>>& fm) {
        uint64_t pw = bnDivModPow2(rem, 60);
        perm.clear();
        for (int i = 0; i < 15; ++i) {
            uint64_t nib = (pw >> (4 * i)) & 15ULL;
            if (nib == 0) break;
            perm.push_back((int)(nib - 1));
        }
        fm.clear();
        for (int i = 0; i < 35 && !rem.d.empty(); ++i) {
            uint64_t b = bnDivModPow2(rem, 10);
            if (b == 0) break;
            fm.push_back({(int)((b & 63ULL) - 1), (int)(b >> 6)});
        }
    };

    for (const auto& w0 : words) {
        BigNat w = w0;
        uint64_t tag = bnDivModPow2(w, 3);
        if (tag == 0) {
            uint64_t body = bnLow64(w);
            for (int k = 0; k < 20; ++k) {
                uint64_t op = body & 7ULL;
                if (op == 0) break;
                body >>= 3;
                if (st.empty()) return false;
                Frame fr = st.back(); st.pop_back();
                if (fr.isCommit) {
                    if (op != 4) return false;
                    tbl[fr.slot] = fr.g;
                } else {
                    if (op == 1) { if (!doSplit(fr.g, 99, false, 0, {}, false, -1)) return false; }
                    else if (op == 2) { if (!pruneB1Fast(fr.g)) return false; }
                    else if (op == 5) { if (!doSplit(fr.g, 3, false, 0, {}, false, -1)) return false; }
                    else if (op == 6) { if (!doSplit(fr.g, 4, false, 0, {}, false, -1)) return false; }
                    else if (op == 7) { if (!doSplit(fr.g, 5, false, 0, {}, false, -1)) return false; }
                    else return false;
                }
            }
        } else if (tag == 1) {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            uint64_t sub = bnDivModPow2(w, 2);
            uint64_t r = bnLow64(w);
            if (sub == 0) { if (!mirrorB2SingleS7(p, g, (int)(r & 15ULL))) return false; }
            else if (sub == 1) { if (!mirrorB2PairS7(p, g, (int)(r & 15ULL), (int)((r >> 4) & 15ULL))) return false; }
            else if (sub == 2) { if (!verifyFarkasInt(p, g, -1, 0, 1, unpackMask(r))) return false; }
            else return false;
        } else if (tag == 2) {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            uint64_t D = bnDivModPow2(w, 4);
            if (!verifyFarkasInt(p, g, -1, 0, D, unpackSmall(w))) return false;
        } else if (tag == 3) {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            int mp = (int)bnDivModPow2(w, 3);
            uint64_t kind = bnDivModPow2(w, 1);
            if (kind == 0) {
                uint64_t m = bnLow64(w);
                if (!doSplit(g, mp, true, 1, unpackMask(m), false, -1)) return false;
            } else {
                uint64_t D = bnDivModPow2(w, 4);
                if (!doSplit(g, mp, true, D, unpackSmall(w), false, -1)) return false;
            }
        } else if (tag == 4) {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            int mp0 = (int)bnDivModPow2(w, 3);
            int mp = (mp0 == 7) ? 99 : mp0;
            uint64_t kind = bnDivModPow2(w, 2);
            if (kind == 0) {
                int slot = (int)(bnLow64(w));
                if (!doSplit(g, mp, false, 0, {}, true, slot)) return false;
            } else {
                int slot = (int)bnDivModPow2(w, 16);
                if (kind == 1) {
                    uint64_t m = bnLow64(w);
                    if (!doSplit(g, mp, true, 1, unpackMask(m), true, slot)) return false;
                } else if (kind == 2) {
                    uint64_t D = bnDivModPow2(w, 4);
                    if (!doSplit(g, mp, true, D, unpackSmall(w), true, slot)) return false;
                } else {
                    uint64_t D = bnDivModPow2(w, 32);
                    if (!doSplit(g, mp, true, D, unpackLarge(w), true, slot)) return false;
                }
            }
        } else if (tag == 5) {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            bool mir = (bnDivModPow2(w, 1) == 1ULL);
            int slot = (int)bnDivModPow2(w, 16);
            auto it = tbl.find(slot);
            if (it == tbl.end()) return false;
            vector<int> perm; vector<pair<int,int>> fm;
            unpackPF(w, perm, fm);
            if (!mirrorCheckPartialIso(g, it->second, perm, fm, mir)) return false;
        } else if (tag == 6) {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            bool mir = (bnDivModPow2(w, 1) == 1ULL);
            int aidx = (int)bnDivModPow2(w, 15);
            if (aidx < 0 || aidx >= (int)localArch.size()) return false;
            vector<int> perm; vector<pair<int,int>> fm;
            unpackPF(w, perm, fm);
            if (!mirrorCheckIsoFinal(g, localArch[aidx], perm, fm, mir)) return false;
        } else {
            if (st.empty() || st.back().isCommit) return false;
            Graph g = st.back().g; st.pop_back();
            uint64_t sub = bnDivModPow2(w, 2);
            if (sub == 0) {
                uint64_t D = bnDivModPow2(w, 32);
                if (!verifyFarkasInt(p, g, -1, 0, D, unpackLarge(w))) return false;
            } else if (sub == 1) {
                int mp = (int)bnDivModPow2(w, 3);
                uint64_t D = bnDivModPow2(w, 32);
                if (!doSplit(g, mp, true, D, unpackLarge(w), false, -1)) return false;
            } else if (sub == 2) {
                int mp = (int)bnDivModPow2(w, 3);
                if (!doSplit(g, mp, false, 0, {}, false, -1)) return false;
            } else return false;
        }
    }
    return st.empty();
}

// Lean 4 ProdCert v2 Emitter (HexArchTree, RootsXX, Sxxx, ArchCheckXX, AsmXX, Main)
// ============================================================================
#include <sys/stat.h>

static void mkdir_p(const string& dir) {
    string cur;
    for (size_t i = 0; i < dir.size(); ++i) {
        cur.push_back(dir[i]);
        if (dir[i] == '/' && cur.size() > 1) mkdir(cur.c_str(), 0755);
    }
    mkdir(dir.c_str(), 0755);
}

static void writeFgraphLean(FILE* fp, const Graph& g) {
    fputc('[', fp);
    for (int f = 0; f < g.nf; ++f) {
        if (f > 0) fputs(", ", fp);
        fputc('[', fp);
        for (int k = 0; k < g.fl[f]; ++k) {
            if (k > 0) fputs(", ", fp);
            fprintf(fp, "%u", (unsigned)g.fv[f][k]);
        }
        fputc(']', fp);
    }
    fputc(']', fp);
}

static void writeArchTreeRec(FILE* fp, const vector<Graph>& graphs, int d, int start, int count) {
    if (count <= 0) { fputs(".empty", fp); return; }
    if (d == 0) {
        fputs("(.leaf ", fp);
        writeFgraphLean(fp, graphs[start]);
        fputc(')', fp);
        return;
    }
    int half = 1 << (d - 1);
    int lc = min(count, half);
    int rc = count - lc;
    fputs("(.node ", fp);
    writeArchTreeRec(fp, graphs, d - 1, start, lc);
    fputc(' ', fp);
    writeArchTreeRec(fp, graphs, d - 1, start + half, rc);
    fputc(')', fp);
}

static void writeHeader3(FILE* fp, const string& inputSha) {
    fprintf(fp, "-- GENERATED BY: codegen/prodcert/gen_isodag_v2_s7.cc\n");
    fprintf(fp, "-- INPUT_SHA256: %s\n", inputSha.c_str());
    fprintf(fp, "-- DO NOT HAND-EDIT\n");
}

static void writePackedGraphLean(FILE* fp, const PackedGraph& pg) {
    fprintf(fp, "(%llu, [", (unsigned long long)pg.heightsW);
    for (size_t i = 0; i < pg.faceWs.size(); ++i) {
        if (i > 0) fputs(", ", fp);
        fprintf(fp, "%llu", (unsigned long long)pg.faceWs[i]);
    }
    fputs("], [", fp);
    for (size_t i = 0; i < pg.atWs.size(); ++i) {
        if (i > 0) fputs(", ", fp);
        fprintf(fp, "%llu", (unsigned long long)pg.atWs[i]);
    }
    fputs("])", fp);
}

static void writePathLean(FILE* fp, const vector<pair<int, int>>& path) {
    fputc('[', fp);
    for (size_t i = 0; i < path.size(); ++i) {
        if (i > 0) fputs(", ", fp);
        fprintf(fp, "(%d, %d)", path[i].first, path[i].second);
    }
    fputc(']', fp);
}

static const char* archDataName(int p) {
    static const char* names[] = {"TriData", "QuadData", "PentData", "HexData"};
    return names[p];
}
static const char* archTreeMemProof(int p) {
    if (p == 0) return "List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))";
    if (p == 1) return "List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))";
    if (p == 2) return "List.mem_append_left _ (List.mem_append_right _ hm)";
    return "List.mem_append_right _ hm";
}
static const char* archTreeModName(int p) {
    static const char* names[] = {"TriArchTree", "QuadArchTree", "PentArchTree", "HexArchTree"};
    return names[p];
}

static void emitArchTreeFile(const string& outDir, const string& leanNs, const string& inputSha,
                             int p, const vector<Graph>& graphs, int& outTreeDepth) {
    int NArch = (int)graphs.size();
    int treeDepth = 1;
    while ((1 << treeDepth) < NArch) ++treeDepth;
    outTreeDepth = treeDepth;
    int subDepth = min(5, treeDepth);
    int topDepth = treeDepth - subDepth;
    int nSubs = 1 << topDepth;
    int subCap = 1 << subDepth;
    string modName = archTreeModName(p);
    int activeSubs = (NArch + subCap - 1) / subCap;
    int splitFiles = (activeSubs > 80) ? ((activeSubs + 63) / 64) : 0;
    if (splitFiles > 0) {
        for (int sf = 0; sf < splitFiles; ++sf) {
            char subMod[64];
            snprintf(subMod, sizeof(subMod), "%sSub%d", modName.c_str(), sf);
            string sfPath = outDir + "/" + subMod + ".lean";
            FILE* sfp = fopen(sfPath.c_str(), "w"); assert(sfp);
            writeHeader3(sfp, inputSha);
            fprintf(sfp, "import Kepler.Graphs.ProdCert.V2.Sound\n\n");
            fprintf(sfp, "namespace %s.%s\n", leanNs.c_str(), modName.c_str());
            fprintf(sfp, "open Kepler.Graphs Kepler.Graphs.ProdCert.V2\n\n");
            fprintf(sfp, "set_option maxRecDepth 1000000\n");
            fprintf(sfp, "set_option maxHeartbeats 0\n\n");
            int bLo = sf * 64, bHi = min(activeSubs, (sf + 1) * 64);
            for (int b = bLo; b < bHi; ++b) {
                int start = b * subCap;
                int cnt = max(0, min(subCap, NArch - start));
                if (cnt == 0) continue;
                fprintf(sfp, "noncomputable def sub_%02d : ArchTree :=\n  ", b);
                writeArchTreeRec(sfp, graphs, subDepth, start, cnt);
                fprintf(sfp, "\n\n");
            }
            fprintf(sfp, "end %s.%s\n", leanNs.c_str(), modName.c_str());
            fclose(sfp);
        }
    }
    string fpath = outDir + "/" + modName + ".lean";
    FILE* fp = fopen(fpath.c_str(), "w"); assert(fp);
    writeHeader3(fp, inputSha);
    fprintf(fp, "import Kepler.Graphs.ProdCert.V2.Sound\n");
    for (int sf = 0; sf < splitFiles; ++sf) {
        fprintf(fp, "import %s.%sSub%d\n", leanNs.c_str(), modName.c_str(), sf);
    }
    fprintf(fp, "\nnamespace %s.%s\n", leanNs.c_str(), modName.c_str());
    fprintf(fp, "open Kepler.Graphs Kepler.Graphs.ProdCert.V2\n\n");
    fprintf(fp, "set_option maxRecDepth 1000000\n");
    fprintf(fp, "set_option maxHeartbeats 0\n\n");
    if (splitFiles == 0) {
        for (int b = 0; b < nSubs; ++b) {
            int start = b * subCap;
            int cnt = max(0, min(subCap, NArch - start));
            if (cnt == 0) continue;
            fprintf(fp, "noncomputable def sub_%02d : ArchTree :=\n  ", b);
            writeArchTreeRec(fp, graphs, subDepth, start, cnt);
            fprintf(fp, "\n\n");
        }
    }
    fprintf(fp, "noncomputable def archTree : ArchTree :=\n  ");
    function<void(int, int)> emitTop = [&](int d, int idx) {
        if (d == 0) {
            if (idx * subCap >= NArch) fputs(".empty", fp);
            else fprintf(fp, "sub_%02d", idx);
            return;
        }
        fputs("(.node ", fp);
        emitTop(d - 1, idx * 2);
        fputc(' ', fp);
        emitTop(d - 1, idx * 2 + 1);
        fputc(')', fp);
    };
    emitTop(topDepth, 0);
    fprintf(fp, "\n\n");
    fprintf(fp, "theorem archTree_toList : archTree.toListAux [] = %s := rfl\n\n", archDataName(p));
    fprintf(fp, "theorem archTree_get_mem_data (idx : Nat) {a : List (List Nat)}\n");
    fprintf(fp, "    (h : ArchTree.getAt %d archTree idx = some a) : a ∈ ({x | x ∈ %s} : Set (fgraph Nat)) := by\n", treeDepth, archDataName(p));
    fprintf(fp, "  show a ∈ %s\n", archDataName(p));
    fprintf(fp, "  rw [← archTree_toList]\n");
    fprintf(fp, "  exact ArchTree.getAt_mem_toListAux %d archTree idx [] h\n\n", treeDepth);
    fprintf(fp, "theorem archTree_get_mem (idx : Nat) {a : List (List Nat)}\n");
    fprintf(fp, "    (h : ArchTree.getAt %d archTree idx = some a) : a ∈ Archive := by\n", treeDepth);
    fprintf(fp, "  have hm : a ∈ %s := archTree_get_mem_data idx h\n", archDataName(p));
    fprintf(fp, "  exact %s\n\n", archTreeMemProof(p));
    fprintf(fp, "end %s.%s\n", leanNs.c_str(), modName.c_str());
    fclose(fp);
}

int main(int argc, char** argv) {
    int p = 2;
    g_modeB = false;
    int maxRootWords = 1350;
    int maxRootSplits = 500;
    int minShared = 12;
    int maxShardSplits = 3600;
    string outPrefix = "pent_s7";

    bool setM2 = false, setEnh = false, setSB2 = false;
    bool noBundle = false;
    bool onlyArchTree = false;
    string outDir = "";
    string leanNs = "";
    string inputSha = "0000000000000000000000000000000000000000000000000000000000000000";
    int rootBuckets = 8;
    int archCheckBuckets = 4;
    int asmBuckets = 8;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--mode" && i + 1 < argc) { string m = argv[++i]; g_modeB = (m == "B" || m == "b"); }
        else if (a == "--seed" && i + 1 < argc) { string s = argv[++i]; if (s=="tri") p=0; else if (s=="quad") p=1; else if (s=="pent") p=2; else if (s=="hex") p=3; }
        else if (a == "--max-root-words" && i + 1 < argc) maxRootWords = atoi(argv[++i]);
        else if (a == "--max-root-splits" && i + 1 < argc) maxRootSplits = atoi(argv[++i]);
        else if (a == "--min-shared" && i + 1 < argc) minShared = atoi(argv[++i]);
        else if (a == "--max-shard-splits" && i + 1 < argc) maxShardSplits = atoi(argv[++i]);
        else if (a == "--out-prefix" && i + 1 < argc) outPrefix = argv[++i];
        else if (a == "--m2" && i + 1 < argc) { g_useM2 = (atoi(argv[++i]) != 0); setM2 = true; }
        else if (a == "--enh-pre" && i + 1 < argc) { g_useEnhPre = (atoi(argv[++i]) != 0); setEnh = true; }
        else if (a == "--strong-b2" && i + 1 < argc) { g_useStrongB2 = (atoi(argv[++i]) != 0); setSB2 = true; }
        else if (a == "--no-bundle") { noBundle = true; }
        else if (a == "--only-arch-tree") { onlyArchTree = true; }
        else if (a == "--out-dir" && i + 1 < argc) outDir = argv[++i];
        else if (a == "--namespace" && i + 1 < argc) leanNs = argv[++i];
        else if (a == "--input-sha256" && i + 1 < argc) inputSha = argv[++i];
        else if (a == "--root-buckets" && i + 1 < argc) rootBuckets = atoi(argv[++i]);
        else if (a == "--arch-check-buckets" && i + 1 < argc) archCheckBuckets = atoi(argv[++i]);
        else if (a == "--asm-buckets" && i + 1 < argc) asmBuckets = atoi(argv[++i]);
        else if (a == "--archive-dir" && i + 1 < argc) g_archiveDir = argv[++i];
    }
    if (!setM2) g_useM2 = g_modeB;
    if (!setEnh) g_useEnhPre = g_modeB;
    if (!setSB2) g_useStrongB2 = g_modeB;

    auto t0 = chrono::steady_clock::now();
    g_curP = p;
    initTightTableS7(p);
    initEnumCache();
    GlobalDag dag; dag.p = p; dag.arch.load(p);
    fprintf(stderr, "[gen_pent_opt mode=%s] Loaded p=%d archive (%zu graphs)\n", g_modeB ? "B" : "A", p, dag.arch.graphs.size());
    if (onlyArchTree) {
        if (leanNs.empty()) {
            static const char* dfltNs[] = {"Kepler.Graphs.TriIsoCert", "Kepler.Graphs.QuadIsoCert",
                                           "Kepler.Graphs.PentIsoCert", "Kepler.Graphs.HexIsoCert"};
            leanNs = dfltNs[p];
        }
        mkdir_p(outDir);
        int td = 0;
        emitArchTreeFile(outDir, leanNs, inputSha, p, dag.arch.graphs, td);
        fprintf(stderr, "[gen_isodag_cert_v2] Emitted %s/%s.lean (depth=%d)\n", outDir.c_str(), archTreeModName(p), td);
        return 0;
    }

    dag.dfs(makeSeed(p), -1, {0, 0});
    auto t1 = chrono::steady_clock::now();
    fprintf(stderr, "[gen_pent_opt mode=%s] Phase A global DAG in %.1fs: splits=%llu b1=%llu b2=%llu fin=%llu (uniqArch=%zu) mrg=%llu pd=%llu (skipped=%llu)\n",
            g_modeB ? "B" : "A", chrono::duration<double>(t1 - t0).count(),
            (unsigned long long)dag.statSplits, (unsigned long long)dag.statB1,
            (unsigned long long)dag.statB2, (unsigned long long)dag.statFin, dag.hitArch.size(),
            (unsigned long long)dag.statMrg, (unsigned long long)dag.statPD, (unsigned long long)dag.statPDSkip);

    // Phase B: Cascade-aware word-capped partitioning + strict post-expansion cap!
    int S = (int)dag.splits.size();
    vector<uint8_t> isRoot(S, 0);
    vector<int> treeW(S, 0), treeSp(S, 0);
    auto recomputeW = [&]() {
        for (int sid : dag.postOrder) {
            int w = dag.splits[sid].localWordsEst, sp = 1;
            for (int cid : dag.splits[sid].treeChildren) if (!isRoot[cid]) { w += treeW[cid]; sp += treeSp[cid]; }
            treeW[sid] = w; treeSp[sid] = sp;
        }
    };
    int softW = max(1, (maxRootWords * 3) / 4), softSp = max(1, (maxRootSplits * 3) / 4);
    for (int sid : dag.postOrder) {
        vector<int> unp; int w = dag.splits[sid].localWordsEst, sp = 1;
        for (int cid : dag.splits[sid].treeChildren) if (!isRoot[cid]) { unp.push_back(cid); w += treeW[cid]; sp += treeSp[cid]; }
        if (w > maxRootWords || sp > maxRootSplits) {
            sort(unp.begin(), unp.end(), [&](int a, int b) { return treeW[a] > treeW[b]; });
            for (int cid : unp) {
                if (w <= maxRootWords && sp <= maxRootSplits) break;
                isRoot[cid] = 1; w -= treeW[cid]; sp -= treeSp[cid];
            }
        }
        if (sid != 0 && (w >= softW || sp >= softSp)) { isRoot[sid] = 1; treeW[sid] = 0; treeSp[sid] = 0; }
        else { treeW[sid] = w; treeSp[sid] = sp; }
    }
    isRoot[0] = 1;

    // Pass 2: Cascade-aware shared-node promotion
    for (int iter = 0; iter < 5; ++iter) {
        recomputeW();
        vector<int> dagSp(S, 0);
        for (int sid : dag.postOrder) {
            int ds = 1;
            for (int cid : dag.splits[sid].children) if (!isRoot[cid]) ds += min(dagSp[cid], maxRootSplits * 2);
            dagSp[sid] = ds;
        }
        vector<int> owner(S, 0);
        for (int i = S - 1; i >= 0; --i) { int sid = dag.postOrder[i]; owner[sid] = isRoot[sid] ? sid : owner[dag.splits[sid].parentId]; }
        vector<int> crossRefs(S, 0);
        for (int sid = 0; sid < S; ++sid)
            for (int tid : dag.splits[sid].mergeTargets)
                if (!isRoot[tid] && owner[sid] != owner[tid]) crossRefs[tid]++;
        int added = 0;
        for (int sid : dag.postOrder)
            if (!isRoot[sid] && crossRefs[sid] > 0 && (long long)crossRefs[sid] * dagSp[sid] >= (long long)minShared) {
                isRoot[sid] = 1; added++;
            }
        if (added == 0) break;
    }

    // Pass 3: Strict post-expansion word-cap enforcement so ZERO roots spike RSS!
    vector<int> vStamp(S, 0); int curStamp = 0;
    for (int round = 0; round < 200; ++round) {
        int promoted = 0;
        for (int sid : dag.postOrder) {
            if (!isRoot[sid]) continue;
            curStamp++;
            int myPO = dag.splits[sid].postOrder;
            int totW = 0, totSp = 0;
            int bestCand = -1, bestCandW = 0;
            function<int(int, bool)> sim = [&](int u, bool isSelf) -> int {
                if (!isSelf) {
                    if (isRoot[u] && dag.splits[u].postOrder < myPO) { totW++; return 0; }
                    if (vStamp[u] == curStamp) { totW++; return 0; }
                }
                int w0 = totW; totSp++; totW += dag.splits[u].localWordsEst;
                for (int c : dag.splits[u].children) sim(c, false);
                vStamp[u] = curStamp;
                int subW = totW - w0;
                if (!isSelf && dag.splits[u].postOrder < myPO && subW > bestCandW && subW <= maxRootWords) { bestCand = u; bestCandW = subW; }
                return subW;
            };
            sim(sid, true);
            if (totW > maxRootWords || totSp > maxRootSplits) {
                if (bestCand >= 0) { isRoot[bestCand] = 1; promoted++; }
                else {
                    for (int c : dag.splits[sid].children) {
                        if (!isRoot[c] && dag.splits[c].postOrder < myPO) { isRoot[c] = 1; promoted++; break; }
                    }
                }
            }
        }
        if (promoted == 0) break;
    }

    // Collect promoted roots + exact post-Phase-C feedback loop to eliminate ANY remaining RSS outlier root!
    vector<int> promotedRoots;
    unordered_map<string, int> promotedByCode;
    vector<RootCertData> rcerts;
    vector<vector<pair<int, int>>> rpaths;
    int R = 0;
    uint64_t totSp = 0, totB1 = 0, totB2 = 0, totB2k1 = 0, totB2k2 = 0, totFin = 0, totMExt = 0, totMLoc = 0, totPD = 0;

    for (int fixIter = 0; fixIter < 5; ++fixIter) {
        promotedRoots.clear();
        promotedByCode.clear();
        for (int sid : dag.postOrder) {
            if (isRoot[sid]) {
                int rIdx = (int)promotedRoots.size();
                promotedRoots.push_back(sid);
                promotedByCode[dag.splits[sid].canon.code] = rIdx;
            }
        }
        R = (int)promotedRoots.size();
        fprintf(stderr, "[gen_pent_opt mode=%s] Phase B(iter=%d) promoted %d roots; building exact root certs...\n",
                g_modeB ? "B" : "A", fixIter, R);

        rcerts.assign(R, RootCertData());
        rpaths.assign(R, {});
        totSp = totB1 = totB2 = totB2k1 = totB2k2 = totFin = totMExt = totMLoc = totPD = 0;
        int overCnt = 0, newPromoted = 0;
        for (int k = 0; k < R; ++k) {
            rcerts[k] = buildRootCertSteps(dag, promotedRoots, promotedByCode, k);
            int wv = 1; for (int dep : rcerts[k].extDeps) wv = max(wv, rcerts[dep].wave + 1);
            rcerts[k].wave = wv;
            if (promotedRoots[k] != 0) rpaths[k] = dag.getRootPath(promotedRoots[k]);
            int estW = (int)packProdSteps(rcerts[k].finalSteps, g_modeB).size();
            if (estW > maxRootWords || rcerts[k].nSplits > maxRootSplits) {
                overCnt++;
                // Promote unpromoted children & mergeTargets in this oversized root's DAG subtree!
                int sid = promotedRoots[k], myPO = dag.splits[sid].postOrder;
                vector<int> q = {sid}; unordered_set<int> vis = {sid};
                for (size_t qi = 0; qi < q.size(); ++qi) {
                    int u = q[qi];
                    for (int c : dag.splits[u].children) {
                        if (vis.insert(c).second && dag.splits[c].postOrder < myPO) {
                            if (!isRoot[c]) {
                                // Promote direct children of oversized root or mergeTargets
                                if (u == sid || find(dag.splits[u].mergeTargets.begin(), dag.splits[u].mergeTargets.end(), c) != dag.splits[u].mergeTargets.end()) {
                                    isRoot[c] = 1; newPromoted++;
                                } else {
                                    q.push_back(c);
                                }
                            }
                        }
                    }
                }
            }
            totSp += rcerts[k].nSplits; totB1 += rcerts[k].nB1; totB2 += rcerts[k].nB2;
            totB2k1 += rcerts[k].nB2k1; totB2k2 += rcerts[k].nB2k2;
            totFin += rcerts[k].nFin; totMExt += rcerts[k].nMergesExt; totMLoc += rcerts[k].nMergesLoc; totPD += rcerts[k].nPD;
        }
        fprintf(stderr, "[gen_pent_opt mode=%s] Phase C(iter=%d): overCapRoots=%d, newPromoted=%d\n",
                g_modeB ? "B" : "A", fixIter, overCnt, newPromoted);
        if (overCnt == 0 || newPromoted == 0) break;
    }

    // Cohesive contiguous DFS-order Two-Phase sharding + shard-local `localArch` remapping!
    struct ShardMod {
        int wave; vector<int> roots; vector<int> localArchOrig;
        int splits = 0, b1 = 0, b2 = 0, b2k1 = 0, b2k2 = 0, fin = 0, mext = 0, mloc = 0, pd = 0, words = 0;
        int maxRW = 0, maxRSp = 0, maxLive = 0, maxSeeds = 0;
    };
    vector<ShardMod> shards;
    uint64_t totWords = 0;
    int globalMaxRW = 0, globalMaxRSp = 0;
    for (int phase = 1; phase <= 2; ++phase) {
        vector<int> pr;
        for (int k = 0; k < R; ++k) {
            bool isW1 = (rcerts[k].wave == 1 && k != R - 1);
            if ((phase == 1 && isW1) || (phase == 2 && !isW1)) pr.push_back(k);
        }
        ShardMod cur; cur.wave = phase;
        auto flush = [&]() {
            if (cur.roots.empty()) return;
            // Collect unique archive indices in this shard (sorted ascending!)
            set<int> aset;
            for (int k : cur.roots)
                for (const auto& st : rcerts[k].finalSteps)
                    if (st.kind == ProdStep::Final) aset.insert(st.idx);
            cur.localArchOrig.assign(aset.begin(), aset.end());
            unordered_map<int, int> origToLocal;
            for (int i = 0; i < (int)cur.localArchOrig.size(); ++i) origToLocal[cur.localArchOrig[i]] = i;
            // Remap Final.idx -> localArch index and pack exact BigNat words!
            for (int k : cur.roots) {
                for (auto& st : rcerts[k].finalSteps)
                    if (st.kind == ProdStep::Final) {
                        g_sumOrigArchIdx += st.idx;
                        st.idx = origToLocal[st.idx];
                        g_sumLocalArchIdx += st.idx;
                    }
                rcerts[k].words = packProdSteps(rcerts[k].finalSteps, g_modeB);
                int w = (int)rcerts[k].words.size();
                cur.words += w; totWords += w;
                cur.maxRW = max(cur.maxRW, w); globalMaxRW = max(globalMaxRW, w);
                cur.maxRSp = max(cur.maxRSp, rcerts[k].nSplits); globalMaxRSp = max(globalMaxRSp, rcerts[k].nSplits);
                cur.maxLive = max(cur.maxLive, rcerts[k].maxLiveSlots);
                cur.maxSeeds = max(cur.maxSeeds, (int)rcerts[k].extDeps.size());
                cur.b1 += rcerts[k].nB1; cur.b2 += rcerts[k].nB2;
                cur.b2k1 += rcerts[k].nB2k1; cur.b2k2 += rcerts[k].nB2k2;
                cur.fin += rcerts[k].nFin; cur.mext += rcerts[k].nMergesExt;
                cur.mloc += rcerts[k].nMergesLoc; cur.pd += rcerts[k].nPD;
            }
            shards.push_back(std::move(cur));
            cur = ShardMod(); cur.wave = phase;
        };
        for (int k : pr) {
            if (!cur.roots.empty() && cur.splits + rcerts[k].nSplits > maxShardSplits) flush();
            cur.roots.push_back(k); cur.splits += rcerts[k].nSplits;
        }
        flush();
    }

    auto t2 = chrono::steady_clock::now();
    // Write plan TSV
    string planPath = outPrefix + "_plan.tsv";
    {
        FILE* fp = fopen(planPath.c_str(), "w"); assert(fp);
        fprintf(fp, "shard\twave\tn_roots\tsplits\tmerges_ext\tmerges_local\tb1\tb2\tb2_k1\tb2_k2\tfinals\tlocal_arch_n\tpoly_duals\tmax_root_splits\tmax_root_words\tmax_live_slots\tpacked_words\test_rss_gib\n");
        for (size_t i = 0; i < shards.size(); ++i) {
            const auto& sh = shards[i];
            double avgSp = (double)sh.splits / max<size_t>(1, sh.roots.size());
            double estRss = 0.822 + 0.002174 * sh.maxRW + 0.002007 * avgSp + 0.006875 * sh.maxLive;
            fprintf(fp, "S%03zu\t%d\t%zu\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%zu\t%d\t%d\t%d\t%d\t%d\t%.3f\n",
                    i, sh.wave, sh.roots.size(), sh.splits, sh.mext, sh.mloc,
                    sh.b1, sh.b2, sh.b2k1, sh.b2k2, sh.fin, sh.localArchOrig.size(), sh.pd,
                    sh.maxRSp, sh.maxRW, sh.maxLive, sh.words, estRss);
        }
        fclose(fp);
    }

    // Write compact binary bundle for 100% independent mirror verifier!
    // Format:
    //   magic="POPT" (4B), u32 modeB, u32 p, u32 R, u32 nShards
    //   For k = 0..R-1:
    //     u32 isSeed (1 if promotedRoots[k]==0 else 0)
    //     PackedGraph: u64 heightsW, u32 nFaces, u64[nFaces], u32 nAt, u64[nAt]
    //     RootPath: u32 pathLen, (u32 polySize, u32 candIdx)[pathLen]
    //     ExtDeps: u32 nDeps, u32[nDeps]
    //     Words: u32 nWords, for each word: u32 nLimbs, u32[nLimbs]
    //   For s = 0..nShards-1:
    //     u32 nRoots, u32[nRoots], u32 nLocalArch, u32[nLocalArch]
    string binPath = outPrefix + "_bundle.bin";
    if (!noBundle) {
        FILE* fp = fopen(binPath.c_str(), "wb"); assert(fp);
        fwrite("POPT", 1, 4, fp);
        wr_u32(fp, g_modeB ? 1U : 0U);
        wr_u32(fp, (uint32_t)p);
        wr_u32(fp, (uint32_t)R);
        wr_u32(fp, (uint32_t)shards.size());
        for (int k = 0; k < R; ++k) {
            bool isSeed = (promotedRoots[k] == 0);
            wr_u32(fp, isSeed ? 1U : 0U);
            PackedGraph pg = packGraph(dag.splits[promotedRoots[k]].g);
            wr_u64(fp, pg.heightsW);
            wr_u32(fp, (uint32_t)pg.faceWs.size());
            for (uint64_t x : pg.faceWs) wr_u64(fp, x);
            wr_u32(fp, (uint32_t)pg.atWs.size());
            for (uint64_t x : pg.atWs) wr_u64(fp, x);
            wr_u32(fp, (uint32_t)rpaths[k].size());
            for (auto& e : rpaths[k]) { wr_u32(fp, (uint32_t)e.first); wr_u32(fp, (uint32_t)e.second); }
            wr_u32(fp, (uint32_t)rcerts[k].extDeps.size());
            for (int dep : rcerts[k].extDeps) wr_u32(fp, (uint32_t)dep);
            wr_u32(fp, (uint32_t)rcerts[k].words.size());
            for (const auto& w : rcerts[k].words) {
                wr_u32(fp, (uint32_t)w.d.size());
                if (!w.d.empty()) fwrite(w.d.data(), 4, w.d.size(), fp);
            }
        }
        for (const auto& sh : shards) {
            wr_u32(fp, (uint32_t)sh.roots.size());
            for (int r : sh.roots) wr_u32(fp, (uint32_t)r);
            wr_u32(fp, (uint32_t)sh.localArchOrig.size());
            for (int a : sh.localArchOrig) wr_u32(fp, (uint32_t)a);
        }
        fclose(fp);
    }

    // Emit Lean 4 ProdCert v2 files if --out-dir is specified!
    if (!outDir.empty()) {
        assert(g_modeB && "Lean v2 emitter requires --mode B");
        mkdir_p(outDir);
        if (leanNs.empty()) {
            static const char* defNs[] = {"Kepler.Graphs.TriIsoCert", "Kepler.Graphs.QuadIsoCert",
                                          "Kepler.Graphs.PentIsoCert", "Kepler.Graphs.HexIsoCert"};
            leanNs = defNs[p];
        }
        int NArch = (int)dag.arch.graphs.size();
        int treeDepth = 1;
        while ((1 << treeDepth) < NArch) treeDepth++;
        // 1. Emit <Seed>ArchTree.lean
        emitArchTreeFile(outDir, leanNs, inputSha, p, dag.arch.graphs, treeDepth);

        // 2. Emit Roots00..Roots(B-1).lean (non-Seed roots 0 .. R-2)
        int nNonSeed = R - 1;
        int rbSize = max(1, (nNonSeed + rootBuckets - 1) / rootBuckets);
        auto rootBucketOf = [&](int k) -> int { return min(rootBuckets - 1, k / rbSize); };
        for (int b = 0; b < rootBuckets; ++b) {
            int lo = b * rbSize;
            int hi = (b + 1 == rootBuckets) ? nNonSeed : min(nNonSeed, (b + 1) * rbSize);
            char fname[64]; snprintf(fname, sizeof(fname), "Roots%02d.lean", b);
            string fpath = outDir + "/" + fname;
            FILE* fp = fopen(fpath.c_str(), "w"); assert(fp);
            writeHeader3(fp, inputSha);
            fprintf(fp, "import Kepler.Graphs.ProdCert.V2.Checker\n\n");
            fprintf(fp, "namespace %s.Roots%02d\n", leanNs.c_str(), b);
            fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.ProdCert Kepler.Graphs.ProdCert.V2\n\n");
            for (int k = lo; k < hi; ++k) {
                PackedGraph pg = packGraph(dag.splits[promotedRoots[k]].g);
                fprintf(fp, "noncomputable def pg_%d : PackedGraph := ", k);
                writePackedGraphLean(fp, pg);
                fprintf(fp, "\nnoncomputable def path_%d : List (Nat × Nat) := ", k);
                writePathLean(fp, rpaths[k]);
                fprintf(fp, "\n");
            }
            fprintf(fp, "\nend %s.Roots%02d\n", leanNs.c_str(), b);
            fclose(fp);
        }

        // Map root k -> shard index
        vector<int> rootToShard(R, -1);
        for (size_t s = 0; s < shards.size(); ++s)
            for (int k : shards[s].roots) rootToShard[k] = (int)s;

        // 3. Emit S000..S(nShards-1).lean (ZERO ArchiveData import! Shard-local localArch!)
        for (size_t s = 0; s < shards.size(); ++s) {
            const auto& sh = shards[s];
            set<int> usedRB;
            for (int k : sh.roots) {
                if (promotedRoots[k] != 0) usedRB.insert(rootBucketOf(k));
                for (int dep : rcerts[k].extDeps) usedRB.insert(rootBucketOf(dep));
            }
            char sname[32]; snprintf(sname, sizeof(sname), "S%03zu", s);
            string fpath = outDir + "/" + sname + ".lean";
            FILE* fp = fopen(fpath.c_str(), "w"); assert(fp);
            writeHeader3(fp, inputSha);
            fprintf(fp, "import Kepler.Graphs.TameTight.CheckerS7\n");
            for (int b : usedRB) fprintf(fp, "import %s.Roots%02d\n", leanNs.c_str(), b);
            fprintf(fp, "\nnamespace %s.%s\n", leanNs.c_str(), sname);
            fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.ProdCert Kepler.Graphs.ProdCert.V2 Kepler.Graphs.TameTight\n\n");
            fprintf(fp, "set_option maxRecDepth 1000000\n");
            fprintf(fp, "set_option maxHeartbeats 0\n");
            fprintf(fp, "set_option Elab.async false\n\n");

            fprintf(fp, "noncomputable def localArch : List (List (List Nat)) := [\n");
            for (size_t i = 0; i < sh.localArchOrig.size(); ++i) {
                fputs("  ", fp);
                writeFgraphLean(fp, dag.arch.graphs[sh.localArchOrig[i]]);
                if (i + 1 < sh.localArchOrig.size()) fputc(',', fp);
                fputc('\n', fp);
            }
            fprintf(fp, "]\n\n");

            for (int k : sh.roots) {
                bool isSeed = (promotedRoots[k] == 0);
                fprintf(fp, "noncomputable def seeds_%d : List (Nat × PackedGraph) := [", k);
                for (size_t i = 0; i < rcerts[k].extDeps.size(); ++i) {
                    if (i > 0) fputs(", ", fp);
                    int dep = rcerts[k].extDeps[i];
                    fprintf(fp, "(%zu, Roots%02d.pg_%d)", i, rootBucketOf(dep), dep);
                }
                fprintf(fp, "]\n\n");

                fprintf(fp, "noncomputable def steps_%d : List Nat := [\n", k);
                const auto& ws = rcerts[k].words;
                for (size_t i = 0; i < ws.size(); ++i) {
                    if (i % 8 == 0) fputs("  ", fp);
                    fputs(ws[i].toDec().c_str(), fp);
                    if (i + 1 < ws.size()) fputs((i % 8 == 7) ? ",\n" : ", ", fp);
                    else fputc('\n', fp);
                }
                fprintf(fp, "]\n\n");

                if (!isSeed) {
                    int rb = rootBucketOf(k);
                    fprintf(fp, "theorem valid_%d : checkRootPathV2 %d Roots%02d.path_%d (unpackGraph Roots%02d.pg_%d) = true := by\n",
                            k, p, rb, k, rb, k);
                    fprintf(fp, "  decide +kernel\n\n");
                    fprintf(fp, "theorem ok_%d : checkPackedIsoDagS7 %d localArch seeds_%d (unpackGraph Roots%02d.pg_%d) steps_%d = true := by\n",
                            k, p, k, rb, k, k);
                    fprintf(fp, "  decide +kernel\n\n");
                } else {
                    fprintf(fp, "theorem ok_%d : checkPackedIsoDagS7 %d localArch seeds_%d (Seed %d) steps_%d = true := by\n",
                            k, p, k, p, k);
                    fprintf(fp, "  decide +kernel\n\n");
                }
            }
            fprintf(fp, "end %s.%s\n", leanNs.c_str(), sname);
            fclose(fp);
        }

        // 4. Emit ArchCheck00..ArchCheck(C-1).lean (proves localArch ⊆ Archive for every shard via ArchTree rfl!)
        int nSh = (int)shards.size();
        int acSize = max(1, (nSh + archCheckBuckets - 1) / archCheckBuckets);
        auto acBucketOf = [&](int s) -> int { return min(archCheckBuckets - 1, s / acSize); };
        string atMod = archTreeModName(p);
        for (int c = 0; c < archCheckBuckets; ++c) {
            int lo = c * acSize;
            int hi = (c + 1 == archCheckBuckets) ? nSh : min(nSh, (c + 1) * acSize);
            char cname[32]; snprintf(cname, sizeof(cname), "ArchCheck%02d", c);
            string fpath = outDir + "/" + cname + ".lean";
            FILE* fp = fopen(fpath.c_str(), "w"); assert(fp);
            writeHeader3(fp, inputSha);
            fprintf(fp, "import %s.%s\n", leanNs.c_str(), atMod.c_str());
            for (int s = lo; s < hi; ++s) fprintf(fp, "import %s.S%03d\n", leanNs.c_str(), s);
            fprintf(fp, "\nnamespace %s.%s\n", leanNs.c_str(), cname);
            fprintf(fp, "open Kepler.Graphs Kepler.Graphs.ProdCert.V2 %s.%s\n\n", leanNs.c_str(), atMod.c_str());
            fprintf(fp, "set_option maxRecDepth 1000000\n");
            fprintf(fp, "set_option maxHeartbeats 0\n");
            fprintf(fp, "set_option Elab.async false\n\n");
            for (int s = lo; s < hi; ++s) {
                const auto& sh = shards[s];
                fprintf(fp, "theorem arch_ok_S%03d : ∀ a ∈ S%03d.localArch, a ∈ ({x | x ∈ %s} : Set (fgraph Nat)) := by\n", s, s, archDataName(p));
                if (sh.localArchOrig.empty()) {
                    fprintf(fp, "  intro a ha; simp [S%03d.localArch] at ha\n\n", s);
                } else {
                    fprintf(fp, "  intro a ha\n");
                    fprintf(fp, "  simp only [S%03d.localArch, List.mem_cons, List.not_mem_nil, or_false] at ha\n", s);
                    fprintf(fp, "  rcases ha with ");
                    for (size_t i = 0; i < sh.localArchOrig.size(); ++i) {
                        if (i > 0) fputs(" | ", fp);
                        fputs("rfl", fp);
                    }
                    fprintf(fp, "\n");
                    for (size_t i = 0; i < sh.localArchOrig.size(); ++i) {
                        fprintf(fp, "  · exact archTree_get_mem_data %d rfl\n", sh.localArchOrig[i]);
                    }
                    fprintf(fp, "\n");
                }
            }
            fprintf(fp, "end %s.%s\n", leanNs.c_str(), cname);
            fclose(fp);
        }

        // 5. Emit Asm00..Asm(A-1).lean (proves safe_0 .. safe_(R-2) in topological order!)
        int asmSize = max(1, (nNonSeed + asmBuckets - 1) / asmBuckets);
        auto asmBucketOf = [&](int k) -> int { return min(asmBuckets - 1, k / asmSize); };
        for (int a = 0; a < asmBuckets; ++a) {
            int lo = a * asmSize;
            int hi = (a + 1 == asmBuckets) ? nNonSeed : min(nNonSeed, (a + 1) * asmSize);
            set<int> needAsm, needRB, needSh, needAC;
            for (int k = lo; k < hi; ++k) {
                int sh = rootToShard[k];
                needSh.insert(sh);
                needAC.insert(acBucketOf(sh));
                needRB.insert(rootBucketOf(k));
                for (int dep : rcerts[k].extDeps) {
                    int ab = asmBucketOf(dep);
                    if (ab < a) needAsm.insert(ab);
                    needRB.insert(rootBucketOf(dep));
                }
            }
            char aname[32]; snprintf(aname, sizeof(aname), "Asm%02d", a);
            string fpath = outDir + "/" + aname + ".lean";
            FILE* fp = fopen(fpath.c_str(), "w"); assert(fp);
            writeHeader3(fp, inputSha);
            fprintf(fp, "import Kepler.Graphs.TameTight.SoundS7\n");
            for (int ab : needAsm) fprintf(fp, "import %s.Asm%02d\n", leanNs.c_str(), ab);
            for (int ac : needAC) fprintf(fp, "import %s.ArchCheck%02d\n", leanNs.c_str(), ac);
            for (int rb : needRB) fprintf(fp, "import %s.Roots%02d\n", leanNs.c_str(), rb);
            for (int sh : needSh) fprintf(fp, "import %s.S%03d\n", leanNs.c_str(), sh);
            fprintf(fp, "\nnamespace %s.%s\n", leanNs.c_str(), aname);
            fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.IsoDag Kepler.Graphs.ProdCert Kepler.Graphs.ProdCert.V2 Kepler.Graphs.TameTight\n\n");
            fprintf(fp, "set_option maxRecDepth 1000000\n");
            fprintf(fp, "set_option maxHeartbeats 0\n");
            fprintf(fp, "set_option Elab.async false\n\n");
            for (int k = lo; k < hi; ++k) {
                int sh = rootToShard[k];
                int ac = acBucketOf(sh);
                int rb = rootBucketOf(k);
                fprintf(fp, "theorem safe_%d : CachedSafeS7 %d ({x | x ∈ %s} : Set (fgraph Nat)) (unpackGraph Roots%02d.pg_%d) :=\n", k, p, archDataName(p), rb, k);
                fprintf(fp, "  cached_safe_of_packed_isodag_s7 ArchCheck%02d.arch_ok_S%03d\n", ac, sh);
                if (rcerts[k].extDeps.empty()) {
                    fprintf(fp, "    (by intro _ h; simp [S%03d.seeds_%d] at h)\n", sh, k);
                } else {
                    fprintf(fp, "    (by intro e he; simp only [S%03d.seeds_%d, List.mem_cons, List.not_mem_nil, or_false] at he\n", sh, k);
                    fprintf(fp, "        rcases he with ");
                    for (size_t i = 0; i < rcerts[k].extDeps.size(); ++i) {
                        if (i > 0) fputs(" | ", fp);
                        fputs("rfl", fp);
                    }
                    fprintf(fp, "\n");
                    for (int dep : rcerts[k].extDeps) {
                        int ab = asmBucketOf(dep);
                        if (ab == a) fprintf(fp, "        · exact safe_%d\n", dep);
                        else fprintf(fp, "        · exact Asm%02d.safe_%d\n", ab, dep);
                    }
                    fprintf(fp, "    )\n");
                }
                fprintf(fp, "    S%03d.valid_%d S%03d.ok_%d\n\n", sh, k, sh, k);
            }
            fprintf(fp, "end %s.%s\n", leanNs.c_str(), aname);
            fclose(fp);
        }

        // 6. Emit Main.lean
        {
            int kSeed = R - 1;
            int shSeed = rootToShard[kSeed];
            int acSeed = acBucketOf(shSeed);
            set<int> needAsm;
            for (int dep : rcerts[kSeed].extDeps) needAsm.insert(asmBucketOf(dep));
            string fpath = outDir + "/Main.lean";
            FILE* fp = fopen(fpath.c_str(), "w"); assert(fp);
            writeHeader3(fp, inputSha);
            fprintf(fp, "import Kepler.Graphs.TameTight.SoundS7\n");
            for (int ab : needAsm) fprintf(fp, "import %s.Asm%02d\n", leanNs.c_str(), ab);
            fprintf(fp, "import %s.ArchCheck%02d\n", leanNs.c_str(), acSeed);
            fprintf(fp, "import %s.S%03d\n", leanNs.c_str(), shSeed);
            fprintf(fp, "\nnamespace %s\n", leanNs.c_str());
            fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.IsoDag Kepler.Graphs.ProdCert Kepler.Graphs.ProdCert.V2 Kepler.Graphs.TameTight\n\n");
            fprintf(fp, "set_option maxRecDepth 1000000\n");
            fprintf(fp, "set_option maxHeartbeats 0\n");
            fprintf(fp, "set_option Elab.async false\n\n");
            fprintf(fp, "theorem same_%d_tame_tight : ∀ g : Graph, TameEnumP %d g → tameTightS7 g → inIso g.fgraph ({x | x ∈ %s} : Set (fgraph Nat)) :=\n", p, p, archDataName(p));
            fprintf(fp, "  same_p_tame_tight_of_packed_isodag_s7 ArchCheck%02d.arch_ok_S%03d\n", acSeed, shSeed);
            if (rcerts[kSeed].extDeps.empty()) {
                fprintf(fp, "    (by intro _ h; simp [S%03d.seeds_%d] at h)\n", shSeed, kSeed);
            } else {
                fprintf(fp, "    (by intro e he; simp only [S%03d.seeds_%d, List.mem_cons, List.not_mem_nil, or_false] at he\n", shSeed, kSeed);
                fprintf(fp, "        rcases he with ");
                for (size_t i = 0; i < rcerts[kSeed].extDeps.size(); ++i) {
                    if (i > 0) fputs(" | ", fp);
                    fputs("rfl", fp);
                }
                fprintf(fp, "\n");
                for (int dep : rcerts[kSeed].extDeps) {
                    fprintf(fp, "        · exact Asm%02d.safe_%d\n", asmBucketOf(dep), dep);
                }
                fprintf(fp, "    )\n");
            }
            fprintf(fp, "    S%03d.ok_%d\n\n", shSeed, kSeed);
            fprintf(fp, "theorem Main.same_%d_tame_tight : ∀ g : Graph, TameEnumP %d g → tameTightS7 g → inIso g.fgraph ({x | x ∈ %s} : Set (fgraph Nat)) :=\n", p, p, archDataName(p));
            fprintf(fp, "  %s.same_%d_tame_tight\n\n", leanNs.c_str(), p);
            fprintf(fp, "theorem same_%d_tame_tight_archive : ∀ g : Graph, TameEnumP %d g → tameTightS7 g → inIso g.fgraph Archive := by\n", p, p);
            fprintf(fp, "  intro g hte ht\n");
            fprintf(fp, "  obtain ⟨y, hm, hiso⟩ := same_%d_tame_tight g hte ht\n", p);
            fprintf(fp, "  exact ⟨y, %s, hiso⟩\n\n", archTreeMemProof(p));
            fprintf(fp, "end %s\n", leanNs.c_str());
            fclose(fp);
        }

        // Also copy plan.tsv into outDir/plan.tsv
        {
            string dp = outDir + "/plan.tsv";
            FILE* fin = fopen(planPath.c_str(), "rb"); assert(fin);
            FILE* fout = fopen(dp.c_str(), "wb"); assert(fout);
            char buf[8192]; size_t nr;
            while ((nr = fread(buf, 1, sizeof(buf), fin)) > 0) fwrite(buf, 1, nr, fout);
            fclose(fin); fclose(fout);
        }
        fprintf(stderr, "[gen_isodag_cert_v2] Emitted Lean v2 files in %s (%s, %d Roots, %zu Shards, %d ArchCheck, %d Asm, Main)\n",
                outDir.c_str(), archTreeModName(p), rootBuckets, shards.size(), archCheckBuckets, asmBuckets);
    }


    // Independent C++ mirror verification of ALL emitted roots + 6 genuine negative controls!
    {
        auto tm0 = chrono::steady_clock::now();
        int nMirPass = 0;
        for (size_t s = 0; s < shards.size(); ++s) {
            const auto& sh = shards[s];
            vector<Graph> locArch;
            locArch.reserve(sh.localArchOrig.size());
            for (int orig : sh.localArchOrig) locArch.push_back(dag.arch.graphs[orig]);
            for (int k : sh.roots) {
                vector<Graph> seeds;
                for (int dep : rcerts[k].extDeps) seeds.push_back(dag.splits[promotedRoots[dep]].g);
                const Graph& rg = (promotedRoots[k] == 0) ? makeSeed(p) : dag.splits[promotedRoots[k]].g;
                bool ok = mirrorVerifyPackedS7(p, locArch, seeds, rg, rcerts[k].words);
                if (!ok) {
                    fprintf(stderr, "MIRROR VERIFY FAILED on shard S%03zu root %d!\n", s, k);
                    return 2;
                }
                nMirPass++;
            }
        }
        // 6 genuine negative controls against mirrorVerifyPackedS7
        Graph seedG = makeSeed(p);
        int negPass = 0;
        // Neg1: bogus B1 on Seed
        if (!mirrorVerifyPackedS7(p, {}, {}, seedG, {BigNat((2ULL << 3) | 0ULL)})) negPass++;
        // Neg2: bogus B2 single v=0 on Seed
        if (!mirrorVerifyPackedS7(p, {}, {}, seedG, {BigNat(((0ULL << 2) | 0ULL) << 3 | 1ULL)})) negPass++;
        // Neg3: bogus B2 pair (0,1) on Seed
        if (!mirrorVerifyPackedS7(p, {}, {}, seedG, {BigNat(((16ULL << 2) | 1ULL) << 3 | 1ULL)})) negPass++;
        // Neg4: invalid D=0 Farkas on Seed
        if (!mirrorVerifyPackedS7(p, {}, {}, seedG, {BigNat(2ULL)})) negPass++;
        // Neg5: bogus final archive claim on non-final Seed
        if (!mirrorVerifyPackedS7(p, {}, {}, seedG, {BigNat(6ULL)})) negPass++;
        // Neg6: truncated step stream on root 0
        {
            const auto& sh0 = shards[0];
            int k0 = sh0.roots[0];
            vector<Graph> locArch0;
            for (int orig : sh0.localArchOrig) locArch0.push_back(dag.arch.graphs[orig]);
            vector<Graph> seeds0;
            for (int dep : rcerts[k0].extDeps) seeds0.push_back(dag.splits[promotedRoots[dep]].g);
            const Graph& rg0 = (promotedRoots[k0] == 0) ? seedG : dag.splits[promotedRoots[k0]].g;
            vector<BigNat> trunc = rcerts[k0].words;
            if (!trunc.empty()) trunc.pop_back();
            if (!mirrorVerifyPackedS7(p, locArch0, seeds0, rg0, trunc)) negPass++;
        }
        assert(negPass == 6);
        printf("MIRROR_VERIFY_S7: PASS %d/%d roots in %.2fs | NEG_CONTROLS: PASS %d/6\n",
               nMirPass, R, chrono::duration<double>(chrono::steady_clock::now() - tm0).count(), negPass);
    }

    // Print exact summary!
    double avgLocA = 0, maxEstRss = 0, medEstRss = 0;
    vector<double> rsss;
    for (const auto& sh : shards) {
        avgLocA += sh.localArchOrig.size();
        double avgSp = (double)sh.splits / max<size_t>(1, sh.roots.size());
        double r = 0.822 + 0.002174 * sh.maxRW + 0.002007 * avgSp + 0.006875 * sh.maxLive;
        rsss.push_back(r); maxEstRss = max(maxEstRss, r);
    }
    sort(rsss.begin(), rsss.end());
    medEstRss = rsss.empty() ? 0 : rsss[rsss.size() / 2];
    avgLocA /= max<size_t>(1, shards.size());

    double cpuOldKernLocA = (6.0 * shards.size() + 0.024971 * totSp + 0.011445 * totB1 +
                             0.022591 * totB2 + 0.090249 * (totMExt + totMLoc) + 0.025 * totFin) / 3600.0;
    double cpuNewKernLocA = (6.0 * shards.size() + 0.024971 * totSp + 0.011445 * totB1 +
                             0.005 * totB2k1 + 0.008 * totB2k2 + 0.022591 * (totB2 - totB2k1 - totB2k2) +
                             0.090249 * (totMExt + totMLoc) + 0.025 * totFin) / 3600.0;

    printf("=== GEN_PENT_OPT SUMMARY (mode=%s, p=%d) ===\n", g_modeB ? "B" : "A", p);
    printf("Elapsed: %.1fs (Phase A=%.1fs, Phase B+C=%.1fs)\n",
           chrono::duration<double>(t2 - t0).count(),
           chrono::duration<double>(t1 - t0).count(),
           chrono::duration<double>(t2 - t1).count());
    printf("Global DAG splits=%llu -> Sharded splits=%llu (overhead=%.3fx)\n",
           (unsigned long long)dag.statSplits, (unsigned long long)totSp, (double)totSp / dag.statSplits);
    printf("Roots=%d, Shards=%zu (avg localArch=%.1f graphs/shard), Words=%llu\n",
           R, shards.size(), avgLocA, (unsigned long long)totWords);
    printf("Steps: B1=%llu, B2=%llu (k1=%llu [%.1f%%], k2=%llu [%.1f%%]), Finals=%llu, ExtMrg=%llu, LocMrg=%llu, PD=%llu\n",
           (unsigned long long)totB1, (unsigned long long)totB2,
           (unsigned long long)totB2k1, 100.0 * totB2k1 / max<uint64_t>(1, totB2),
           (unsigned long long)totB2k2, 100.0 * totB2k2 / max<uint64_t>(1, totB2),
           (unsigned long long)totFin, (unsigned long long)totMExt, (unsigned long long)totMLoc, (unsigned long long)totPD);
    printf("Caps: maxRootSplits=%d, maxRootWords=%d -> Peak RSS median=%.2f GiB, max=%.2f GiB\n",
           globalMaxRSp, globalMaxRW, medEstRss, maxEstRss);
    printf("Bounds: maxN=%d (<=15), maxNf=%d (<=32), maxFaceLen=%d (<=15), maxAtN=%d (<=10)\n",
           g_maxN, g_maxNf, g_maxFaceLen, g_maxAtN);
    printf("ArchiveIdx: avgOrigArchIdx=%.1f -> avgLocalArchIdx=%.1f (%.1fx shorter scan)\n",
           (double)g_sumOrigArchIdx / max<uint64_t>(1, totFin),
           (double)g_sumLocalArchIdx / max<uint64_t>(1, totFin),
           (double)g_sumOrigArchIdx / max<double>(1.0, (double)g_sumLocalArchIdx));
    printf("StrongB2 hits (global+local calls): nf3Rule=%llu, maxDeg4Rule=%llu, vNoNewExcRule=%llu\n",
           (unsigned long long)g_cntNf3Rule, (unsigned long long)g_cntMaxDeg4Rule, (unsigned long long)g_cntVNoNewExcRule);
    printf("Estimated Total Shards CPU-h: oldKern+localArch=%.2f CPU-h | newKern(ModeB)=%.2f CPU-h\n",
           cpuOldKernLocA, g_modeB ? cpuNewKernLocA : cpuOldKernLocA);
    printf("Outputs: %s, %s\n", planPath.c_str(), binPath.c_str());
    return 0;
}
