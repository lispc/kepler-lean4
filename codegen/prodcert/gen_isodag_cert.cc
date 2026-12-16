// gen_isodag_cert.cc — Production Two-Phase Topological Iso-DAG Certificate Generator
// Targets Kepler.Graphs.ProdCert.Checker (unified 3-in-1 Compact + Fast Kernel + Iso-DAG engine).
//
// Supports all 4 Flyspeck-Tame seeds:
//   --seed tri|quad|pent|hex   (p = 0, 1, 2, 3)
//   --max-splits <N>           (target max splits per shard module, default 1000)
//   --max-root-splits <N>      (max splits per individual `by decide` root theorem, default = max-splits)
//   --min-shared <N>           (promote shared nodes with >=2 merges and >=N splits, default 80)
//   --archive-dir <DIR>        (directory with {Tri,Quad,Pent,Hex}.lean or .ML, default lean/Kepler/Graphs/ArchiveData)
//   --out-dir <DIR>            (output directory for Roots.lean, S*.lean, Main.lean, plan.tsv)
//   --ns <NAMESPACE>           (Lean module prefix, e.g. Kepler.Graphs.TriIsoCert)
//   --only-shard <NAME>        (optional: only write Roots.lean + specified shard Sxxx, for calibration)
//   --plan-only                (only compute DAG & shard plan, write plan.tsv, no .lean files)
//
// Compile:
//   clang++ -O3 -std=c++17 -I/opt/homebrew/include -L/opt/homebrew/lib -lglpk \
//     gen_isodag_cert.cc -o gen_isodag_cert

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
#include <numeric>
#include <sys/stat.h>
#include <glpk.h>

using namespace std;

static const int MAXF = 40, MAXV = 24, MAXLEN = 24;
static const int SQUANDER_TARGET = 15410;
static const int EXCESS_TCOUNT = 6295;

// ============================================================================
// Arbitrary-precision unsigned integer (for packing 64..400-bit Lean Nat words)
// ============================================================================
struct BigNat {
    vector<uint32_t> d; // little-endian base 2^32

    BigNat() {}
    explicit BigNat(uint64_t v) {
        if (v) {
            d.push_back((uint32_t)(v & 0xFFFFFFFFULL));
            if (v >> 32) d.push_back((uint32_t)(v >> 32));
        }
    }
    void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
    bool isZero() const { return d.empty(); }

    void add_u64(uint64_t v) {
        uint64_t carry = v;
        for (size_t i = 0; carry && i < d.size(); ++i) {
            uint64_t cur = (uint64_t)d[i] + carry;
            d[i] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        while (carry) {
            d.push_back((uint32_t)(carry & 0xFFFFFFFFULL));
            carry >>= 32;
        }
    }

    void shl(int bits) {
        if (d.empty() || bits == 0) return;
        int words = bits / 32;
        int rem = bits % 32;
        if (rem) {
            uint64_t carry = 0;
            for (size_t i = 0; i < d.size(); ++i) {
                uint64_t cur = ((uint64_t)d[i] << rem) | carry;
                d[i] = (uint32_t)(cur & 0xFFFFFFFFULL);
                carry = cur >> 32;
            }
            if (carry) d.push_back((uint32_t)carry);
        }
        if (words) d.insert(d.begin(), words, 0);
    }

    // self = self * 2^bits + val  (requires val < 2^bits)
    void shl_add(int bits, uint64_t val) {
        shl(bits);
        add_u64(val);
    }

    // Divide in-place by divisor (<= 10^9) and return remainder
    uint32_t divmod_u32(uint32_t divisor) {
        uint64_t rem = 0;
        for (int i = (int)d.size() - 1; i >= 0; --i) {
            uint64_t cur = (rem << 32) | d[i];
            d[i] = (uint32_t)(cur / divisor);
            rem = cur % divisor;
        }
        trim();
        return (uint32_t)rem;
    }

    uint64_t divmod_pow2(int bits) {
        assert(bits > 0 && bits <= 60);
        uint64_t mask = (1ULL << bits) - 1;
        uint64_t lo = d.empty() ? 0 : (uint64_t)d[0];
        if (d.size() >= 2) lo |= ((uint64_t)d[1] << 32);
        uint64_t rem = lo & mask;
        // right-shift by bits
        int words = bits / 32;
        int r = bits % 32;
        if (words >= (int)d.size()) {
            d.clear();
            return rem;
        }
        if (words > 0) d.erase(d.begin(), d.begin() + words);
        if (r > 0) {
            for (size_t i = 0; i < d.size(); ++i) {
                uint64_t cur = d[i] >> r;
                if (i + 1 < d.size()) cur |= ((uint64_t)d[i + 1] << (32 - r));
                d[i] = (uint32_t)(cur & 0xFFFFFFFFULL);
            }
        }
        trim();
        return rem;
    }

    string to_dec() const {
        if (d.empty()) return "0";
        BigNat tmp = *this;
        vector<uint32_t> chunks;
        while (!tmp.isZero()) chunks.push_back(tmp.divmod_u32(1000000000U));
        char buf[32];
        string out;
        snprintf(buf, sizeof(buf), "%u", chunks.back());
        out += buf;
        for (int i = (int)chunks.size() - 2; i >= 0; --i) {
            snprintf(buf, sizeof(buf), "%09u", chunks[i]);
            out += buf;
        }
        return out;
    }
};

// ============================================================================
// Graph & exact bit-for-bit Lean KernCertFast semantics
// ============================================================================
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

static inline int maxGon(int p) { return p + 3; }

static inline uint8_t nextElem(const uint8_t* xs, int m, uint8_t base, uint8_t x) {
    for (int i = 0; i < m; ++i)
        if (xs[i] == x) return (i + 1 < m) ? xs[i + 1] : base;
    return base;
}
static inline uint8_t nextVertex(const Graph& g, int f, uint8_t v) {
    return nextElem(g.fv[f], g.fl[f], g.fv[f][0], v);
}
static inline uint8_t nextVertices(const Graph& g, int f, int k, uint8_t v) {
    const uint8_t* xs = g.fv[f];
    int m = g.fl[f];
    for (int i = 0; i < m; ++i)
        if (xs[i] == v) return xs[(i + k) % m];
    for (int i = 0; i < k; ++i) v = nextVertex(g, f, v);
    return v;
}

static inline int betweenBuf(const uint8_t* vs, int m, uint8_t a, uint8_t b, uint8_t* out) {
    int ia = 0;
    while (ia < m && vs[ia] != a) ++ia;
    int cnt = 0;
    for (int j = ia + 1; j < m; ++j) {
        if (vs[j] == b) return cnt;
        out[cnt++] = vs[j];
    }
    for (int j = 0; j < ia; ++j) {
        if (vs[j] == b) return cnt;
        out[cnt++] = vs[j];
    }
    return cnt;
}

static inline int degree(const Graph& g, int v) { return g.atn[v]; }
static inline int except_(const Graph& g, int v) {
    int c = 0;
    for (int i = 0; i < g.atn[v]; ++i) {
        int f = g.at[v][i];
        if (g.fin[f] && g.fl[f] >= 5) ++c;
    }
    return c;
}
static inline bool finalGraph(const Graph& g) {
    for (int f = 0; f < g.nf; ++f) if (!g.fin[f]) return false;
    return true;
}

// Precomputed enumerator cache (identical order to Lean enumerator / enumFast56)
static vector<pair<vector<uint8_t>, int>> ENUM_CACHE[7][MAXLEN + 1];

static vector<vector<uint8_t>> computeEnumerator(int inner, int outer) {
    int k = inner - 2;
    vector<vector<uint8_t>> cur = {{0}};
    for (int step = 0; step < k; ++step) {
        vector<vector<uint8_t>> nxt;
        for (auto& xs : cur) {
            uint8_t last = xs.back();
            for (int v = last; v < outer - 1; ++v) {
                vector<uint8_t> ys = xs;
                ys.push_back((uint8_t)v);
                nxt.push_back(std::move(ys));
            }
        }
        cur = std::move(nxt);
    }
    for (auto& xs : cur) xs.push_back((uint8_t)(outer - 1));
    return cur;
}

static void initEnumCache() {
    for (int inner = 3; inner <= 6; ++inner) {
        for (int outer = 3; outer <= MAXLEN; ++outer) {
            auto raw = computeEnumerator(inner, outer);
            for (auto& is_ : raw) {
                int add = 0;
                for (size_t i = 1; i < is_.size(); ++i)
                    if (is_[i] == is_[i - 1]) ++add;
                ENUM_CACHE[inner][outer].push_back({std::move(is_), add});
            }
        }
    }
}

static inline pair<int, int> splitFaceFast(Graph& g, uint8_t ram1, uint8_t ram2, int ofi,
                                           int nNew) {
    uint8_t vs1[MAXLEN], vs2[MAXLEN];
    int l1 = betweenBuf(g.fv[ofi], g.fl[ofi], ram1, ram2, vs1);
    int l2 = betweenBuf(g.fv[ofi], g.fl[ofi], ram2, ram1, vs2);
    uint8_t f1[MAXLEN], f2[MAXLEN];
    int nf1 = 0, nf2 = 0;
    for (int i = nNew - 1; i >= 0; --i) f1[nf1++] = (uint8_t)(g.n + i);
    f1[nf1++] = ram1;
    for (int i = 0; i < l1; ++i) f1[nf1++] = vs1[i];
    f1[nf1++] = ram2;

    f2[nf2++] = ram2;
    for (int i = 0; i < l2; ++i) f2[nf2++] = vs2[i];
    f2[nf2++] = ram1;
    for (int i = 0; i < nNew; ++i) f2[nf2++] = (uint8_t)(g.n + i);

    int newi = g.nf;
    // Update vs1: replace ofi -> newi
    for (int i = 0; i < l1; ++i) {
        uint8_t v = vs1[i];
        for (int j = 0; j < g.atn[v]; ++j)
            if (g.at[v][j] == ofi) { g.at[v][j] = (uint8_t)newi; break; }
    }
    // ram1: replace ofi -> [ofi, newi] = [f2, f1]
    for (int j = 0; j < g.atn[ram1]; ++j) {
        if (g.at[ram1][j] == ofi) {
            for (int k = g.atn[ram1]; k > j; --k) g.at[ram1][k] = g.at[ram1][k - 1];
            g.at[ram1][j + 1] = (uint8_t)newi;
            g.atn[ram1]++;
            break;
        }
    }
    // ram2: replace ofi -> [newi, ofi] = [f1, f2]
    for (int j = 0; j < g.atn[ram2]; ++j) {
        if (g.at[ram2][j] == ofi) {
            for (int k = g.atn[ram2]; k > j; --k) g.at[ram2][k] = g.at[ram2][k - 1];
            g.at[ram2][j] = (uint8_t)newi;
            g.atn[ram2]++;
            break;
        }
    }
    for (int t = 0; t < nNew; ++t) {
        uint8_t nv = (uint8_t)(g.n + t);
        g.atn[nv] = 2;
        g.at[nv][0] = (uint8_t)newi;
        g.at[nv][1] = (uint8_t)ofi;
        g.h[nv] = (uint8_t)min<int>(g.h[ram1] + t + 1, g.h[ram2] + nNew - t);
    }
    g.fl[ofi] = (uint8_t)nf2;
    memcpy(g.fv[ofi], f2, nf2);
    g.fin[ofi] = 0;
    g.fl[newi] = (uint8_t)nf1;
    memcpy(g.fv[newi], f1, nf1);
    g.fin[newi] = 0;
    g.nf++;
    g.n = (uint8_t)(g.n + nNew);
    return {newi, ofi};
}

static inline void subdivFaceFast(Graph& g, int fidx, const uint8_t* bvs,
                                  const vector<uint8_t>& is_) {
    if (is_.empty()) return;
    uint8_t u = bvs[is_[0]];
    int prevIdx = is_[0];
    int nNew = 0;
    for (size_t t = 1; t < is_.size(); ++t) {
        int k = is_[t];
        if (k == prevIdx) {
            nNew++;
        } else {
            uint8_t w = bvs[k];
            if (nNew == 0 && prevIdx + 1 == k) {
                u = w; prevIdx = k; nNew = 0;
            } else {
                auto fr = splitFaceFast(g, u, w, fidx, nNew);
                fidx = fr.second;
                u = w; prevIdx = k; nNew = 0;
            }
        }
    }
    g.fin[fidx] = 1;
}

// ============================================================================
// Squander tables, B1++, B2++ rows, greedy D=1 & GLPK Farkas dual solver
// ============================================================================
struct Squander {
    static inline int faceW(int n) {
        if (n == 3) return 0;
        if (n == 4) return 2058;
        if (n == 5) return 4819;
        if (n == 6) return 7120;
        return SQUANDER_TARGET;
    }
    static inline int vertW(int p, int q) {
        if (q == 0) {
            if (p == 5) return 395;
            if (p == 4) return 3466;
            if (p == 6) return 6854;
            if (p == 7) return 14493;
            return SQUANDER_TARGET;
        }
        if (q == 1) {
            if (p == 3) return 3106;
            if (p == 4) return 3655;
            if (p == 2) return 7967;
            if (p == 5) return 11354;
            return SQUANDER_TARGET;
        }
        if (q == 2) {
            if (p == 2) return 4116;
            if (p == 1) return 6557;
            if (p == 3) return 8165;
            return SQUANDER_TARGET;
        }
        if (q == 3) {
            if (p == 1) return 6176;
            if (p == 0) return 6177;
            if (p == 2) return 12846;
            return SQUANDER_TARGET;
        }
        if (q == 4 && p == 0) return 9696;
        return SQUANDER_TARGET;
    }
};

static inline int faceSquanderLowerBound(const Graph& g) {
    int s = 0;
    for (int f = 0; f < g.nf; ++f) if (g.fin[f]) s += Squander::faceW(g.fl[f]);
    return s;
}
static inline int maxDegOfFsq(int fsq) {
    if (fsq >= 9115) return 5;
    if (fsq >= 917) return 6;
    return 7;
}

// Exact match to KernCertFast.minBGenFast
static inline int minBTriFast(int t, int d) {
    if (t <= 5 && d <= 5) return 395;
    if (t <= 6 && d <= 6) return 6854;
    if (t <= 7 && d <= 7) return 14493;
    return SQUANDER_TARGET;
}
static inline int minBGenFast(int t, int q, int d) {
    if (q == 0) return minBTriFast(t, d);
    if (q == 1) {
        if (t <= 3 && d <= 4) return 3106;
        if (t <= 4 && d <= 5) return 3655;
        if (t <= 5 && d <= 6) return 11354;
        return SQUANDER_TARGET;
    }
    if (q == 2) {
        if (t <= 2 && d <= 4) return 4116;
        if (t <= 3 && d <= 5) return 8165;
        return SQUANDER_TARGET;
    }
    if (q == 3) {
        if (t <= 1 && d <= 4) return 6176;
        if (t <= 2 && d <= 5) return 12846;
        return SQUANDER_TARGET;
    }
    if (q == 4) {
        if (t == 0 && d <= 4) return 9696;
        return SQUANDER_TARGET;
    }
    return SQUANDER_TARGET;
}

static inline bool isTameFastV2b(const Graph& g) {
    if (g.n < 13 || g.n > 15) return false;
    for (int v = 0; v < g.n; ++v) {
        int deg = g.atn[v];
        if (deg < 3) return false;
        int e = 0, q = 0;
        for (int i = 0; i < deg; ++i) {
            int f = g.at[v][i];
            if (g.fin[f]) {
                if (g.fl[f] == 4) q++;
                else if (g.fl[f] >= 5) e++;
            }
        }
        if (e > 0 && deg == 6 && (q > 0 || e >= 2)) return false;
    }
    return true;
}

static inline bool pruneB1Fast(const Graph& g) {
    if (g.n > 15) return true;
    int fsq = faceSquanderLowerBound(g);
    if (fsq >= SQUANDER_TARGET) return true;
    int maxDegGlobal = maxDegOfFsq(fsq);
    for (int v = 0; v < g.n; ++v) {
        int deg = g.atn[v], t = 0, q = 0, e = 0;
        bool finV = true;
        for (int i = 0; i < deg; ++i) {
            int f = g.at[v][i];
            if (!g.fin[f]) finV = false;
            else if (g.fl[f] == 3) t++;
            else if (g.fl[f] == 4) q++;
            else if (g.fl[f] >= 5) e++;
        }
        int lim = (e == 0) ? maxDegGlobal : min(6, maxDegGlobal);
        if (deg > lim) return true;
        if (e != 0 && deg == 6 && (q != 0 || e >= 2)) return true;
        if (finV && (deg < 3 ||
            (e == 0 && Squander::vertW(t, q) >= SQUANDER_TARGET) ||
            (e != 0 && deg == 6 && !(t == 5 && q == 0 && e == 1))))
            return true;
    }
    return false;
}

struct B2Row { int mode = 0, rhs = 0; };

static inline B2Row b2RowInfoFast(int maxDeg, bool noNewExc, const Graph& g, int v) {
    int deg = g.atn[v], t = 0, q = 0, e = 0;
    bool finV = true;
    for (int i = 0; i < deg; ++i) {
        int f = g.at[v][i];
        if (!g.fin[f]) finV = false;
        else if (g.fl[f] == 3) t++;
        else if (g.fl[f] == 4) q++;
        else if (g.fl[f] >= 5) e++;
    }
    if (finV) {
        if (e == 0) return {1, Squander::vertW(t, q)};
        if (deg == 6 && t == 5 && q == 0 && e == 1) return {2, EXCESS_TCOUNT};
        return {0, 0};
    } else {
        if (e == 0) {
            int mn = (deg > maxDeg) ? SQUANDER_TARGET : minBGenFast(t, q, deg);
            bool canEscape = !noNewExc && (deg <= maxDeg) && (deg <= 5 || (deg == 6 && q == 0));
            int rhs = mn;
            if (canEscape) {
                int esc = (deg == 6 && q == 0) ? 11114 : (2058 * q + 4819);
                if (esc < rhs) rhs = esc;
            }
            return {1, rhs};
        } else {
            if (deg == 6 && q == 0 && e == 1) return {2, EXCESS_TCOUNT};
            return {0, 0};
        }
    }
}

struct FarkasDual {
    bool ok = false;
    uint64_t D = 0;
    vector<pair<int, uint64_t>> duals;
};

static bool verifyFarkasInt(int p, const Graph& g, int extraFace, int extraW,
                            uint64_t D, const vector<pair<int, uint64_t>>& duals) {
    if (D == 0) return false;
    int fsq = faceSquanderLowerBound(g);
    int maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    B2Row rows[MAXV];
    for (int v = 0; v < g.n; ++v) rows[v] = b2RowInfoFast(maxDeg, noNewExc, g, v);
    uint64_t yAll[MAXV] = {0}, yTri[MAXV] = {0};
    __int128 lhs = 0;
    for (auto& pr : duals) {
        int v = pr.first;
        uint64_t y = pr.second;
        if (v < 0 || v >= g.n) return false;
        if (rows[v].mode == 1) { yAll[v] += y; lhs += (__int128)y * rows[v].rhs; }
        else if (rows[v].mode == 2) { yTri[v] += y; lhs += (__int128)y * rows[v].rhs; }
    }
    for (int f = 0; f < g.nf; ++f) {
        uint64_t cf = 0;
        bool isTriOrNf = (!g.fin[f] || g.fl[f] == 3);
        for (int j = 0; j < g.fl[f]; ++j) {
            uint8_t v = g.fv[f][j];
            cf += yAll[v];
            if (isTriOrNf) cf += yTri[v];
        }
        if (cf > D) return false;
        if (g.fin[f]) lhs += (__int128)(D - cf) * Squander::faceW(g.fl[f]);
        else if (f == extraFace && extraW > 0) lhs += (__int128)(D - cf) * extraW;
    }
    return lhs >= (__int128)SQUANDER_TARGET * D;
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static glp_prob* g_lp = nullptr;
static uint64_t g_glpkCalls = 0;

// Fast greedy D=1 integer dual before calling GLPK (catches ~95% of B2 prunes in <1 us!)
static bool tryGreedyD1Dual(int p, const Graph& g, int extraFace, int extraW, FarkasDual& out) {
    int fsq = faceSquanderLowerBound(g);
    int base = fsq + (extraFace >= 0 ? extraW : 0);
    if (base >= SQUANDER_TARGET) {
        out.ok = true; out.D = 1; out.duals.clear();
        return true;
    }
    int maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    int fWeight[MAXF];
    for (int f = 0; f < g.nf; ++f) {
        if (g.fin[f]) fWeight[f] = Squander::faceW(g.fl[f]);
        else if (f == extraFace) fWeight[f] = extraW;
        else fWeight[f] = 0;
    }
    struct Cand { int v, gain, mode; uint64_t fmask; };
    Cand cands[MAXV];
    int nc = 0;
    for (int v = 0; v < g.n; ++v) {
        B2Row br = b2RowInfoFast(maxDeg, noNewExc, g, v);
        if (br.mode == 0 || br.rhs <= 0) continue;
        int sub = 0;
        uint64_t fmask = 0;
        for (int i = 0; i < g.atn[v]; ++i) {
            int f = g.at[v][i];
            if (br.mode == 2 && g.fin[f] && g.fl[f] != 3) continue;
            fmask |= (1ULL << f);
            sub += fWeight[f];
        }
        int gain = br.rhs - sub;
        if (gain > 0) cands[nc++] = {v, gain, br.mode, fmask};
    }
    // Single-vertex quick check
    for (int i = 0; i < nc; ++i) {
        if (base + cands[i].gain >= SQUANDER_TARGET) {
            out.ok = true; out.D = 1;
            out.duals = {{cands[i].v, 1}};
            assert(verifyFarkasInt(p, g, extraFace, extraW, 1, out.duals));
            return true;
        }
    }
    if (nc <= 1) return false;
    sort(cands, cands + nc, [](const Cand& a, const Cand& b) {
        return a.gain != b.gain ? a.gain > b.gain : a.v < b.v;
    });
    uint64_t used = 0;
    int total = base;
    vector<pair<int, uint64_t>> ds;
    for (int i = 0; i < nc; ++i) {
        if ((used & cands[i].fmask) == 0) {
            used |= cands[i].fmask;
            total += cands[i].gain;
            ds.push_back({cands[i].v, 1});
            if (total >= SQUANDER_TARGET) {
                sort(ds.begin(), ds.end());
                out.ok = true; out.D = 1; out.duals = std::move(ds);
                assert(verifyFarkasInt(p, g, extraFace, extraW, 1, out.duals));
                return true;
            }
        }
    }
    return false;
}

static bool extractIntDual(int p, const Graph& g, int extraFace, int extraW,
                           const vector<int>& rowVert, const vector<double>& uvec,
                           FarkasDual& out) {
    static const uint64_t cands[] = {1,2,3,4,5,6,8,10,12,15,20,24,30,60,120,240,360,720,1000,2520,10000};
    int fsq = faceSquanderLowerBound(g);
    int maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    B2Row rows[MAXV];
    for (int v = 0; v < g.n; ++v) rows[v] = b2RowInfoFast(maxDeg, noNewExc, g, v);
    for (uint64_t D0 : cands) {
        for (int mode = 0; mode < 2; ++mode) {
            vector<pair<int, uint64_t>> ds;
            uint64_t yAll[MAXV] = {0}, yTri[MAXV] = {0};
            for (size_t i = 0; i < rowVert.size(); ++i) {
                double val = uvec[i] * (double)D0;
                if (val <= 1e-12) continue;
                uint64_t yi = (mode == 0) ? (uint64_t)llround(val) : (uint64_t)floor(val + 1e-12);
                if (yi == 0) continue;
                int v = rowVert[i];
                ds.push_back({v, yi});
                if (rows[v].mode == 1) yAll[v] += yi;
                else if (rows[v].mode == 2) yTri[v] += yi;
            }
            uint64_t maxC = 0;
            for (int f = 0; f < g.nf; ++f) {
                uint64_t cf = 0;
                bool isTriOrNf = (!g.fin[f] || g.fl[f] == 3);
                for (int j = 0; j < g.fl[f]; ++j) {
                    uint8_t v = g.fv[f][j];
                    cf += yAll[v];
                    if (isTriOrNf) cf += yTri[v];
                }
                if (cf > maxC) maxC = cf;
            }
            vector<uint64_t> tryDs;
            if (maxC <= D0) tryDs.push_back(D0);
            if (maxC > 0 && maxC != D0) tryDs.push_back(maxC);
            for (uint64_t Dtry : tryDs) {
                if (verifyFarkasInt(p, g, extraFace, extraW, Dtry, ds)) {
                    uint64_t g0 = Dtry;
                    for (auto& pr : ds) g0 = gcd_u64(g0, pr.second);
                    if (g0 > 1) {
                        Dtry /= g0;
                        for (auto& pr : ds) pr.second /= g0;
                    }
                    sort(ds.begin(), ds.end());
                    out.ok = true; out.D = Dtry; out.duals = std::move(ds);
                    return true;
                }
            }
        }
    }
    return false;
}

static FarkasDual solveB2Dual(int p, const Graph& g, int extraFace = -1, int extraW = 0) {
    FarkasDual res;
    if (g.n > 15) return res;
    if (tryGreedyD1Dual(p, g, extraFace, extraW, res)) return res;

    g_glpkCalls++;
    if (!g_lp) g_lp = glp_create_prob();
    else glp_erase_prob(g_lp);

    glp_set_obj_dir(g_lp, GLP_MIN);
    glp_add_cols(g_lp, g.nf);
    for (int f = 0; f < g.nf; ++f) {
        double lb = g.fin[f] ? (double)Squander::faceW(g.fl[f])
                             : (f == extraFace ? (double)extraW : 0.0);
        glp_set_col_bnds(g_lp, f + 1, GLP_LO, lb, 0.0);
        glp_set_obj_coef(g_lp, f + 1, 1.0);
    }
    int fsq = faceSquanderLowerBound(g);
    int maxDeg = maxDegOfFsq(fsq);
    bool noNewExc = (p <= 1) || (fsq >= 10591);
    vector<int> ia(1, 0), ja(1, 0), rowVert;
    vector<double> ar(1, 0.0), rowLb;
    int nRows = 0;
    for (int v = 0; v < g.n; ++v) {
        B2Row br = b2RowInfoFast(maxDeg, noNewExc, g, v);
        if (br.mode == 0 || br.rhs <= 0) continue;
        vector<int> incF;
        for (int f = 0; f < g.nf; ++f) {
            bool hasV = false;
            for (int j = 0; j < g.fl[f]; ++j) if (g.fv[f][j] == v) { hasV = true; break; }
            if (!hasV) continue;
            if (br.mode == 2 && g.fin[f] && g.fl[f] != 3) continue;
            incF.push_back(f);
        }
        if (incF.empty()) continue;
        nRows++;
        rowVert.push_back(v);
        rowLb.push_back((double)br.rhs);
        for (int f : incF) { ia.push_back(nRows); ja.push_back(f + 1); ar.push_back(1.0); }
    }
    if (nRows > 0) {
        glp_add_rows(g_lp, nRows);
        for (int r = 1; r <= nRows; ++r) glp_set_row_bnds(g_lp, r, GLP_LO, rowLb[r - 1], 0.0);
        glp_load_matrix(g_lp, (int)ia.size() - 1, ia.data(), ja.data(), ar.data());
    }
    glp_smcp parm; glp_init_smcp(&parm);
    parm.msg_lev = GLP_MSG_OFF; parm.meth = GLP_DUALP; parm.presolve = GLP_OFF;
    int rc = glp_simplex(g_lp, &parm);
    int st = (rc == 0) ? glp_get_status(g_lp) : GLP_UNDEF;
    if (st != GLP_OPT) {
        parm.presolve = GLP_ON;
        rc = glp_simplex(g_lp, &parm);
        st = (rc == 0) ? glp_get_status(g_lp) : GLP_UNDEF;
    }
    if (st == GLP_OPT && glp_get_obj_val(g_lp) >= 15409.99) {
        vector<double> uvec(nRows);
        for (int r = 1; r <= nRows; ++r) uvec[r - 1] = max(0.0, glp_get_row_dual(g_lp, r));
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
// Canonicalizer & PartialIso / Archive witness extractor
// ============================================================================
struct FaceCode { uint8_t flag, len, lab[MAXLEN]; };
struct CanonInfo {
    string code;
    bool mirrored = false;
    vector<int> label;
};

static CanonInfo canonCodeRawInfo(const Graph& g) {
    CanonInfo best;
    if (g.n > 15) return best;
    int16_t dartFace[256], dartPos[256];
    for (int i = 0; i < 256; ++i) { dartFace[i] = -1; dartPos[i] = -1; }
    int ndarts = 0;
    for (int f = 0; f < g.nf; ++f) {
        int m = g.fl[f];
        for (int i = 0; i < m; ++i) {
            int d = (g.fv[f][i] << 4) | g.fv[f][(i + 1) % m];
            if (dartFace[d] >= 0) return best;
            dartFace[d] = (int16_t)f;
            dartPos[d] = (int16_t)i;
            ndarts++;
        }
    }
    bool have = false;
    for (int d0 = 0; d0 < 256; ++d0) {
        if (dartFace[d0] < 0) continue;
        int label[16];
        for (int i = 0; i < 16; ++i) label[i] = -1;
        label[d0 >> 4] = 0;
        label[d0 & 15] = 1;
        int nxt = 2;
        bool vis[256] = {false};
        int q[256], qh = 0, qt = 0;
        vis[d0] = true; q[qt++] = d0;
        int seen = 0;
        while (qh < qt) {
            int d = q[qh++]; seen++;
            int a = d >> 4, b = d & 15, f = dartFace[d], i = dartPos[d], m = g.fl[f];
            int gens[2][2] = {{g.fv[f][(i + 1) % m], g.fv[f][(i + 2) % m]}, {b, a}};
            for (int t = 0; t < 2; ++t) {
                int x = gens[t][0], y = gens[t][1];
                if (label[x] < 0) label[x] = nxt++;
                if (label[y] < 0) label[y] = nxt++;
                int dd = (x << 4) | y;
                if (!vis[dd]) { vis[dd] = true; q[qt++] = dd; }
            }
        }
        if (seen != ndarts) continue;
        FaceCode fc[MAXF];
        for (int f = 0; f < g.nf; ++f) {
            int m = g.fl[f], mn = 99, mnp = 0;
            uint8_t labs[MAXLEN];
            for (int i = 0; i < m; ++i) {
                labs[i] = (uint8_t)label[g.fv[f][i]];
                if (labs[i] < mn) { mn = labs[i]; mnp = i; }
            }
            fc[f].flag = g.fin[f];
            fc[f].len = (uint8_t)m;
            for (int i = 0; i < m; ++i) fc[f].lab[i] = labs[(mnp + i) % m];
        }
        sort(fc, fc + g.nf, [](const FaceCode& x, const FaceCode& y) {
            if (x.flag != y.flag) return x.flag < y.flag;
            for (int i = 0; i < x.len && i < y.len; ++i)
                if (x.lab[i] != y.lab[i]) return x.lab[i] < y.lab[i];
            return x.len < y.len;
        });
        string code;
        code.reserve(2 + g.nf * 6);
        code.push_back((char)g.n);
        code.push_back((char)g.nf);
        for (int f = 0; f < g.nf; ++f) {
            code.push_back((char)fc[f].flag);
            code.push_back((char)fc[f].len);
            for (int i = 0; i < fc[f].len; ++i) code.push_back((char)fc[f].lab[i]);
        }
        if (!have || code < best.code) {
            best.code = std::move(code);
            best.label.assign(label, label + g.n);
            have = true;
        }
    }
    return best;
}

static void mirrorGraph(const Graph& g, Graph& out) {
    out = g;
    for (int f = 0; f < g.nf; ++f) {
        int m = g.fl[f];
        for (int i = 0; i < m; ++i) out.fv[f][i] = g.fv[f][m - 1 - i];
    }
}

static CanonInfo canonInfo(const Graph& g) {
    CanonInfo a = canonCodeRawInfo(g); a.mirrored = false;
    Graph gm; mirrorGraph(g, gm);
    CanonInfo b = canonCodeRawInfo(gm); b.mirrored = true;
    if (b.code.empty()) return a;
    if (a.code.empty()) return b;
    return (a.code <= b.code) ? a : b;
}

// Compute exact witness (perm, faceMap, mirror) for checkPartialIsoWitnessFast(g1, g2)
// (Also works for checkIsoWitnessFast when g1, g2 are final!)
static bool buildIsoWitness(const Graph& g1, const CanonInfo& c1,
                            const Graph& g2, const CanonInfo& c2,
                            vector<int>& perm, vector<pair<int, int>>& faceMap, bool& mirror) {
    if (g1.n != g2.n || g1.nf != g2.nf || c1.code != c2.code || c1.code.empty()) return false;
    vector<int> inv2(g2.n, -1);
    for (int u = 0; u < g2.n; ++u) inv2[c2.label[u]] = u;
    perm.resize(g1.n);
    for (int v = 0; v < g1.n; ++v) perm[v] = inv2[c1.label[v]];
    mirror = (c1.mirrored != c2.mirrored);
    faceMap.clear();
    faceMap.reserve(g1.nf);
    vector<bool> used(g2.nf, false);
    for (int f = 0; f < g1.nf; ++f) {
        int m = g1.fl[f];
        int mf[MAXLEN];
        for (int k = 0; k < m; ++k) mf[k] = perm[g1.fv[f][k]];
        bool found = false;
        for (int j = 0; j < g2.nf && !found; ++j) {
            if (used[j] || g2.fin[j] != g1.fin[f] || g2.fl[j] != m) continue;
            int tg[MAXLEN];
            for (int k = 0; k < m; ++k) tg[k] = mirror ? g2.fv[j][m - 1 - k] : g2.fv[j][k];
            for (int rot = 0; rot < m; ++rot) {
                bool ok = true;
                for (int k = 0; k < m; ++k)
                    if (mf[k] != tg[(rot + k) % m]) { ok = false; break; }
                if (ok) { used[j] = true; faceMap.push_back({j, rot}); found = true; break; }
            }
        }
        if (!found) return false;
    }
    return (int)faceMap.size() == g2.nf;
}

static bool verifyIsoWitness(const Graph& g1, const Graph& g2,
                             const vector<int>& perm, const vector<pair<int, int>>& faceMap,
                             bool mirror) {
    if (g1.n != g2.n || g1.nf != g2.nf) return false;
    if ((int)perm.size() != g1.n || (int)faceMap.size() != g1.nf) return false;
    uint32_t vmask = 0;
    for (int x : perm) {
        if (x < 0 || x >= g1.n || (vmask & (1U << x))) return false;
        vmask |= (1U << x);
    }
    uint64_t fmask = 0;
    for (int f = 0; f < g1.nf; ++f) {
        int j = faceMap[f].first, rot = faceMap[f].second;
        if (j < 0 || j >= g2.nf || (fmask & (1ULL << j))) return false;
        fmask |= (1ULL << j);
        if (g1.fin[f] != g2.fin[j] || g1.fl[f] != g2.fl[j]) return false;
        int m = g1.fl[f];
        for (int k = 0; k < m; ++k) {
            int w = mirror ? g2.fv[j][m - 1 - ((rot + k) % m)] : g2.fv[j][(rot + k) % m];
            if (perm[g1.fv[f][k]] != w) return false;
        }
    }
    return fmask == ((1ULL << g2.nf) - 1);
}

static vector<Graph> loadArchiveML(const string& path) {
    FILE* fp = fopen(path.c_str(), "rb");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s\n", path.c_str()); exit(1); }
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    string buf(sz, '\0');
    size_t nr = fread(&buf[0], 1, sz, fp); (void)nr;
    fclose(fp);
    vector<Graph> res;
    size_t pos = buf.find(":= [");
    if (pos != string::npos) {
        pos = buf.find('[', pos);
    } else {
        pos = buf.find('=');
        pos = buf.find('[', pos);
    }
    pos++;
    int depth = 1, curFaceLen = 0, maxV = -1;
    Graph cur; bool inGraph = false, inFace = false;
    while (pos < buf.size() && depth > 0) {
        char c = buf[pos];
        if (c == '[') {
            depth++;
            if (depth == 2) { memset(&cur, 0, sizeof(cur)); inGraph = true; maxV = -1; }
            else if (depth == 3) { inFace = true; curFaceLen = 0; }
            pos++;
        } else if (c == ']') {
            if (depth == 3 && inFace) { cur.fl[cur.nf] = (uint8_t)curFaceLen; cur.fin[cur.nf] = 1; cur.nf++; inFace = false; }
            else if (depth == 2 && inGraph) { cur.n = (uint8_t)(maxV + 1); res.push_back(cur); inGraph = false; }
            depth--; pos++;
        } else if (c >= '0' && c <= '9') {
            int val = 0;
            while (pos < buf.size() && buf[pos] >= '0' && buf[pos] <= '9') { val = val * 10 + (buf[pos] - '0'); pos++; }
            if (inFace) { cur.fv[cur.nf][curFaceLen++] = (uint8_t)val; if (val > maxV) maxV = val; }
        } else pos++;
    }
    return res;
}

struct ArchiveIndex {
    vector<Graph> graphs;
    vector<CanonInfo> canons;
    unordered_map<string, int> byCode;
    void load(int p, const string& archiveDir = "lean/Kepler/Graphs/ArchiveData") {
        static const char* stems[] = {"Tri", "Quad", "Pent", "Hex"};
        string base = archiveDir.empty() ? "lean/Kepler/Graphs/ArchiveData" : archiveDir;
        string leanPath = base + "/" + stems[p] + ".lean";
        string mlPath = base + "/" + stems[p] + ".ML";
        struct stat st;
        string chosen = (stat(leanPath.c_str(), &st) == 0) ? leanPath : mlPath;
        graphs = loadArchiveML(chosen);
        canons.resize(graphs.size());
        for (size_t i = 0; i < graphs.size(); ++i) {
            canons[i] = canonInfo(graphs[i]);
            byCode[canons[i].code] = (int)i;
        }
    }
    bool findWitness(const Graph& g, int& archIdx, vector<int>& perm,
                     vector<pair<int, int>>& faceMap, bool& mirror) const {
        CanonInfo cg = canonInfo(g);
        auto it = byCode.find(cg.code);
        if (it == byCode.end()) return false;
        archIdx = it->second;
        return buildIsoWitness(g, cg, graphs[archIdx], canons[archIdx], perm, faceMap, mirror);
    }
};

// ============================================================================
// Exact KernCertFast expansion (Opt B + Opt C + Opt D)
// ============================================================================
static Graph makeSeed(int p) {
    Graph g;
    memset(&g, 0, sizeof(g));
    int n = maxGon(p);
    g.n = (uint8_t)n;
    g.nf = 2;
    g.fl[0] = (uint8_t)n;
    for (int i = 0; i < n; ++i) g.fv[0][i] = (uint8_t)i;
    g.fin[0] = 1;
    g.fl[1] = (uint8_t)n;
    for (int i = 0; i < n; ++i) g.fv[1][i] = (uint8_t)(n - 1 - i);
    g.fin[1] = 0;
    for (int v = 0; v < n; ++v) { g.atn[v] = 2; g.at[v][0] = 0; g.at[v][1] = 1; g.h[v] = 0; }
    return g;
}

static inline int findMinimalNonFinal(const Graph& g) {
    int best = -1;
    for (int x = 0; x < g.nf; ++x)
        if (!g.fin[x] && (best < 0 || g.fl[x] < g.fl[best])) best = x;
    return best;
}

static inline uint8_t minimalVertexFast(const Graph& g, int f) {
    uint8_t best = g.fv[f][0];
    for (int i = 1; i < g.fl[f]; ++i) {
        uint8_t u = g.fv[f][i];
        if (g.h[u] < g.h[best]) best = u;
    }
    return best;
}

struct SplitContext {
    int f, m, fsq, maxAdd;
    uint8_t v;
    uint8_t bvs[MAXLEN];
    uint32_t nbrMask[MAXLEN]; // bitmask of neighbors(g, bvs[i])
    int bdDeg[MAXLEN];
    bool bdExc[MAXLEN];
};

static inline void initSplitContext(const Graph& g, SplitContext& ctx) {
    ctx.f = findMinimalNonFinal(g);
    assert(ctx.f >= 0);
    ctx.v = minimalVertexFast(g, ctx.f);
    ctx.m = g.fl[ctx.f];
    ctx.fsq = faceSquanderLowerBound(g);
    ctx.maxAdd = 15 - g.n;
    // buildBvs: rotate f.vertices to start at v
    int iv = 0;
    while (iv < ctx.m && g.fv[ctx.f][iv] != ctx.v) ++iv;
    for (int i = 0; i < ctx.m; ++i) ctx.bvs[i] = g.fv[ctx.f][(iv + i) % ctx.m];
    // buildNbrs & buildBdDegs
    for (int i = 0; i < ctx.m; ++i) {
        uint8_t u = ctx.bvs[i];
        uint32_t mask = 0;
        bool exc = false;
        for (int j = 0; j < g.atn[u]; ++j) {
            int fj = g.at[u][j];
            uint8_t nxt = nextVertex(g, fj, u);
            if (nxt < 32) mask |= (1U << nxt);
            if (g.fin[fj] && g.fl[fj] >= 5) exc = true;
        }
        ctx.nbrMask[i] = mask;
        ctx.bdDeg[i] = g.atn[u];
        ctx.bdExc[i] = exc;
    }
}

static inline bool dupEdgeFast(const SplitContext& ctx, int i, int j) {
    return (i + 2 <= j) && (j + 2 <= i + ctx.m) && ((ctx.nbrMask[i] >> ctx.bvs[j]) & 1U);
}

static inline bool containsDupEdgeFast(const SplitContext& ctx, const vector<uint8_t>& is_) {
    if (is_.size() < 2) return false;
    if (is_[0] < is_[1] && dupEdgeFast(ctx, is_[0], is_[1])) return true;
    for (size_t t = 1; t + 1 < is_.size(); ++t) {
        if (is_[t - 1] < is_[t] && is_[t] < is_[t + 1] && dupEdgeFast(ctx, is_[t], is_[t + 1]))
            return true;
    }
    return false;
}

static inline bool projDegExceedsFast(const SplitContext& ctx, int md, const vector<uint8_t>& is_) {
    if (is_.empty()) return false;
    auto checkAdd = [&](int pos, int add) -> bool {
        int lim = ctx.bdExc[pos] ? min(6, md) : md;
        return ctx.bdDeg[pos] + add > lim;
    };
    int prev = is_[0];
    bool hasGap = false;
    int prevAdd = 0;
    for (size_t t = 1; t < is_.size(); ++t) {
        int cur = is_[t];
        if (cur == prev) {
            hasGap = true;
        } else {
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

struct ChildWithEdge {
    Graph g;
    int polySize;
    int candIdx;
};

static void computeBestMaxPoly(int p, const Graph& g, const SplitContext& ctx,
                               int& maxPoly, bool& hasPD, FarkasDual& pdOut) {
    maxPoly = maxGon(p);
    hasPD = false;
    if (p == 0) return;
    // Try smallest maxPoly in [3 .. maxGon(p)-1]
    for (int tryMax = 3; tryMax < maxGon(p); ++tryMax) {
        int extraW = Squander::faceW(tryMax + 1);
        if (ctx.fsq + extraW >= SQUANDER_TARGET) {
            maxPoly = tryMax;
            hasPD = false;
            return;
        }
        FarkasDual pd = solveB2Dual(p, g, ctx.f, extraW);
        if (pd.ok) {
            maxPoly = tryMax;
            hasPD = true;
            pdOut = std::move(pd);
            return;
        }
    }
}

static void expandSplitFastChildren(int p, const Graph& g, const SplitContext& ctx,
                                    int maxPoly, vector<ChildWithEdge>& out) {
    out.clear();
    if (g.n > 15) return;
    int hi = min(maxPoly, maxGon(p));
    for (int i = 3; i <= hi; ++i) {
        int fsq2 = ctx.fsq + Squander::faceW(i);
        if (fsq2 >= SQUANDER_TARGET) continue;
        int md = maxDegOfFsq(fsq2);
        const auto& cands = ENUM_CACHE[i][ctx.m];
        for (int ci = 0; ci < (int)cands.size(); ++ci) {
            const auto& is_ = cands[ci].first;
            int add = cands[ci].second;
            if (add > ctx.maxAdd) continue;
            if (containsDupEdgeFast(ctx, is_)) continue;
            if (projDegExceedsFast(ctx, md, is_)) continue;
            Graph h = g;
            subdivFaceFast(h, ctx.f, ctx.bvs, is_);
            if (finalGraph(h) && !isTameFastV2b(h)) continue;
            out.push_back({h, i, ci});
        }
    }
}

// Exact C++ mirror of ProdCert.Checker.stepOneEdge + checkRootPath
static bool verifyRootPath(int p, const vector<pair<int, int>>& path, const Graph& target) {
    Graph cur = makeSeed(p);
    for (auto& st : path) {
        int polySize = st.first, candIdx = st.second;
        if (polySize < 3 || polySize > maxGon(p)) return false;
        int f = findMinimalNonFinal(cur);
        if (f < 0) return false;
        SplitContext ctx;
        initSplitContext(cur, ctx);
        const auto& cands = ENUM_CACHE[polySize][ctx.m];
        if (candIdx < 0 || candIdx >= (int)cands.size()) return false;
        const auto& is_ = cands[candIdx].first;
        if (containsDupEdgeFast(ctx, is_)) return false;
        subdivFaceFast(cur, ctx.f, ctx.bvs, is_);
    }
    return graphEq(cur, target);
}

// ============================================================================
// Phase A: Full DFS Iso-DAG Construction
// ============================================================================
struct SplitNode {
    Graph g;
    CanonInfo canon;
    int parentId = -1;
    pair<int, int> parentEdge = {0, 0};
    int maxPoly = 3;
    bool hasPolyDual = false;
    FarkasDual polyDual;
    vector<int> treeChildren;  // SplitNode IDs of tree-edge split children
    vector<int> mergeTargets;  // SplitNode IDs merged into directly from this node's children
    int mergeInDeg = 0;
    int postOrder = -1;
    int treeWeight = 0;
};

struct GlobalDag {
    int p;
    ArchiveIndex arch;
    vector<SplitNode> splits;
    unordered_map<string, int> doneSplitByCode;
    vector<int> postOrderList;
    uint64_t statTotal = 0, statSplits = 0, statB1 = 0, statB2 = 0, statFinals = 0, statMerges = 0, statPolyDual = 0;
    unordered_set<int> hitArch;

    int dfs(const Graph& g, int parentSplit, pair<int, int> edge) {
        statTotal++;
        if (finalGraph(g)) {
            int aidx = -1; vector<int> perm; vector<pair<int, int>> fm; bool mir = false;
            if (arch.findWitness(g, aidx, perm, fm, mir)) {
                statFinals++;
                hitArch.insert(aidx);
                return -1;
            }
            FarkasDual fd = solveB2Dual(p, g);
            if (!fd.ok) {
                fprintf(stderr, "FATAL: final non-archive graph not killed by B2!\n");
                exit(1);
            }
            statB2++;
            return -1;
        }
        if (pruneB1Fast(g)) { statB1++; return -1; }
        {
            FarkasDual fd = solveB2Dual(p, g);
            if (fd.ok) { statB2++; return -1; }
        }
        // Check Iso-DAG cache (only completed SPLIT nodes!)
        CanonInfo ci = canonInfo(g);
        auto it = doneSplitByCode.find(ci.code);
        if (it != doneSplitByCode.end()) {
            statMerges++;
            int tid = it->second;
            splits[tid].mergeInDeg++;
            if (parentSplit >= 0) splits[parentSplit].mergeTargets.push_back(tid);
            return -2; // merged
        }

        int myId = (int)splits.size();
        splits.emplace_back();
        splits[myId].g = g;
        splits[myId].canon = std::move(ci);
        splits[myId].parentId = parentSplit;
        splits[myId].parentEdge = edge;
        statSplits++;
        if (parentSplit >= 0) splits[parentSplit].treeChildren.push_back(myId);

        SplitContext ctx;
        initSplitContext(g, ctx);
        computeBestMaxPoly(p, g, ctx, splits[myId].maxPoly, splits[myId].hasPolyDual, splits[myId].polyDual);
        if (splits[myId].hasPolyDual) statPolyDual++;

        vector<ChildWithEdge> ch;
        expandSplitFastChildren(p, g, ctx, splits[myId].maxPoly, ch);
        for (int i = (int)ch.size() - 1; i >= 0; --i) {
            dfs(ch[i].g, myId, {ch[i].polySize, ch[i].candIdx});
        }

        splits[myId].postOrder = (int)postOrderList.size();
        postOrderList.push_back(myId);
        doneSplitByCode[splits[myId].canon.code] = myId;
        return myId;
    }

    vector<pair<int, int>> getRootPath(int splitId) const {
        vector<pair<int, int>> path;
        int cur = splitId;
        while (cur > 0) {
            path.push_back(splits[cur].parentEdge);
            cur = splits[cur].parentId;
        }
        reverse(path.begin(), path.end());
        return path;
    }
};

// ============================================================================
// Phase B & C: Two-Phase Topological Partitioning + Per-Shard Step Packing
// ============================================================================
struct ProdStep {
    enum Kind { B1, B2, Final, IsoMerge, Split, SplitCache, Commit } kind;
    int maxPoly = 99;
    bool hasPolyDual = false;
    uint64_t D = 1;
    vector<pair<int, uint64_t>> duals;
    int idx = 0; // archIdx or targetSlot or cacheSlot
    vector<int> perm;
    vector<pair<int, int>> faceMap;
    bool mirror = false;
    int localNodeId = -1; // internal tracking for live-range slot recycling
};

// Pack a Graph into PackedGraph (heightsW, faceWs, atWs) — exact mirror of KernCertCompact
struct PackedGraph {
    uint64_t heightsW = 0;
    vector<uint64_t> faceWs;
    vector<uint64_t> atWs;
};

static PackedGraph packGraph(const Graph& g) {
    PackedGraph pg;
    assert(g.n <= 15);
    uint64_t hw = 0;
    for (int v = g.n - 1; v >= 0; --v) {
        assert(g.h[v] < 15);
        hw = (hw << 4) | (uint64_t)(g.h[v] + 1);
    }
    pg.heightsW = hw;
    pg.faceWs.resize(g.nf);
    for (int f = 0; f < g.nf; ++f) {
        assert(g.fl[f] <= 15);
        uint64_t fw = 0;
        for (int i = g.fl[f] - 1; i >= 0; --i) {
            assert(g.fv[f][i] < 15);
            fw = (fw << 4) | (uint64_t)(g.fv[f][i] + 1);
        }
        fw = (fw << 1) | (uint64_t)(g.fin[f] ? 1 : 0);
        pg.faceWs[f] = fw;
    }
    pg.atWs.resize(g.n);
    for (int v = 0; v < g.n; ++v) {
        assert(g.atn[v] <= 10);
        uint64_t aw = 0;
        for (int i = g.atn[v] - 1; i >= 0; --i) {
            assert(g.at[v][i] < 63);
            aw = (aw << 6) | (uint64_t)(g.at[v][i] + 1);
        }
        pg.atWs[v] = aw;
    }
    return pg;
}

static Graph unpackGraphCheck(const PackedGraph& pg) {
    Graph g;
    memset(&g, 0, sizeof(g));
    uint64_t hw = pg.heightsW;
    int n = 0;
    while (hw > 0) {
        g.h[n++] = (uint8_t)((hw & 15) - 1);
        hw >>= 4;
    }
    g.n = (uint8_t)n;
    g.nf = (uint8_t)pg.faceWs.size();
    for (int f = 0; f < g.nf; ++f) {
        uint64_t fw = pg.faceWs[f];
        g.fin[f] = (uint8_t)(fw & 1);
        fw >>= 1;
        int len = 0;
        while (fw > 0) {
            g.fv[f][len++] = (uint8_t)((fw & 15) - 1);
            fw >>= 4;
        }
        g.fl[f] = (uint8_t)len;
    }
    for (int v = 0; v < g.n; ++v) {
        uint64_t aw = pg.atWs[v];
        int deg = 0;
        while (aw > 0) {
            g.at[v][deg++] = (uint8_t)((aw & 63) - 1);
            aw >>= 6;
        }
        g.atn[v] = (uint8_t)deg;
    }
    return g;
}

// Pack duals / perm / faceMap matching ProdCert/Checker.lean decodeIsoWord!
static BigNat packSmallDuals(const vector<pair<int, uint64_t>>& duals) {
    BigNat bn;
    for (int i = (int)duals.size() - 1; i >= 0; --i) {
        assert(duals[i].first < 16 && duals[i].second < 16 && duals[i].second > 0);
        uint64_t pair = (uint64_t)duals[i].first + 16ULL * duals[i].second;
        bn.shl_add(8, pair);
    }
    return bn;
}

static BigNat packLargeDuals(const vector<pair<int, uint64_t>>& duals) {
    BigNat bn;
    for (int i = (int)duals.size() - 1; i >= 0; --i) {
        assert(duals[i].first < 16 && duals[i].second < (1ULL << 32) && duals[i].second > 0);
        uint64_t pair = (uint64_t)duals[i].first + 16ULL * duals[i].second;
        bn.shl_add(36, pair);
    }
    return bn;
}

static bool isMaskDual(uint64_t D, const vector<pair<int, uint64_t>>& duals, uint64_t& maskOut) {
    if (D != 1) return false;
    uint64_t m = 0;
    for (auto& pr : duals) {
        if (pr.second != 1 || pr.first >= 16) return false;
        if (m & (1ULL << pr.first)) return false;
        m |= (1ULL << pr.first);
    }
    maskOut = m;
    return true;
}

static bool isSmallDual(uint64_t D, const vector<pair<int, uint64_t>>& duals) {
    if (D >= 16) return false;
    for (auto& pr : duals)
        if (pr.first >= 16 || pr.second == 0 || pr.second >= 16) return false;
    return true;
}

static BigNat packPermAndFaceMap(const vector<int>& perm, const vector<pair<int, int>>& fm) {
    BigNat bn;
    for (int i = (int)fm.size() - 1; i >= 0; --i) {
        int idx = fm[i].first, rot = fm[i].second;
        assert(idx >= 0 && idx < 63 && rot >= 0 && rot < 16);
        uint64_t pair = (uint64_t)(idx + 1) + 64ULL * (uint64_t)rot;
        bn.shl_add(10, pair);
    }
    uint64_t pw = 0;
    assert(perm.size() <= 15);
    for (int i = (int)perm.size() - 1; i >= 0; --i) {
        assert(perm[i] >= 0 && perm[i] < 15);
        pw = (pw << 4) | (uint64_t)(perm[i] + 1);
    }
    bn.shl_add(60, pw);
    return bn;
}

static vector<BigNat> packProdSteps(const vector<ProdStep>& steps) {
    vector<BigNat> words;
    vector<int> simpleBatch;

    auto flushSimple = [&]() {
        if (simpleBatch.empty()) return;
        // Pack up to 19 3-bit ops per 60-bit fixnum (tag = 0)
        for (size_t off = 0; off < simpleBatch.size(); off += 19) {
            size_t cnt = min<size_t>(19, simpleBatch.size() - off);
            uint64_t body = 0;
            for (int i = (int)cnt - 1; i >= 0; --i) {
                body = (body << 3) | (uint64_t)simpleBatch[off + i];
            }
            words.push_back(BigNat((body << 3) | 0ULL));
        }
        simpleBatch.clear();
    };

    for (const auto& s : steps) {
        if (s.kind == ProdStep::B1) {
            simpleBatch.push_back(2);
            continue;
        }
        if (s.kind == ProdStep::Commit) {
            simpleBatch.push_back(4);
            continue;
        }
        if (s.kind == ProdStep::Split && !s.hasPolyDual) {
            if (s.maxPoly >= 6) { simpleBatch.push_back(1); continue; }
            if (s.maxPoly == 3) { simpleBatch.push_back(5); continue; }
            if (s.maxPoly == 4) { simpleBatch.push_back(6); continue; }
            if (s.maxPoly == 5) { simpleBatch.push_back(7); continue; }
        }
        flushSimple();

        if (s.kind == ProdStep::B2) {
            uint64_t mask = 0;
            if (isMaskDual(s.D, s.duals, mask)) {
                words.push_back(BigNat((mask << 3) | 1ULL));
            } else if (isSmallDual(s.D, s.duals)) {
                BigNat bn = packSmallDuals(s.duals);
                bn.shl_add(4, s.D);
                bn.shl_add(3, 2ULL);
                words.push_back(std::move(bn));
            } else {
                BigNat bn = packLargeDuals(s.duals);
                bn.shl_add(32, s.D);
                bn.shl_add(2, 0ULL); // sub = 0
                bn.shl_add(3, 7ULL); // tag = 7
                words.push_back(std::move(bn));
            }
        } else if (s.kind == ProdStep::Split) {
            if (!s.hasPolyDual) {
                // tag = 7, sub = 2
                uint64_t w = (uint64_t)s.maxPoly;
                w = (w << 2) | 2ULL;
                w = (w << 3) | 7ULL;
                words.push_back(BigNat(w));
            } else {
                uint64_t mask = 0;
                assert(s.maxPoly < 8);
                if (isMaskDual(s.D, s.duals, mask)) {
                    uint64_t body = (mask << 4) | (0ULL << 3) | (uint64_t)s.maxPoly;
                    words.push_back(BigNat((body << 3) | 3ULL));
                } else if (isSmallDual(s.D, s.duals)) {
                    BigNat bn = packSmallDuals(s.duals);
                    bn.shl_add(4, s.D);
                    bn.shl_add(1, 1ULL); // kind = 1
                    bn.shl_add(3, (uint64_t)s.maxPoly);
                    bn.shl_add(3, 3ULL);
                    words.push_back(std::move(bn));
                } else {
                    BigNat bn = packLargeDuals(s.duals);
                    bn.shl_add(32, s.D);
                    bn.shl_add(3, (uint64_t)s.maxPoly);
                    bn.shl_add(2, 1ULL); // sub = 1
                    bn.shl_add(3, 7ULL);
                    words.push_back(std::move(bn));
                }
            }
        } else if (s.kind == ProdStep::SplitCache) {
            uint64_t mpEnc = (s.maxPoly >= 7) ? 7ULL : (uint64_t)s.maxPoly;
            uint64_t slot = (uint64_t)s.idx;
            if (!s.hasPolyDual) {
                BigNat bn(slot);
                bn.shl_add(2, 0ULL); // kind = 0
                bn.shl_add(3, mpEnc);
                bn.shl_add(3, 4ULL);
                words.push_back(std::move(bn));
            } else {
                assert(slot < 65536);
                uint64_t mask = 0;
                if (isMaskDual(s.D, s.duals, mask)) {
                    BigNat bn(mask);
                    bn.shl_add(16, slot);
                    bn.shl_add(2, 1ULL); // kind = 1
                    bn.shl_add(3, mpEnc);
                    bn.shl_add(3, 4ULL);
                    words.push_back(std::move(bn));
                } else if (isSmallDual(s.D, s.duals)) {
                    BigNat bn = packSmallDuals(s.duals);
                    bn.shl_add(4, s.D);
                    bn.shl_add(16, slot);
                    bn.shl_add(2, 2ULL); // kind = 2
                    bn.shl_add(3, mpEnc);
                    bn.shl_add(3, 4ULL);
                    words.push_back(std::move(bn));
                } else {
                    BigNat bn = packLargeDuals(s.duals);
                    bn.shl_add(32, s.D);
                    bn.shl_add(16, slot);
                    bn.shl_add(2, 3ULL); // kind = 3
                    bn.shl_add(3, mpEnc);
                    bn.shl_add(3, 4ULL);
                    words.push_back(std::move(bn));
                }
            }
        } else if (s.kind == ProdStep::IsoMerge) {
            assert(s.idx >= 0 && s.idx < 65536);
            BigNat bn = packPermAndFaceMap(s.perm, s.faceMap);
            bn.shl_add(16, (uint64_t)s.idx);
            bn.shl_add(1, s.mirror ? 1ULL : 0ULL);
            bn.shl_add(3, 5ULL);
            words.push_back(std::move(bn));
        } else if (s.kind == ProdStep::Final) {
            assert(s.idx >= 0 && s.idx < 32768);
            BigNat bn = packPermAndFaceMap(s.perm, s.faceMap);
            bn.shl_add(15, (uint64_t)s.idx);
            bn.shl_add(1, s.mirror ? 1ULL : 0ULL);
            bn.shl_add(3, 6ULL);
            words.push_back(std::move(bn));
        }
    }
    flushSimple();
    return words;
}

// ============================================================================
// Exact C++ round-trip verifier of packed words (mirrors checkPackedIsoDag!)
// ============================================================================
static vector<pair<int, uint64_t>> decMaskDuals(uint64_t mask) {
    vector<pair<int, uint64_t>> ds;
    for (int v = 0; v < 20 && mask > 0; ++v) {
        if (mask & 1ULL) ds.push_back({v, 1});
        mask >>= 1;
    }
    return ds;
}
static vector<pair<int, uint64_t>> decSmallDuals(BigNat bn) {
    vector<pair<int, uint64_t>> ds;
    for (int i = 0; i < 20 && !bn.isZero(); ++i) {
        uint64_t pair = bn.divmod_pow2(8);
        ds.push_back({(int)(pair & 15), pair >> 4});
    }
    return ds;
}
static vector<pair<int, uint64_t>> decLargeDuals(BigNat bn) {
    vector<pair<int, uint64_t>> ds;
    for (int i = 0; i < 20 && !bn.isZero(); ++i) {
        uint64_t pair = bn.divmod_pow2(36);
        ds.push_back({(int)(pair & 15), pair >> 4});
    }
    return ds;
}
static void decPermAndFM(BigNat bn, vector<int>& perm, vector<pair<int, int>>& fm) {
    uint64_t pw = bn.divmod_pow2(60);
    perm.clear();
    for (int i = 0; i < 15; ++i) {
        uint64_t d = pw & 15;
        if (d == 0) break;
        perm.push_back((int)(d - 1));
        pw >>= 4;
    }
    fm.clear();
    for (int i = 0; i < 35; ++i) {
        uint64_t pair = bn.divmod_pow2(10);
        if (pair == 0) break;
        fm.push_back({(int)((pair & 63) - 1), (int)(pair >> 6)});
    }
}

static bool selfVerifyPackedShard(int p, const ArchiveIndex& arch,
                                  const vector<pair<int, Graph>>& seedEntries,
                                  const Graph& rootG, const vector<BigNat>& words) {
    struct Frame { bool isCommit; int slot; Graph g; };
    vector<Frame> st;
    st.push_back({false, 0, rootG});
    unordered_map<int, Graph> tbl;
    for (auto& e : seedEntries) tbl[e.first] = e.second;

    auto execStep = [&](const ProdStep& s) -> bool {
        if (st.empty()) return false;
        Frame top = st.back(); st.pop_back();
        if (s.kind == ProdStep::Commit) {
            if (!top.isCommit) return false;
            tbl[top.slot] = top.g;
            return true;
        }
        if (top.isCommit) return false;
        const Graph& g = top.g;
        if (s.kind == ProdStep::B1) return pruneB1Fast(g);
        if (s.kind == ProdStep::B2) return verifyFarkasInt(p, g, -1, 0, s.D, s.duals);
        if (s.kind == ProdStep::Final) {
            if (!finalGraph(g) || s.idx < 0 || s.idx >= (int)arch.graphs.size()) return false;
            return verifyIsoWitness(g, arch.graphs[s.idx], s.perm, s.faceMap, s.mirror);
        }
        if (s.kind == ProdStep::IsoMerge) {
            auto it = tbl.find(s.idx);
            if (it == tbl.end()) return false;
            return verifyIsoWitness(g, it->second, s.perm, s.faceMap, s.mirror);
        }
        if (s.kind == ProdStep::Split || s.kind == ProdStep::SplitCache) {
            if (finalGraph(g)) return false;
            SplitContext ctx;
            initSplitContext(g, ctx);
            if (s.maxPoly < maxGon(p)) {
                if (s.maxPoly < 2) return false;
                int extraW = Squander::faceW(s.maxPoly + 1);
                if (ctx.fsq + extraW < SQUANDER_TARGET) {
                    if (!s.hasPolyDual) return false;
                    if (!verifyFarkasInt(p, g, ctx.f, extraW, s.D, s.duals)) return false;
                }
            }
            vector<ChildWithEdge> ch;
            expandSplitFastChildren(p, g, ctx, s.maxPoly, ch);
            if (s.kind == ProdStep::SplitCache) st.push_back({true, s.idx, g});
            // pushTodos pushes ch[0], ch[1], ..., ch[k-1] onto stack so ch[k-1] is on TOP (LIFO!)
            for (int i = 0; i < (int)ch.size(); ++i) st.push_back({false, 0, ch[i].g});
            return true;
        }
        return false;
    };

    for (BigNat bn : words) {
        uint64_t tag = bn.divmod_pow2(3);
        if (tag == 0) {
            for (int i = 0; i < 20; ++i) {
                uint64_t op = bn.divmod_pow2(3);
                if (op == 0) break;
                ProdStep s;
                if (op == 1) { s.kind = ProdStep::Split; s.maxPoly = 99; }
                else if (op == 2) { s.kind = ProdStep::B1; }
                else if (op == 4) { s.kind = ProdStep::Commit; }
                else if (op == 5) { s.kind = ProdStep::Split; s.maxPoly = 3; }
                else if (op == 6) { s.kind = ProdStep::Split; s.maxPoly = 4; }
                else if (op == 7) { s.kind = ProdStep::Split; s.maxPoly = 5; }
                else return false;
                if (!execStep(s)) return false;
            }
        } else if (tag == 1) {
            ProdStep s; s.kind = ProdStep::B2; s.D = 1;
            s.duals = decMaskDuals(bn.divmod_pow2(20));
            if (!execStep(s)) return false;
        } else if (tag == 2) {
            ProdStep s; s.kind = ProdStep::B2;
            s.D = bn.divmod_pow2(4);
            s.duals = decSmallDuals(bn);
            if (!execStep(s)) return false;
        } else if (tag == 3) {
            ProdStep s; s.kind = ProdStep::Split; s.hasPolyDual = true;
            s.maxPoly = (int)bn.divmod_pow2(3);
            uint64_t kind = bn.divmod_pow2(1);
            if (kind == 0) { s.D = 1; s.duals = decMaskDuals(bn.divmod_pow2(20)); }
            else { s.D = bn.divmod_pow2(4); s.duals = decSmallDuals(bn); }
            if (!execStep(s)) return false;
        } else if (tag == 4) {
            ProdStep s; s.kind = ProdStep::SplitCache;
            int mp0 = (int)bn.divmod_pow2(3);
            s.maxPoly = (mp0 == 7) ? 99 : mp0;
            uint64_t kind = bn.divmod_pow2(2);
            if (kind == 0) {
                s.idx = (int)bn.divmod_pow2(32);
            } else {
                s.idx = (int)bn.divmod_pow2(16);
                s.hasPolyDual = true;
                if (kind == 1) { s.D = 1; s.duals = decMaskDuals(bn.divmod_pow2(20)); }
                else if (kind == 2) { s.D = bn.divmod_pow2(4); s.duals = decSmallDuals(bn); }
                else { s.D = bn.divmod_pow2(32); s.duals = decLargeDuals(bn); }
            }
            if (!execStep(s)) return false;
        } else if (tag == 5) {
            ProdStep s; s.kind = ProdStep::IsoMerge;
            s.mirror = (bn.divmod_pow2(1) == 1);
            s.idx = (int)bn.divmod_pow2(16);
            decPermAndFM(bn, s.perm, s.faceMap);
            if (!execStep(s)) return false;
        } else if (tag == 6) {
            ProdStep s; s.kind = ProdStep::Final;
            s.mirror = (bn.divmod_pow2(1) == 1);
            s.idx = (int)bn.divmod_pow2(15);
            decPermAndFM(bn, s.perm, s.faceMap);
            if (!execStep(s)) return false;
        } else {
            uint64_t sub = bn.divmod_pow2(2);
            if (sub == 0) {
                ProdStep s; s.kind = ProdStep::B2;
                s.D = bn.divmod_pow2(32); s.duals = decLargeDuals(bn);
                if (!execStep(s)) return false;
            } else if (sub == 1) {
                ProdStep s; s.kind = ProdStep::Split; s.hasPolyDual = true;
                s.maxPoly = (int)bn.divmod_pow2(3);
                s.D = bn.divmod_pow2(32); s.duals = decLargeDuals(bn);
                if (!execStep(s)) return false;
            } else if (sub == 2) {
                ProdStep s; s.kind = ProdStep::Split;
                s.maxPoly = (int)bn.divmod_pow2(3);
                if (!execStep(s)) return false;
            }
        }
    }
    return st.empty();
}

// ============================================================================
// Build local shard certificate for one promoted root (with live-range slot recycling!)
// ============================================================================
struct RootCertData {
    int rootIdx = 0;         // index in promotedRoots[]
    int splitId = 0;         // index in dag.splits[]
    int wave = 1;
    vector<int> extDeps;     // indices in promotedRoots[] actually merged into
    vector<BigNat> words;
    int nSplits = 0, nMergesExt = 0, nMergesLocal = 0, nB1 = 0, nB2 = 0, nFinals = 0, nPolyDual = 0;
    int maxLiveSlots = 0;
};

static RootCertData buildRootCert(const GlobalDag& dag,
                                  const vector<int>& promotedRoots,
                                  const unordered_map<string, int>& promotedByCode,
                                  int myRootIdx) {
    int mySplitId = promotedRoots[myRootIdx];
    int myPO = dag.splits[mySplitId].postOrder;

    struct LocalNode {
        Graph g;
        CanonInfo canon;
        int mergeCount = 0;
        int splitStepIdx = -1;
        int commitStepIdx = -1;
        int lastConsumerIdx = -1;
    };

    vector<LocalNode> localNodes;
    unordered_map<string, int> localDoneByCode;
    vector<ProdStep> rawSteps;
    unordered_map<int, int> extRootToSlot; // extRootIdx -> local seed slot
    vector<int> extDeps;

    RootCertData res;
    res.rootIdx = myRootIdx;
    res.splitId = mySplitId;

    auto getExtSlot = [&](int extRootIdx) -> int {
        auto it = extRootToSlot.find(extRootIdx);
        if (it != extRootToSlot.end()) return it->second;
        int s = (int)extDeps.size();
        extDeps.push_back(extRootIdx);
        extRootToSlot[extRootIdx] = s;
        return s;
    };

    // Local DFS starting from dag.splits[mySplitId].g
    function<void(const Graph&, bool)> dfsLocal = [&](const Graph& g, bool isSelfRoot) {
        if (finalGraph(g)) {
            int aidx = -1; vector<int> perm; vector<pair<int, int>> fm; bool mir = false;
            if (dag.arch.findWitness(g, aidx, perm, fm, mir)) {
                ProdStep s; s.kind = ProdStep::Final; s.idx = aidx;
                s.perm = std::move(perm); s.faceMap = std::move(fm); s.mirror = mir;
                rawSteps.push_back(std::move(s));
                res.nFinals++;
                return;
            }
            FarkasDual fd = solveB2Dual(dag.p, g);
            assert(fd.ok);
            ProdStep s; s.kind = ProdStep::B2; s.D = fd.D; s.duals = std::move(fd.duals);
            rawSteps.push_back(std::move(s));
            res.nB2++;
            return;
        }
        if (pruneB1Fast(g)) {
            ProdStep s; s.kind = ProdStep::B1;
            rawSteps.push_back(std::move(s));
            res.nB1++;
            return;
        }
        {
            FarkasDual fd = solveB2Dual(dag.p, g);
            if (fd.ok) {
                ProdStep s; s.kind = ProdStep::B2; s.D = fd.D; s.duals = std::move(fd.duals);
                rawSteps.push_back(std::move(s));
                res.nB2++;
                return;
            }
        }

        CanonInfo ci = canonInfo(g);
        // 1. Check external promoted roots with strictly smaller postOrder!
        if (!isSelfRoot) {
            auto itExt = promotedByCode.find(ci.code);
            if (itExt != promotedByCode.end()) {
                int extRIdx = itExt->second;
                int extSplitId = promotedRoots[extRIdx];
                if (dag.splits[extSplitId].postOrder < myPO) {
                    int slot = getExtSlot(extRIdx);
                    ProdStep s; s.kind = ProdStep::IsoMerge; s.idx = slot;
                    bool ok = buildIsoWitness(g, ci, dag.splits[extSplitId].g, dag.splits[extSplitId].canon,
                                              s.perm, s.faceMap, s.mirror);
                    assert(ok);
                    rawSteps.push_back(std::move(s));
                    res.nMergesExt++;
                    return;
                }
            }
            // 2. Check local completed nodes!
            auto itLoc = localDoneByCode.find(ci.code);
            if (itLoc != localDoneByCode.end()) {
                int locId = itLoc->second;
                localNodes[locId].mergeCount++;
                ProdStep s; s.kind = ProdStep::IsoMerge;
                s.idx = -1; // assigned in pass 2
                s.localNodeId = locId;
                bool ok = buildIsoWitness(g, ci, localNodes[locId].g, localNodes[locId].canon,
                                          s.perm, s.faceMap, s.mirror);
                assert(ok);
                localNodes[locId].lastConsumerIdx = (int)rawSteps.size();
                rawSteps.push_back(std::move(s));
                res.nMergesLocal++;
                return;
            }
        }

        // 3. Expand locally!
        int locId = (int)localNodes.size();
        localNodes.push_back({g, std::move(ci), 0, -1, -1, -1});

        SplitContext ctx;
        initSplitContext(g, ctx);
        int maxPoly = maxGon(dag.p);
        bool hasPD = false;
        FarkasDual pd;
        // Reuse precomputed maxPoly/polyDual from GlobalDag if exact same graph!
        auto itG = dag.doneSplitByCode.find(localNodes[locId].canon.code);
        if (itG != dag.doneSplitByCode.end() && graphEq(dag.splits[itG->second].g, g)) {
            maxPoly = dag.splits[itG->second].maxPoly;
            hasPD = dag.splits[itG->second].hasPolyDual;
            pd = dag.splits[itG->second].polyDual;
        } else {
            computeBestMaxPoly(dag.p, g, ctx, maxPoly, hasPD, pd);
        }
        if (hasPD) res.nPolyDual++;

        ProdStep sp;
        sp.kind = ProdStep::Split; // upgraded to SplitCache if mergeCount > 0
        sp.maxPoly = maxPoly;
        sp.hasPolyDual = hasPD;
        if (hasPD) { sp.D = pd.D; sp.duals = pd.duals; }
        sp.localNodeId = locId;
        localNodes[locId].splitStepIdx = (int)rawSteps.size();
        rawSteps.push_back(std::move(sp));
        res.nSplits++;

        vector<ChildWithEdge> ch;
        expandSplitFastChildren(dag.p, g, ctx, maxPoly, ch);
        for (int i = (int)ch.size() - 1; i >= 0; --i) dfsLocal(ch[i].g, false);

        // Placeholder commit step (filtered out if mergeCount == 0!)
        ProdStep cm; cm.kind = ProdStep::Commit; cm.localNodeId = locId;
        localNodes[locId].commitStepIdx = (int)rawSteps.size();
        rawSteps.push_back(std::move(cm));
        localDoneByCode[localNodes[locId].canon.code] = locId;
    };

    dfsLocal(dag.splits[mySplitId].g, true);

    // Pass 2: filter unused commits & assign recycled live-range slots >= extDeps.size()!
    int baseSlot = (int)extDeps.size();
    priority_queue<int, vector<int>, greater<int>> freeSlots;
    int nextFreshSlot = baseSlot;
    vector<int> assignedSlot(localNodes.size(), -1);
    vector<ProdStep> finalSteps;
    finalSteps.reserve(rawSteps.size());

    for (int i = 0; i < (int)rawSteps.size(); ++i) {
        ProdStep& s = rawSteps[i];
        if (s.kind == ProdStep::Split) {
            int locId = s.localNodeId;
            if (localNodes[locId].mergeCount > 0) {
                // Allocate slot NOW (when splitCache pushes commit frame, or wait:
                // slot is only written at commit, read until lastConsumerIdx!
                // Wait: what if another inner node allocates a slot before our commit?
                // Assigning at SplitCache and freeing at lastConsumerIdx guarantees ZERO conflicts!)
                int slot;
                if (!freeSlots.empty()) { slot = freeSlots.top(); freeSlots.pop(); }
                else { slot = nextFreshSlot++; }
                assignedSlot[locId] = slot;
                s.kind = ProdStep::SplitCache;
                s.idx = slot;
            }
            finalSteps.push_back(std::move(s));
        } else if (s.kind == ProdStep::Commit) {
            int locId = s.localNodeId;
            if (localNodes[locId].mergeCount > 0) {
                finalSteps.push_back(std::move(s));
            }
        } else if (s.kind == ProdStep::IsoMerge && s.localNodeId >= 0) {
            int locId = s.localNodeId;
            int slot = assignedSlot[locId];
            assert(slot >= baseSlot);
            s.idx = slot;
            finalSteps.push_back(std::move(s));
            if (i == localNodes[locId].lastConsumerIdx) {
                freeSlots.push(slot);
            }
        } else {
            finalSteps.push_back(std::move(s));
        }
    }

    res.extDeps = std::move(extDeps);
    res.maxLiveSlots = nextFreshSlot;
    res.words = packProdSteps(finalSteps);

    // Self-verify packed words in exact C++ checker!
    vector<pair<int, Graph>> seedEntries;
    for (int k = 0; k < (int)res.extDeps.size(); ++k) {
        Graph rg = dag.splits[promotedRoots[res.extDeps[k]]].g;
        // Also verify PackedGraph round-trip!
        Graph rt = unpackGraphCheck(packGraph(rg));
        assert(graphEq(rg, rt));
        seedEntries.push_back({k, rg});
    }
    Graph rootG = dag.splits[mySplitId].g;
    if (mySplitId != 0) {
        assert(graphEq(rootG, unpackGraphCheck(packGraph(rootG))));
    }
    bool verified = selfVerifyPackedShard(dag.p, dag.arch, seedEntries, rootG, res.words);
    if (!verified) {
        fprintf(stderr, "FATAL: selfVerifyPackedShard FAILED on rootIdx=%d (splitId=%d)!\n",
                myRootIdx, mySplitId);
        exit(1);
    }
    return res;
}

// ============================================================================
// Lean file emission (100% noncomputable def for 38x-42x .olean compression!)
// ============================================================================
static void writePackedGraph(FILE* fp, const PackedGraph& pg) {
    fprintf(fp, "(%llu, [", (unsigned long long)pg.heightsW);
    for (size_t i = 0; i < pg.faceWs.size(); ++i) {
        if (i) fprintf(fp, ", ");
        fprintf(fp, "%llu", (unsigned long long)pg.faceWs[i]);
    }
    fprintf(fp, "], [");
    for (size_t i = 0; i < pg.atWs.size(); ++i) {
        if (i) fprintf(fp, ", ");
        fprintf(fp, "%llu", (unsigned long long)pg.atWs[i]);
    }
    fprintf(fp, "])");
}

static void writeRootPath(FILE* fp, const vector<pair<int, int>>& path) {
    fprintf(fp, "[");
    for (size_t i = 0; i < path.size(); ++i) {
        if (i) fprintf(fp, ", ");
        fprintf(fp, "(%d, %d)", path[i].first, path[i].second);
    }
    fprintf(fp, "]");
}

struct ShardModule {
    string name;
    int wave = 1;
    vector<int> rootIndices; // indices into promotedRoots[]
    int totalSplits = 0;
    int totalMergesExt = 0;
    int totalMergesLocal = 0;
    int totalB1 = 0, totalB2 = 0, totalFinals = 0, totalPolyDual = 0;
    int totalWords = 0;
    int maxSeedEntries = 0;
    int maxLiveSlots = 0;
    set<int> depModules;
};

static const char* archModName(int p) {
    static const char* m[] = {
        "Kepler.Graphs.ArchiveData.Tri",
        "Kepler.Graphs.ArchiveData.Quad",
        "Kepler.Graphs.ArchiveData.Pent",
        "Kepler.Graphs.ArchiveData.Hex"
    };
    return m[p];
}
static const char* archDefName(int p) {
    static const char* d[] = {"TriData", "QuadData", "PentData", "HexData"};
    return d[p];
}

int main(int argc, char** argv) {
    int p = 0;
    int maxSplits = 1000;
    int maxRootSplits = -1;
    int minShared = 80;
    string outDir = "";
    string archiveDir = "lean/Kepler/Graphs/ArchiveData";
    string ns = "Kepler.Graphs.TriIsoCert";
    string onlyShard = "";
    bool planOnly = false;

    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--seed" && i + 1 < argc) {
            string s = argv[++i];
            if (s == "tri") p = 0;
            else if (s == "quad") p = 1;
            else if (s == "pent") p = 2;
            else if (s == "hex") p = 3;
            else { fprintf(stderr, "Unknown seed: %s\n", s.c_str()); return 1; }
        } else if (a == "--max-splits" && i + 1 < argc) {
            maxSplits = atoi(argv[++i]);
        } else if (a == "--max-root-splits" && i + 1 < argc) {
            maxRootSplits = atoi(argv[++i]);
        } else if (a == "--min-shared" && i + 1 < argc) {
            minShared = atoi(argv[++i]);
        } else if (a == "--out-dir" && i + 1 < argc) {
            outDir = argv[++i];
        } else if (a == "--archive-dir" && i + 1 < argc) {
            archiveDir = argv[++i];
        } else if (a == "--ns" && i + 1 < argc) {
            ns = argv[++i];
        } else if (a == "--only-shard" && i + 1 < argc) {
            onlyShard = argv[++i];
        } else if (a == "--plan-only") {
            planOnly = true;
        }
    }
    if (maxRootSplits <= 0) maxRootSplits = maxSplits;

    auto t0 = chrono::steady_clock::now();
    initEnumCache();

    GlobalDag dag;
    dag.p = p;
    dag.arch.load(p, archiveDir);
    auto t1 = chrono::steady_clock::now();
    fprintf(stderr, "[gen_isodag] Loaded archive for p=%d (%zu graphs) in %.2f s\n",
            p, dag.arch.graphs.size(), chrono::duration<double>(t1 - t0).count());

    Graph seed = makeSeed(p);
    dag.dfs(seed, -1, {0, 0});
    auto t2 = chrono::steady_clock::now();
    fprintf(stderr,
            "[gen_isodag] Full Iso-DAG built in %.2f s: splits=%llu b1=%llu b2=%llu finals=%llu (unique_arch=%zu) merges=%llu polyDual=%llu glpk=%llu\n",
            chrono::duration<double>(t2 - t1).count(),
            (unsigned long long)dag.statSplits, (unsigned long long)dag.statB1,
            (unsigned long long)dag.statB2, (unsigned long long)dag.statFinals,
            dag.hitArch.size(), (unsigned long long)dag.statMerges,
            (unsigned long long)dag.statPolyDual, (unsigned long long)g_glpkCalls);

    // Phase B: 2-Pass Exact Cross-Shard Merge Target Partitioning!
    // Pass 1: Coarse tree-size partitioning capped by maxRootSplits (controls Peak RSS per `by decide`!)
    int S = (int)dag.splits.size();
    vector<bool> isRoot(S, false);
    int softPromote = max(1, (maxRootSplits * 3) / 4);

    auto recomputeTreeWeights = [&]() {
        for (int sid : dag.postOrderList) {
            int w = 1;
            for (int cid : dag.splits[sid].treeChildren) {
                if (!isRoot[cid]) w += dag.splits[cid].treeWeight;
            }
            dag.splits[sid].treeWeight = w;
        }
    };

    for (int sid : dag.postOrderList) {
        auto& node = dag.splits[sid];
        vector<int> unp;
        int w = 1;
        for (int cid : node.treeChildren) {
            if (!isRoot[cid]) { unp.push_back(cid); w += dag.splits[cid].treeWeight; }
        }
        if (w > maxRootSplits) {
            sort(unp.begin(), unp.end(), [&](int a, int b) {
                return dag.splits[a].treeWeight > dag.splits[b].treeWeight;
            });
            for (int cid : unp) {
                if (w <= maxRootSplits) break;
                isRoot[cid] = true;
                w -= dag.splits[cid].treeWeight;
            }
        }
        if (sid != 0 && w >= softPromote) {
            isRoot[sid] = true;
            node.treeWeight = 0;
        } else {
            node.treeWeight = w;
        }
    }
    isRoot[0] = true;

    // Pass 2: Iteratively promote ACTUAL cross-shard merge targets whose sub-tree >= minShared!
    for (int iter = 0; iter < 3; ++iter) {
        recomputeTreeWeights();
        // Assign owner[sid] = nearest promoted ancestor in DFS tree (top-down from 0)
        vector<int> owner(S, 0);
        for (int i = S - 1; i >= 0; --i) {
            int sid = dag.postOrderList[i];
            if (isRoot[sid]) owner[sid] = sid;
            else owner[sid] = owner[dag.splits[sid].parentId];
        }
        // Count cross-shard incoming merges to non-root nodes
        vector<int> crossRefs(S, 0);
        for (int sid = 0; sid < S; ++sid) {
            for (int tid : dag.splits[sid].mergeTargets) {
                if (!isRoot[tid] && owner[sid] != owner[tid]) {
                    crossRefs[tid]++;
                }
            }
        }
        int added = 0;
        for (int sid : dag.postOrderList) {
            if (!isRoot[sid] && crossRefs[sid] > 0) {
                // Promote if total saved work (crossRefs * treeWeight) >= minShared
                if ((long long)crossRefs[sid] * dag.splits[sid].treeWeight >= (long long)minShared) {
                    isRoot[sid] = true;
                    added++;
                }
            }
        }
        if (added == 0) break;
    }

    // Collect promoted roots in ascending post-order (topological order!)
    vector<int> promotedRoots;
    unordered_map<string, int> promotedByCode;
    for (int sid : dag.postOrderList) {
        if (isRoot[sid]) {
            int rIdx = (int)promotedRoots.size();
            promotedRoots.push_back(sid);
            promotedByCode[dag.splits[sid].canon.code] = rIdx;
        }
    }
    int R = (int)promotedRoots.size();
    fprintf(stderr, "[gen_isodag] Promoted %d topological sub-DAG roots (maxSplits=%d, minShared=%d)\n",
            R, maxSplits, minShared);

    // Build & self-verify every promoted root's certificate!
    vector<RootCertData> rootCerts(R);
    uint64_t sumSplits = 0, sumExtMerges = 0, sumLocMerges = 0, sumWords = 0;
    for (int k = 0; k < R; ++k) {
        rootCerts[k] = buildRootCert(dag, promotedRoots, promotedByCode, k);
        int wv = 1;
        for (int dep : rootCerts[k].extDeps) wv = max(wv, rootCerts[dep].wave + 1);
        rootCerts[k].wave = wv;
        sumSplits += rootCerts[k].nSplits;
        sumExtMerges += rootCerts[k].nMergesExt;
        sumLocMerges += rootCerts[k].nMergesLocal;
        sumWords += rootCerts[k].words.size();
    }
    // Verify all non-Seed root paths!
    vector<vector<pair<int, int>>> rootPaths(R);
    for (int k = 0; k < R; ++k) {
        if (promotedRoots[k] != 0) {
            rootPaths[k] = dag.getRootPath(promotedRoots[k]);
            bool ok = verifyRootPath(p, rootPaths[k], dag.splits[promotedRoots[k]].g);
            if (!ok) {
                fprintf(stderr, "FATAL: verifyRootPath FAILED for rootIdx=%d (splitId=%d)!\n",
                        k, promotedRoots[k]);
                return 1;
            }
        }
    }
    auto t3 = chrono::steady_clock::now();
    fprintf(stderr,
            "[gen_isodag] Built & 100%% self-verified %d root certs in %.2f s: totalSplits=%llu (overhead %.3fx vs %llu) extMerges=%llu locMerges=%llu words=%llu\n",
            R, chrono::duration<double>(t3 - t2).count(),
            (unsigned long long)sumSplits,
            (double)sumSplits / max<double>(1.0, (double)dag.statSplits),
            (unsigned long long)dag.statSplits,
            (unsigned long long)sumExtMerges, (unsigned long long)sumLocMerges,
            (unsigned long long)sumWords);

    // Bin-pack roots into clean Two-Phase balanced shard modules up to maxSplits:
    //   Phase 1 (wave = 1): pure leaf/shared roots (extDeps.empty())
    //   Phase 2 (wave = 2): dependent frontier roots + Seed p (all Lean shard .oleans are 100% independent!)
    int maxWave = 1;
    for (auto& rc : rootCerts) maxWave = max(maxWave, rc.wave);

    vector<ShardModule> modules;
    vector<int> rootToModule(R, -1);
    for (int phase = 1; phase <= 2; ++phase) {
        vector<int> phaseRoots;
        for (int k = 0; k < R; ++k) {
            bool isW1 = (rootCerts[k].wave == 1 && k != R - 1);
            if ((phase == 1 && isW1) || (phase == 2 && !isW1)) phaseRoots.push_back(k);
        }
        // Sort descending by nSplits (First-Fit Decreasing bin packing)
        sort(phaseRoots.begin(), phaseRoots.end(), [&](int a, int b) {
            return rootCerts[a].nSplits > rootCerts[b].nSplits;
        });
        vector<ShardModule> phaseMods;
        for (int k : phaseRoots) {
            int sp = rootCerts[k].nSplits;
            int chosen = -1;
            for (int m = 0; m < (int)phaseMods.size(); ++m) {
                if (phaseMods[m].totalSplits + sp <= maxSplits) { chosen = m; break; }
            }
            if (chosen < 0) {
                chosen = (int)phaseMods.size();
                phaseMods.emplace_back();
                phaseMods.back().wave = phase;
            }
            auto& mod = phaseMods[chosen];
            mod.rootIndices.push_back(k);
            mod.totalSplits += sp;
            mod.totalMergesExt += rootCerts[k].nMergesExt;
            mod.totalMergesLocal += rootCerts[k].nMergesLocal;
            mod.totalB1 += rootCerts[k].nB1;
            mod.totalB2 += rootCerts[k].nB2;
            mod.totalFinals += rootCerts[k].nFinals;
            mod.totalPolyDual += rootCerts[k].nPolyDual;
            mod.totalWords += (int)rootCerts[k].words.size();
            mod.maxSeedEntries = max(mod.maxSeedEntries, (int)rootCerts[k].extDeps.size());
            mod.maxLiveSlots = max(mod.maxLiveSlots, rootCerts[k].maxLiveSlots);
        }
        for (auto& m : phaseMods) {
            // Keep rootIndices in ascending topological order inside each module for readability
            sort(m.rootIndices.begin(), m.rootIndices.end());
            int mid = (int)modules.size();
            char buf[32];
            snprintf(buf, sizeof(buf), "S%03d", mid);
            m.name = buf;
            for (int k : m.rootIndices) rootToModule[k] = mid;
            modules.push_back(std::move(m));
        }
    }

    // Compute inter-module dependencies (for plan reporting; note Lean shard .oleans are 100% independent!)
    for (auto& mod : modules) {
        for (int k : mod.rootIndices) {
            for (int dep : rootCerts[k].extDeps) {
                if (rootToModule[dep] != rootToModule[k]) mod.depModules.insert(rootToModule[dep]);
            }
        }
    }

    // Phase summary
    int p1Mods = 0, p1Splits = 0, p2Mods = 0, p2Splits = 0;
    for (auto& mod : modules) {
        if (mod.wave == 1) { p1Mods++; p1Splits += mod.totalSplits; }
        else { p2Mods++; p2Splits += mod.totalSplits; }
    }
    fprintf(stderr, "[gen_isodag] Packed into %zu Two-Phase shard modules (DAG depth=%d):\n",
            modules.size(), maxWave);
    fprintf(stderr, "  Wave 1 (independent shared roots): %d modules, %d splits\n", p1Mods, p1Splits);
    fprintf(stderr, "  Wave 2 (frontier + Seed assembly): %d modules, %d splits\n", p2Mods, p2Splits);

    if (outDir.empty()) return 0;

    // Ensure output directory exists
    string mkdirCmd = "mkdir -p \"" + outDir + "\"";
    int rc = system(mkdirCmd.c_str()); (void)rc;

    // Write plan.tsv
    {
        string ppath = outDir + "/plan.tsv";
        FILE* fp = fopen(ppath.c_str(), "w");
        assert(fp);
        fprintf(fp, "shard\twave\tn_roots\tsplits\tmerges_ext\tmerges_local\tb1\tb2\tfinals\tpoly_duals\tmax_seed_entries\tmax_live_slots\tpacked_words\tdep_modules\n");
        for (auto& mod : modules) {
            fprintf(fp, "%s\t%d\t%zu\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t",
                    mod.name.c_str(), mod.wave, mod.rootIndices.size(),
                    mod.totalSplits, mod.totalMergesExt, mod.totalMergesLocal,
                    mod.totalB1, mod.totalB2, mod.totalFinals, mod.totalPolyDual,
                    mod.maxSeedEntries, mod.maxLiveSlots, mod.totalWords);
            bool first = true;
            for (int dm : mod.depModules) {
                if (!first) fprintf(fp, ",");
                fprintf(fp, "S%03d", dm);
                first = false;
            }
            if (first) fprintf(fp, "-");
            fprintf(fp, "\n");
        }
        fclose(fp);
    }

    if (planOnly) return 0;

    // 1. Write Roots.lean (all non-Seed promoted roots as noncomputable def PackedGraph + path!)
    {
        string rpath = outDir + "/Roots.lean";
        FILE* fp = fopen(rpath.c_str(), "w");
        assert(fp);
        fprintf(fp, "/-\nAuto-generated compact PackedGraph shared sub-DAG roots for p=%d (%d roots).\n", p, R - 1);
        fprintf(fp, "All data defs are `noncomputable def` (eliminates VM/LCNF .olean bloat).\n-/\n");
        fprintf(fp, "import Kepler.Graphs.ProdCert.Checker\n\n");
        fprintf(fp, "namespace %s.Roots\n", ns.c_str());
        fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.ProdCert\n\n");
        for (int k = 0; k < R - 1; ++k) {
            PackedGraph pg = packGraph(dag.splits[promotedRoots[k]].g);
            fprintf(fp, "noncomputable def pg_%d : PackedGraph := ", k);
            writePackedGraph(fp, pg);
            fprintf(fp, "\n");
            fprintf(fp, "noncomputable def path_%d : List (Nat × Nat) := ", k);
            writeRootPath(fp, rootPaths[k]);
            fprintf(fp, "\n");
        }
        fprintf(fp, "\nend %s.Roots\n", ns.c_str());
        fclose(fp);
    }

    // 2. Write shard modules S000.lean .. S{M-1}.lean (or only --only-shard!)
    for (const auto& mod : modules) {
        if (!onlyShard.empty() && mod.name != onlyShard) continue;
        string spath = outDir + "/" + mod.name + ".lean";
        FILE* fp = fopen(spath.c_str(), "w");
        assert(fp);
        fprintf(fp, "/-\nAuto-generated Iso-DAG shard %s (p=%d, wave=%d, roots=%zu, splits=%d, merges=%d+%d, words=%d).\n-/\n",
                mod.name.c_str(), p, mod.wave, mod.rootIndices.size(),
                mod.totalSplits, mod.totalMergesExt, mod.totalMergesLocal, mod.totalWords);
        fprintf(fp, "import Kepler.Graphs.ProdCert.Checker\n");
        fprintf(fp, "import %s\n", archModName(p));
        fprintf(fp, "import %s.Roots\n\n", ns.c_str());
        fprintf(fp, "namespace %s.%s\n", ns.c_str(), mod.name.c_str());
        fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.ProdCert %s.Roots\n\n", ns.c_str());
        fprintf(fp, "set_option maxRecDepth 1000000\n");
        fprintf(fp, "set_option maxHeartbeats 0\n\n");

        for (int k : mod.rootIndices) {
            const auto& rc = rootCerts[k];
            bool isSeed = (k == R - 1);
            // seedEntries
            fprintf(fp, "noncomputable def seeds_%d : List (Nat × PackedGraph) := [", k);
            for (size_t i = 0; i < rc.extDeps.size(); ++i) {
                if (i) fprintf(fp, ", ");
                fprintf(fp, "(%zu, pg_%d)", i, rc.extDeps[i]);
            }
            fprintf(fp, "]\n\n");
            // packed steps
            fprintf(fp, "noncomputable def steps_%d : List Nat := [\n", k);
            for (size_t i = 0; i < rc.words.size(); ++i) {
                if (i % 8 == 0) fprintf(fp, "  ");
                fprintf(fp, "%s", rc.words[i].to_dec().c_str());
                if (i + 1 < rc.words.size()) fprintf(fp, ",");
                if (i % 8 == 7 || i + 1 == rc.words.size()) fprintf(fp, "\n");
                else fprintf(fp, " ");
            }
            fprintf(fp, "]\n\n");
            if (!isSeed) {
                fprintf(fp, "theorem valid_%d : checkRootPath %d path_%d (unpackGraph pg_%d) = true := by\n  decide\n\n",
                        k, p, k, k);
                fprintf(fp, "theorem ok_%d : checkPackedIsoDag %d %s seeds_%d (unpackGraph pg_%d) steps_%d = true := by\n  decide\n\n",
                        k, p, archDefName(p), k, k, k);
            } else {
                fprintf(fp, "theorem ok_%d : checkPackedIsoDag %d %s seeds_%d (Seed %d) steps_%d = true := by\n  decide\n\n",
                        k, p, archDefName(p), k, p, k);
            }
        }
        fprintf(fp, "end %s.%s\n", ns.c_str(), mod.name.c_str());
        fclose(fp);
    }

    // 3. Write Main.lean (unless --only-shard is set)
    if (onlyShard.empty()) {
        string mpath = outDir + "/Main.lean";
        FILE* fp = fopen(mpath.c_str(), "w");
        assert(fp);
        fprintf(fp, "/-\nAuto-generated top-level Iso-DAG assembly for p=%d (%zu shards, %d roots, %llu splits).\n",
                p, modules.size(), R, (unsigned long long)sumSplits);
        fprintf(fp, "Zero `sorry`, zero `native_decide`, pure Standard Three.\n-/\n");
        fprintf(fp, "import Kepler.Graphs.ProdCert.Sound\n");
        fprintf(fp, "import %s.Roots\n", ns.c_str());
        for (const auto& mod : modules) {
            fprintf(fp, "import %s.%s\n", ns.c_str(), mod.name.c_str());
        }
        fprintf(fp, "\nnamespace %s\n", ns.c_str());
        fprintf(fp, "open Kepler.Graphs Kepler.Graphs.KernCert Kepler.Graphs.IsoDag Kepler.Graphs.ProdCert %s.Roots\n\n", ns.c_str());

        // Archive subset lemma for p = 0,1,2,3
        fprintf(fp, "private theorem arch_subset_Archive : ∀ a ∈ %s, a ∈ Archive := fun _ ha =>\n", archDefName(p));
        if (p == 0)
            fprintf(fp, "  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))\n\n");
        else if (p == 1)
            fprintf(fp, "  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))\n\n");
        else if (p == 2)
            fprintf(fp, "  List.mem_append_left _ (List.mem_append_right _ ha)\n\n");
        else
            fprintf(fp, "  List.mem_append_right _ ha\n\n");

        // Assemble safe_k in topological order k = 0 .. R-2!
        for (int k = 0; k < R - 1; ++k) {
            const auto& rc = rootCerts[k];
            const string& mname = modules[rootToModule[k]].name;
            fprintf(fp, "private theorem safe_%d : CachedSafe %d (unpackGraph pg_%d) :=\n", k, p, k);
            fprintf(fp, "  cached_safe_of_packed_isodag arch_subset_Archive\n");
            if (rc.extDeps.empty()) {
                fprintf(fp, "    (by intro _ h; simp [%s.seeds_%d] at h)\n", mname.c_str(), k);
            } else {
                fprintf(fp, "    (by intro e he; simp only [%s.seeds_%d, List.mem_cons, List.not_mem_nil, or_false] at he\n",
                        mname.c_str(), k);
                fprintf(fp, "        rcases he with ");
                for (size_t i = 0; i < rc.extDeps.size(); ++i) {
                    if (i) fprintf(fp, " | ");
                    fprintf(fp, "rfl");
                }
                fprintf(fp, "\n");
                for (size_t i = 0; i < rc.extDeps.size(); ++i) {
                    fprintf(fp, "        · exact safe_%d\n", rc.extDeps[i]);
                }
                fprintf(fp, "    )\n");
            }
            fprintf(fp, "    %s.valid_%d %s.ok_%d\n\n", mname.c_str(), k, mname.c_str(), k);
        }

        // Final root k = R-1 (Seed p)!
        {
            int k = R - 1;
            const auto& rc = rootCerts[k];
            const string& mname = modules[rootToModule[k]].name;
            fprintf(fp, "theorem same_%d_tame : ∀ g : Graph, TameEnumP %d g → tame g → inIso g.fgraph Archive :=\n", p, p);
            fprintf(fp, "  same_p_tame_of_packed_isodag arch_subset_Archive\n");
            if (rc.extDeps.empty()) {
                fprintf(fp, "    (by intro _ h; simp [%s.seeds_%d] at h)\n", mname.c_str(), k);
            } else {
                fprintf(fp, "    (by intro e he; simp only [%s.seeds_%d, List.mem_cons, List.not_mem_nil, or_false] at he\n",
                        mname.c_str(), k);
                fprintf(fp, "        rcases he with ");
                for (size_t i = 0; i < rc.extDeps.size(); ++i) {
                    if (i) fprintf(fp, " | ");
                    fprintf(fp, "rfl");
                }
                fprintf(fp, "\n");
                for (size_t i = 0; i < rc.extDeps.size(); ++i) {
                    fprintf(fp, "        · exact safe_%d\n", rc.extDeps[i]);
                }
                fprintf(fp, "    )\n");
            }
            fprintf(fp, "    %s.ok_%d\n\n", mname.c_str(), k);
        }

        fprintf(fp, "end %s\n", ns.c_str());
        fclose(fp);
    }

    auto t4 = chrono::steady_clock::now();
    fprintf(stderr, "[gen_isodag] Done! Total elapsed: %.2f s\n",
            chrono::duration<double>(t4 - t0).count());
    return 0;
}
