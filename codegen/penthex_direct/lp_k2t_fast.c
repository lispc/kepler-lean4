/* pbhr_fast.c — Bit-exact C+GMP mirror of Lean's pCheckFuseTPS, pCheckSlimOx,
 * pErrMat, and adaptive sub-box bisection under PBHR (pS = 2^96).
 *
 * Read-only analysis engine for lane ox-pbhr-heavy-dp-w1 (zero Lean).
 * Verified 0-bit discrepancy against s0_mirror.py across all 660 OxN1I30Full leaves.
 */
#include <gmp.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_NODES 600
#define N_DIM 6
#define N_TRI 21  /* 6*7/2 lower-triangular entries: idx(i,j) = i*(i+1)/2 + j for j<=i */

static inline int tri_idx(int i, int j) {
    return (j <= i) ? (i * (i + 1) / 2 + j) : (j * (j + 1) / 2 + i);
}

typedef struct {
    mpz_t lo;
    mpz_t hi;
} PQI;

typedef struct {
    PQI v;
    PQI g[N_DIM];
    PQI e[N_TRI];
} PJet;

typedef struct {
    PQI v;
    PQI g[N_DIM];
} PSlim;

typedef struct {
    int op;
    int a;
    int b;
    PQI const_v;  /* pre-packed constant PQI for op 0 and op 7 */
} DagNode;

typedef struct {
    int n_nodes;
    DagNode nodes[MAX_NODES];
} DagTemplate;

/* Global constants (initialized once) */
static int g_inited = 0;
static mpz_t g_PS, g_NEG_PS, g_PS2, g_NEG_PS2, g_PS3, g_P_CAP2;
static mpz_t g_HALFPI_LO, g_HALFPI_HI;
static mpz_t g_SCALE, g_SCALE2;
static PQI g_ATAN_COEF[10];

/* Thread-local / per-context workspace to avoid repeated mpz_init/clear */
typedef struct {
    PJet jets[MAX_NODES];
    PSlim slims[MAX_NODES];
    mpz_t wp[N_DIM];
    PQI cq[N_DIM];
    mpz_t absE_parent[N_TRI];
    /* scratch mpz_t */
    mpz_t t0, t1, t2, t3, t4, t5, t6, t7, t8, t9;
    PQI p0, p1, p2, p3, p4, p5, p6, p7;
    PQI pa[N_DIM], pb[N_DIM];
    PQI va, vb, ufv, ufb, ct;
} Workspace;

static void pqi_init(PQI *p) { mpz_init(p->lo); mpz_init(p->hi); }
static void pqi_clear(PQI *p) { mpz_clear(p->lo); mpz_clear(p->hi); }

void pbhr_global_init(void) {
    if (g_inited) return;
    mpz_init_set_ui(g_PS, 1);
    mpz_mul_2exp(g_PS, g_PS, 96);
    mpz_init(g_NEG_PS);
    mpz_neg(g_NEG_PS, g_PS);

    mpz_init_set_ui(g_PS2, 1);
    mpz_mul_2exp(g_PS2, g_PS2, 192);
    mpz_init(g_NEG_PS2);
    mpz_neg(g_NEG_PS2, g_PS2);

    mpz_init_set_ui(g_PS3, 1);
    mpz_mul_2exp(g_PS3, g_PS3, 288);

    mpz_init(g_P_CAP2);
    mpz_mul_ui(g_P_CAP2, g_PS, 13);
    mpz_cdiv_q_ui(g_P_CAP2, g_P_CAP2, 20);

    mpz_init_set_ui(g_SCALE, 1000000000000ULL); /* 10^12 */
    mpz_init(g_SCALE2);
    mpz_mul(g_SCALE2, g_SCALE, g_SCALE);

    for (int k = 0; k < 10; k++) {
        pqi_init(&g_ATAN_COEF[k]);
        mpz_fdiv_q_ui(g_ATAN_COEF[k].lo, g_PS, (unsigned long)(2 * k + 1));
        mpz_cdiv_q_ui(g_ATAN_COEF[k].hi, g_PS, (unsigned long)(2 * k + 1));
    }
    mpz_init_set_str(g_HALFPI_LO, "124451306656115542615156257110", 10);
    mpz_init_set_str(g_HALFPI_HI, "124451306656115542615552397924", 10);
    g_inited = 1;
}

Workspace *pbhr_ws_new(void) {
    pbhr_global_init();
    Workspace *w = (Workspace *)calloc(1, sizeof(Workspace));
    for (int i = 0; i < MAX_NODES; i++) {
        pqi_init(&w->jets[i].v);
        pqi_init(&w->slims[i].v);
        for (int k = 0; k < N_DIM; k++) {
            pqi_init(&w->jets[i].g[k]);
            pqi_init(&w->slims[i].g[k]);
        }
        for (int k = 0; k < N_TRI; k++) {
            pqi_init(&w->jets[i].e[k]);
        }
    }
    for (int k = 0; k < N_DIM; k++) {
        mpz_init(w->wp[k]);
        pqi_init(&w->cq[k]);
        pqi_init(&w->pa[k]);
        pqi_init(&w->pb[k]);
    }
    for (int k = 0; k < N_TRI; k++) mpz_init(w->absE_parent[k]);
    mpz_inits(w->t0, w->t1, w->t2, w->t3, w->t4, w->t5, w->t6, w->t7, w->t8, w->t9, NULL);
    pqi_init(&w->p0); pqi_init(&w->p1); pqi_init(&w->p2); pqi_init(&w->p3);
    pqi_init(&w->p4); pqi_init(&w->p5); pqi_init(&w->p6); pqi_init(&w->p7);
    pqi_init(&w->va); pqi_init(&w->vb); pqi_init(&w->ufv); pqi_init(&w->ufb); pqi_init(&w->ct);
    return w;
}

void pbhr_ws_free(Workspace *w) {
    if (!w) return;
    for (int i = 0; i < MAX_NODES; i++) {
        pqi_clear(&w->jets[i].v);
        pqi_clear(&w->slims[i].v);
        for (int k = 0; k < N_DIM; k++) {
            pqi_clear(&w->jets[i].g[k]);
            pqi_clear(&w->slims[i].g[k]);
        }
        for (int k = 0; k < N_TRI; k++) pqi_clear(&w->jets[i].e[k]);
    }
    for (int k = 0; k < N_DIM; k++) {
        mpz_clear(w->wp[k]);
        pqi_clear(&w->cq[k]);
        pqi_clear(&w->pa[k]);
        pqi_clear(&w->pb[k]);
    }
    for (int k = 0; k < N_TRI; k++) mpz_clear(w->absE_parent[k]);
    mpz_clears(w->t0, w->t1, w->t2, w->t3, w->t4, w->t5, w->t6, w->t7, w->t8, w->t9, NULL);
    pqi_clear(&w->p0); pqi_clear(&w->p1); pqi_clear(&w->p2); pqi_clear(&w->p3);
    pqi_clear(&w->p4); pqi_clear(&w->p5); pqi_clear(&w->p6); pqi_clear(&w->p7);
    pqi_clear(&w->va); pqi_clear(&w->vb); pqi_clear(&w->ufv); pqi_clear(&w->ufb); pqi_clear(&w->ct);
    free(w);
}

DagTemplate *pbhr_dag_new(int n_nodes) {
    pbhr_global_init();
    if (n_nodes > MAX_NODES) return NULL;
    DagTemplate *d = (DagTemplate *)calloc(1, sizeof(DagTemplate));
    d->n_nodes = n_nodes;
    for (int i = 0; i < n_nodes; i++) pqi_init(&d->nodes[i].const_v);
    return d;
}

void pbhr_dag_set_node(DagTemplate *d, int idx, int op, int a, int b,
                       const char *clo_str, const char *chi_str) {
    DagNode *nd = &d->nodes[idx];
    nd->op = op;
    nd->a = a;
    nd->b = b;
    if (clo_str && clo_str[0]) mpz_set_str(nd->const_v.lo, clo_str, 10);
    else mpz_set_ui(nd->const_v.lo, 0);
    if (chi_str && chi_str[0]) mpz_set_str(nd->const_v.hi, chi_str, 10);
    else mpz_set_ui(nd->const_v.hi, 0);
}

void pbhr_dag_free(DagTemplate *d) {
    if (!d) return;
    for (int i = 0; i < d->n_nodes; i++) pqi_clear(&d->nodes[i].const_v);
    free(d);
}

/* ------------------ Low-level PQI ops (bit-exact with s0_mirror.py) ------------------ */

static inline int pqi_is_zero(const PQI *I) {
    return mpz_sgn(I->lo) == 0 && mpz_sgn(I->hi) == 0;
}

static inline void pqi_set_zero(PQI *out) {
    mpz_set_ui(out->lo, 0);
    mpz_set_ui(out->hi, 0);
}

static inline void pqi_set(PQI *out, const PQI *src) {
    mpz_set(out->lo, src->lo);
    mpz_set(out->hi, src->hi);
}

static inline void pqi_add(PQI *out, const PQI *A, const PQI *B) {
    mpz_add(out->lo, A->lo, B->lo);
    mpz_add(out->hi, A->hi, B->hi);
}

static inline void pqi_sub(PQI *out, const PQI *A, const PQI *B, mpz_t tmp) {
    /* A - B = (A.lo - B.hi, A.hi - B.lo); safe even if out == A or out == B */
    mpz_sub(tmp, A->lo, B->hi);
    mpz_sub(out->hi, A->hi, B->lo);
    mpz_set(out->lo, tmp);
}

static inline void pqi_neg(PQI *out, const PQI *A, mpz_t tmp) {
    mpz_neg(tmp, A->hi);
    mpz_neg(out->hi, A->lo);
    mpz_set(out->lo, tmp);
}

static inline void iabs_up(mpz_t out, const PQI *I, mpz_t tmp) {
    mpz_neg(tmp, I->lo);
    if (mpz_cmp(I->hi, tmp) <= 0) mpz_set(out, tmp);
    else mpz_set(out, I->hi);
}

static inline void mul_up(mpz_t out, const mpz_t a, const mpz_t b, mpz_t tmp) {
    if (mpz_sgn(a) == 0 || mpz_sgn(b) == 0) {
        mpz_set_ui(out, 0);
        return;
    }
    mpz_mul(tmp, a, b);
    mpz_cdiv_q_2exp(out, tmp, 96);
}

/* Sign-dispatched pmulS (proved == pmul on wfI in PackedMulS.lean:63).
 * Safe when out aliases I or J. Uses tmp1, tmp2, tmp3. */
static inline void pqi_mul(PQI *out, const PQI *I, const PQI *J,
                           mpz_t t1, mpz_t t2, mpz_t t3) {
    if (pqi_is_zero(I) || pqi_is_zero(J)) {
        pqi_set_zero(out);
        return;
    }
    int ilo_s = mpz_sgn(I->lo), ihi_s = mpz_sgn(I->hi);
    int jlo_s = mpz_sgn(J->lo), jhi_s = mpz_sgn(J->hi);

    if (jlo_s >= 0) {
        if (ilo_s >= 0) {
            mpz_mul(t1, I->lo, J->lo);
            mpz_mul(t2, I->hi, J->hi);
        } else if (ihi_s <= 0) {
            mpz_mul(t1, I->lo, J->hi);
            mpz_mul(t2, I->hi, J->lo);
        } else {
            mpz_mul(t1, I->lo, J->hi);
            mpz_mul(t2, I->hi, J->hi);
        }
    } else if (jhi_s <= 0) {
        if (ilo_s >= 0) {
            mpz_mul(t1, I->hi, J->lo);
            mpz_mul(t2, I->lo, J->hi);
        } else if (ihi_s <= 0) {
            mpz_mul(t1, I->hi, J->hi);
            mpz_mul(t2, I->lo, J->lo);
        } else {
            mpz_mul(t1, I->hi, J->lo);
            mpz_mul(t2, I->lo, J->lo);
        }
    } else {
        if (ilo_s >= 0) {
            mpz_mul(t1, I->hi, J->lo);
            mpz_mul(t2, I->hi, J->hi);
        } else if (ihi_s <= 0) {
            mpz_mul(t1, I->lo, J->hi);
            mpz_mul(t2, I->lo, J->lo);
        } else {
            mpz_mul(t1, I->lo, J->hi);
            mpz_mul(t3, I->hi, J->lo);
            if (mpz_cmp(t3, t1) < 0) mpz_set(t1, t3);

            mpz_mul(t2, I->lo, J->lo);
            mpz_mul(t3, I->hi, J->hi);
            if (mpz_cmp(t3, t2) > 0) mpz_set(t2, t3);
        }
    }
    mpz_fdiv_q_2exp(out->lo, t1, 96);
    mpz_cdiv_q_2exp(out->hi, t2, 96);
}

static inline int pqi_inv_ok(const PQI *I) {
    return mpz_sgn(I->lo) > 0 || mpz_sgn(I->hi) < 0;
}

/* p_inv: assumes pqi_inv_ok(I). Safe if out == I. Uses t1, t2. */
static void p_inv(PQI *out, const PQI *I, mpz_t t1, mpz_t t2) {
    if (mpz_sgn(I->lo) > 0) {
        mpz_fdiv_q(t1, g_PS2, I->hi);
        mpz_cdiv_q(t2, g_PS2, I->lo);
    } else {
        mpz_neg(t1, I->hi);
        mpz_neg(t2, I->lo);
        mpz_fdiv_q(t1, g_NEG_PS2, t1);
        mpz_cdiv_q(t2, g_NEG_PS2, t2);
    }
    mpz_set(out->lo, t1);
    mpz_set(out->hi, t2);
}

static void p_inv_first(PQI *out, const PQI *I, Workspace *w) {
    p_inv(&w->p0, I, w->t0, w->t1);
    pqi_mul(&w->p1, &w->p0, &w->p0, w->t0, w->t1, w->t2);
    pqi_neg(out, &w->p1, w->t0);
}

static void p_inv_second(PQI *out, const PQI *I, Workspace *w) {
    p_inv(&w->p0, I, w->t0, w->t1);
    pqi_mul(&w->p1, &w->p0, &w->p0, w->t0, w->t1, w->t2);
    pqi_mul(&w->p2, &w->p1, &w->p0, w->t0, w->t1, w->t2);
    mpz_mul_2exp(out->lo, w->p2.lo, 1);
    mpz_mul_2exp(out->hi, w->p2.hi, 1);
}

/* Dynamic tight sqrt bracket on PQI (scale = 10^12, matching sqrt_bracket_pqi).
 * Returns 1 if ok (k_lo > 0 and scale_two_ok), 0 on guard failure.
 * Outputs k_lo, k_hi into out_klo, out_khi. */
static int sqrt_bracket_pqi(mpz_t out_klo, mpz_t out_khi, const PQI *I,
                            mpz_t t0, mpz_t t1, mpz_t t2) {
    if (mpz_sgn(I->lo) <= 0) return 0;
    /* k_lo = isqrt(floor(I.lo * SCALE^2 / 2^96)) */
    mpz_mul(t0, I->lo, g_SCALE2);
    mpz_fdiv_q_2exp(t1, t0, 96);
    mpz_sqrt(out_klo, t1);
    /* Verify k_lo^2 * 2^96 <= I.lo * SCALE^2 (guaranteed by floor, double-check) */
    while (mpz_sgn(out_klo) > 0) {
        mpz_mul(t1, out_klo, out_klo);
        mpz_mul_2exp(t1, t1, 96);
        if (mpz_cmp(t1, t0) <= 0) break;
        mpz_sub_ui(out_klo, out_klo, 1);
    }
    if (mpz_sgn(out_klo) <= 0) return 0;

    /* k_hi: smallest int with k_hi^2 * 2^96 >= I.hi * SCALE^2 */
    mpz_mul(t0, I->hi, g_SCALE2);
    mpz_cdiv_q_2exp(t1, t0, 96);
    mpz_sqrt(out_khi, t1);
    for (;;) {
        mpz_mul(t2, out_khi, out_khi);
        mpz_mul_2exp(t2, t2, 96);
        if (mpz_cmp(t2, t0) >= 0) break;
        mpz_add_ui(out_khi, out_khi, 1);
    }
    return 1;
}

/* pack_qi([k_lo/SCALE, k_hi/SCALE]) */
static void pack_k_bracket(PQI *out, const mpz_t klo, const mpz_t khi, mpz_t t0) {
    mpz_mul_2exp(t0, klo, 96);
    mpz_fdiv_q(out->lo, t0, g_SCALE);
    mpz_mul_2exp(t0, khi, 96);
    mpz_cdiv_q(out->hi, t0, g_SCALE);
}

/* p_sq_factor([k_lo/SCALE, k_hi/SCALE]) -> returns 0 if scale_two_ok fails */
static int p_sq_factor_k(PQI *out, const mpz_t klo, const mpz_t khi,
                         mpz_t t0, mpz_t t1, PQI *p) {
    mpz_mul_2exp(t0, klo, 97); /* 2 * klo * 2^96 */
    mpz_fdiv_q(p->lo, t0, g_SCALE);
    mpz_mul_2exp(t0, khi, 97);
    mpz_cdiv_q(p->hi, t0, g_SCALE);
    if (!pqi_inv_ok(p)) return 0;
    p_inv(out, p, t0, t1);
    return 1;
}

/* p_sq_factor_p(W) -> returns 0 if p_scale_two_pok fails */
static int p_sq_factor_p(PQI *out, const PQI *W, mpz_t t0, mpz_t t1, PQI *p) {
    mpz_mul_2exp(p->lo, W->lo, 1);
    mpz_mul_2exp(p->hi, W->hi, 1);
    if (!pqi_inv_ok(p)) return 0;
    p_inv(out, p, t0, t1);
    return 1;
}

/* ------------------ Atan native tight (op 11) ------------------ */

static void atan_first_raw_packed(PQI *out, const PQI *V, Workspace *w) {
    /* R = max(|V.lo|, |V.hi|) */
    iabs_up(w->t0, V, w->t1);
    mpz_mul(w->t1, w->t0, w->t0);
    mpz_add(w->t1, g_PS2, w->t1);
    mpz_fdiv_q(out->lo, g_PS3, w->t1);

    /* sq_min */
    if (mpz_sgn(V->lo) <= 0 && mpz_sgn(V->hi) >= 0) {
        mpz_set_ui(w->t0, 0);
    } else {
        mpz_mul(w->t0, V->lo, V->lo);
        mpz_mul(w->t1, V->hi, V->hi);
        if (mpz_cmp(w->t1, w->t0) < 0) mpz_set(w->t0, w->t1);
    }
    mpz_add(w->t1, g_PS2, w->t0);
    mpz_cdiv_q(out->hi, g_PS3, w->t1);
}

static void p_atan_poly_eval(mpz_t out, const mpz_t s, int m, int want_hi, Workspace *w) {
    /* S = (s, s), U = pmul(S, S), negU = pneg(U) */
    mpz_set(w->p0.lo, s);
    mpz_set(w->p0.hi, s);
    pqi_mul(&w->p1, &w->p0, &w->p0, w->t0, w->t1, w->t2);
    pqi_neg(&w->p2, &w->p1, w->t0); /* negU */

    pqi_set(&w->p3, &g_ATAN_COEF[m - 1]); /* acc */
    for (int k = m - 2; k >= 0; k--) {
        pqi_mul(&w->p4, &w->p2, &w->p3, w->t0, w->t1, w->t2);
        pqi_add(&w->p3, &g_ATAN_COEF[k], &w->p4);
    }
    pqi_mul(&w->p4, &w->p0, &w->p3, w->t0, w->t1, w->t2);
    mpz_set(out, want_hi ? w->p4.hi : w->p4.lo);
}

static void p_atan_value_p(PQI *out, const PQI *V, Workspace *w) {
    if (mpz_sgn(V->lo) >= 0) {
        p_atan_poly_eval(w->t8, V->lo, 10, 0, w);
        p_atan_poly_eval(w->t9, V->hi, 9, 1, w);
        mpz_set(out->lo, w->t8);
        mpz_set(out->hi, w->t9);
    } else if (mpz_sgn(V->hi) >= 0) {
        mpz_neg(w->t7, V->lo);
        p_atan_poly_eval(w->t8, w->t7, 9, 1, w);
        p_atan_poly_eval(w->t9, V->hi, 9, 1, w);
        mpz_neg(out->lo, w->t8);
        mpz_set(out->hi, w->t9);
    } else {
        mpz_neg(w->t7, V->lo);
        p_atan_poly_eval(w->t8, w->t7, 9, 1, w);
        mpz_neg(w->t7, V->hi);
        p_atan_poly_eval(w->t9, w->t7, 10, 0, w);
        mpz_neg(out->lo, w->t8);
        mpz_neg(out->hi, w->t9);
    }
}

static void p_atan_lo_pt(mpz_t out, const mpz_t q, Workspace *w) {
    if (mpz_cmp(g_PS, q) <= 0) {
        /* q >= 1: halfPiLo - pAtanHiPoly(ceil(pS^2 / q)) */
        mpz_cdiv_q(w->t7, g_PS2, q);
        p_atan_poly_eval(w->t8, w->t7, 9, 1, w);
        mpz_sub(out, g_HALFPI_LO, w->t8);
    } else if (mpz_sgn(q) >= 0) {
        p_atan_poly_eval(out, q, 10, 0, w);
    } else if (mpz_cmp(g_NEG_PS, q) <= 0) {
        mpz_neg(w->t7, q);
        p_atan_poly_eval(w->t8, w->t7, 9, 1, w);
        mpz_neg(out, w->t8);
    } else {
        /* q < -1: pAtanLoPoly(floor(pS^2 / (-q))) - halfPiHi */
        mpz_neg(w->t6, q);
        mpz_fdiv_q(w->t7, g_PS2, w->t6);
        p_atan_poly_eval(w->t8, w->t7, 10, 0, w);
        mpz_sub(out, w->t8, g_HALFPI_HI);
    }
}

static void p_atan_hi_pt(mpz_t out, const mpz_t q, Workspace *w) {
    if (mpz_cmp(g_PS, q) <= 0) {
        /* q >= 1: halfPiHi - pAtanLoPoly(floor(pS^2 / q)) */
        mpz_fdiv_q(w->t7, g_PS2, q);
        p_atan_poly_eval(w->t8, w->t7, 10, 0, w);
        mpz_sub(out, g_HALFPI_HI, w->t8);
    } else if (mpz_sgn(q) >= 0) {
        p_atan_poly_eval(out, q, 9, 1, w);
    } else if (mpz_cmp(g_NEG_PS, q) <= 0) {
        mpz_neg(w->t7, q);
        p_atan_poly_eval(w->t8, w->t7, 10, 0, w);
        mpz_neg(out, w->t8);
    } else {
        /* q < -1: pAtanHiPoly(ceil(pS^2 / (-q))) - halfPiLo */
        mpz_neg(w->t6, q);
        mpz_cdiv_q(w->t7, g_PS2, w->t6);
        p_atan_poly_eval(w->t8, w->t7, 9, 1, w);
        mpz_sub(out, w->t8, g_HALFPI_LO);
    }
}

static void p_atan_value_px(PQI *out, const PQI *V, Workspace *w) {
    p_atan_lo_pt(out->lo, V->lo, w);
    p_atan_hi_pt(out->hi, V->hi, w);
}

static int p_atan_class_ok(const PQI *V) {
    if (mpz_cmp(g_NEG_PS, V->lo) < 0 && mpz_cmp(V->hi, g_PS) < 0) return 1;
    if (mpz_cmp(V->hi, g_NEG_PS) < 0) return 1;
    if (mpz_cmp(g_PS, V->lo) < 0) return 1;
    return 0;
}

static void p_cap_tight(PQI *out, const PQI *VB, Workspace *w) {
    /* R = p_r(VB) */
    iabs_up(w->t0, VB, w->t1); /* R */
    /* r2 = p_sq_min_lo(VB) */
    if (mpz_sgn(VB->lo) <= 0 && mpz_sgn(VB->hi) >= 0) {
        mpz_set_ui(w->t2, 0);
    } else if (mpz_sgn(VB->lo) >= 0) {
        mpz_mul(w->t2, VB->lo, VB->lo);
        mpz_fdiv_q_2exp(w->t2, w->t2, 96);
    } else {
        mpz_mul(w->t2, VB->hi, VB->hi);
        mpz_fdiv_q_2exp(w->t2, w->t2, 96);
    }

    if (mpz_cmp(w->t0, g_PS) <= 0) {
        /* den = p_mul_lo(PS + p_mul_lo(R, R), PS + r2) */
        mpz_mul(w->t3, w->t0, w->t0);
        mpz_fdiv_q_2exp(w->t3, w->t3, 96);
        mpz_add(w->t3, g_PS, w->t3);
        mpz_add(w->t4, g_PS, w->t2);
        mpz_mul(w->t5, w->t3, w->t4);
        mpz_fdiv_q_2exp(w->t5, w->t5, 96); /* den */
        /* q = p_quot_up(2*R, den) = ceil((2*R * PS) / den) */
        mpz_mul_2exp(w->t6, w->t0, 97);
        mpz_cdiv_q(w->t3, w->t6, w->t5);
    } else {
        /* q = p_quot_up(PS, PS + r2) = ceil(PS^2 / (PS + r2)) */
        mpz_add(w->t4, g_PS, w->t2);
        mpz_cdiv_q(w->t3, g_PS2, w->t4);
    }
    if (mpz_cmp(g_P_CAP2, w->t3) < 0) mpz_set(w->t3, g_P_CAP2);
    mpz_neg(out->lo, w->t3);
    mpz_set(out->hi, w->t3);
}

/* ------------------ Inflation / VB / PB / Sum2 / Err ------------------ */

static void p_sum2_g(mpz_t out, const mpz_t wp[N_DIM], const PQI g[N_DIM],
                     mpz_t t0, mpz_t t1, mpz_t t2) {
    mpz_set_ui(out, 0);
    for (int i = 0; i < N_DIM; i++) {
        if (pqi_is_zero(&g[i])) continue;
        iabs_up(t0, &g[i], t1);
        mul_up(t1, wp[i], t0, t2);
        mpz_add(out, out, t1);
    }
}

static void p_err_jet(mpz_t out, const mpz_t wp[N_DIM], const PJet *X,
                      mpz_t row, mpz_t t0, mpz_t t1, mpz_t t2) {
    mpz_set_ui(out, 0);
    for (int i = 0; i < N_DIM; i++) {
        mpz_set_ui(row, 0);
        for (int j = 0; j < N_DIM; j++) {
            const PQI *eij = &X->e[tri_idx(i, j)];
            if (pqi_is_zero(eij)) continue;
            iabs_up(t0, eij, t1);
            mul_up(t1, wp[j], t0, t2);
            mpz_add(row, row, t1);
        }
        if (mpz_sgn(row) != 0) {
            mul_up(t1, wp[i], row, t2);
            mpz_add(out, out, t1);
        }
    }
}

static void p_err_absE(mpz_t out, const mpz_t wp[N_DIM], const mpz_t absE[N_TRI],
                       mpz_t row, mpz_t t1, mpz_t t2) {
    mpz_set_ui(out, 0);
    for (int i = 0; i < N_DIM; i++) {
        mpz_set_ui(row, 0);
        for (int j = 0; j < N_DIM; j++) {
            const mpz_t *eij = &absE[tri_idx(i, j)];
            if (mpz_sgn(*eij) == 0) continue;
            mul_up(t1, wp[j], *eij, t2);
            mpz_add(row, row, t1);
        }
        if (mpz_sgn(row) != 0) {
            mul_up(t1, wp[i], row, t2);
            mpz_add(out, out, t1);
        }
    }
}

static void p_vb_jet(PQI *out, const mpz_t wp[N_DIM], const PJet *X, Workspace *w) {
    p_sum2_g(w->t3, wp, X->g, w->t0, w->t1, w->t2);
    p_err_jet(w->t4, wp, X, w->t5, w->t0, w->t1, w->t2);
    mpz_cdiv_q_2exp(w->t4, w->t4, 1); /* halfUp */
    mpz_add(w->t3, w->t3, w->t4);
    mpz_sub(out->lo, X->v.lo, w->t3);
    mpz_add(out->hi, X->v.hi, w->t3);
}

static void p_pb_jet(PQI out[N_DIM], const mpz_t wp[N_DIM], const PJet *X, Workspace *w) {
    for (int i = 0; i < N_DIM; i++) {
        mpz_set_ui(w->t3, 0);
        for (int k = 0; k < N_DIM; k++) {
            const PQI *eik = &X->e[tri_idx(i, k)];
            if (pqi_is_zero(eik)) continue;
            iabs_up(w->t0, eik, w->t1);
            mul_up(w->t1, wp[k], w->t0, w->t2);
            mpz_add(w->t3, w->t3, w->t1);
        }
        mpz_sub(out[i].lo, X->g[i].lo, w->t3);
        mpz_add(out[i].hi, X->g[i].hi, w->t3);
    }
}

static void p_slim_vb(PQI *out, const mpz_t wp[N_DIM], const PSlim *X, Workspace *w) {
    p_sum2_g(w->t3, wp, X->g, w->t0, w->t1, w->t2);
    mpz_sub(out->lo, X->v.lo, w->t3);
    mpz_add(out->hi, X->v.hi, w->t3);
}

/* ------------------ Box setup from rational lo/hi or exact cq/wq ------------------ */

/* Set box from exact rational lo[i] = lo_n/lo_d, hi[i] = hi_n/hi_d (as decimal strings).
 * Computes exact cq = (lo+hi)/2, wq = (hi-lo)/2, packs cq into w->cq and wq into w->wp. */
static void setup_box_from_mpq(Workspace *w, mpq_t lo[N_DIM], mpq_t hi[N_DIM]) {
    mpq_t sum, diff;
    mpq_init(sum);
    mpq_init(diff);
    for (int i = 0; i < N_DIM; i++) {
        mpq_add(sum, lo[i], hi[i]);
        mpq_div_2exp(sum, sum, 1); /* cq */
        mpq_sub(diff, hi[i], lo[i]);
        mpq_div_2exp(diff, diff, 1); /* wq */

        /* pack_round_qi(cq) == (floor(cq * 2^96), ceil(cq * 2^96)) */
        mpz_mul_2exp(w->t0, mpq_numref(sum), 96);
        mpz_fdiv_q(w->cq[i].lo, w->t0, mpq_denref(sum));
        mpz_cdiv_q(w->cq[i].hi, w->t0, mpq_denref(sum));

        /* pack_qr_up(wq) = ceil(wq * 2^96) */
        mpz_mul_2exp(w->t0, mpq_numref(diff), 96);
        mpz_cdiv_q(w->wp[i], w->t0, mpq_denref(diff));
    }
    mpq_clear(sum);
    mpq_clear(diff);
}

/* Set box directly from decimal string arrays: cq_n[6], cq_d[6], wq_n[6], wq_d[6] */
void pbhr_set_box_cqwq_str(Workspace *w,
                           const char **cqn, const char **cqd,
                           const char **wqn, const char **wqd) {
    for (int i = 0; i < N_DIM; i++) {
        mpz_set_str(w->t0, cqn[i], 10);
        mpz_set_str(w->t1, cqd[i], 10);
        mpz_mul_2exp(w->t0, w->t0, 96);
        mpz_fdiv_q(w->cq[i].lo, w->t0, w->t1);
        mpz_cdiv_q(w->cq[i].hi, w->t0, w->t1);

        mpz_set_str(w->t0, wqn[i], 10);
        mpz_set_str(w->t1, wqd[i], 10);
        mpz_mul_2exp(w->t0, w->t0, 96);
        mpz_cdiv_q(w->wp[i], w->t0, w->t1);
    }
}

/* Compute outer y-box [sqrt_down(xlo, 30), sqrt_up(xhi, 30)] from x-box mpq, then setup box. */
static void setup_box_from_xbox_mpq(Workspace *w, mpq_t xlo[N_DIM], mpq_t xhi[N_DIM],
                                    double *out_max_w) {
    static int dec30_init = 0;
    static mpz_t D30, D60;
    if (!dec30_init) {
        mpz_init(D30);
        mpz_ui_pow_ui(D30, 10, 30);
        mpz_init(D60);
        mpz_mul(D60, D30, D30);
        dec30_init = 1;
    }
    mpq_t ylo[N_DIM], yhi[N_DIM];
    double mw = 0.0;
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(ylo[i]);
        mpq_init(yhi[i]);
        /* sqrt_down(xlo): k = isqrt(floor(n * 10^60 / d)) */
        mpz_mul(w->t0, mpq_numref(xlo[i]), D60);
        mpz_fdiv_q(w->t1, w->t0, mpq_denref(xlo[i]));
        mpz_sqrt(w->t2, w->t1);
        mpz_set(mpq_numref(ylo[i]), w->t2);
        mpz_set(mpq_denref(ylo[i]), D30);
        mpq_canonicalize(ylo[i]);

        /* sqrt_up(xhi): smallest k with k^2 * d >= n * 10^60 */
        mpz_mul(w->t0, mpq_numref(xhi[i]), D60);
        mpz_fdiv_q(w->t1, w->t0, mpq_denref(xhi[i]));
        mpz_sqrt(w->t2, w->t1);
        for (;;) {
            mpz_mul(w->t3, w->t2, w->t2);
            mpz_mul(w->t3, w->t3, mpq_denref(xhi[i]));
            if (mpz_cmp(w->t3, w->t0) >= 0) break;
            mpz_add_ui(w->t2, w->t2, 1);
        }
        mpz_set(mpq_numref(yhi[i]), w->t2);
        mpz_set(mpq_denref(yhi[i]), D30);
        mpq_canonicalize(yhi[i]);

        double wi = 0.5 * (mpq_get_d(yhi[i]) - mpq_get_d(ylo[i]));
        if (wi > mw) mw = wi;
    }
    if (out_max_w) *out_max_w = mw;
    setup_box_from_mpq(w, ylo, yhi);
    for (int i = 0; i < N_DIM; i++) {
        mpq_clear(ylo[i]);
        mpq_clear(yhi[i]);
    }
}

/* ------------------ Closed-form FastJet3/4/5 ops (exact mirror of mkJ5Pre/mkJ4Pre) ------------------ */

static inline void pqi_dbl(PQI *out, const PQI *a) {
    mpz_mul_2exp(out->lo, a->lo, 1);
    mpz_mul_2exp(out->hi, a->hi, 1);
}

static inline void pqi_quad(PQI *out, const PQI *a) {
    mpz_mul_2exp(out->lo, a->lo, 2);
    mpz_mul_2exp(out->hi, a->hi, 2);
}

static inline void pqi_oct(PQI *out, const PQI *a) {
    mpz_mul_2exp(out->lo, a->lo, 3);
    mpz_mul_2exp(out->hi, a->hi, 3);
}

static inline void pqi_inflate(PQI *out, const PQI *c, const mpz_t r) {
    if (mpz_sgn(r) == 0) {
        pqi_set(out, c);
    } else {
        mpz_sub(out->lo, c->lo, r);
        mpz_add(out->hi, c->hi, r);
    }
}

typedef struct {
    PQI c[6], cx[6], by[6], bx[6];
    PQI u0c, u1c, u2c, a1c, a2c, a3c, dx3c, dx4c, dx5c;
    PQI u0b, u1b, u2b, a1b, a2b, a3b, bdx3, bdx4, bdx5;
} CFPre;

static void cf_pre_init(CFPre *p) {
    for (int i = 0; i < 6; i++) {
        pqi_init(&p->c[i]); pqi_init(&p->cx[i]);
        pqi_init(&p->by[i]); pqi_init(&p->bx[i]);
    }
    pqi_init(&p->u0c); pqi_init(&p->u1c); pqi_init(&p->u2c);
    pqi_init(&p->a1c); pqi_init(&p->a2c); pqi_init(&p->a3c);
    pqi_init(&p->dx3c); pqi_init(&p->dx4c); pqi_init(&p->dx5c);
    pqi_init(&p->u0b); pqi_init(&p->u1b); pqi_init(&p->u2b);
    pqi_init(&p->a1b); pqi_init(&p->a2b); pqi_init(&p->a3b);
    pqi_init(&p->bdx3); pqi_init(&p->bdx4); pqi_init(&p->bdx5);
}

static void cf_pre_clear(CFPre *p) {
    for (int i = 0; i < 6; i++) {
        pqi_clear(&p->c[i]); pqi_clear(&p->cx[i]);
        pqi_clear(&p->by[i]); pqi_clear(&p->bx[i]);
    }
    pqi_clear(&p->u0c); pqi_clear(&p->u1c); pqi_clear(&p->u2c);
    pqi_clear(&p->a1c); pqi_clear(&p->a2c); pqi_clear(&p->a3c);
    pqi_clear(&p->dx3c); pqi_clear(&p->dx4c); pqi_clear(&p->dx5c);
    pqi_clear(&p->u0b); pqi_clear(&p->u1b); pqi_clear(&p->u2b);
    pqi_clear(&p->a1b); pqi_clear(&p->a2b); pqi_clear(&p->a3b);
    pqi_clear(&p->bdx3); pqi_clear(&p->bdx4); pqi_clear(&p->bdx5);
}

static void cf_pre_compute(CFPre *p, Workspace *w) {
    PQI s1, s2, s3, s4;
    pqi_init(&s1); pqi_init(&s2); pqi_init(&s3); pqi_init(&s4);
    for (int i = 0; i < 6; i++) {
        pqi_set(&p->c[i], &w->cq[i]);
        pqi_mul(&p->cx[i], &p->c[i], &p->c[i], w->t0, w->t1, w->t2);
        pqi_inflate(&p->by[i], &p->c[i], w->wp[i]);
        if (mpz_sgn(w->wp[i]) == 0) pqi_set(&p->bx[i], &p->cx[i]);
        else pqi_mul(&p->bx[i], &p->by[i], &p->by[i], w->t0, w->t1, w->t2);
    }
    /* u0c = (cx1+cx2-cx0-cx3)+(cx4+cx5) */
    pqi_add(&s1, &p->cx[1], &p->cx[2]); pqi_sub(&s2, &s1, &p->cx[0], w->t0); pqi_sub(&s1, &s2, &p->cx[3], w->t0);
    pqi_add(&s2, &p->cx[4], &p->cx[5]); pqi_add(&p->u0c, &s1, &s2);
    /* u1c = (cx0+cx2-cx1-cx4)+(cx3+cx5) */
    pqi_add(&s1, &p->cx[0], &p->cx[2]); pqi_sub(&s2, &s1, &p->cx[1], w->t0); pqi_sub(&s1, &s2, &p->cx[4], w->t0);
    pqi_add(&s2, &p->cx[3], &p->cx[5]); pqi_add(&p->u1c, &s1, &s2);
    /* u2c = (cx0+cx1-cx2-cx5)+(cx3+cx4) */
    pqi_add(&s1, &p->cx[0], &p->cx[1]); pqi_sub(&s2, &s1, &p->cx[2], w->t0); pqi_sub(&s1, &s2, &p->cx[5], w->t0);
    pqi_add(&s2, &p->cx[3], &p->cx[4]); pqi_add(&p->u2c, &s1, &s2);

    pqi_add(&s1, &p->cx[1], &p->cx[2]); pqi_sub(&p->a1c, &s1, &p->cx[3], w->t0);
    pqi_add(&s1, &p->cx[0], &p->cx[2]); pqi_sub(&p->a2c, &s1, &p->cx[4], w->t0);
    pqi_add(&s1, &p->cx[0], &p->cx[1]); pqi_sub(&p->a3c, &s1, &p->cx[5], w->t0);

    /* dx3c = cx0*(u0c-cx3) + (cx1-cx5)*(cx4-cx2) */
    pqi_sub(&s1, &p->u0c, &p->cx[3], w->t0); pqi_mul(&s2, &p->cx[0], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p->cx[1], &p->cx[5], w->t0); pqi_sub(&s3, &p->cx[4], &p->cx[2], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&p->dx3c, &s2, &s4);
    /* dx4c = cx1*(u1c-cx4) + (cx2-cx3)*(cx5-cx0) */
    pqi_sub(&s1, &p->u1c, &p->cx[4], w->t0); pqi_mul(&s2, &p->cx[1], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p->cx[2], &p->cx[3], w->t0); pqi_sub(&s3, &p->cx[5], &p->cx[0], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&p->dx4c, &s2, &s4);
    /* dx5c = cx2*(u2c-cx5) + (cx0-cx4)*(cx3-cx1) */
    pqi_sub(&s1, &p->u2c, &p->cx[5], w->t0); pqi_mul(&s2, &p->cx[2], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p->cx[0], &p->cx[4], w->t0); pqi_sub(&s3, &p->cx[3], &p->cx[1], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&p->dx5c, &s2, &s4);

    /* Boxed */
    pqi_add(&s1, &p->bx[1], &p->bx[2]); pqi_sub(&s2, &s1, &p->bx[0], w->t0); pqi_sub(&s1, &s2, &p->bx[3], w->t0);
    pqi_add(&s2, &p->bx[4], &p->bx[5]); pqi_add(&p->u0b, &s1, &s2);
    pqi_add(&s1, &p->bx[0], &p->bx[2]); pqi_sub(&s2, &s1, &p->bx[1], w->t0); pqi_sub(&s1, &s2, &p->bx[4], w->t0);
    pqi_add(&s2, &p->bx[3], &p->bx[5]); pqi_add(&p->u1b, &s1, &s2);
    pqi_add(&s1, &p->bx[0], &p->bx[1]); pqi_sub(&s2, &s1, &p->bx[2], w->t0); pqi_sub(&s1, &s2, &p->bx[5], w->t0);
    pqi_add(&s2, &p->bx[3], &p->bx[4]); pqi_add(&p->u2b, &s1, &s2);

    pqi_add(&s1, &p->bx[1], &p->bx[2]); pqi_sub(&p->a1b, &s1, &p->bx[3], w->t0);
    pqi_add(&s1, &p->bx[0], &p->bx[2]); pqi_sub(&p->a2b, &s1, &p->bx[4], w->t0);
    pqi_add(&s1, &p->bx[0], &p->bx[1]); pqi_sub(&p->a3b, &s1, &p->bx[5], w->t0);

    pqi_sub(&s1, &p->u0b, &p->bx[3], w->t0); pqi_mul(&s2, &p->bx[0], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p->bx[1], &p->bx[5], w->t0); pqi_sub(&s3, &p->bx[4], &p->bx[2], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&p->bdx3, &s2, &s4);

    pqi_sub(&s1, &p->u1b, &p->bx[4], w->t0); pqi_mul(&s2, &p->bx[1], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p->bx[2], &p->bx[3], w->t0); pqi_sub(&s3, &p->bx[5], &p->bx[0], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&p->bdx4, &s2, &s4);

    pqi_sub(&s1, &p->u2b, &p->bx[5], w->t0); pqi_mul(&s2, &p->bx[2], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p->bx[0], &p->bx[4], w->t0); pqi_sub(&s3, &p->bx[3], &p->bx[1], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&p->bdx5, &s2, &s4);

    pqi_clear(&s1); pqi_clear(&s2); pqi_clear(&s3); pqi_clear(&s4);
}

static void eval_delta_cf(PJet *R, Workspace *w) {
    CFPre p; cf_pre_init(&p); cf_pre_compute(&p, w);
    PQI s1, s2, s3, s4, s5;
    pqi_init(&s1); pqi_init(&s2); pqi_init(&s3); pqi_init(&s4); pqi_init(&s5);

    /* dVal = (4*cx0*cx1*cx2 + a1c*a2c*a3c) - (cx0*a1c^2 + cx1*a2c^2 + cx2*a3c^2) */
    pqi_quad(&s1, &p.cx[0]); pqi_mul(&s2, &p.cx[1], &p.cx[2], w->t0, w->t1, w->t2);
    pqi_mul(&s3, &s1, &s2, w->t0, w->t1, w->t2);
    pqi_mul(&s1, &p.a1c, &p.a2c, w->t0, w->t1, w->t2); pqi_mul(&s2, &s1, &p.a3c, w->t0, w->t1, w->t2);
    pqi_add(&s4, &s3, &s2);
    pqi_mul(&s1, &p.a1c, &p.a1c, w->t0, w->t1, w->t2); pqi_mul(&s2, &p.cx[0], &s1, w->t0, w->t1, w->t2);
    pqi_mul(&s1, &p.a2c, &p.a2c, w->t0, w->t1, w->t2); pqi_mul(&s3, &p.cx[1], &s1, w->t0, w->t1, w->t2);
    pqi_add(&s5, &s2, &s3);
    pqi_mul(&s1, &p.a3c, &p.a3c, w->t0, w->t1, w->t2); pqi_mul(&s2, &p.cx[2], &s1, w->t0, w->t1, w->t2);
    pqi_add(&s3, &s5, &s2);
    pqi_sub(&R->v, &s4, &s3, w->t0);

    /* g0..g5 */
    pqi_sub(&s1, &p.u0c, &p.cx[0], w->t0); pqi_mul(&s2, &p.cx[3], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p.cx[1], &p.cx[2], w->t0); pqi_sub(&s3, &p.cx[4], &p.cx[5], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&s1, &s2, &s4);
    pqi_mul(&s2, &p.c[0], &s1, w->t0, w->t1, w->t2); pqi_dbl(&R->g[0], &s2);

    pqi_sub(&s1, &p.u1c, &p.cx[1], w->t0); pqi_mul(&s2, &p.cx[4], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p.cx[2], &p.cx[0], w->t0); pqi_sub(&s3, &p.cx[5], &p.cx[3], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&s1, &s2, &s4);
    pqi_mul(&s2, &p.c[1], &s1, w->t0, w->t1, w->t2); pqi_dbl(&R->g[1], &s2);

    pqi_sub(&s1, &p.u2c, &p.cx[2], w->t0); pqi_mul(&s2, &p.cx[5], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p.cx[0], &p.cx[1], w->t0); pqi_sub(&s3, &p.cx[3], &p.cx[4], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&s1, &s2, &s4);
    pqi_mul(&s2, &p.c[2], &s1, w->t0, w->t1, w->t2); pqi_dbl(&R->g[2], &s2);

    pqi_mul(&s1, &p.c[3], &p.dx3c, w->t0, w->t1, w->t2); pqi_dbl(&R->g[3], &s1);
    pqi_mul(&s1, &p.c[4], &p.dx4c, w->t0, w->t1, w->t2); pqi_dbl(&R->g[4], &s1);
    pqi_mul(&s1, &p.c[5], &p.dx5c, w->t0, w->t1, w->t2); pqi_dbl(&R->g[5], &s1);

    /* Hessian e00..e55 */
    /* e00 = 2*(bx3*(u0b-bx0) + (bx1-bx2)*(bx4-bx5)) - 8*bx0*bx3 */
    pqi_sub(&s1, &p.u0b, &p.bx[0], w->t0); pqi_mul(&s2, &p.bx[3], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p.bx[1], &p.bx[2], w->t0); pqi_sub(&s3, &p.bx[4], &p.bx[5], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&s1, &s2, &s4); pqi_dbl(&s2, &s1);
    pqi_mul(&s1, &p.bx[0], &p.bx[3], w->t0, w->t1, w->t2); pqi_oct(&s3, &s1);
    pqi_sub(&R->e[tri_idx(0,0)], &s2, &s3, w->t0);

    /* e10 = 4*by1*by0*(bx3+bx4-bx5) */
    pqi_mul(&s1, &p.by[1], &p.by[0], w->t0, w->t1, w->t2);
    pqi_add(&s2, &p.bx[3], &p.bx[4]); pqi_sub(&s3, &s2, &p.bx[5], w->t0);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(1,0)], &s2);

    /* e11 */
    pqi_sub(&s1, &p.u1b, &p.bx[1], w->t0); pqi_mul(&s2, &p.bx[4], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p.bx[2], &p.bx[0], w->t0); pqi_sub(&s3, &p.bx[5], &p.bx[3], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&s1, &s2, &s4); pqi_dbl(&s2, &s1);
    pqi_mul(&s1, &p.bx[1], &p.bx[4], w->t0, w->t1, w->t2); pqi_oct(&s3, &s1);
    pqi_sub(&R->e[tri_idx(1,1)], &s2, &s3, w->t0);

    /* e20 = 4*by2*by0*(bx3-bx4+bx5) */
    pqi_mul(&s1, &p.by[2], &p.by[0], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[3], &p.bx[4], w->t0); pqi_add(&s3, &s2, &p.bx[5]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(2,0)], &s2);

    /* e21 = 4*by2*by1*(bx4-bx3+bx5) */
    pqi_mul(&s1, &p.by[2], &p.by[1], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[4], &p.bx[3], w->t0); pqi_add(&s3, &s2, &p.bx[5]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(2,1)], &s2);

    /* e22 */
    pqi_sub(&s1, &p.u2b, &p.bx[2], w->t0); pqi_mul(&s2, &p.bx[5], &s1, w->t0, w->t1, w->t2);
    pqi_sub(&s1, &p.bx[0], &p.bx[1], w->t0); pqi_sub(&s3, &p.bx[3], &p.bx[4], w->t0);
    pqi_mul(&s4, &s1, &s3, w->t0, w->t1, w->t2); pqi_add(&s1, &s2, &s4); pqi_dbl(&s2, &s1);
    pqi_mul(&s1, &p.bx[2], &p.bx[5], w->t0, w->t1, w->t2); pqi_oct(&s3, &s1);
    pqi_sub(&R->e[tri_idx(2,2)], &s2, &s3, w->t0);

    /* e30..e33 */
    pqi_mul(&s1, &p.by[3], &p.by[0], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.u0b, &p.bx[0], w->t0); pqi_sub(&s3, &s2, &p.bx[3], w->t0);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(3,0)], &s2);

    pqi_mul(&s1, &p.by[3], &p.by[1], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[0], &p.bx[2], w->t0); pqi_add(&s3, &s2, &p.bx[4]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(3,1)], &s2);

    pqi_mul(&s1, &p.by[3], &p.by[2], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[0], &p.bx[1], w->t0); pqi_add(&s3, &s2, &p.bx[5]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(3,2)], &s2);

    pqi_dbl(&s1, &p.bdx3); pqi_mul(&s2, &p.bx[3], &p.bx[0], w->t0, w->t1, w->t2); pqi_oct(&s3, &s2);
    pqi_sub(&R->e[tri_idx(3,3)], &s1, &s3, w->t0);

    /* e40..e44 */
    pqi_mul(&s1, &p.by[4], &p.by[0], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[1], &p.bx[2], w->t0); pqi_add(&s3, &s2, &p.bx[3]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(4,0)], &s2);

    pqi_mul(&s1, &p.by[4], &p.by[1], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.u1b, &p.bx[1], w->t0); pqi_sub(&s3, &s2, &p.bx[4], w->t0);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(4,1)], &s2);

    pqi_mul(&s1, &p.by[4], &p.by[2], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[1], &p.bx[0], w->t0); pqi_add(&s3, &s2, &p.bx[5]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(4,2)], &s2);

    pqi_mul(&s1, &p.by[4], &p.by[3], w->t0, w->t1, w->t2);
    pqi_mul(&s2, &s1, &p.a3b, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(4,3)], &s2);

    pqi_dbl(&s1, &p.bdx4); pqi_mul(&s2, &p.bx[4], &p.bx[1], w->t0, w->t1, w->t2); pqi_oct(&s3, &s2);
    pqi_sub(&R->e[tri_idx(4,4)], &s1, &s3, w->t0);

    /* e50..e55 */
    pqi_mul(&s1, &p.by[5], &p.by[0], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[2], &p.bx[1], w->t0); pqi_add(&s3, &s2, &p.bx[3]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(5,0)], &s2);

    pqi_mul(&s1, &p.by[5], &p.by[1], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.bx[2], &p.bx[0], w->t0); pqi_add(&s3, &s2, &p.bx[4]);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(5,1)], &s2);

    pqi_mul(&s1, &p.by[5], &p.by[2], w->t0, w->t1, w->t2);
    pqi_sub(&s2, &p.u2b, &p.bx[2], w->t0); pqi_sub(&s3, &s2, &p.bx[5], w->t0);
    pqi_mul(&s2, &s1, &s3, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(5,2)], &s2);

    pqi_mul(&s1, &p.by[5], &p.by[3], w->t0, w->t1, w->t2);
    pqi_mul(&s2, &s1, &p.a2b, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(5,3)], &s2);

    pqi_mul(&s1, &p.by[5], &p.by[4], w->t0, w->t1, w->t2);
    pqi_mul(&s2, &s1, &p.a1b, w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(5,4)], &s2);

    pqi_dbl(&s1, &p.bdx5); pqi_mul(&s2, &p.bx[5], &p.bx[2], w->t0, w->t1, w->t2); pqi_oct(&s3, &s2);
    pqi_sub(&R->e[tri_idx(5,5)], &s1, &s3, w->t0);

    pqi_clear(&s1); pqi_clear(&s2); pqi_clear(&s3); pqi_clear(&s4); pqi_clear(&s5);
    cf_pre_clear(&p);
}

static void eval_eulera2_cf(PJet *R, Workspace *w) {
    CFPre p; cf_pre_init(&p); cf_pre_compute(&p, w);
    PQI s1, s2, s3, s012;
    pqi_init(&s1); pqi_init(&s2); pqi_init(&s3); pqi_init(&s012);

    pqi_mul(&s1, &p.c[0], &p.c[1], w->t0, w->t1, w->t2); pqi_mul(&s2, &s1, &p.c[2], w->t0, w->t1, w->t2);
    pqi_dbl(&s3, &s2);
    pqi_mul(&s1, &p.c[0], &p.a1c, w->t0, w->t1, w->t2); pqi_mul(&s2, &p.c[1], &p.a2c, w->t0, w->t1, w->t2);
    pqi_add(&s012, &s1, &s2);
    pqi_mul(&s1, &p.c[2], &p.a3c, w->t0, w->t1, w->t2); pqi_add(&s2, &s012, &s1);
    pqi_add(&R->v, &s3, &s2);

    pqi_mul(&s1, &p.c[1], &p.c[2], w->t0, w->t1, w->t2); pqi_dbl(&s2, &s1); pqi_add(&s3, &s2, &p.a1c);
    pqi_add(&s1, &p.c[1], &p.c[2]); pqi_mul(&s2, &p.c[0], &s1, w->t0, w->t1, w->t2); pqi_dbl(&s1, &s2);
    pqi_add(&R->g[0], &s3, &s1);

    pqi_mul(&s1, &p.c[0], &p.c[2], w->t0, w->t1, w->t2); pqi_dbl(&s2, &s1); pqi_add(&s3, &s2, &p.a2c);
    pqi_add(&s1, &p.c[0], &p.c[2]); pqi_mul(&s2, &p.c[1], &s1, w->t0, w->t1, w->t2); pqi_dbl(&s1, &s2);
    pqi_add(&R->g[1], &s3, &s1);

    pqi_mul(&s1, &p.c[0], &p.c[1], w->t0, w->t1, w->t2); pqi_dbl(&s2, &s1); pqi_add(&s3, &s2, &p.a3c);
    pqi_add(&s1, &p.c[0], &p.c[1]); pqi_mul(&s2, &p.c[2], &s1, w->t0, w->t1, w->t2); pqi_dbl(&s1, &s2);
    pqi_add(&R->g[2], &s3, &s1);

    pqi_mul(&s1, &p.c[0], &p.c[3], w->t0, w->t1, w->t2); pqi_dbl(&s2, &s1); pqi_neg(&R->g[3], &s2, w->t0);
    pqi_mul(&s1, &p.c[1], &p.c[4], w->t0, w->t1, w->t2); pqi_dbl(&s2, &s1); pqi_neg(&R->g[4], &s2, w->t0);
    pqi_mul(&s1, &p.c[2], &p.c[5], w->t0, w->t1, w->t2); pqi_dbl(&s2, &s1); pqi_neg(&R->g[5], &s2, w->t0);

    for (int m = 0; m < N_TRI; m++) pqi_set_zero(&R->e[m]);
    pqi_add(&s1, &p.by[0], &p.by[1]); pqi_add(&s2, &s1, &p.by[2]); pqi_dbl(&s012, &s2);
    pqi_add(&s1, &p.by[1], &p.by[2]); pqi_dbl(&R->e[tri_idx(0,0)], &s1);
    pqi_set(&R->e[tri_idx(1,0)], &s012);
    pqi_add(&s1, &p.by[0], &p.by[2]); pqi_dbl(&R->e[tri_idx(1,1)], &s1);
    pqi_set(&R->e[tri_idx(2,0)], &s012);
    pqi_set(&R->e[tri_idx(2,1)], &s012);
    pqi_add(&s1, &p.by[0], &p.by[1]); pqi_dbl(&R->e[tri_idx(2,2)], &s1);

    pqi_dbl(&s1, &p.by[3]); pqi_neg(&R->e[tri_idx(3,0)], &s1, w->t0);
    pqi_dbl(&s1, &p.by[0]); pqi_neg(&R->e[tri_idx(3,3)], &s1, w->t0);
    pqi_dbl(&s1, &p.by[4]); pqi_neg(&R->e[tri_idx(4,1)], &s1, w->t0);
    pqi_dbl(&s1, &p.by[1]); pqi_neg(&R->e[tri_idx(4,4)], &s1, w->t0);
    pqi_dbl(&s1, &p.by[5]); pqi_neg(&R->e[tri_idx(5,2)], &s1, w->t0);
    pqi_dbl(&s1, &p.by[2]); pqi_neg(&R->e[tri_idx(5,5)], &s1, w->t0);

    pqi_clear(&s1); pqi_clear(&s2); pqi_clear(&s3); pqi_clear(&s012);
    cf_pre_clear(&p);
}

static void eval_d4_cf(PJet *R, Workspace *w, int k) {
    static const int perm[3][6] = {
        {0, 1, 2, 3, 4, 5},
        {1, 2, 0, 4, 5, 3},
        {2, 0, 1, 5, 3, 4},
    };
    const int *q = perm[k];
    int i0 = q[0], i1 = q[1], i2 = q[2], i3 = q[3], i4 = q[4], i5 = q[5];
    CFPre p; cf_pre_init(&p); cf_pre_compute(&p, w);
    PQI s1, s2, s3;
    pqi_init(&s1); pqi_init(&s2); pqi_init(&s3);

    const PQI *dxc = (k == 0) ? &p.dx3c : (k == 1 ? &p.dx4c : &p.dx5c);
    const PQI *ub  = (k == 0) ? &p.u0b  : (k == 1 ? &p.u1b  : &p.u2b);
    const PQI *a3c = (k == 0) ? &p.a3c  : (k == 1 ? &p.a1c  : &p.a2c);
    const PQI *a2c = (k == 0) ? &p.a2c  : (k == 1 ? &p.a3c  : &p.a1c);
    const PQI *a3b = (k == 0) ? &p.a3b  : (k == 1 ? &p.a1b  : &p.a2b);
    const PQI *a2b = (k == 0) ? &p.a2b  : (k == 1 ? &p.a3b  : &p.a1b);

    pqi_set(&R->v, dxc);
    /* g[i0] = 2*c[i0]*(cx[i1]+cx[i2]+cx[i4]+cx[i5] - 2*cx[i0] - 2*cx[i3]) */
    pqi_add(&s1, &p.cx[i1], &p.cx[i2]); pqi_add(&s2, &p.cx[i4], &p.cx[i5]); pqi_add(&s3, &s1, &s2);
    pqi_dbl(&s1, &p.cx[i0]); pqi_sub(&s2, &s3, &s1, w->t0);
    pqi_dbl(&s1, &p.cx[i3]); pqi_sub(&s3, &s2, &s1, w->t0);
    pqi_mul(&s1, &p.c[i0], &s3, w->t0, w->t1, w->t2); pqi_dbl(&R->g[i0], &s1);

    pqi_sub(&s1, &p.cx[i0], &p.cx[i2], w->t0); pqi_add(&s2, &s1, &p.cx[i4]);
    pqi_mul(&s1, &p.c[i1], &s2, w->t0, w->t1, w->t2); pqi_dbl(&R->g[i1], &s1);

    pqi_sub(&s1, &p.cx[i0], &p.cx[i1], w->t0); pqi_add(&s2, &s1, &p.cx[i5]);
    pqi_mul(&s1, &p.c[i2], &s2, w->t0, w->t1, w->t2); pqi_dbl(&R->g[i2], &s1);

    pqi_mul(&s1, &p.c[i3], &p.cx[i0], w->t0, w->t1, w->t2); pqi_quad(&s2, &s1); pqi_neg(&R->g[i3], &s2, w->t0);
    pqi_mul(&s1, &p.c[i4], a3c, w->t0, w->t1, w->t2); pqi_dbl(&R->g[i4], &s1);
    pqi_mul(&s1, &p.c[i5], a2c, w->t0, w->t1, w->t2); pqi_dbl(&R->g[i5], &s1);

    for (int m = 0; m < N_TRI; m++) pqi_set_zero(&R->e[m]);
    /* e[i0,i0] = 2*(ub - bx[i0] - bx[i3]) - 8*bx[i0] */
    pqi_sub(&s1, ub, &p.bx[i0], w->t0); pqi_sub(&s2, &s1, &p.bx[i3], w->t0); pqi_dbl(&s1, &s2);
    pqi_oct(&s2, &p.bx[i0]); pqi_sub(&R->e[tri_idx(i0,i0)], &s1, &s2, w->t0);

    pqi_mul(&s1, &p.by[i1], &p.by[i0], w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(i1,i0)], &s1);
    pqi_sub(&s1, &p.bx[i0], &p.bx[i2], w->t0); pqi_add(&s2, &s1, &p.bx[i4]); pqi_dbl(&R->e[tri_idx(i1,i1)], &s2);

    pqi_mul(&s1, &p.by[i2], &p.by[i0], w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(i2,i0)], &s1);
    pqi_mul(&s1, &p.by[i2], &p.by[i1], w->t0, w->t1, w->t2); pqi_quad(&s2, &s1); pqi_neg(&R->e[tri_idx(i2,i1)], &s2, w->t0);
    pqi_sub(&s1, &p.bx[i0], &p.bx[i1], w->t0); pqi_add(&s2, &s1, &p.bx[i5]); pqi_dbl(&R->e[tri_idx(i2,i2)], &s2);

    pqi_mul(&s1, &p.by[i3], &p.by[i0], w->t0, w->t1, w->t2); pqi_oct(&s2, &s1); pqi_neg(&R->e[tri_idx(i3,i0)], &s2, w->t0);
    pqi_quad(&s1, &p.bx[i0]); pqi_neg(&R->e[tri_idx(i3,i3)], &s1, w->t0);

    pqi_mul(&s1, &p.by[i4], &p.by[i0], w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(i4,i0)], &s1);
    pqi_mul(&s1, &p.by[i4], &p.by[i1], w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(i4,i1)], &s1);
    pqi_dbl(&R->e[tri_idx(i4,i4)], a3b);

    pqi_mul(&s1, &p.by[i5], &p.by[i0], w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(i5,i0)], &s1);
    pqi_mul(&s1, &p.by[i5], &p.by[i2], w->t0, w->t1, w->t2); pqi_quad(&R->e[tri_idx(i5,i2)], &s1);
    pqi_mul(&s1, &p.by[i5], &p.by[i4], w->t0, w->t1, w->t2); pqi_quad(&s2, &s1); pqi_neg(&R->e[tri_idx(i5,i4)], &s2, w->t0);
    pqi_dbl(&R->e[tri_idx(i5,i5)], a2b);

    pqi_clear(&s1); pqi_clear(&s2); pqi_clear(&s3);
    cf_pre_clear(&p);
}

/* ------------------ Full walk: pFuseNodesTS ------------------ */

/* Runs full pFuseNodesTS on current workspace box (w->cq, w->wp).
 * Returns:
 *   0 = guard failure (fail_node written if non-NULL)
 *   1 = walk OK, slack <= 0 (SLACK fail)
 *   2 = walk OK, slack > 0 (PASS!)
 * Also writes out_vlo_d, out_sum2_d, out_r_d, out_slack_d (approx doubles in real units)
 * and exact absE into w->absE_parent if store_absE != 0. */
int pbhr_run_full(Workspace *w, const DagTemplate *dag, int store_absE,
                  double *out_slack_d, int *out_fail_node) {
    int n_nodes = dag->n_nodes;
    for (int idx = 0; idx < n_nodes; idx++) {
        const DagNode *nd = &dag->nodes[idx];
        PJet *R = &w->jets[idx];
        int op = nd->op;

        if (op == 0 || op == 7) {
            pqi_set(&R->v, &nd->const_v);
            for (int i = 0; i < N_DIM; i++) pqi_set_zero(&R->g[i]);
            for (int k = 0; k < N_TRI; k++) pqi_set_zero(&R->e[k]);
        } else if (op == 1) {
            int k = nd->a;
            pqi_set(&R->v, &w->cq[k]);
            for (int i = 0; i < N_DIM; i++) {
                if (i == k) {
                    mpz_set(R->g[i].lo, g_PS);
                    mpz_set(R->g[i].hi, g_PS);
                } else {
                    pqi_set_zero(&R->g[i]);
                }
            }
            for (int m = 0; m < N_TRI; m++) pqi_set_zero(&R->e[m]);
        } else if (op == 2) {
            const PJet *A = &w->jets[nd->a];
            const PJet *B = &w->jets[nd->b];
            pqi_add(&R->v, &A->v, &B->v);
            for (int i = 0; i < N_DIM; i++) pqi_add(&R->g[i], &A->g[i], &B->g[i]);
            for (int m = 0; m < N_TRI; m++) pqi_add(&R->e[m], &A->e[m], &B->e[m]);
        } else if (op == 3) {
            const PJet *A = &w->jets[nd->a];
            const PJet *B = &w->jets[nd->b];
            pqi_sub(&R->v, &A->v, &B->v, w->t0);
            for (int i = 0; i < N_DIM; i++) pqi_sub(&R->g[i], &A->g[i], &B->g[i], w->t0);
            for (int m = 0; m < N_TRI; m++) pqi_sub(&R->e[m], &A->e[m], &B->e[m], w->t0);
        } else if (op == 4) {
            const PJet *A = &w->jets[nd->a];
            const PJet *B = &w->jets[nd->b];
            int b_const = 1, a_const = 1;
            for (int i = 0; i < N_DIM; i++) if (!pqi_is_zero(&B->g[i])) { b_const = 0; break; }
            if (b_const) for (int m = 0; m < N_TRI; m++) if (!pqi_is_zero(&B->e[m])) { b_const = 0; break; }
            if (!b_const) {
                for (int i = 0; i < N_DIM; i++) if (!pqi_is_zero(&A->g[i])) { a_const = 0; break; }
                if (a_const) for (int m = 0; m < N_TRI; m++) if (!pqi_is_zero(&A->e[m])) { a_const = 0; break; }
            }
            if (b_const || a_const) {
                const PJet *X = b_const ? A : B;
                const PJet *K = b_const ? B : A;
                pqi_mul(&R->v, &X->v, &K->v, w->t0, w->t1, w->t2);
                for (int i = 0; i < N_DIM; i++) pqi_mul(&R->g[i], &K->v, &X->g[i], w->t0, w->t1, w->t2);
                for (int m = 0; m < N_TRI; m++) pqi_mul(&R->e[m], &K->v, &X->e[m], w->t0, w->t1, w->t2);
                continue;
            }
            p_vb_jet(&w->va, w->wp, A, w);
            p_vb_jet(&w->vb, w->wp, B, w);
            p_pb_jet(w->pa, w->wp, A, w);
            p_pb_jet(w->pb, w->wp, B, w);

            pqi_mul(&R->v, &A->v, &B->v, w->t0, w->t1, w->t2);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&w->p0, &A->v, &B->g[i], w->t0, w->t1, w->t2);
                pqi_mul(&w->p1, &B->v, &A->g[i], w->t0, w->t1, w->t2);
                pqi_add(&R->g[i], &w->p0, &w->p1);
            }
            for (int i = 0; i < N_DIM; i++) {
                for (int j = 0; j <= i; j++) {
                    int m = tri_idx(i, j);
                    pqi_mul(&w->p0, &w->va, &B->e[m], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p1, &w->pb[i], &w->pa[j], w->t0, w->t1, w->t2);
                    pqi_add(&w->p2, &w->p0, &w->p1);

                    pqi_mul(&w->p0, &w->vb, &A->e[m], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p1, &w->pa[i], &w->pb[j], w->t0, w->t1, w->t2);
                    pqi_add(&w->p3, &w->p0, &w->p1);

                    pqi_add(&R->e[m], &w->p2, &w->p3);
                }
            }
        } else if (op == 5) {
            const PJet *A = &w->jets[nd->a];
            if (!pqi_inv_ok(&A->v)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            p_vb_jet(&w->vb, w->wp, A, w);
            if (!pqi_inv_ok(&w->vb)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            p_pb_jet(w->pa, w->wp, A, w);
            p_inv(&R->v, &A->v, w->t0, w->t1);
            p_inv_first(&w->ufv, &A->v, w);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&R->g[i], &w->ufv, &A->g[i], w->t0, w->t1, w->t2);
            }
            p_inv_first(&w->ufb, &w->vb, w);
            p_inv_second(&w->ct, &w->vb, w);
            for (int i = 0; i < N_DIM; i++) {
                for (int j = 0; j <= i; j++) {
                    int m = tri_idx(i, j);
                    pqi_mul(&w->p0, &w->ct, &w->pa[j], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p1, &w->p0, &w->pa[i], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p2, &w->ufb, &A->e[m], w->t0, w->t1, w->t2);
                    pqi_add(&R->e[m], &w->p1, &w->p2);
                }
            }
        } else if (op == 6) {
            const PJet *A = &w->jets[nd->a];
            p_vb_jet(&w->vb, w->wp, A, w);
            if (!sqrt_bracket_pqi(w->t6, w->t7, &A->v, w->t0, w->t1, w->t2)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            if (!sqrt_bracket_pqi(w->t8, w->t9, &w->vb, w->t0, w->t1, w->t2)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            if (!p_sq_factor_k(&w->ufv, w->t6, w->t7, w->t0, w->t1, &w->p0)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            if (!p_sq_factor_k(&w->ufb, w->t8, w->t9, w->t0, w->t1, &w->p0)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            if (!p_sq_factor_p(&w->p5, &w->vb, w->t0, w->t1, &w->p0)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            /* ct = p_sq_second(V2, VB) = -ufb * p_sq_factor_p(VB) */
            pqi_mul(&w->p6, &w->ufb, &w->p5, w->t0, w->t1, w->t2);
            pqi_neg(&w->ct, &w->p6, w->t0);

            pack_k_bracket(&R->v, w->t6, w->t7, w->t0);
            p_pb_jet(w->pa, w->wp, A, w);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&R->g[i], &w->ufv, &A->g[i], w->t0, w->t1, w->t2);
            }
            for (int i = 0; i < N_DIM; i++) {
                for (int j = 0; j <= i; j++) {
                    int m = tri_idx(i, j);
                    pqi_mul(&w->p0, &w->ct, &w->pa[j], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p1, &w->p0, &w->pa[i], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p2, &w->ufb, &A->e[m], w->t0, w->t1, w->t2);
                    pqi_add(&R->e[m], &w->p1, &w->p2);
                }
            }
        } else if (op == 11) {
            const PJet *A = &w->jets[nd->a];
            if (!p_atan_class_ok(&A->v)) {
                if (out_fail_node) *out_fail_node = idx;
                return 0;
            }
            p_vb_jet(&w->vb, w->wp, A, w);
            p_pb_jet(w->pa, w->wp, A, w);
            atan_first_raw_packed(&w->ufv, &A->v, w);
            atan_first_raw_packed(&w->ufb, &w->vb, w);
            p_cap_tight(&w->ct, &w->vb, w);
            p_atan_value_px(&R->v, &A->v, w);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&R->g[i], &w->ufv, &A->g[i], w->t0, w->t1, w->t2);
            }
            for (int i = 0; i < N_DIM; i++) {
                for (int j = 0; j <= i; j++) {
                    int m = tri_idx(i, j);
                    pqi_mul(&w->p0, &w->ct, &w->pa[j], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p1, &w->p0, &w->pa[i], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p2, &w->ufb, &A->e[m], w->t0, w->t1, w->t2);
                    pqi_add(&R->e[m], &w->p1, &w->p2);
                }
            }
        } else if (op == 20) {
            eval_delta_cf(R, w);
        } else if (op == 21) {
            eval_eulera2_cf(R, w);
        } else if (op == 22) {
            eval_d4_cf(R, w, nd->a);
        } else {
            if (out_fail_node) *out_fail_node = idx;
            return 0;
        }
    }

    const PJet *root = &w->jets[n_nodes - 1];
    p_sum2_g(w->t3, w->wp, root->g, w->t0, w->t1, w->t2);
    p_err_jet(w->t4, w->wp, root, w->t5, w->t0, w->t1, w->t2);
    mpz_cdiv_q_2exp(w->t4, w->t4, 1); /* R_own = halfUp(pErr) */
    mpz_add(w->t5, w->t3, w->t4);     /* infl = sum2 + R_own */
    mpz_sub(w->t6, root->v.lo, w->t5); /* margin = v.lo - infl */

    if (out_slack_d) {
        double m_d = mpz_get_d(w->t6);
        *out_slack_d = ldexp(m_d, -96);
    }
    if (store_absE) {
        for (int m = 0; m < N_TRI; m++) {
            iabs_up(w->absE_parent[m], &root->e[m], w->t0);
        }
    }
    return (mpz_sgn(w->t6) > 0) ? 2 : 1;
}

/* ------------------ Slim walk: pCheckSlimOx under stored w->absE_parent ------------------ */

/* Runs pFuseNodesSlimOx on current workspace box and checks sum2 + halfUp(pErrMat(wp, absE_parent)) < v.lo.
 * Returns:
 *   0 = slim walk guard failure
 *   1 = walk OK, PBHR slack <= 0
 *   2 = walk OK, PBHR slack > 0 (PASS!) */
int pbhr_run_slim_with_parent(Workspace *w, const DagTemplate *dag, double *out_r_ratio_or_margin) {
    int n_nodes = dag->n_nodes;
    for (int idx = 0; idx < n_nodes; idx++) {
        const DagNode *nd = &dag->nodes[idx];
        PSlim *R = &w->slims[idx];
        int op = nd->op;

        if (op == 0 || op == 7) {
            pqi_set(&R->v, &nd->const_v);
            for (int i = 0; i < N_DIM; i++) pqi_set_zero(&R->g[i]);
        } else if (op == 1) {
            int k = nd->a;
            pqi_set(&R->v, &w->cq[k]);
            for (int i = 0; i < N_DIM; i++) {
                if (i == k) {
                    mpz_set(R->g[i].lo, g_PS);
                    mpz_set(R->g[i].hi, g_PS);
                } else {
                    pqi_set_zero(&R->g[i]);
                }
            }
        } else if (op == 2) {
            const PSlim *A = &w->slims[nd->a];
            const PSlim *B = &w->slims[nd->b];
            pqi_add(&R->v, &A->v, &B->v);
            for (int i = 0; i < N_DIM; i++) pqi_add(&R->g[i], &A->g[i], &B->g[i]);
        } else if (op == 3) {
            const PSlim *A = &w->slims[nd->a];
            const PSlim *B = &w->slims[nd->b];
            pqi_sub(&R->v, &A->v, &B->v, w->t0);
            for (int i = 0; i < N_DIM; i++) pqi_sub(&R->g[i], &A->g[i], &B->g[i], w->t0);
        } else if (op == 4) {
            const PSlim *A = &w->slims[nd->a];
            const PSlim *B = &w->slims[nd->b];
            pqi_mul(&R->v, &A->v, &B->v, w->t0, w->t1, w->t2);
            for (int i = 0; i < N_DIM; i++) {
                int agz = pqi_is_zero(&A->g[i]);
                int bgz = pqi_is_zero(&B->g[i]);
                if (agz && bgz) {
                    pqi_set_zero(&R->g[i]);
                } else if (agz) {
                    pqi_mul(&R->g[i], &A->v, &B->g[i], w->t0, w->t1, w->t2);
                } else if (bgz) {
                    pqi_mul(&R->g[i], &B->v, &A->g[i], w->t0, w->t1, w->t2);
                } else {
                    pqi_mul(&w->p0, &A->v, &B->g[i], w->t0, w->t1, w->t2);
                    pqi_mul(&w->p1, &B->v, &A->g[i], w->t0, w->t1, w->t2);
                    pqi_add(&R->g[i], &w->p0, &w->p1);
                }
            }
        } else if (op == 5) {
            const PSlim *A = &w->slims[nd->a];
            if (!pqi_inv_ok(&A->v)) return 0;
            p_slim_vb(&w->vb, w->wp, A, w);
            if (!pqi_inv_ok(&w->vb)) return 0;
            p_inv(&R->v, &A->v, w->t0, w->t1);
            p_inv_first(&w->ufv, &A->v, w);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&R->g[i], &w->ufv, &A->g[i], w->t0, w->t1, w->t2);
            }
        } else if (op == 6) {
            const PSlim *A = &w->slims[nd->a];
            p_slim_vb(&w->vb, w->wp, A, w);
            if (!sqrt_bracket_pqi(w->t6, w->t7, &A->v, w->t0, w->t1, w->t2)) return 0;
            if (!sqrt_bracket_pqi(w->t8, w->t9, &w->vb, w->t0, w->t1, w->t2)) return 0;
            if (!p_sq_factor_k(&w->ufv, w->t6, w->t7, w->t0, w->t1, &w->p0)) return 0;
            if (!p_sq_factor_k(&w->ufb, w->t8, w->t9, w->t0, w->t1, &w->p0)) return 0;
            if (!p_sq_factor_p(&w->p5, &w->vb, w->t0, w->t1, &w->p0)) return 0;
            pack_k_bracket(&R->v, w->t6, w->t7, w->t0);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&R->g[i], &w->ufv, &A->g[i], w->t0, w->t1, w->t2);
            }
        } else if (op == 11) {
            const PSlim *A = &w->slims[nd->a];
            if (!(mpz_cmp(g_NEG_PS, A->v.lo) < 0 && mpz_cmp(A->v.hi, g_PS) < 0)) return 0;
            atan_first_raw_packed(&w->ufv, &A->v, w);
            p_atan_value_p(&R->v, &A->v, w);
            for (int i = 0; i < N_DIM; i++) {
                pqi_mul(&R->g[i], &w->ufv, &A->g[i], w->t0, w->t1, w->t2);
            }
        } else {
            return 0;
        }
    }

    const PSlim *root = &w->slims[n_nodes - 1];
    p_sum2_g(w->t3, w->wp, root->g, w->t0, w->t1, w->t2);
    p_err_absE(w->t4, w->wp, w->absE_parent, w->t5, w->t0, w->t1);
    mpz_cdiv_q_2exp(w->t4, w->t4, 1); /* R_pbhr = halfUp(pErrMat) */
    mpz_add(w->t5, w->t3, w->t4);
    mpz_sub(w->t6, root->v.lo, w->t5);
    if (out_r_ratio_or_margin) {
        *out_r_ratio_or_margin = ldexp(mpz_get_d(w->t6), -96);
    }
    return (mpz_sgn(w->t6) > 0) ? 2 : 1;
}

/* ------------------ Exported helpers for Python ctypes ------------------ */

/* Retrieve exact root v.lo, sum2, R_own strings from last pbhr_run_full */
void pbhr_get_last_full_exact(Workspace *w, const DagTemplate *dag,
                              char *vlo_buf, char *sum2_buf, char *rown_buf, int buf_sz) {
    const PJet *root = &w->jets[dag->n_nodes - 1];
    p_sum2_g(w->t3, w->wp, root->g, w->t0, w->t1, w->t2);
    p_err_jet(w->t4, w->wp, root, w->t5, w->t0, w->t1, w->t2);
    mpz_cdiv_q_2exp(w->t4, w->t4, 1);
    char *s1 = mpz_get_str(NULL, 10, root->v.lo);
    char *s2 = mpz_get_str(NULL, 10, w->t3);
    char *s3 = mpz_get_str(NULL, 10, w->t4);
    snprintf(vlo_buf, buf_sz, "%s", s1);
    snprintf(sum2_buf, buf_sz, "%s", s2);
    snprintf(rown_buf, buf_sz, "%s", s3);
    free(s1); free(s2); free(s3);
}

/* Evaluate full check on an x-box given as 12 decimal fraction strings (n/d). */
int pbhr_eval_xbox_full(Workspace *w, const DagTemplate *dag,
                        const char **xlo_n, const char **xlo_d,
                        const char **xhi_n, const char **xhi_d,
                        int store_absE, double *out_slack_d, double *out_max_w) {
    mpq_t xlo[N_DIM], xhi[N_DIM];
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(xlo[i]); mpq_init(xhi[i]);
        mpz_set_str(mpq_numref(xlo[i]), xlo_n[i], 10);
        mpz_set_str(mpq_denref(xlo[i]), xlo_d[i], 10);
        mpq_canonicalize(xlo[i]);
        mpz_set_str(mpq_numref(xhi[i]), xhi_n[i], 10);
        mpz_set_str(mpq_denref(xhi[i]), xhi_d[i], 10);
        mpq_canonicalize(xhi[i]);
    }
    setup_box_from_xbox_mpq(w, xlo, xhi, out_max_w);
    for (int i = 0; i < N_DIM; i++) { mpq_clear(xlo[i]); mpq_clear(xhi[i]); }
    return pbhr_run_full(w, dag, store_absE, out_slack_d, NULL);
}

/* Evaluate full check on a y-box given as 12 decimal fraction strings (n/d). */
int pbhr_eval_ybox_full(Workspace *w, const DagTemplate *dag,
                        const char **ylo_n, const char **ylo_d,
                        const char **yhi_n, const char **yhi_d,
                        int store_absE, double *out_slack_d) {
    mpq_t ylo[N_DIM], yhi[N_DIM];
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(ylo[i]); mpq_init(yhi[i]);
        mpz_set_str(mpq_numref(ylo[i]), ylo_n[i], 10);
        mpz_set_str(mpq_denref(ylo[i]), ylo_d[i], 10);
        mpq_canonicalize(ylo[i]);
        mpz_set_str(mpq_numref(yhi[i]), yhi_n[i], 10);
        mpz_set_str(mpq_denref(yhi[i]), yhi_d[i], 10);
        mpq_canonicalize(yhi[i]);
    }
    setup_box_from_mpq(w, ylo, yhi);
    for (int i = 0; i < N_DIM; i++) { mpq_clear(ylo[i]); mpq_clear(yhi[i]); }
    return pbhr_run_full(w, dag, store_absE, out_slack_d, NULL);
}

/* Compute exact R_pbhr (double in real units) for current box under w->absE_parent,
 * and check slim pass. */
int pbhr_eval_ybox_slim(Workspace *w, const DagTemplate *dag,
                        const char **ylo_n, const char **ylo_d,
                        const char **yhi_n, const char **yhi_d,
                        double *out_margin_d) {
    mpq_t ylo[N_DIM], yhi[N_DIM];
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(ylo[i]); mpq_init(yhi[i]);
        mpz_set_str(mpq_numref(ylo[i]), ylo_n[i], 10);
        mpz_set_str(mpq_denref(ylo[i]), ylo_d[i], 10);
        mpq_canonicalize(ylo[i]);
        mpz_set_str(mpq_numref(yhi[i]), yhi_n[i], 10);
        mpz_set_str(mpq_denref(yhi[i]), yhi_d[i], 10);
        mpq_canonicalize(yhi[i]);
    }
    setup_box_from_mpq(w, ylo, yhi);
    for (int i = 0; i < N_DIM; i++) { mpq_clear(ylo[i]); mpq_clear(yhi[i]); }
    return pbhr_run_slim_with_parent(w, dag, out_margin_d);
}

/* Adaptive bisection of a y-box under w->absE_parent (exact mirror of close_subbox_under_parent).
 * Returns n_leaves (1..max_leaves) on success, or -1 if > max_leaves needed. */
typedef struct {
    mpq_t lo[N_DIM];
    mpq_t hi[N_DIM];
} YBox;

int pbhr_close_ybox_under_parent(Workspace *w, const DagTemplate *dag,
                                 const char **ylo_n, const char **ylo_d,
                                 const char **yhi_n, const char **yhi_d,
                                 int max_leaves) {
    int cap = max_leaves + 4;
    YBox *stack = (YBox *)calloc((size_t)cap, sizeof(YBox));
    int top = 0;
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(stack[0].lo[i]); mpq_init(stack[0].hi[i]);
        mpz_set_str(mpq_numref(stack[0].lo[i]), ylo_n[i], 10);
        mpz_set_str(mpq_denref(stack[0].lo[i]), ylo_d[i], 10);
        mpq_canonicalize(stack[0].lo[i]);
        mpz_set_str(mpq_numref(stack[0].hi[i]), yhi_n[i], 10);
        mpz_set_str(mpq_denref(stack[0].hi[i]), yhi_d[i], 10);
        mpq_canonicalize(stack[0].hi[i]);
    }
    top = 1;
    int accepted = 0;
    int ok = 1;
    mpq_t mid, wcur, wbest;
    mpq_init(mid); mpq_init(wcur); mpq_init(wbest);

    while (top > 0) {
        if (accepted + top > max_leaves) {
            ok = 0;
            break;
        }
        top--;
        YBox cur = stack[top]; /* take ownership of mpq_ts */

        setup_box_from_mpq(w, cur.lo, cur.hi);
        int rc = pbhr_run_slim_with_parent(w, dag, NULL);
        if (rc == 2) {
            accepted++;
            for (int i = 0; i < N_DIM; i++) { mpq_clear(cur.lo[i]); mpq_clear(cur.hi[i]); }
            continue;
        }
        /* Need to split widest axis */
        if (accepted + top + 2 > max_leaves) {
            for (int i = 0; i < N_DIM; i++) { mpq_clear(cur.lo[i]); mpq_clear(cur.hi[i]); }
            ok = 0;
            break;
        }
        int ax = 0;
        mpq_sub(wbest, cur.hi[0], cur.lo[0]);
        for (int i = 1; i < N_DIM; i++) {
            mpq_sub(wcur, cur.hi[i], cur.lo[i]);
            if (mpq_cmp(wcur, wbest) > 0) {
                mpq_set(wbest, wcur);
                ax = i;
            }
        }
        mpq_add(mid, cur.lo[ax], cur.hi[ax]);
        mpq_div_2exp(mid, mid, 1);

        /* Push right child then left child */
        YBox *rbox = &stack[top++];
        YBox *lbox = &stack[top++];
        for (int i = 0; i < N_DIM; i++) {
            mpq_init(rbox->lo[i]); mpq_init(rbox->hi[i]);
            mpq_init(lbox->lo[i]); mpq_init(lbox->hi[i]);
            mpq_set(rbox->lo[i], (i == ax) ? mid : cur.lo[i]);
            mpq_set(rbox->hi[i], cur.hi[i]);
            mpq_set(lbox->lo[i], cur.lo[i]);
            mpq_set(lbox->hi[i], (i == ax) ? mid : cur.hi[i]);
        }
        for (int i = 0; i < N_DIM; i++) { mpq_clear(cur.lo[i]); mpq_clear(cur.hi[i]); }
    }

    while (top > 0) {
        top--;
        for (int i = 0; i < N_DIM; i++) {
            mpq_clear(stack[top].lo[i]);
            mpq_clear(stack[top].hi[i]);
        }
    }
    mpq_clear(mid); mpq_clear(wcur); mpq_clear(wbest);
    free(stack);
    return ok ? accepted : -1;
}

/* Same adaptive bisection in x-space (bisects widest x-axis, converts each leaf to outer y-box),
 * which mirrors the Lean PosTree6 x-space cover directly! */
int pbhr_close_xbox_under_parent(Workspace *w, const DagTemplate *dag,
                                 const char **xlo_n, const char **xlo_d,
                                 const char **xhi_n, const char **xhi_d,
                                 int max_leaves) {
    int cap = max_leaves + 4;
    YBox *stack = (YBox *)calloc((size_t)cap, sizeof(YBox));
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(stack[0].lo[i]); mpq_init(stack[0].hi[i]);
        mpz_set_str(mpq_numref(stack[0].lo[i]), xlo_n[i], 10);
        mpz_set_str(mpq_denref(stack[0].lo[i]), xlo_d[i], 10);
        mpq_canonicalize(stack[0].lo[i]);
        mpz_set_str(mpq_numref(stack[0].hi[i]), xhi_n[i], 10);
        mpz_set_str(mpq_denref(stack[0].hi[i]), xhi_d[i], 10);
        mpq_canonicalize(stack[0].hi[i]);
    }
    int top = 1;
    int accepted = 0;
    int ok = 1;
    mpq_t mid, wcur, wbest;
    mpq_init(mid); mpq_init(wcur); mpq_init(wbest);

    while (top > 0) {
        if (accepted + top > max_leaves) {
            ok = 0;
            break;
        }
        top--;
        YBox cur = stack[top];
        setup_box_from_xbox_mpq(w, cur.lo, cur.hi, NULL);
        int rc = pbhr_run_slim_with_parent(w, dag, NULL);
        if (rc == 2) {
            accepted++;
            for (int i = 0; i < N_DIM; i++) { mpq_clear(cur.lo[i]); mpq_clear(cur.hi[i]); }
            continue;
        }
        if (accepted + top + 2 > max_leaves) {
            for (int i = 0; i < N_DIM; i++) { mpq_clear(cur.lo[i]); mpq_clear(cur.hi[i]); }
            ok = 0;
            break;
        }
        int ax = 0;
        mpq_sub(wbest, cur.hi[0], cur.lo[0]);
        for (int i = 1; i < N_DIM; i++) {
            mpq_sub(wcur, cur.hi[i], cur.lo[i]);
            if (mpq_cmp(wcur, wbest) > 0) {
                mpq_set(wbest, wcur);
                ax = i;
            }
        }
        mpq_add(mid, cur.lo[ax], cur.hi[ax]);
        mpq_div_2exp(mid, mid, 1);

        YBox *rbox = &stack[top++];
        YBox *lbox = &stack[top++];
        for (int i = 0; i < N_DIM; i++) {
            mpq_init(rbox->lo[i]); mpq_init(rbox->hi[i]);
            mpq_init(lbox->lo[i]); mpq_init(lbox->hi[i]);
            mpq_set(rbox->lo[i], (i == ax) ? mid : cur.lo[i]);
            mpq_set(rbox->hi[i], cur.hi[i]);
            mpq_set(lbox->lo[i], cur.lo[i]);
            mpq_set(lbox->hi[i], (i == ax) ? mid : cur.hi[i]);
        }
        for (int i = 0; i < N_DIM; i++) { mpq_clear(cur.lo[i]); mpq_clear(cur.hi[i]); }
    }

    while (top > 0) {
        top--;
        for (int i = 0; i < N_DIM; i++) {
            mpq_clear(stack[top].lo[i]);
            mpq_clear(stack[top].hi[i]);
        }
    }
    mpq_clear(mid); mpq_clear(wcur); mpq_clear(wbest);
    free(stack);
    return ok ? accepted : -1;
}

/* Evaluate full SymK2S on exact rational y-box and also return exact pPB monotonicity mask!
 * mono_mask:
 *   bit (2*i)   = 1 iff 0 < (pPB wp root i).lo  (strictly increasing in y_i -> pin lo!)
 *   bit (2*i+1) = 1 iff (pPB wp root i).hi < 0  (strictly decreasing in y_i -> pin hi!)
 */
int ox_eval_ybox_pb(Workspace *w, const DagTemplate *dag,
                    const char **ylo_n, const char **ylo_d,
                    const char **yhi_n, const char **yhi_d,
                    double *out_slack_d, int *out_mono_mask,
                    double *out_pb_lo, double *out_pb_hi,
                    double *out_g_mid, double *out_err_d, int *out_fail_node) {
    mpq_t ylo[N_DIM], yhi[N_DIM];
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(ylo[i]); mpq_init(yhi[i]);
        mpz_set_str(mpq_numref(ylo[i]), ylo_n[i], 10);
        mpz_set_str(mpq_denref(ylo[i]), ylo_d[i], 10);
        mpq_canonicalize(ylo[i]);
        mpz_set_str(mpq_numref(yhi[i]), yhi_n[i], 10);
        mpz_set_str(mpq_denref(yhi[i]), yhi_d[i], 10);
        mpq_canonicalize(yhi[i]);
    }
    setup_box_from_mpq(w, ylo, yhi);
    for (int i = 0; i < N_DIM; i++) { mpq_clear(ylo[i]); mpq_clear(yhi[i]); }
    int rc = pbhr_run_full(w, dag, 0, out_slack_d, out_fail_node);
    if (out_mono_mask) *out_mono_mask = 0;
    if (rc == 0) return 0;

    const PJet *root = &w->jets[dag->n_nodes - 1];
    p_pb_jet(w->pa, w->wp, root, w);
    int mask = 0;
    for (int i = 0; i < N_DIM; i++) {
        if (mpz_sgn(w->pa[i].lo) > 0) mask |= (1 << (2 * i));
        if (mpz_sgn(w->pa[i].hi) < 0) mask |= (1 << (2 * i + 1));
        if (out_pb_lo) out_pb_lo[i] = ldexp(mpz_get_d(w->pa[i].lo), -96);
        if (out_pb_hi) out_pb_hi[i] = ldexp(mpz_get_d(w->pa[i].hi), -96);
        if (out_g_mid) out_g_mid[i] = 0.5 * (ldexp(mpz_get_d(root->g[i].lo), -96) + ldexp(mpz_get_d(root->g[i].hi), -96));
    }
    if (out_mono_mask) *out_mono_mask = mask;
    if (out_err_d) {
        p_err_jet(w->t4, w->wp, root, w->t5, w->t0, w->t1, w->t2);
        mpz_cdiv_q_2exp(w->t4, w->t4, 1);
        *out_err_d = ldexp(mpz_get_d(w->t4), -96);
    }
    return rc;
}

/* Also allow setting a tag-7 node directly with exact packed (lo_int, hi_int) decimal strings! */
void ox_dag_set_node_pqi(DagTemplate *d, int idx, int op, int a, int b,
                         const char *plo_str, const char *phi_str) {
    DagNode *nd = &d->nodes[idx];
    nd->op = op;
    nd->a = a;
    nd->b = b;
    mpz_set_str(nd->const_v.lo, plo_str, 10);
    mpz_set_str(nd->const_v.hi, phi_str, 10);
}

/* Extended bit-exact readout of PJet (v, g, e[21], pPB) for ConcaveSplit & QuadCert */
int lp_eval_ybox_ext(Workspace *w, const DagTemplate *dag,
                     const char **ylo_n, const char **ylo_d,
                     const char **yhi_n, const char **yhi_d,
                     double *out_slack_d, int *out_mono_mask, int *out_conc_mask,
                     double *out_v_lo, double *out_g_lo, double *out_g_hi,
                     double *out_pb_lo, double *out_pb_hi,
                     double *out_e_lo, double *out_e_hi, int *out_fail_node) {
    mpq_t ylo[N_DIM], yhi[N_DIM];
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(ylo[i]); mpq_init(yhi[i]);
        mpz_set_str(mpq_numref(ylo[i]), ylo_n[i], 10);
        mpz_set_str(mpq_denref(ylo[i]), ylo_d[i], 10);
        mpq_canonicalize(ylo[i]);
        mpz_set_str(mpq_numref(yhi[i]), yhi_n[i], 10);
        mpz_set_str(mpq_denref(yhi[i]), yhi_d[i], 10);
        mpq_canonicalize(yhi[i]);
    }
    setup_box_from_mpq(w, ylo, yhi);
    for (int i = 0; i < N_DIM; i++) { mpq_clear(ylo[i]); mpq_clear(yhi[i]); }
    int rc = pbhr_run_full(w, dag, 0, out_slack_d, out_fail_node);
    if (out_mono_mask) *out_mono_mask = 0;
    if (out_conc_mask) *out_conc_mask = 0;
    if (rc == 0) return 0;

    const PJet *root = &w->jets[dag->n_nodes - 1];
    p_pb_jet(w->pa, w->wp, root, w);
    int mmask = 0, cmask = 0;
    if (out_v_lo) *out_v_lo = ldexp(mpz_get_d(root->v.lo), -96);
    for (int i = 0; i < N_DIM; i++) {
        if (mpz_sgn(w->pa[i].lo) > 0) mmask |= (1 << (2 * i));
        if (mpz_sgn(w->pa[i].hi) < 0) mmask |= (1 << (2 * i + 1));
        int mii = tri_idx(i, i);
        if (mpz_sgn(root->e[mii].hi) <= 0) cmask |= (1 << i);
        if (out_g_lo) out_g_lo[i] = ldexp(mpz_get_d(root->g[i].lo), -96);
        if (out_g_hi) out_g_hi[i] = ldexp(mpz_get_d(root->g[i].hi), -96);
        if (out_pb_lo) out_pb_lo[i] = ldexp(mpz_get_d(w->pa[i].lo), -96);
        if (out_pb_hi) out_pb_hi[i] = ldexp(mpz_get_d(w->pa[i].hi), -96);
    }
    for (int m = 0; m < N_TRI; m++) {
        if (out_e_lo) out_e_lo[m] = ldexp(mpz_get_d(root->e[m].lo), -96);
        if (out_e_hi) out_e_hi[m] = ldexp(mpz_get_d(root->e[m].hi), -96);
    }
    if (out_mono_mask) *out_mono_mask = mmask;
    if (out_conc_mask) *out_conc_mask = cmask;
    return rc;
}
