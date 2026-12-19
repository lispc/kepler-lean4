/* lp_k2t_emit.c — Bit-exact C+GMP mirror of `LpCompact.Core` & `sCheckDualChol56` for emission.
 * Includes `lp_k2t_fast.c` and exports:
 *   - `lp_eval_ybox_emit` (unchanged ABI for backward compatibility)
 *   - `lp_eval_ybox_emit_chol`: additionally runs exact pure-Int `2^56` `sCheckDualChol56`
 *     with Barrier-Newton Trust-Region Box SDP optimal `lam1024 : Fin 6 -> Nat` shifts.
 */
#include "lp_k2t_fast.c"

/* Exact bit-for-bit mirror of `LpCompact.Core.pCheckQuadCert` (pure GMP Int, pS = 2^96). */
static int p_check_quad_cert_exact(Workspace *w, const PJet *root, double *out_quad_margin_d) {
    mpz_t tot, Gi, off, Mij, di, num, den, q1, q2, lhs, rhs, cost;
    mpz_inits(tot, Gi, off, Mij, di, num, den, q1, q2, lhs, rhs, cost, NULL);
    mpz_set_ui(tot, 0);

    for (int i = 0; i < N_DIM; i++) {
        if (mpz_sgn(w->wp[i]) <= 0) continue;
        iabs_up(Gi, &root->g[i], num);
        mpz_set_ui(off, 0);
        for (int j = 0; j < N_DIM; j++) {
            if (j == i) continue;
            if (mpz_sgn(w->wp[j]) <= 0) continue;
            int m = (j <= i) ? tri_idx(i, j) : tri_idx(j, i);
            iabs_up(Mij, &root->e[m], num);
            mpz_mul(num, Mij, w->wp[j]);
            mpz_cdiv_q(q1, num, w->wp[i]);
            mpz_add(off, off, q1);
        }
        int mii = tri_idx(i, i);
        mpz_sub(di, root->e[mii].lo, off);

        mpz_mul(lhs, Gi, g_PS);
        mpz_mul(rhs, di, w->wp[i]);
        if (mpz_sgn(di) > 0 && mpz_cmp(lhs, rhs) <= 0) {
            mpz_mul(num, Gi, Gi);
            mpz_mul_2exp(den, di, 1);
            mpz_cdiv_q(cost, num, den);
        } else {
            mpz_mul(num, Gi, w->wp[i]);
            mpz_cdiv_q_2exp(q1, num, 96);
            mpz_mul(num, di, w->wp[i]);
            mpz_mul(num, num, w->wp[i]);
            mpz_fdiv_q_2exp(q2, num, 193); /* 2 * 2^96 * 2^96 = 2^193 */
            mpz_sub(cost, q1, q2);
        }
        mpz_add(tot, tot, cost);
    }

    mpz_sub(num, root->v.lo, tot);
    if (out_quad_margin_d) {
        *out_quad_margin_d = ldexp(mpz_get_d(num), -96);
    }
    int ok = (mpz_sgn(num) > 0) ? 1 : 0;
    mpz_clears(tot, Gi, off, Mij, di, num, den, q1, q2, lhs, rhs, cost, NULL);
    return ok;
}

/* ============================================================================
 * Exact `2^56` `sCheckDualChol56` + Barrier-Newton Trust-Region SDP `lam1024`
 * ============================================================================ */

static mpz_t g56_LAM_SCALE;
static int g56_inited = 0;

static void init56(void) {
    if (g56_inited) return;
    mpz_init_set_ui(g56_LAM_SCALE, 70368744177664ULL); /* 2^46: lam1024 * 2^46 / 2^56 = lam1024 / 1024 */
    g56_inited = 1;
}

static inline void pqi_to_56(mpz_t lo56, mpz_t hi56, const PQI *p) {
    mpz_fdiv_q_2exp(lo56, p->lo, 40);
    mpz_cdiv_q_2exp(hi56, p->hi, 40);
}

static inline void mid_rad_56(mpz_t m, mpz_t r, const mpz_t lo, const mpz_t hi, mpz_t tmp) {
    mpz_add(tmp, lo, hi);
    mpz_fdiv_q_2exp(m, tmp, 1);
    mpz_sub(r, m, lo);
    mpz_sub(tmp, hi, m);
    if (mpz_cmp(tmp, r) > 0) mpz_set(r, tmp);
}

static inline void ceil_div_pos_56(mpz_t out, const mpz_t a, const mpz_t b) {
    if (mpz_sgn(a) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_cdiv_q(out, a, b);
}

static inline void ceil_shift_pos_56(mpz_t out, const mpz_t a, mp_bitcnt_t s) {
    if (mpz_sgn(a) <= 0) { mpz_set_ui(out, 0); return; }
    mpz_cdiv_q_2exp(out, a, s);
}

static inline void bracket_res_56(mpz_t out, const mpz_t target, const mpz_t sLo, const mpz_t sHi, mpz_t t1) {
    mpz_sub(out, target, sLo);
    if (mpz_sgn(out) < 0) mpz_set_ui(out, 0);
    mpz_sub(t1, sHi, target);
    if (mpz_cmp(t1, out) > 0) mpz_set(out, t1);
}

static int check_dual_chol_56_raw(
    const mpz_t vLo, const int act[6], const mpz_t w56[6],
    const mpz_t g_lo[6], const mpz_t g_hi[6],
    const mpz_t e_lo[21], const mpz_t e_hi[21],
    const uint64_t lam1024[6],
    double *out_margin_d
) {
    init56();
    if (mpz_sgn(vLo) <= 0) {
        if (out_margin_d) *out_margin_d = -1e30;
        return 0;
    }
    mpz_t a[6][6], hr[6][6], off[6], lam[6], d[6], l[6][6];
    mpz_t gm[6], rg[6], y[6], pL[6][6], pH[6][6], rres[6][6];
    mpz_t tmp, tmp2, t3, t4, sumL, sumH, rr, totLin, totQ, totSh;
    mpz_inits(tmp, tmp2, t3, t4, sumL, sumH, rr, totLin, totQ, totSh, NULL);
    for (int i = 0; i < 6; i++) {
        mpz_inits(off[i], lam[i], d[i], gm[i], rg[i], y[i], NULL);
        for (int j = 0; j < 6; j++) {
            mpz_inits(a[i][j], hr[i][j], l[i][j], pL[i][j], pH[i][j], rres[i][j], NULL);
        }
    }

    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < i; j++) {
            if (act[i] && act[j]) {
                int m = tri_idx(i, j);
                mid_rad_56(a[i][j], hr[i][j], e_lo[m], e_hi[m], tmp);
                mpz_set(a[j][i], a[i][j]);
                mpz_set(hr[j][i], hr[i][j]);
            }
        }
    }
    for (int i = 0; i < 6; i++) {
        if (!act[i]) continue;
        mpz_set_ui(off[i], 0);
        for (int j = 0; j < 6; j++) {
            if (j == i || !act[j]) continue;
            mpz_mul(tmp, hr[i][j], w56[j]);
            ceil_div_pos_56(tmp2, tmp, w56[i]);
            mpz_add(off[i], off[i], tmp2);
        }
        mpz_mul_ui(lam[i], g56_LAM_SCALE, (unsigned long)lam1024[i]);
        mpz_sub(a[i][i], e_lo[tri_idx(i, i)], off[i]);
        mpz_add(a[i][i], a[i][i], lam[i]);
    }

    int ok = 1;
    for (int i = 0; i < 6; i++) {
        if (!act[i]) { mpz_set_ui(d[i], 1); continue; }
        mpz_set(tmp, a[i][i]);
        for (int k = 0; k < i; k++) {
            if (!act[k]) continue;
            mpz_mul(tmp2, l[i][k], l[i][k]);
            mpz_mul(tmp2, tmp2, d[k]);
            mpz_fdiv_q_2exp(tmp2, tmp2, 56);
            mpz_sub(tmp, tmp, tmp2);
        }
        if (mpz_sgn(tmp) <= 0) { ok = 0; break; }
        mpz_set(d[i], tmp);
        for (int j = i + 1; j < 6; j++) {
            if (!act[j]) continue;
            mpz_set(tmp, a[j][i]);
            for (int k = 0; k < i; k++) {
                if (!act[k]) continue;
                mpz_mul(tmp2, l[j][k], l[i][k]);
                mpz_mul(tmp2, tmp2, d[k]);
                mpz_fdiv_q_2exp(tmp2, tmp2, 56);
                mpz_sub(tmp, tmp, tmp2);
            }
            mpz_mul_2exp(tmp, tmp, 28);
            mpz_fdiv_q(l[j][i], tmp, d[i]);
        }
    }
    if (!ok) {
        if (out_margin_d) *out_margin_d = -1e30;
        goto cleanup;
    }

    for (int i = 0; i < 6; i++) {
        if (!act[i]) continue;
        mid_rad_56(gm[i], rg[i], g_lo[i], g_hi[i], tmp);
        mpz_set(y[i], gm[i]);
        for (int k = 0; k < i; k++) {
            if (!act[k]) continue;
            mpz_mul(tmp, l[i][k], y[k]);
            mpz_fdiv_q_2exp(pL[i][k], tmp, 28);
            mpz_cdiv_q_2exp(pH[i][k], tmp, 28);
            mpz_sub(y[i], y[i], pL[i][k]);
        }
    }

    mpz_set_ui(totLin, 0);
    mpz_set_ui(totQ, 0);
    for (int i = 0; i < 6; i++) {
        if (!act[i]) continue;
        mpz_set(sumL, y[i]);
        mpz_set(sumH, y[i]);
        for (int k = 0; k < i; k++) {
            if (!act[k]) continue;
            mpz_add(sumL, sumL, pL[i][k]);
            mpz_add(sumH, sumH, pH[i][k]);
        }
        bracket_res_56(rr, gm[i], sumL, sumH, tmp);
        mpz_add(rr, rr, rg[i]);
        mpz_mul(rr, rr, w56[i]);
        ceil_shift_pos_56(tmp, rr, 56);
        mpz_add(totLin, totLin, tmp);

        mpz_mul(tmp, y[i], y[i]);
        mpz_mul_2exp(tmp2, d[i], 1);
        ceil_div_pos_56(t3, tmp, tmp2);
        mpz_add(totQ, totQ, t3);
    }

    for (int i = 0; i < 6; i++) {
        if (!act[i]) continue;
        for (int j = i + 1; j < 6; j++) {
            if (!act[j]) continue;
            mpz_set_ui(sumL, 0);
            mpz_set_ui(sumH, 0);
            for (int k = 0; k < i; k++) {
                if (!act[k]) continue;
                mpz_mul(tmp, l[j][k], l[i][k]);
                mpz_mul(tmp, tmp, d[k]);
                mpz_fdiv_q_2exp(t3, tmp, 56);
                mpz_cdiv_q_2exp(t4, tmp, 56);
                mpz_add(sumL, sumL, t3);
                mpz_add(sumH, sumH, t4);
            }
            mpz_mul(tmp, l[j][i], d[i]);
            mpz_fdiv_q_2exp(t3, tmp, 28);
            mpz_cdiv_q_2exp(t4, tmp, 28);
            mpz_add(sumL, sumL, t3);
            mpz_add(sumH, sumH, t4);
            bracket_res_56(rres[j][i], a[j][i], sumL, sumH, tmp);
            mpz_set(rres[i][j], rres[j][i]);
        }
    }

    mpz_set_ui(totSh, 0);
    for (int i = 0; i < 6; i++) {
        if (!act[i]) continue;
        mpz_set(tmp, d[i]);
        for (int k = 0; k < i; k++) {
            if (!act[k]) continue;
            mpz_mul(tmp2, l[i][k], l[i][k]);
            mpz_mul(tmp2, tmp2, d[k]);
            ceil_shift_pos_56(t3, tmp2, 56);
            mpz_add(tmp, tmp, t3);
        }
        for (int j = 0; j < 6; j++) {
            if (j == i || !act[j]) continue;
            mpz_mul(tmp2, rres[i][j], w56[j]);
            ceil_div_pos_56(t3, tmp2, w56[i]);
            mpz_add(tmp, tmp, t3);
        }
        mpz_sub(tmp, tmp, a[i][i]);
        if (mpz_sgn(tmp) < 0) mpz_set_ui(tmp, 0);
        mpz_add(tmp, tmp, lam[i]);
        mpz_mul(tmp, tmp, w56[i]);
        mpz_mul(tmp, tmp, w56[i]);
        ceil_shift_pos_56(t3, tmp, 113);
        mpz_add(totSh, totSh, t3);
    }

    mpz_add(tmp, totLin, totSh);
    mpz_add(tmp, tmp, totQ);
    mpz_sub(tmp2, vLo, tmp);
    if (out_margin_d) *out_margin_d = ldexp(mpz_get_d(tmp2), -56);
    ok = (mpz_cmp(tmp, vLo) < 0) ? 1 : 0;

cleanup:
    mpz_clears(tmp, tmp2, t3, t4, sumL, sumH, rr, totLin, totQ, totSh, NULL);
    for (int i = 0; i < 6; i++) {
        mpz_clears(off[i], lam[i], d[i], gm[i], rg[i], y[i], NULL);
        for (int j = 0; j < 6; j++) {
            mpz_clears(a[i][j], hr[i][j], l[i][j], pL[i][j], pH[i][j], rres[i][j], NULL);
        }
    }
    return ok;
}

static int d_chol_inv(int m, const double A[6][6], double invA[6][6], double *logdet) {
    double L[6][6];
    memset(L, 0, sizeof(L));
    double ld = 0.0;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j <= i; j++) {
            double s = A[i][j];
            for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
            if (i == j) {
                if (!(s > 1e-18)) return 0;
                L[i][i] = sqrt(s);
                ld += 2.0 * log(L[i][i]);
            } else {
                L[i][j] = s / L[j][j];
            }
        }
    }
    if (logdet) *logdet = ld;
    for (int col = 0; col < m; col++) {
        double y[6];
        for (int i = 0; i < m; i++) {
            double s = (i == col) ? 1.0 : 0.0;
            for (int k = 0; k < i; k++) s -= L[i][k] * y[k];
            y[i] = s / L[i][i];
        }
        for (int i = m - 1; i >= 0; i--) {
            double s = y[i];
            for (int k = i + 1; k < m; k++) s -= L[k][i] * invA[k][col];
            invA[i][col] = s / L[i][i];
        }
    }
    return 1;
}

static int d_solve_spd(int m, const double A[6][6], const double b[6], double x[6]) {
    double L[6][6];
    memset(L, 0, sizeof(L));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j <= i; j++) {
            double s = A[i][j];
            for (int k = 0; k < j; k++) s -= L[i][k] * L[j][k];
            if (i == j) {
                if (!(s > 1e-24)) return 0;
                L[i][i] = sqrt(s);
            } else {
                L[i][j] = s / L[j][j];
            }
        }
    }
    double y[6];
    for (int i = 0; i < m; i++) {
        double s = b[i];
        for (int k = 0; k < i; k++) s -= L[i][k] * y[k];
        y[i] = s / L[i][i];
    }
    for (int i = m - 1; i >= 0; i--) {
        double s = y[i];
        for (int k = i + 1; k < m; k++) s -= L[k][i] * x[k];
        x[i] = s / L[i][i];
    }
    return 1;
}

static int solve_dual_chol_56(
    const PJet *root, const mpz_t w56[6],
    uint64_t out_lam[6], double *out_margin_d, double *out_sdp_lb_d
) {
    init56();
    mpz_t vLo, vHi, g_lo[6], g_hi[6], e_lo[21], e_hi[21], tmp, mm, rr;
    mpz_inits(vLo, vHi, tmp, mm, rr, NULL);
    pqi_to_56(vLo, vHi, &root->v);
    int act[6];
    double wd[6], gd[6], rgd[6], ad[6][6], hrd[6][6], offd[6];
    for (int i = 0; i < 6; i++) {
        mpz_inits(g_lo[i], g_hi[i], NULL);
        pqi_to_56(g_lo[i], g_hi[i], &root->g[i]);
        act[i] = (mpz_sgn(w56[i]) > 0) ? 1 : 0;
        wd[i] = ldexp(mpz_get_d(w56[i]), -56);
        mid_rad_56(mm, rr, g_lo[i], g_hi[i], tmp);
        gd[i] = ldexp(mpz_get_d(mm), -56);
        rgd[i] = ldexp(mpz_get_d(rr), -56);
    }
    for (int k = 0; k < 21; k++) {
        mpz_inits(e_lo[k], e_hi[k], NULL);
        pqi_to_56(e_lo[k], e_hi[k], &root->e[k]);
    }
    memset(ad, 0, sizeof(ad)); memset(hrd, 0, sizeof(hrd)); memset(offd, 0, sizeof(offd));
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < i; j++) {
            if (act[i] && act[j]) {
                int m = tri_idx(i, j);
                mid_rad_56(mm, rr, e_lo[m], e_hi[m], tmp);
                ad[i][j] = ad[j][i] = ldexp(mpz_get_d(mm), -56);
                hrd[i][j] = hrd[j][i] = ldexp(mpz_get_d(rr), -56);
            }
        }
    }
    int idx_map[6], m = 0;
    for (int i = 0; i < 6; i++) {
        if (!act[i]) continue;
        for (int j = 0; j < 6; j++) if (j != i && act[j]) offd[i] += hrd[i][j] * wd[j] / wd[i];
        ad[i][i] = ldexp(mpz_get_d(e_lo[tri_idx(i, i)]), -56) - offd[i];
        idx_map[m++] = i;
    }

    memset(out_lam, 0, 6 * sizeof(uint64_t));
    double best_margin = -1e30;
    int best_ok = 0;
    uint64_t best_lam[6] = {0,0,0,0,0,0};

    if (m == 0) {
        best_ok = check_dual_chol_56_raw(vLo, act, w56, g_lo, g_hi, e_lo, e_hi, best_lam, &best_margin);
        if (out_sdp_lb_d) *out_sdp_lb_d = ldexp(mpz_get_d(vLo), -56);
        goto done;
    }

    double As[6][6], gs[6], vLod = ldexp(mpz_get_d(vLo), -56), lin_unc = 0.0;
    for (int p = 0; p < m; p++) {
        int i = idx_map[p];
        gs[p] = wd[i] * gd[i];
        lin_unc += rgd[i] * wd[i];
        for (int q = 0; q < m; q++) {
            int j = idx_map[q];
            As[p][q] = wd[i] * wd[j] * ad[i][j];
        }
    }

    /* Barrier-Newton Trust-Region Box SDP dual:
     *   min_{mu >= 0, As + diag(mu) > 0} 0.5*gs^T (As + diag(mu))^{-1} gs + 0.5*sum(mu) */
    double gersh_mu[6], mu_work[6], M[6][6], invM[6][6], x[6];
    double scale_diag = 1e-6;
    for (int p = 0; p < m; p++) {
        double rs = 0.0;
        for (int q = 0; q < m; q++) if (q != p) rs += fabs(As[p][q]);
        gersh_mu[p] = fmax(0.0, rs - As[p][p]) + 1e-4;
        if (fabs(As[p][p]) > scale_diag) scale_diag = fabs(As[p][p]);
        if (fabs(gs[p]) > scale_diag) scale_diag = fabs(gs[p]);
    }
    memcpy(mu_work, gersh_mu, sizeof(mu_work));
    double taus[5] = { 1e-2 * scale_diag, 1e-3 * scale_diag, 1e-4 * scale_diag, 1e-5 * scale_diag, 1e-6 * scale_diag };
    for (int ti = 0; ti < 5; ti++) {
        double tau = taus[ti];
        for (int it = 0; it < 20; it++) {
            for (int p = 0; p < m; p++) {
                for (int q = 0; q < m; q++) M[p][q] = As[p][q];
                M[p][p] += mu_work[p];
            }
            double ld = 0.0;
            if (!d_chol_inv(m, M, invM, &ld)) break;
            double gMinvG = 0.0, sumMu = 0.0;
            for (int p = 0; p < m; p++) {
                double s = 0.0;
                for (int q = 0; q < m; q++) s -= invM[p][q] * gs[q];
                x[p] = s;
                gMinvG -= gs[p] * s;
                sumMu += mu_work[p];
            }
            double phi = 0.5 * gMinvG + 0.5 * sumMu - tau * ld;
            double grad[6];
            int free_idx[6], nf = 0;
            for (int p = 0; p < m; p++) {
                grad[p] = 0.5 * (1.0 - x[p] * x[p]) - tau * invM[p][p];
                if (mu_work[p] > 1e-12 || grad[p] < 0.0) free_idx[nf++] = p;
            }
            if (nf == 0) break;
            double Hsub[6][6], bsub[6], dsub[6];
            for (int a0 = 0; a0 < nf; a0++) {
                int p = free_idx[a0];
                bsub[a0] = -grad[p];
                for (int b0 = 0; b0 < nf; b0++) {
                    int q = free_idx[b0];
                    Hsub[a0][b0] = x[p] * invM[p][q] * x[q] + tau * invM[p][q] * invM[p][q];
                }
                Hsub[a0][a0] += 1e-10 * (1.0 + scale_diag);
            }
            if (!d_solve_spd(nf, Hsub, bsub, dsub)) break;
            double step[6] = {0,0,0,0,0,0}, max_d = 0.0, dir_deriv = 0.0;
            for (int a0 = 0; a0 < nf; a0++) {
                int p = free_idx[a0];
                step[p] = dsub[a0];
                if (fabs(dsub[a0]) > max_d) max_d = fabs(dsub[a0]);
                dir_deriv += grad[p] * dsub[a0];
            }
            if (max_d < 1e-8 || dir_deriv >= -1e-12) break;
            double alpha = 1.0;
            int accepted = 0;
            for (int ls = 0; ls < 18; ls++) {
                double mn[6], Mn[6][6], invMn[6][6], ldn = 0.0;
                for (int p = 0; p < m; p++) mn[p] = fmax(0.0, mu_work[p] + alpha * step[p]);
                for (int p = 0; p < m; p++) {
                    for (int q = 0; q < m; q++) Mn[p][q] = As[p][q];
                    Mn[p][p] += mn[p];
                }
                if (d_chol_inv(m, Mn, invMn, &ldn)) {
                    double gm2 = 0.0, sm2 = 0.0;
                    for (int p = 0; p < m; p++) {
                        double s = 0.0;
                        for (int q = 0; q < m; q++) s += invMn[p][q] * gs[q];
                        gm2 += gs[p] * s;
                        sm2 += mn[p];
                    }
                    double phin = 0.5 * gm2 + 0.5 * sm2 - tau * ldn;
                    if (phin < phi + 1e-14) {
                        memcpy(mu_work, mn, sizeof(mn));
                        accepted = 1;
                        break;
                    }
                }
                alpha *= 0.5;
            }
            if (!accepted) break;
        }
    }

    double sdp_cost = 1e30;
    for (int p = 0; p < m; p++) {
        for (int q = 0; q < m; q++) M[p][q] = As[p][q];
        M[p][p] += mu_work[p];
    }
    if (d_chol_inv(m, M, invM, NULL)) {
        double gm = 0.0, sm = 0.0;
        for (int p = 0; p < m; p++) {
            double s = 0.0;
            for (int q = 0; q < m; q++) s += invM[p][q] * gs[q];
            gm += gs[p] * s;
            sm += mu_work[p];
        }
        sdp_cost = 0.5 * gm + 0.5 * sm;
    }
    if (out_sdp_lb_d) *out_sdp_lb_d = vLod - lin_unc - sdp_cost;
    if (out_sdp_lb_d && *out_sdp_lb_d < -1e-4 * fmax(1.0, scale_diag)) {
        best_margin = *out_sdp_lb_d;
        goto done;
    }

    double lam_base[6] = {0,0,0,0,0,0};
    for (int p = 0; p < m; p++) {
        int i = idx_map[p];
        lam_base[i] = mu_work[p] / (wd[i] * wd[i]);
    }
    uint64_t cand[6] = {0,0,0,0,0,0};
    double mg = -1e30;
    int ok = check_dual_chol_56_raw(vLo, act, w56, g_lo, g_hi, e_lo, e_hi, cand, &mg);
    if (mg > best_margin) { best_margin = mg; memcpy(best_lam, cand, sizeof(cand)); best_ok = ok; }
    if (ok) goto done;

    double mults[6] = { 1.00, 1.02, 1.05, 1.10, 0.98, 1.25 };
    for (int mi = 0; mi < 6; mi++) {
        double mult = mults[mi];
        for (int i = 0; i < 6; i++) {
            if (!act[i]) { cand[i] = 0; continue; }
            double v = lam_base[i] * mult * 1024.0;
            cand[i] = (v <= 0.0) ? 0 : ((v > 1e12) ? 1000000000000ULL : (uint64_t)ceil(v));
        }
        ok = check_dual_chol_56_raw(vLo, act, w56, g_lo, g_hi, e_lo, e_hi, cand, &mg);
        if (mg > best_margin) { best_margin = mg; memcpy(best_lam, cand, sizeof(cand)); best_ok = ok; }
        if (ok) goto done;
    }

    int bumps[3] = {1, 4, 16};
    for (int bi = 0; bi < 3; bi++) {
        for (int i = 0; i < 6; i++) {
            if (!act[i]) { cand[i] = 0; continue; }
            double v = lam_base[i] * 1024.0;
            cand[i] = ((v <= 0.0) ? 0 : (uint64_t)floor(v)) + (uint64_t)bumps[bi];
        }
        ok = check_dual_chol_56_raw(vLo, act, w56, g_lo, g_hi, e_lo, e_hi, cand, &mg);
        if (mg > best_margin) { best_margin = mg; memcpy(best_lam, cand, sizeof(cand)); best_ok = ok; }
        if (ok) goto done;
    }

    for (int i = 0; i < 6; i++) cand[i] = 0;
    for (int p = 0; p < m; p++) {
        int i = idx_map[p];
        double v = (gersh_mu[p] / (wd[i] * wd[i])) * 1024.0;
        cand[i] = (v <= 0.0) ? 0 : (uint64_t)ceil(v);
    }
    ok = check_dual_chol_56_raw(vLo, act, w56, g_lo, g_hi, e_lo, e_hi, cand, &mg);
    if (mg > best_margin) { best_margin = mg; memcpy(best_lam, cand, sizeof(cand)); best_ok = ok; }

done:
    memcpy(out_lam, best_lam, sizeof(best_lam));
    if (out_margin_d) *out_margin_d = best_margin;
    mpz_clears(vLo, vHi, tmp, mm, rr, NULL);
    for (int i = 0; i < 6; i++) mpz_clears(g_lo[i], g_hi[i], NULL);
    for (int k = 0; k < 21; k++) mpz_clears(e_lo[k], e_hi[k], NULL);
    return best_ok;
}

/* Full bit-exact evaluation + exact QuadCert + exact sqrt bracket extraction for every op=6 node.
 * Preserved ABI for backward compatibility. */
int lp_eval_ybox_emit(Workspace *w, const DagTemplate *dag,
                      const char **ylo_n, const char **ylo_d,
                      const char **yhi_n, const char **yhi_d,
                      double *out_slack_d, int *out_quad_ok, double *out_quad_margin_d,
                      int *out_mono_mask, int *out_conc_mask,
                      double *out_g_lo, double *out_g_hi,
                      double *out_e_lo, double *out_e_hi,
                      char *out_sqrt_buf, int max_sqrts, int *out_n_sqrts,
                      int *out_fail_node) {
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
    if (out_quad_ok) *out_quad_ok = 0;
    if (out_quad_margin_d) *out_quad_margin_d = -1e30;
    if (out_mono_mask) *out_mono_mask = 0;
    if (out_conc_mask) *out_conc_mask = 0;
    if (out_n_sqrts) *out_n_sqrts = 0;
    if (rc == 0) return 0;

    int ns = 0;
    for (int idx = 0; idx < dag->n_nodes; idx++) {
        const DagNode *nd = &dag->nodes[idx];
        if (nd->op == 6) {
            if (ns < max_sqrts && out_sqrt_buf) {
                const PJet *A = &w->jets[nd->a];
                p_vb_jet(&w->vb, w->wp, A, w);
                sqrt_bracket_pqi(w->t6, w->t7, &A->v, w->t0, w->t1, w->t2);
                sqrt_bracket_pqi(w->t8, w->t9, &w->vb, w->t0, w->t1, w->t2);
                mpz_t *ks[4] = { &w->t6, &w->t7, &w->t8, &w->t9 };
                for (int c = 0; c < 4; c++) {
                    char *s = mpz_get_str(NULL, 10, *ks[c]);
                    snprintf(out_sqrt_buf + ((ns * 4 + c) * 64), 64, "%s", s);
                    free(s);
                }
            }
            ns++;
        }
    }
    if (out_n_sqrts) *out_n_sqrts = ns;

    const PJet *root = &w->jets[dag->n_nodes - 1];
    if (out_quad_ok) {
        *out_quad_ok = p_check_quad_cert_exact(w, root, out_quad_margin_d);
    }

    p_pb_jet(w->pa, w->wp, root, w);
    int mmask = 0, cmask = 0;
    for (int i = 0; i < N_DIM; i++) {
        if (mpz_sgn(w->pa[i].lo) >= 0) mmask |= (1 << (2 * i));
        if (mpz_sgn(w->pa[i].hi) <= 0) mmask |= (1 << (2 * i + 1));
        int mii = tri_idx(i, i);
        if (mpz_sgn(root->e[mii].hi) <= 0) cmask |= (1 << i);
        if (out_g_lo) out_g_lo[i] = ldexp(mpz_get_d(root->g[i].lo), -96);
        if (out_g_hi) out_g_hi[i] = ldexp(mpz_get_d(root->g[i].hi), -96);
    }
    for (int m = 0; m < N_TRI; m++) {
        if (out_e_lo) out_e_lo[m] = ldexp(mpz_get_d(root->e[m].lo), -96);
        if (out_e_hi) out_e_hi[m] = ldexp(mpz_get_d(root->e[m].hi), -96);
    }
    if (out_mono_mask) *out_mono_mask = mmask;
    if (out_conc_mask) *out_conc_mask = cmask;
    return rc;
}

/* Extended evaluation including exact `2^56` `sCheckDualChol56` + Trust-Region SDP `lam1024`. */
int lp_eval_ybox_emit_chol(
    Workspace *w, const DagTemplate *dag,
    const char **ylo_n, const char **ylo_d,
    const char **yhi_n, const char **yhi_d,
    double *out_slack_d, int *out_quad_ok, double *out_quad_margin_d,
    int *out_chol_ok, double *out_chol_margin_d, double *out_sdp_lb_d,
    uint64_t *out_lam6,
    int *out_mono_mask, int *out_conc_mask,
    double *out_g_lo, double *out_g_hi,
    double *out_e_lo, double *out_e_hi,
    char *out_sqrt_buf, int max_sqrts, int *out_n_sqrts,
    int *out_fail_node
) {
    init56();
    mpq_t ylo[N_DIM], yhi[N_DIM], diff;
    mpq_init(diff);
    mpz_t w56[N_DIM], ztmp;
    mpz_init(ztmp);
    for (int i = 0; i < N_DIM; i++) {
        mpq_init(ylo[i]); mpq_init(yhi[i]); mpz_init(w56[i]);
        mpz_set_str(mpq_numref(ylo[i]), ylo_n[i], 10);
        mpz_set_str(mpq_denref(ylo[i]), ylo_d[i], 10);
        mpq_canonicalize(ylo[i]);
        mpz_set_str(mpq_numref(yhi[i]), yhi_n[i], 10);
        mpz_set_str(mpq_denref(yhi[i]), yhi_d[i], 10);
        mpq_canonicalize(yhi[i]);
        mpq_sub(diff, yhi[i], ylo[i]);
        mpq_div_2exp(diff, diff, 1);
        if (mpq_sgn(diff) <= 0) mpz_set_ui(w56[i], 0);
        else {
            mpz_mul_2exp(ztmp, mpq_numref(diff), 56);
            mpz_cdiv_q(w56[i], ztmp, mpq_denref(diff));
        }
    }
    setup_box_from_mpq(w, ylo, yhi);
    for (int i = 0; i < N_DIM; i++) { mpq_clear(ylo[i]); mpq_clear(yhi[i]); }
    mpq_clear(diff); mpz_clear(ztmp);

    int rc = pbhr_run_full(w, dag, 0, out_slack_d, out_fail_node);
    if (out_quad_ok) *out_quad_ok = 0;
    if (out_quad_margin_d) *out_quad_margin_d = -1e30;
    if (out_chol_ok) *out_chol_ok = 0;
    if (out_chol_margin_d) *out_chol_margin_d = -1e30;
    if (out_sdp_lb_d) *out_sdp_lb_d = -1e30;
    if (out_mono_mask) *out_mono_mask = 0;
    if (out_conc_mask) *out_conc_mask = 0;
    if (out_n_sqrts) *out_n_sqrts = 0;
    if (rc == 0) {
        for (int i = 0; i < N_DIM; i++) mpz_clear(w56[i]);
        return 0;
    }

    int ns = 0;
    for (int idx = 0; idx < dag->n_nodes; idx++) {
        const DagNode *nd = &dag->nodes[idx];
        if (nd->op == 6) {
            if (ns < max_sqrts && out_sqrt_buf) {
                const PJet *A = &w->jets[nd->a];
                p_vb_jet(&w->vb, w->wp, A, w);
                sqrt_bracket_pqi(w->t6, w->t7, &A->v, w->t0, w->t1, w->t2);
                sqrt_bracket_pqi(w->t8, w->t9, &w->vb, w->t0, w->t1, w->t2);
                mpz_t *ks[4] = { &w->t6, &w->t7, &w->t8, &w->t9 };
                for (int c = 0; c < 4; c++) {
                    char *s = mpz_get_str(NULL, 10, *ks[c]);
                    snprintf(out_sqrt_buf + ((ns * 4 + c) * 64), 64, "%s", s);
                    free(s);
                }
            }
            ns++;
        }
    }
    if (out_n_sqrts) *out_n_sqrts = ns;

    const PJet *root = &w->jets[dag->n_nodes - 1];
    int qok = p_check_quad_cert_exact(w, root, out_quad_margin_d);
    if (out_quad_ok) *out_quad_ok = qok;

    if (out_chol_ok || out_sdp_lb_d || out_chol_margin_d) {
        uint64_t lam[6];
        double cmg = -1e30, slb = -1e30;
        int cok = 0;
        if (rc == 1 && !qok) {
            cok = solve_dual_chol_56(root, w56, lam, &cmg, &slb);
        } else {
            memset(lam, 0, sizeof(lam));
            slb = (rc == 2 && out_slack_d) ? *out_slack_d : (out_quad_margin_d ? *out_quad_margin_d : 0.0);
        }
        if (out_chol_ok) *out_chol_ok = cok;
        if (out_chol_margin_d) *out_chol_margin_d = cmg;
        if (out_sdp_lb_d) *out_sdp_lb_d = slb;
        if (out_lam6) for (int i = 0; i < 6; i++) out_lam6[i] = lam[i];
    }

    p_pb_jet(w->pa, w->wp, root, w);
    int mmask = 0, cmask = 0;
    for (int i = 0; i < N_DIM; i++) {
        if (mpz_sgn(w->pa[i].lo) >= 0) mmask |= (1 << (2 * i));
        if (mpz_sgn(w->pa[i].hi) <= 0) mmask |= (1 << (2 * i + 1));
        int mii = tri_idx(i, i);
        if (mpz_sgn(root->e[mii].hi) <= 0) cmask |= (1 << i);
        if (out_g_lo) out_g_lo[i] = ldexp(mpz_get_d(root->g[i].lo), -96);
        if (out_g_hi) out_g_hi[i] = ldexp(mpz_get_d(root->g[i].hi), -96);
    }
    for (int m = 0; m < N_TRI; m++) {
        if (out_e_lo) out_e_lo[m] = ldexp(mpz_get_d(root->e[m].lo), -96);
        if (out_e_hi) out_e_hi[m] = ldexp(mpz_get_d(root->e[m].hi), -96);
    }
    if (out_mono_mask) *out_mono_mask = mmask;
    if (out_conc_mask) *out_conc_mask = cmask;

    for (int i = 0; i < N_DIM; i++) mpz_clear(w56[i]);
    return rc;
}
