/* lp_k2t_emit.c — Bit-exact C+GMP mirror of `LpCompact.Core` for certificate emission.
 * Includes `lp_k2t_fast.c` and exports `lp_eval_ybox_emit` which additionally returns:
 *   - exact pure-Int `pCheckQuadCert` result (`out_quad_ok`), bit-identical to Lean `Core.lean`
 *   - exact `sqrt_bracket_pqi` integer brackets (`out_sqrt_k`: 4 strings per op=6 node, scale 10^12)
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

/* Full bit-exact evaluation + exact QuadCert + exact sqrt bracket extraction for every op=6 node.
 * `out_sqrt_buf`: flat buffer of `max_sqrts * 4 * 64` bytes (4 decimal integer strings per op=6 node,
 *   each up to 63 chars, representing k0, k1, k2, k3 at scale 10^12).
 * `out_n_sqrts`: number of op=6 nodes encountered in DAG order.
 */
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

    /* Extract exact sqrt brackets for every op=6 node in DAG order */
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
