#ifndef CARP_FABER_KRAHN_RUNTIME_H
#define CARP_FABER_KRAHN_RUNTIME_H

#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * carp-faber-krahn / faber_krahn_runtime.h
 *   1. Zero-Float Ring-Z BigInt (`FKBigZ`) & Hardware `__int128` Exact-Q
 *      Proof Certifier for 3D Polyhedral Dirichlet Rayleigh-Faber-Krahn:
 *        - Exact 3-plane integer vertex enumeration & combinatorial CCW cycle
 *          walk + conforming p=3 macro-tetrahedral Rayleigh-Ritz upper bound.
 *        - Exact 2-Tet Coxeter-48 (1/48th O_h simplex) degree-7 -> degree-10
 *          Bernstein-Picone-Barta continuum lower bound on Plato's Octahedron.
 *        - Exact cross-multiplied 300-bit integer proof of:
 *            lam1(P_8^*)^3 * |P_8^*|^2 < lam1(Octahedron)^3 * |Octahedron|^2.
 *   2. Fast Closed-Form Simplex Beta-Integral p-FEM (p = 1..6) Solver &
 *      Shape Optimizer for 3D Convex H-Polyhedra { U_i . x <= 1 }.
 * ============================================================================ */

/* ----------------------------------------------------------------------------
 * PART 1: Minimal Unsigned Zero-Float Multi-Limb Integer (`FKBigU`, base 2^32)
 *         for Exact 300-Bit Cross-Multiplied Cubed Eigenvalue Comparisons
 * ---------------------------------------------------------------------------- */
#define FK_BIG_LIMBS 48

typedef struct {
    uint32_t d[FK_BIG_LIMBS];
    int len;
} FKBigU;

static inline void fkbu_zero(FKBigU* a) {
    memset(a->d, 0, sizeof(a->d));
    a->len = 0;
}

static inline void fkbu_trim(FKBigU* a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
}

static inline void fkbu_from_u128(FKBigU* a, unsigned __int128 v) {
    fkbu_zero(a);
    if (v == 0) return;
    a->d[0] = (uint32_t)(v & 0xFFFFFFFFULL);
    a->d[1] = (uint32_t)((v >> 32) & 0xFFFFFFFFULL);
    a->d[2] = (uint32_t)((v >> 64) & 0xFFFFFFFFULL);
    a->d[3] = (uint32_t)((v >> 96) & 0xFFFFFFFFULL);
    a->len = 4;
    fkbu_trim(a);
}

static inline void fkbu_add(FKBigU* out, const FKBigU* a, const FKBigU* b) {
    FKBigU r;
    fkbu_zero(&r);
    int ml = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; (i < ml || carry != 0) && i < FK_BIG_LIMBS; i++) {
        uint64_t va = (i < a->len) ? (uint64_t)a->d[i] : 0ULL;
        uint64_t vb = (i < b->len) ? (uint64_t)b->d[i] : 0ULL;
        uint64_t s = va + vb + carry;
        r.d[i] = (uint32_t)(s & 0xFFFFFFFFULL);
        carry = s >> 32;
        r.len = i + 1;
    }
    fkbu_trim(&r);
    *out = r;
}

/* Assumes a >= b */
static inline void fkbu_sub(FKBigU* out, const FKBigU* a, const FKBigU* b) {
    FKBigU r;
    fkbu_zero(&r);
    int64_t borrow = 0;
    for (int i = 0; i < a->len && i < FK_BIG_LIMBS; i++) {
        int64_t va = (int64_t)a->d[i];
        int64_t vb = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = va - vb - borrow;
        if (diff < 0) { diff += ((int64_t)1 << 32); borrow = 1; }
        else { borrow = 0; }
        r.d[i] = (uint32_t)diff;
    }
    r.len = a->len;
    fkbu_trim(&r);
    *out = r;
}

static inline void fkbu_mul(FKBigU* out, const FKBigU* a, const FKBigU* b) {
    FKBigU r;
    fkbu_zero(&r);
    if (a->len == 0 || b->len == 0) { *out = r; return; }
    for (int i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < b->len && (i + j) < FK_BIG_LIMBS; j++) {
            uint64_t cur = (uint64_t)r.d[i + j] + (uint64_t)a->d[i] * (uint64_t)b->d[j] + carry;
            r.d[i + j] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        if (i + b->len < FK_BIG_LIMBS) r.d[i + b->len] = (uint32_t)carry;
    }
    r.len = (a->len + b->len < FK_BIG_LIMBS) ? (a->len + b->len) : FK_BIG_LIMBS;
    fkbu_trim(&r);
    *out = r;
}

static inline int fkbu_cmp(const FKBigU* a, const FKBigU* b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static inline double fkbu_to_double(const FKBigU* a) {
    double v = 0.0;
    for (int i = a->len - 1; i >= 0; i--) v = v * 4294967296.0 + (double)a->d[i];
    return v;
}

static inline unsigned __int128 fku_gcd128(unsigned __int128 a, unsigned __int128 b) {
    while (b != 0) { unsigned __int128 t = a % b; a = b; b = t; }
    return a;
}

static inline unsigned __int128 fku_lcm128(unsigned __int128 a, unsigned __int128 b) {
    if (a == 0 || b == 0) return 0;
    return (a / fku_gcd128(a, b)) * b;
}

/* ----------------------------------------------------------------------------
 * PART 2: 100% Zero-Float Ring-Z Exact Integer / Rational Proof Certifier!
 * ---------------------------------------------------------------------------- */
typedef struct { int64_t x, y, z; } FKIV3;

static inline FKIV3 fkiv3(int64_t x, int64_t y, int64_t z) { return (FKIV3){x, y, z}; }

static inline __int128 fkidot(FKIV3 a, FKIV3 b) {
    return (__int128)a.x * b.x + (__int128)a.y * b.y + (__int128)a.z * b.z;
}

static inline FKIV3 fkicross(FKIV3 a, FKIV3 b) {
    return fkiv3(
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    );
}

static inline __int128 fkidet(FKIV3 a, FKIV3 b, FKIV3 c) {
    return (__int128)a.x * ((__int128)b.y * c.z - (__int128)b.z * c.y)
         - (__int128)a.y * ((__int128)b.x * c.z - (__int128)b.z * c.x)
         + (__int128)a.z * ((__int128)b.x * c.y - (__int128)b.y * c.x);
}

static inline int64_t fki_gcd64(int64_t a, int64_t b) {
    uint64_t ua = (a < 0) ? (uint64_t)(-a) : (uint64_t)a;
    uint64_t ub = (b < 0) ? (uint64_t)(-b) : (uint64_t)b;
    while (ub != 0) { uint64_t t = ua % ub; ua = ub; ub = t; }
    return (int64_t)ua;
}

static inline int64_t fki_lcm64(int64_t a, int64_t b) {
    if (a <= 0 || b <= 0) return 0;
    return (a / fki_gcd64(a, b)) * b;
}

/* Exact 9! * a0! a1! a2! a3! / (a0 + a1 + a2 + a3 + 3)! for a0+a1+a2+a3 <= 6 (pure integer!) */
static inline int64_t fk_beta9_int(int a0, int a1, int a2, int a3) {
    static const int64_t f[10] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880};
    int s = a0 + a1 + a2 + a3 + 3;
    int64_t num = 362880LL * f[a0] * f[a1] * f[a2] * f[a3];
    return num / f[s];
}

/* Verify 2-Tet Coxeter-48 (tau = 3/4, N = 7, E = 3 => D = 10) Bernstein-Picone-Barta
 * lower bound lam1(Octahedron) >= lam_num / lam_den in 100% ZERO-FLOAT integer arithmetic!
 *
 * Geometry in rational coordinates cleared by factor 24:
 *   v0 = (0,0,0), v1 = (0,0,1), v2 = (0,1/2,1/2), vm = (0,3/8,3/8), v3 = (1/3,1/3,1/3).
 *   Exact barycentric gradients (100% integer entries!!):
 *     Tet A = (v0, v1, vm, v3): det = -1/8
 *       gA[0] = (  0, -2,  0 )   -- wait: let's compute 3 * g_q in exact integer cross products!
 *   Better yet, compute exact scaled integer gradients directly via 24 * v_k and exact integer det! */
static inline int fk_verify_octahedron_barta_int(
    const int64_t* W204, int64_t lam_num, int64_t lam_den,
    int* out_pos_ok, int* out_flux_ok, int* out_pde_ok
) {
    *out_pos_ok = 0; *out_flux_ok = 0; *out_pde_ok = 0;
    if (lam_num <= 0 || lam_den <= 0) return 0;

    /* 1. Strict positivity of all 204 Bernstein weights on bar(Delta_48) */
    for (int i = 0; i < 204; i++) {
        if (W204[i] < 1) return 0;
    }
    *out_pos_ok = 1;

    /* Build degree-d multi-index tables for d = 0..10 (pure integer indexing) */
    int idx4[11][11][11][11];
    int list4[11][300][4];
    int cnt4[11];
    memset(idx4, -1, sizeof(idx4));
    for (int d = 0; d <= 10; d++) {
        int c = 0;
        for (int i0 = 0; i0 <= d; i0++)
            for (int i1 = 0; i1 <= d - i0; i1++)
                for (int i2 = 0; i2 <= d - i0 - i1; i2++) {
                    int i3 = d - i0 - i1 - i2;
                    idx4[d][i0][i1][i2] = c;
                    list4[d][c][0] = i0; list4[d][c][1] = i1;
                    list4[d][c][2] = i2; list4[d][c][3] = i3;
                    c++;
                }
        cnt4[d] = c;
    }

    int list3_6[32][3];
    int nTri6 = 0;
    for (int j0 = 0; j0 <= 6; j0++)
        for (int j1 = 0; j1 <= 6 - j0; j1++) {
            list3_6[nTri6][0] = j0;
            list3_6[nTri6][1] = j1;
            list3_6[nTri6][2] = 6 - j0 - j1;
            nTri6++;
        }

    /* Map 204 variables to Tet A (120 coeffs) & Tet B (120 coeffs, sharing i0 == 0!) */
    int64_t bA[120], bB[120];
    int nv = 120;
    for (int m = 0; m < 120; m++) bA[m] = W204[m];
    for (int m = 0; m < 120; m++) {
        if (list4[7][m][0] == 0) bB[m] = bA[m];
        else bB[m] = W204[nv++];
    }
    if (nv != 204) return 0;

    /* Exact vertices scaled by S_v = 24:
     *   V0 = (0, 0, 0), V1 = (0, 0, 24), V2 = (0, 12, 12), VM = (0, 9, 9), V3 = (8, 8, 8).
     * For V = S_v * v:
     *   e_q_scaled = S_v * e_q, det_scaled = S_v^3 * det, cross_scaled = S_v^2 * cross.
     *   Therefore grad(lam_q) = cross / det = S_v * cross_scaled / det_scaled!
     *   Let's check S_v * cross_scaled vs det_scaled:
     *     Tet A: det_scaled = 24^3 * (-1/8) = -1728.
     *     Tet B: det_scaled = 24^3 * (-1/24) = -576.
     *   Notice 1728 divides 24 * cross_scaled? Even cleaner: keep exact integer numerator
     *   G_num[q] = 24 * cross_scaled and exact integer denominator D_tet = det_scaled, so
     *   grad(lam_q) = G_num[q] / D_tet with ZERO divisions!! */
    FKIV3 V0 = fkiv3(0, 0, 0), V1 = fkiv3(0, 0, 24), V2 = fkiv3(0, 12, 12);
    FKIV3 VM = fkiv3(0, 9, 9), V3 = fkiv3(8, 8, 8);

    FKIV3 eA1 = fkiv3(V1.x-V0.x, V1.y-V0.y, V1.z-V0.z);
    FKIV3 eA2 = fkiv3(VM.x-V0.x, VM.y-V0.y, VM.z-V0.z);
    FKIV3 eA3 = fkiv3(V3.x-V0.x, V3.y-V0.y, V3.z-V0.z);
    int64_t detA = (int64_t)fkidet(eA1, eA2, eA3);
    if (detA == 0) return 0;
    int64_t sA_sgn = (detA < 0) ? -1 : 1;
    int64_t DA = sA_sgn * detA;
    FKIV3 cA1 = fkicross(eA2, eA3), cA2 = fkicross(eA3, eA1), cA3 = fkicross(eA1, eA2);
    FKIV3 gA_num[4];
    gA_num[1] = fkiv3(sA_sgn * 24 * cA1.x, sA_sgn * 24 * cA1.y, sA_sgn * 24 * cA1.z);
    gA_num[2] = fkiv3(sA_sgn * 24 * cA2.x, sA_sgn * 24 * cA2.y, sA_sgn * 24 * cA2.z);
    gA_num[3] = fkiv3(sA_sgn * 24 * cA3.x, sA_sgn * 24 * cA3.y, sA_sgn * 24 * cA3.z);
    gA_num[0] = fkiv3(-(gA_num[1].x + gA_num[2].x + gA_num[3].x),
                      -(gA_num[1].y + gA_num[2].y + gA_num[3].y),
                      -(gA_num[1].z + gA_num[2].z + gA_num[3].z));

    FKIV3 eB1 = fkiv3(V1.x-V2.x, V1.y-V2.y, V1.z-V2.z);
    FKIV3 eB2 = fkiv3(VM.x-V2.x, VM.y-V2.y, VM.z-V2.z);
    FKIV3 eB3 = fkiv3(V3.x-V2.x, V3.y-V2.y, V3.z-V2.z);
    int64_t detB = (int64_t)fkidet(eB1, eB2, eB3);
    if (detB == 0) return 0;
    int64_t sB_sgn = (detB < 0) ? -1 : 1;
    int64_t DB = sB_sgn * detB;
    FKIV3 cB1 = fkicross(eB2, eB3), cB2 = fkicross(eB3, eB1), cB3 = fkicross(eB1, eB2);
    FKIV3 gB_num[4];
    gB_num[1] = fkiv3(sB_sgn * 24 * cB1.x, sB_sgn * 24 * cB1.y, sB_sgn * 24 * cB1.z);
    gB_num[2] = fkiv3(sB_sgn * 24 * cB2.x, sB_sgn * 24 * cB2.y, sB_sgn * 24 * cB2.z);
    gB_num[3] = fkiv3(sB_sgn * 24 * cB3.x, sB_sgn * 24 * cB3.y, sB_sgn * 24 * cB3.z);
    gB_num[0] = fkiv3(-(gB_num[1].x + gB_num[2].x + gB_num[3].x),
                      -(gB_num[1].y + gB_num[2].y + gB_num[3].y),
                      -(gB_num[1].z + gB_num[2].z + gB_num[3].z));

    if (DA <= 0 || DB <= 0) return 0;

    /* Exact outward normal nA on shared face (V1, VM, V3) pointing away from V0: */
    FKIV3 nA = fkicross(fkiv3(VM.x-V1.x, VM.y-V1.y, VM.z-V1.z),
                        fkiv3(V3.x-V1.x, V3.y-V1.y, V3.z-V1.z));
    if (fkidot(nA, fkiv3(V0.x-V1.x, V0.y-V1.y, V0.z-V1.z)) > 0) {
        nA = fkiv3(-nA.x, -nA.y, -nA.z);
    }
    FKIV3 nB = fkiv3(-nA.x, -nA.y, -nA.z);

    /* 2. Check all 6 * 28 = 168 superharmonic normal-flux triangle Bernstein numerators >= 0! */
    /* Helper: check single-tet mirror face flux >= 0 (since DA, DB > 0, denominator > 0!) */
    struct { const FKIV3* g; const int64_t* b; FKIV3 dir; int opp; } mirrors[5] = {
        {gA_num, bA, fkiv3( 0,  1, -1), 1}, /* Tet A y = z */
        {gA_num, bA, fkiv3( 1, -1,  0), 2}, /* Tet A x = y */
        {gA_num, bA, fkiv3(-1,  0,  0), 3}, /* Tet A x = 0 */
        {gB_num, bB, fkiv3( 0,  1, -1), 1}, /* Tet B y = z */
        {gB_num, bB, fkiv3(-1,  0,  0), 3}  /* Tet B x = 0 */
    };
    for (int f = 0; f < 5; f++) {
        int slots[3], ns = 0;
        for (int q = 0; q < 4; q++) if (q != mirrors[f].opp) slots[ns++] = q;
        __int128 gd[4];
        for (int q = 0; q < 4; q++) gd[q] = fkidot(mirrors[f].g[q], mirrors[f].dir);
        for (int m = 0; m < nTri6; m++) {
            int base[4] = {0, 0, 0, 0};
            base[slots[0]] = list3_6[m][0];
            base[slots[1]] = list3_6[m][1];
            base[slots[2]] = list3_6[m][2];
            __int128 sum = 0;
            for (int q = 0; q < 4; q++) {
                int c[4] = {base[0], base[1], base[2], base[3]};
                c[q]++;
                sum += gd[q] * (__int128)mirrors[f].b[idx4[7][c[0]][c[1]][c[2]]];
            }
            if (sum < 0) return 0;
        }
    }
    /* Shared interface opp 0 = (V1, VM, V3): DB * fluxA_num + DA * fluxB_num >= 0! */
    {
        __int128 gdA[4], gdB[4];
        for (int q = 0; q < 4; q++) {
            gdA[q] = fkidot(gA_num[q], nA);
            gdB[q] = fkidot(gB_num[q], nB);
        }
        for (int m = 0; m < nTri6; m++) {
            int base[4] = {0, list3_6[m][0], list3_6[m][1], list3_6[m][2]};
            __int128 sA = 0, sB = 0;
            for (int q = 0; q < 4; q++) {
                int c[4] = {base[0], base[1], base[2], base[3]};
                c[q]++;
                int id = idx4[7][c[0]][c[1]][c[2]];
                sA += gdA[q] * (__int128)bA[id];
                sB += gdB[q] * (__int128)bB[id];
            }
            if ((__int128)DB * sA + (__int128)DA * sB < 0) return 0;
        }
    }
    *out_flux_ok = 1;

    /* 3. Exact Integer Elevation of (-Delta phi) (deg 5 -> 10) and phi (deg 7 -> 10) on Tet A & Tet B!
     * Notice:
     *   - (-Delta phi) at deg 5 has denominator D_tet^2.
     *   - Elevating deg 5 -> 6 -> 7 -> 8 -> 9 -> 10 without dividing multiplies by (6*7*8*9*10) = 30240.
     *   - Elevating phi from deg 7 -> 8 -> 9 -> 10 without dividing multiplies by (8*9*10) = 720.
     *   - Since 30240 / 720 = 42, the exact inequality (-Delta phi)_m / phi_m >= lam_num / lam_den is:
     *       lam_den * L10_unscaled[m] >= lam_num * 42 * (D_tet^2) * P10_unscaled[m]!!
     *   Check max bit size:
     *     L10_unscaled <= 42 * (1728^2 * 24) * 10^12 * 30240 ~ 9 * 10^25 < 1.7 * 10^38 = INT128_MAX!!
     *   EVERY SINGLE INTERMEDIATE VALUE FITS CLEANLY INSIDE SIGNED 128-BIT `__int128` WITH ZERO OVERFLOW!! */
    const FKIV3* gs[2] = {gA_num, gB_num};
    const int64_t* bs[2] = {bA, bB};
    int64_t Ds[2] = {DA, DB};

    for (int t = 0; t < 2; t++) {
        __int128 G[4][4];
        for (int q = 0; q < 4; q++)
            for (int r = 0; r < 4; r++)
                G[q][r] = fkidot(gs[t][q], gs[t][r]);

        __int128 l_cur[300], l_nxt[300];
        for (int m = 0; m < cnt4[5]; m++) {
            __int128 s = 0;
            for (int q = 0; q < 4; q++) {
                for (int r = 0; r < 4; r++) {
                    int c[4] = {list4[5][m][0], list4[5][m][1], list4[5][m][2], list4[5][m][3]};
                    c[q]++; c[r]++;
                    s += G[q][r] * (__int128)bs[t][idx4[7][c[0]][c[1]][c[2]]];
                }
            }
            l_cur[m] = -(__int128)42 * s; /* -N*(N-1) = -42 */
        }
        for (int d = 5; d < 10; d++) {
            for (int m = 0; m < cnt4[d + 1]; m++) {
                int* k = list4[d + 1][m];
                __int128 s = 0;
                if (k[0] > 0) s += (__int128)k[0] * l_cur[idx4[d][k[0]-1][k[1]][k[2]]];
                if (k[1] > 0) s += (__int128)k[1] * l_cur[idx4[d][k[0]][k[1]-1][k[2]]];
                if (k[2] > 0) s += (__int128)k[2] * l_cur[idx4[d][k[0]][k[1]][k[2]-1]];
                if (k[3] > 0) s += (__int128)k[3] * l_cur[idx4[d][k[0]][k[1]][k[2]]];
                l_nxt[m] = s;
            }
            memcpy(l_cur, l_nxt, (size_t)cnt4[d + 1] * sizeof(__int128));
        }

        __int128 p_cur[300], p_nxt[300];
        for (int m = 0; m < cnt4[7]; m++) p_cur[m] = (__int128)bs[t][m];
        for (int d = 7; d < 10; d++) {
            for (int m = 0; m < cnt4[d + 1]; m++) {
                int* k = list4[d + 1][m];
                __int128 s = 0;
                if (k[0] > 0) s += (__int128)k[0] * p_cur[idx4[d][k[0]-1][k[1]][k[2]]];
                if (k[1] > 0) s += (__int128)k[1] * p_cur[idx4[d][k[0]][k[1]-1][k[2]]];
                if (k[2] > 0) s += (__int128)k[2] * p_cur[idx4[d][k[0]][k[1]][k[2]-1]];
                if (k[3] > 0) s += (__int128)k[3] * p_cur[idx4[d][k[0]][k[1]][k[2]]];
                p_nxt[m] = s;
            }
            memcpy(p_cur, p_nxt, (size_t)cnt4[d + 1] * sizeof(__int128));
        }

        __int128 rhs_mul = (__int128)lam_num * (__int128)42 * (__int128)Ds[t] * (__int128)Ds[t];
        for (int m = 0; m < cnt4[10]; m++) {
            if (p_cur[m] <= 0) return 0;
            if ((__int128)lam_den * l_cur[m] < rhs_mul * p_cur[m]) return 0;
        }
    }

    *out_pde_ok = 1;
    return 1;
}

/* Complete Zero-Float Ring-Z Exact-Q Certifier proving:
 *   lam1(P_8^*)^3 * |P_8^*|^2 < lam1(Octahedron)^3 * |Octahedron|^2!
 * (Uses floating-point ONLY at the very end to populate human-readable diagnostic `out_d`!) */
static inline int fk_certify_octahedron_suboptimal_c(
    const int* a_flat, int scale_d, const int* u_fem55,
    const int64_t* w_barta204, int lam_oct_num, int lam_oct_den,
    int* out_i, double* out_d
) {
    memset(out_i, 0, 12 * sizeof(int));
    memset(out_d, 0, 10 * sizeof(double));
    if (scale_d <= 0) return 0;

    const int F = 8;
    FKIV3 A[8];
    for (int i = 0; i < F; i++) {
        A[i] = fkiv3(a_flat[3*i + 0], a_flat[3*i + 1], a_flat[3*i + 2]);
        if (A[i].x == 0 && A[i].y == 0 && A[i].z == 0) return 0;
    }
    int64_t D = (int64_t)scale_d;

    /* 1. Farkas 4-plane positive determinant boundedness check in Z */
    int bounded_ok = 0;
    for (int i1 = 0; i1 < F && !bounded_ok; i1++)
        for (int i2 = i1 + 1; i2 < F && !bounded_ok; i2++)
            for (int i3 = i2 + 1; i3 < F && !bounded_ok; i3++) {
                __int128 c0 = fkidet(A[i1], A[i2], A[i3]);
                if (c0 == 0) continue;
                int t1 = i1, t2 = i2, t3 = i3;
                if (c0 < 0) { int sw = t2; t2 = t3; t3 = sw; }
                for (int i0 = 0; i0 < F; i0++) {
                    if (i0 == t1 || i0 == t2 || i0 == t3) continue;
                    if (fkidet(A[i0], A[t2], A[t3]) >= 0) continue;
                    if (fkidet(A[t1], A[i0], A[t3]) >= 0) continue;
                    if (fkidet(A[t1], A[t2], A[i0]) >= 0) continue;
                    bounded_ok = 1; break;
                }
            }
    if (!bounded_ok) return 0;

    /* 2. Exact integer 3-plane vertex enumeration (verifies exact integer lattice vertices on scaled polyhedron!) */
    FKIV3 verts[32];
    int v_inc[32][3];
    int V = 0;
    for (int i = 0; i < F; i++) {
        for (int j = i + 1; j < F; j++) {
            for (int k = j + 1; k < F; k++) {
                __int128 dt = fkidet(A[i], A[j], A[k]);
                if (dt == 0) continue;
                __int128 nx = fkidet(fkiv3(D, A[i].y, A[i].z), fkiv3(D, A[j].y, A[j].z), fkiv3(D, A[k].y, A[k].z));
                __int128 ny = fkidet(fkiv3(A[i].x, D, A[i].z), fkiv3(A[j].x, D, A[j].z), fkiv3(A[k].x, D, A[k].z));
                __int128 nz = fkidet(fkiv3(A[i].x, A[i].y, D), fkiv3(A[j].x, A[j].y, D), fkiv3(A[k].x, A[k].y, D));
                /* Check strict containment against all m != i, j, k using signed cross-multiplied inequality! */
                __int128 adt = (dt < 0) ? -dt : dt;
                int sgn = (dt < 0) ? -1 : 1;
                __int128 snx = sgn * nx, sny = sgn * ny, snz = sgn * nz;
                __int128 rhs = (__int128)D * adt;
                int inside = 1, degen = 0;
                for (int m = 0; m < F; m++) {
                    if (m == i || m == j || m == k) continue;
                    __int128 lhs = (__int128)A[m].x * snx + (__int128)A[m].y * sny + (__int128)A[m].z * snz;
                    if (lhs > rhs) { inside = 0; break; }
                    if (lhs == rhs) {
                        int really = 1;
                        for (int m2 = m + 1; m2 < F; m2++) {
                            if (m2 == i || m2 == j || m2 == k) continue;
                            __int128 l2 = (__int128)A[m2].x * snx + (__int128)A[m2].y * sny + (__int128)A[m2].z * snz;
                            if (l2 > rhs) { really = 0; break; }
                        }
                        if (really) degen = 1;
                        inside = 0; break;
                    }
                }
                if (degen) return 0; /* Non-simple >=4-plane vertex! */
                if (inside) {
                    if (V >= 32 || (nx % dt != 0) || (ny % dt != 0) || (nz % dt != 0)) return 0;
                    verts[V] = fkiv3((int64_t)(nx / dt), (int64_t)(ny / dt), (int64_t)(nz / dt));
                    v_inc[V][0] = i; v_inc[V][1] = j; v_inc[V][2] = k;
                    V++;
                }
            }
        }
    }
    if (V != 12) return 0; /* Simple F=8 MUST have V = 2*8 - 4 = 12, E = 3*8 - 6 = 18! */

    /* 3. Pure Zero-Float Combinatorial Face Cycle Walk & 20-Tet Conforming Star Decomposition */
    typedef struct { FKIV3 va, vb, vc; int64_t det6; } FKTetZ;
    FKTetZ tets[32];
    int n_tets = 0, deg_sum = 0;
    int64_t vol6_sum = 0, lcm_det = 1;

    for (int i = 0; i < F; i++) {
        int fv[16], nfv = 0;
        for (int v = 0; v < V; v++) {
            if (v_inc[v][0] == i || v_inc[v][1] == i || v_inc[v][2] == i) fv[nfv++] = v;
        }
        if (nfv < 3) return 0;
        deg_sum += nfv;

        int cur = fv[0], nbrs[2], nn = 0;
        for (int q = 1; q < nfv; q++) {
            int cand = fv[q], sh = 0;
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    if (v_inc[cur][a] == v_inc[cand][b]) sh++;
            if (sh == 2) { if (nn >= 2) return 0; nbrs[nn++] = cand; }
        }
        if (nn != 2) return 0;

        int cyc[16];
        cyc[0] = cur;
        cyc[1] = (fkidet(verts[cur], verts[nbrs[0]], verts[nbrs[1]]) > 0) ? nbrs[0] : nbrs[1];
        for (int step = 2; step < nfv; step++) {
            int prev = cyc[step - 2], c = cyc[step - 1], nxt = -1;
            for (int q = 0; q < nfv; q++) {
                int cand = fv[q];
                if (cand == c || cand == prev) continue;
                int sh = 0;
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++)
                        if (v_inc[c][a] == v_inc[cand][b]) sh++;
                if (sh == 2) { nxt = cand; break; }
            }
            if (nxt < 0) return 0;
            cyc[step] = nxt;
        }

        for (int m = 1; m + 1 < nfv; m++) {
            if (n_tets >= 32) return 0;
            FKIV3 va = verts[cyc[0]], vb = verts[cyc[m]], vc = verts[cyc[m + 1]];
            int64_t d6 = (int64_t)fkidet(va, vb, vc);
            if (d6 <= 0) return 0;
            tets[n_tets++] = (FKTetZ){va, vb, vc, d6};
            vol6_sum += d6;
            lcm_det = fki_lcm64(lcm_det, d6);
            if (lcm_det <= 0) return 0;
        }
    }
    int E_cnt = deg_sum / 2;
    if ((deg_sum % 2 != 0) || (3 * V != 2 * E_cnt) || (V - E_cnt + F != 2) || (n_tets != 20) || (vol6_sum % 6 != 0))
        return 0;
    int64_t vol_int = vol6_sum / 6;

    /* 4. Exact Integer Conforming p = 3 Lattice Stitching & Closed-Form Beta-Integral Rayleigh Quotient! */
    int loc[20][4], mult[20], n_loc = 0;
    static const int f3[4] = {1, 1, 2, 6};
    for (int i0 = 0; i0 <= 3; i0++)
        for (int i1 = 0; i1 <= 3 - i0; i1++)
            for (int i2 = 0; i2 <= 3 - i0 - i1; i2++) {
                int i3 = 3 - i0 - i1 - i2;
                loc[n_loc][0] = i0; loc[n_loc][1] = i1; loc[n_loc][2] = i2; loc[n_loc][3] = i3;
                mult[n_loc] = 6 / (f3[i0] * f3[i1] * f3[i2] * f3[i3]);
                n_loc++;
            }

    FKIV3 dof_pts[64];
    int n_dof = 0, tet_dof[20][20];
    for (int t = 0; t < n_tets; t++) {
        FKIV3 vs[4] = {fkiv3(0, 0, 0), tets[t].va, tets[t].vb, tets[t].vc};
        for (int a = 0; a < 20; a++) {
            if (loc[a][0] == 0) { tet_dof[t][a] = -1; continue; } /* Dirichlet u = 0 on outer face! */
            FKIV3 pt3 = fkiv3(0, 0, 0);
            for (int q = 1; q < 4; q++) {
                pt3.x += loc[a][q] * vs[q].x;
                pt3.y += loc[a][q] * vs[q].y;
                pt3.z += loc[a][q] * vs[q].z;
            }
            int found = -1;
            for (int g = 0; g < n_dof; g++) {
                if (dof_pts[g].x == pt3.x && dof_pts[g].y == pt3.y && dof_pts[g].z == pt3.z) {
                    found = g; break;
                }
            }
            if (found < 0) {
                if (n_dof >= 64) return 0;
                found = n_dof++;
                dof_pts[found] = pt3;
            }
            tet_dof[t][a] = found;
        }
    }
    if (n_dof != 55) return 0;

    __int128 QK_int = 0, QM_int = 0;
    for (int t = 0; t < n_tets; t++) {
        int64_t d6 = tets[t].det6;
        int64_t k_scale = lcm_det / d6;
        FKIV3 C[4];
        C[1] = fkicross(tets[t].vb, tets[t].vc);
        C[2] = fkicross(tets[t].vc, tets[t].va);
        C[3] = fkicross(tets[t].va, tets[t].vb);
        C[0] = fkiv3(-(C[1].x + C[2].x + C[3].x),
                     -(C[1].y + C[2].y + C[3].y),
                     -(C[1].z + C[2].z + C[3].z));
        __int128 G[4][4];
        for (int q = 0; q < 4; q++)
            for (int r = 0; r < 4; r++)
                G[q][r] = fkidot(C[q], C[r]);

        int64_t c_loc[20];
        for (int a = 0; a < 20; a++)
            c_loc[a] = (tet_dof[t][a] < 0) ? 0 : ((int64_t)mult[a] * (int64_t)u_fem55[tet_dof[t][a]]);

        for (int a = 0; a < 20; a++) {
            if (c_loc[a] == 0) continue;
            for (int b = 0; b < 20; b++) {
                if (c_loc[b] == 0) continue;
                __int128 cc = (__int128)c_loc[a] * (__int128)c_loc[b];
                int64_t m_beta = fk_beta9_int(loc[a][0]+loc[b][0], loc[a][1]+loc[b][1],
                                              loc[a][2]+loc[b][2], loc[a][3]+loc[b][3]);
                QM_int += cc * (__int128)d6 * (__int128)m_beta;

                __int128 kd = 0;
                for (int q = 0; q < 4; q++) {
                    if (loc[a][q] == 0) continue;
                    for (int r = 0; r < 4; r++) {
                        if (loc[b][r] == 0) continue;
                        int s[4] = {loc[a][0]+loc[b][0], loc[a][1]+loc[b][1],
                                    loc[a][2]+loc[b][2], loc[a][3]+loc[b][3]};
                        s[q]--; s[r]--;
                        kd += G[q][r] * (__int128)(loc[a][q] * loc[b][r]) * (__int128)fk_beta9_int(s[0], s[1], s[2], s[3]);
                    }
                }
                QK_int += cc * (__int128)k_scale * kd;
            }
        }
    }
    if (QK_int <= 0 || QM_int <= 0) return 0;

    /* 5. Verify Octahedron 2-Tet Coxeter-48 Bernstein-Picone-Barta Lower Bound in Zero-Float Z! */
    int pos_ok = 0, flux_ok = 0, pde_ok = 0;
    int barta_ok = fk_verify_octahedron_barta_int(
        w_barta204, (int64_t)lam_oct_num, (int64_t)lam_oct_den,
        &pos_ok, &flux_ok, &pde_ok
    );

    /* 6. Exact 300-Bit Zero-Float Cross-Multiplied Cubed Inequality:
     *    Challenger: lam1(60*P_8^*)^3 * |60*P_8^*|^2 <= (QK_int / (lcm_det * QM_int))^3 * vol_int^2
     *    Octahedron: lam1(Oct)^3 * |Oct|^2           >= (lam_oct_num / lam_oct_den)^3 * (16 / 9)
     *    Cross-multiplied positive integer check:
     *      9 * (lam_oct_den^3) * (QK_int^3) * (vol_int^2)  <  16 * (lam_oct_num^3) * ((lcm_det * QM_int)^3)! */
    unsigned __int128 uQK  = (unsigned __int128)QK_int;
    unsigned __int128 uDQM = (unsigned __int128)lcm_det * (unsigned __int128)QM_int;
    unsigned __int128 uLHS_c = (unsigned __int128)9ULL *
        (unsigned __int128)lam_oct_den * (unsigned __int128)lam_oct_den * (unsigned __int128)lam_oct_den *
        (unsigned __int128)vol_int * (unsigned __int128)vol_int;
    unsigned __int128 uRHS_c = (unsigned __int128)16ULL *
        (unsigned __int128)lam_oct_num * (unsigned __int128)lam_oct_num * (unsigned __int128)lam_oct_num;

    FKBigU bQK, bQK2, bQK3, bC_L, bLHS;
    fkbu_from_u128(&bQK, uQK);
    fkbu_mul(&bQK2, &bQK, &bQK);
    fkbu_mul(&bQK3, &bQK2, &bQK);
    fkbu_from_u128(&bC_L, uLHS_c);
    fkbu_mul(&bLHS, &bQK3, &bC_L);

    FKBigU bDQM, bDQM2, bDQM3, bC_R, bRHS;
    fkbu_from_u128(&bDQM, uDQM);
    fkbu_mul(&bDQM2, &bDQM, &bDQM);
    fkbu_mul(&bDQM3, &bDQM2, &bDQM);
    fkbu_from_u128(&bC_R, uRHS_c);
    fkbu_mul(&bRHS, &bDQM3, &bC_R);

    int strict_beat = (barta_ok && fkbu_cmp(&bLHS, &bRHS) < 0) ? 1 : 0;

    out_i[0] = F;
    out_i[1] = V;
    out_i[2] = E_cnt;
    out_i[3] = n_tets;
    out_i[4] = n_dof;
    out_i[5] = pos_ok;
    out_i[6] = flux_ok;
    out_i[7] = pde_ok;
    out_i[8] = strict_beat;

    /* Diagnostic human-readable floats (unscaled back to D = 9 unit scale: scale factor = 60) */
    double vol_unit = (double)vol_int / (60.0 * 60.0 * 60.0);
    double lam_chal_scaled = (double)QK_int / (double)uDQM;
    double lam_chal_unit   = lam_chal_scaled * (60.0 * 60.0);
    double cub_chal = lam_chal_unit * lam_chal_unit * lam_chal_unit * vol_unit * vol_unit;
    double phi_chal = cbrt(cub_chal);

    double lam_oct = (double)lam_oct_num / (double)lam_oct_den;
    double cub_oct = lam_oct * lam_oct * lam_oct * (16.0 / 9.0);
    double phi_oct = cbrt(cub_oct);

    out_d[0] = vol_unit;
    out_d[1] = lam_chal_unit;
    out_d[2] = phi_chal;
    out_d[3] = cub_chal;
    out_d[4] = lam_oct;
    out_d[5] = phi_oct;
    out_d[6] = cub_oct;
    out_d[7] = cub_oct - cub_chal;

    return strict_beat;
}

static inline int fk_append_str(char* buf, int cap, int pos, const char* s) {
    if (pos >= cap - 1) return pos;
    int n = snprintf(buf + pos, (size_t)(cap - pos), "%s", s);
    return (n > 0 && pos + n < cap) ? (pos + n) : pos;
}

/* Portable repo-root relative path resolver via compile-time __FILE__ (zero hardcoded user paths) */
static inline int fk_repo_subpath_c(const char* rel_path, char* out_buf, int cap) {
    if (!rel_path || !out_buf || cap < 64) return 0;
    const char* f = __FILE__;
    const char* slash = strrchr(f, '/');
    const char* bslash = strrchr(f, '\\');
    if (bslash && (!slash || bslash > slash)) slash = bslash;
    if (!slash) {
        int n = snprintf(out_buf, (size_t)cap, "%s", rel_path);
        return (n > 0 && n < cap) ? 1 : 0;
    }
    size_t dlen = (size_t)(slash - f);
    if (dlen + strlen(rel_path) + 2 >= (size_t)cap) return 0;
    memcpy(out_buf, f, dlen);
    out_buf[dlen] = '/';
    strcpy(out_buf + dlen + 1, rel_path);
    return 1;
}

static inline int fk_append_li(char* buf, int cap, int pos, int64_t v) {
    if (pos >= cap - 32) return pos;
    int n = (v < 0)
        ? snprintf(buf + pos, (size_t)(cap - pos), "(%lld)", (long long)v)
        : snprintf(buf + pos, (size_t)(cap - pos), "%lld", (long long)v);
    return (n > 0 && pos + n < cap) ? (pos + n) : pos;
}

static inline int fk_append_iv3(char* buf, int cap, int pos, FKIV3 p) {
    pos = fk_append_str(buf, cap, pos, "(");
    pos = fk_append_li(buf, cap, pos, p.x);
    pos = fk_append_str(buf, cap, pos, ", ");
    pos = fk_append_li(buf, cap, pos, p.y);
    pos = fk_append_str(buf, cap, pos, ", ");
    pos = fk_append_li(buf, cap, pos, p.z);
    pos = fk_append_str(buf, cap, pos, ")");
    return pos;
}

/* Format zero-division Lean 4 structural mesh & p=3 lattice witnesses for { A_i . x <= scale_d } */
static inline int fk_format_lean_mesh_defs_c(const int* a_flat, int scale_d, char* out_buf, int cap) {
    if (!a_flat || !out_buf || cap < 4096 || scale_d <= 0) return 0;
    out_buf[0] = '\0';
    const int F = 8;
    const int64_t D = (int64_t)scale_d;
    FKIV3 A[8];
    for (int i = 0; i < F; i++) {
        A[i] = fkiv3(a_flat[3 * i + 0], a_flat[3 * i + 1], a_flat[3 * i + 2]);
        if (A[i].x == 0 && A[i].y == 0 && A[i].z == 0) return 0;
    }

    FKIV3 verts[32];
    int v_inc[32][3];
    int V = 0;
    for (int i = 0; i < F; i++) {
        for (int j = i + 1; j < F; j++) {
            for (int k = j + 1; k < F; k++) {
                __int128 dt = fkidet(A[i], A[j], A[k]);
                if (dt == 0) continue;
                __int128 nx = fkidet(fkiv3(D, A[i].y, A[i].z), fkiv3(D, A[j].y, A[j].z), fkiv3(D, A[k].y, A[k].z));
                __int128 ny = fkidet(fkiv3(A[i].x, D, A[i].z), fkiv3(A[j].x, D, A[j].z), fkiv3(A[k].x, D, A[k].z));
                __int128 nz = fkidet(fkiv3(A[i].x, A[i].y, D), fkiv3(A[j].x, A[j].y, D), fkiv3(A[k].x, A[k].y, D));
                __int128 adt = (dt < 0) ? -dt : dt;
                int sgn = (dt < 0) ? -1 : 1;
                __int128 snx = sgn * nx, sny = sgn * ny, snz = sgn * nz;
                __int128 rhs = (__int128)D * adt;
                int inside = 1, degen = 0;
                for (int m = 0; m < F; m++) {
                    if (m == i || m == j || m == k) continue;
                    __int128 lhs = (__int128)A[m].x * snx + (__int128)A[m].y * sny + (__int128)A[m].z * snz;
                    if (lhs > rhs) { inside = 0; break; }
                    if (lhs == rhs) {
                        int really = 1;
                        for (int m2 = m + 1; m2 < F; m2++) {
                            if (m2 == i || m2 == j || m2 == k) continue;
                            __int128 l2 = (__int128)A[m2].x * snx + (__int128)A[m2].y * sny + (__int128)A[m2].z * snz;
                            if (l2 > rhs) { really = 0; break; }
                        }
                        if (really) degen = 1;
                        inside = 0; break;
                    }
                }
                if (degen) return 0;
                if (inside) {
                    if (V >= 32 || (nx % dt != 0) || (ny % dt != 0) || (nz % dt != 0)) return 0;
                    verts[V] = fkiv3((int64_t)(nx / dt), (int64_t)(ny / dt), (int64_t)(nz / dt));
                    v_inc[V][0] = i; v_inc[V][1] = j; v_inc[V][2] = k;
                    V++;
                }
            }
        }
    }
    if (V != 12) return 0;

    int cycs[8][16], cyc_len[8];
    int tet_idx[20][3];
    int64_t tet_d6[20];
    int n_tets = 0, deg_sum = 0;
    int64_t vol6_sum = 0, lcm_det = 1;

    for (int i = 0; i < F; i++) {
        int fv[16], nfv = 0;
        for (int v = 0; v < V; v++)
            if (v_inc[v][0] == i || v_inc[v][1] == i || v_inc[v][2] == i) fv[nfv++] = v;
        if (nfv < 3) return 0;
        deg_sum += nfv;
        int cur = fv[0], nbrs[2], nn = 0;
        for (int q = 1; q < nfv; q++) {
            int cand = fv[q], sh = 0;
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    if (v_inc[cur][a] == v_inc[cand][b]) sh++;
            if (sh == 2) { if (nn >= 2) return 0; nbrs[nn++] = cand; }
        }
        if (nn != 2) return 0;
        cycs[i][0] = cur;
        cycs[i][1] = (fkidet(verts[cur], verts[nbrs[0]], verts[nbrs[1]]) > 0) ? nbrs[0] : nbrs[1];
        for (int step = 2; step < nfv; step++) {
            int prev = cycs[i][step - 2], c = cycs[i][step - 1], nxt = -1;
            for (int q = 0; q < nfv; q++) {
                int cand = fv[q];
                if (cand == c || cand == prev) continue;
                int sh = 0;
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++)
                        if (v_inc[c][a] == v_inc[cand][b]) sh++;
                if (sh == 2) { nxt = cand; break; }
            }
            if (nxt < 0) return 0;
            cycs[i][step] = nxt;
        }
        cyc_len[i] = nfv;
        for (int m = 1; m + 1 < nfv; m++) {
            if (n_tets >= 20) return 0;
            int ia = cycs[i][0], ib = cycs[i][m], ic = cycs[i][m + 1];
            int64_t d6 = (int64_t)fkidet(verts[ia], verts[ib], verts[ic]);
            if (d6 <= 0) return 0;
            tet_idx[n_tets][0] = ia; tet_idx[n_tets][1] = ib; tet_idx[n_tets][2] = ic;
            tet_d6[n_tets] = d6;
            n_tets++;
            vol6_sum += d6;
            lcm_det = fki_lcm64(lcm_det, d6);
            if (lcm_det <= 0) return 0;
        }
    }
    if (deg_sum != 36 || n_tets != 20 || (vol6_sum % 6 != 0)) return 0;
    int64_t vol_int = vol6_sum / 6;

    int loc10[10][4], nl10 = 0;
    for (int i0 = 1; i0 <= 3; i0++)
        for (int i1 = 0; i1 <= 3 - i0; i1++)
            for (int i2 = 0; i2 <= 3 - i0 - i1; i2++) {
                loc10[nl10][0] = i0; loc10[nl10][1] = i1;
                loc10[nl10][2] = i2; loc10[nl10][3] = 3 - i0 - i1 - i2;
                nl10++;
            }

    FKIV3 dof_pts[64];
    int n_dof = 0, tet_dof10[20][10];
    for (int t = 0; t < 20; t++) {
        FKIV3 va = verts[tet_idx[t][0]], vb = verts[tet_idx[t][1]], vc = verts[tet_idx[t][2]];
        for (int a = 0; a < 10; a++) {
            FKIV3 pt3 = fkiv3(
                loc10[a][1] * va.x + loc10[a][2] * vb.x + loc10[a][3] * vc.x,
                loc10[a][1] * va.y + loc10[a][2] * vb.y + loc10[a][3] * vc.y,
                loc10[a][1] * va.z + loc10[a][2] * vb.z + loc10[a][3] * vc.z
            );
            int found = -1;
            for (int g = 0; g < n_dof; g++)
                if (dof_pts[g].x == pt3.x && dof_pts[g].y == pt3.y && dof_pts[g].z == pt3.z) {
                    found = g; break;
                }
            if (found < 0) {
                if (n_dof >= 64) return 0;
                found = n_dof++;
                dof_pts[found] = pt3;
            }
            tet_dof10[t][a] = found;
        }
    }
    if (n_dof != 55) return 0;

    int pos = 0;
    pos = fk_append_str(out_buf, cap, pos, "def d2d8LcmDet : Int := ");
    pos = fk_append_li(out_buf, cap, pos, lcm_det);
    pos = fk_append_str(out_buf, cap, pos, "\ndef d2d8VolInt : Int := ");
    pos = fk_append_li(out_buf, cap, pos, vol_int);

    pos = fk_append_str(out_buf, cap, pos, "\n\ndef d2d8Verts12 : List (IV3 × Nat × Nat × Nat) := [\n  ");
    for (int v = 0; v < 12; v++) {
        if (v > 0) pos = fk_append_str(out_buf, cap, pos, (v % 3 == 0) ? ",\n  " : ", ");
        pos = fk_append_str(out_buf, cap, pos, "(");
        pos = fk_append_iv3(out_buf, cap, pos, verts[v]);
        char inc_s[64];
        snprintf(inc_s, sizeof(inc_s), ", %d, %d, %d)", v_inc[v][0], v_inc[v][1], v_inc[v][2]);
        pos = fk_append_str(out_buf, cap, pos, inc_s);
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef d2d8Cycles8 : List (Nat × List Nat) := [\n  ");
    for (int f = 0; f < 8; f++) {
        if (f > 0) pos = fk_append_str(out_buf, cap, pos, (f % 4 == 0) ? ",\n  " : ", ");
        char hd[32];
        snprintf(hd, sizeof(hd), "(%d, [", f);
        pos = fk_append_str(out_buf, cap, pos, hd);
        for (int k = 0; k < cyc_len[f]; k++) {
            char vs[24];
            snprintf(vs, sizeof(vs), "%s%d", (k == 0) ? "" : ", ", cycs[f][k]);
            pos = fk_append_str(out_buf, cap, pos, vs);
        }
        pos = fk_append_str(out_buf, cap, pos, "])");
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef d2d8DofPts55 : List IV3 := [\n  ");
    for (int g = 0; g < 55; g++) {
        if (g > 0) pos = fk_append_str(out_buf, cap, pos, (g % 5 == 0) ? ",\n  " : ", ");
        pos = fk_append_iv3(out_buf, cap, pos, dof_pts[g]);
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef d2d8Tets20 : List (Nat × Nat × Nat × Int × List Nat) := [\n  ");
    for (int t = 0; t < 20; t++) {
        if (t > 0) pos = fk_append_str(out_buf, cap, pos, ",\n  ");
        int64_t ks = lcm_det / tet_d6[t];
        char thd[96];
        snprintf(thd, sizeof(thd), "(%d, %d, %d, %lld, [",
                 tet_idx[t][0], tet_idx[t][1], tet_idx[t][2], (long long)ks);
        pos = fk_append_str(out_buf, cap, pos, thd);
        for (int a = 0; a < 10; a++) {
            char gs[24];
            snprintf(gs, sizeof(gs), "%s%d", (a == 0) ? "" : ", ", tet_dof10[t][a]);
            pos = fk_append_str(out_buf, cap, pos, gs);
        }
        pos = fk_append_str(out_buf, cap, pos, "])");
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n");
    return (pos < cap - 16) ? 1 : 0;
}

static inline int fk_append_u128(char* buf, int cap, int pos, unsigned __int128 v) {
    if (pos >= cap - 48) return pos;
    if (v == 0) return fk_append_str(buf, cap, pos, "0");
    char rev[48];
    int nr = 0;
    while (v > 0 && nr < 46) {
        rev[nr++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    char fwd[48];
    for (int i = 0; i < nr; i++) fwd[i] = rev[nr - 1 - i];
    fwd[nr] = '\0';
    return fk_append_str(buf, cap, pos, fwd);
}

/* ----------------------------------------------------------------------------
 * PART 2B: Zero-Float Quadratic Ring Z[phi] (phi^2 = phi + 1) & F = 20
 *          Regular Icosahedron Coxeter-120 Collar Barta + C_36 Fullerene Proof!
 * ---------------------------------------------------------------------------- */
typedef struct { __int128 a, b; } FKZPhi;
typedef struct { FKZPhi x, y, z; } FKZPV3;

static inline FKZPhi fkzp(__int128 a, __int128 b) { return (FKZPhi){a, b}; }
static inline FKZPhi fkzp_add(FKZPhi u, FKZPhi v) { return fkzp(u.a + v.a, u.b + v.b); }
static inline FKZPhi fkzp_sub(FKZPhi u, FKZPhi v) { return fkzp(u.a - v.a, u.b - v.b); }
static inline FKZPhi fkzp_scale(__int128 s, FKZPhi u) { return fkzp(s * u.a, s * u.b); }
static inline FKZPhi fkzp_mul(FKZPhi u, FKZPhi v) {
    return fkzp(u.a * v.a + u.b * v.b, u.a * v.b + u.b * v.a + u.b * v.b);
}

/* Exact zero-float sign test in Z[phi]: 2*(a + b*phi) = (2*a + b) + b*sqrt(5) >= 0 */
static inline int fkzp_nonneg(FKZPhi x) {
    __int128 bigA = (__int128)2 * x.a + x.b;
    __int128 bigB = x.b;
    if (bigA >= 0 && bigB >= 0) return 1;
    if (bigA < 0 && bigB < 0) return 0;
    unsigned __int128 uA = (bigA < 0) ? (-(unsigned __int128)bigA) : (unsigned __int128)bigA;
    unsigned __int128 uB = (bigB < 0) ? (-(unsigned __int128)bigB) : (unsigned __int128)bigB;
    FKBigU bA, bB, b5, bA2, bB2, b5B2;
    fkbu_from_u128(&bA, uA);
    fkbu_from_u128(&bB, uB);
    fkbu_from_u128(&b5, 5ULL);
    fkbu_mul(&bA2, &bA, &bA);
    fkbu_mul(&bB2, &bB, &bB);
    fkbu_mul(&b5B2, &b5, &bB2);
    if (bigA >= 0) return (fkbu_cmp(&bA2, &b5B2) >= 0) ? 1 : 0;
    return (fkbu_cmp(&b5B2, &bA2) >= 0) ? 1 : 0;
}

static inline int fkzp_pos(FKZPhi x) {
    return ((x.a != 0 || x.b != 0) && fkzp_nonneg(x)) ? 1 : 0;
}

static inline FKZPV3 fkzpv3(int64_t a0, int64_t b0, int64_t a1, int64_t b1, int64_t a2, int64_t b2) {
    return (FKZPV3){fkzp(a0, b0), fkzp(a1, b1), fkzp(a2, b2)};
}
static inline FKZPV3 fkzpv_sub(FKZPV3 u, FKZPV3 v) {
    return (FKZPV3){fkzp_sub(u.x, v.x), fkzp_sub(u.y, v.y), fkzp_sub(u.z, v.z)};
}
static inline FKZPV3 fkzpv_add(FKZPV3 u, FKZPV3 v) {
    return (FKZPV3){fkzp_add(u.x, v.x), fkzp_add(u.y, v.y), fkzp_add(u.z, v.z)};
}
static inline FKZPV3 fkzpv_scale(__int128 s, FKZPV3 u) {
    return (FKZPV3){fkzp_scale(s, u.x), fkzp_scale(s, u.y), fkzp_scale(s, u.z)};
}
static inline FKZPV3 fkzpv_mul(FKZPhi s, FKZPV3 u) {
    return (FKZPV3){fkzp_mul(s, u.x), fkzp_mul(s, u.y), fkzp_mul(s, u.z)};
}
static inline FKZPhi fkzpv_dot(FKZPV3 u, FKZPV3 v) {
    return fkzp_add(fkzp_mul(u.x, v.x), fkzp_add(fkzp_mul(u.y, v.y), fkzp_mul(u.z, v.z)));
}
static inline FKZPV3 fkzpv_cross(FKZPV3 u, FKZPV3 v) {
    return (FKZPV3){
        fkzp_sub(fkzp_mul(u.y, v.z), fkzp_mul(u.z, v.y)),
        fkzp_sub(fkzp_mul(u.z, v.x), fkzp_mul(u.x, v.z)),
        fkzp_sub(fkzp_mul(u.x, v.y), fkzp_mul(u.y, v.x))
    };
}
static inline FKZPhi fkzpv_det(FKZPV3 u, FKZPV3 v, FKZPV3 w) {
    return fkzpv_dot(u, fkzpv_cross(v, w));
}

/* Deterministic 372-node C^0 degree-7 lattice stitcher on the 4-Tet Coxeter-120 collar */
static inline int fk_build_ico_collar4_map(int pts372[372][3], int tet_map[4][120]) {
    static const int bary4[7][3] = {
        {0, 0, 0}, {4, 0, 0}, {0, 4, 0}, {0, 0, 4},
        {3, 0, 0}, {0, 3, 0}, {0, 0, 3}
    };
    static const int tvids[4][4] = {
        {0, 4, 5, 6}, {4, 5, 6, 3}, {4, 5, 2, 3}, {4, 1, 2, 3}
    };
    int n_pts = 0;
    for (int t = 0; t < 4; t++) {
        int m = 0;
        for (int i0 = 0; i0 <= 7; i0++) {
            for (int i1 = 0; i1 <= 7 - i0; i1++) {
                for (int i2 = 0; i2 <= 7 - i0 - i1; i2++) {
                    int i3 = 7 - i0 - i1 - i2;
                    int pt[3];
                    for (int c = 0; c < 3; c++) {
                        pt[c] = i0 * bary4[tvids[t][0]][c] + i1 * bary4[tvids[t][1]][c]
                              + i2 * bary4[tvids[t][2]][c] + i3 * bary4[tvids[t][3]][c];
                    }
                    int found = -1;
                    for (int g = 0; g < n_pts; g++) {
                        if (pts372[g][0] == pt[0] && pts372[g][1] == pt[1] && pts372[g][2] == pt[2]) {
                            found = g; break;
                        }
                    }
                    if (found < 0) {
                        if (n_pts >= 372) return -1;
                        found = n_pts++;
                        pts372[found][0] = pt[0]; pts372[found][1] = pt[1]; pts372[found][2] = pt[2];
                    }
                    tet_map[t][m++] = found;
                }
            }
        }
    }
    return n_pts;
}

/* Verify 4-Tet Coxeter-120 (tau = 3/4, S = 24, N = 7 -> D = 10) Bernstein-Picone-Barta
 * Lower Bound on Plato's Regular Icosahedron in 100% Zero-Float Z[phi]! */
static inline int fk_verify_icosahedron_barta_zphi(
    const int64_t* W372,
    int64_t lam_num,
    int64_t lam_den,
    int* out_pos_ok,
    int* out_flux_ok,
    int* out_pde_ok
) {
    *out_pos_ok = 0; *out_flux_ok = 0; *out_pde_ok = 0;
    if (!W372 || lam_num <= 0 || lam_den <= 0) return 0;
    for (int i = 0; i < 372; i++) {
        if (W372[i] < 1) return 0;
    }
    *out_pos_ok = 1;

    int pts372[372][3], tet_map[4][120];
    if (fk_build_ico_collar4_map(pts372, tet_map) != 372) return 0;

    int idx4[11][11][11][11];
    int list4[11][300][4];
    int cnt4[11];
    memset(idx4, -1, sizeof(idx4));
    for (int d = 5; d <= 10; d++) {
        int c = 0;
        for (int i0 = 0; i0 <= d; i0++)
            for (int i1 = 0; i1 <= d - i0; i1++)
                for (int i2 = 0; i2 <= d - i0 - i1; i2++) {
                    int i3 = d - i0 - i1 - i2;
                    idx4[d][i0][i1][i2] = c;
                    list4[d][c][0] = i0; list4[d][c][1] = i1;
                    list4[d][c][2] = i2; list4[d][c][3] = i3;
                    c++;
                }
        cnt4[d] = c;
    }
    int list3_6[28][3], nTri6 = 0;
    for (int j0 = 0; j0 <= 6; j0++)
        for (int j1 = 0; j1 <= 6 - j0; j1++) {
            list3_6[nTri6][0] = j0; list3_6[nTri6][1] = j1; list3_6[nTri6][2] = 6 - j0 - j1;
            nTri6++;
        }

    int64_t b_tet[4][120];
    for (int t = 0; t < 4; t++)
        for (int m = 0; m < 120; m++)
            b_tet[t][m] = W372[tet_map[t][m]];

    /* Exact scale S = 24 vertices in Z[phi]^3 */
    FKZPV3 V[7] = {
        fkzpv3( 0,  0,   0,  0,   0,  0), /* 0: V0 */
        fkzpv3( 8,  8,   8,  8,   8,  8), /* 1: VF */
        fkzpv3(12,  0,  12, 12,   0, 12), /* 2: VE */
        fkzpv3( 0,  0,  24,  0,   0, 24), /* 3: VV */
        fkzpv3( 6,  6,   6,  6,   6,  6), /* 4: PF */
        fkzpv3( 9,  0,   9,  9,   0,  9), /* 5: PE */
        fkzpv3( 0,  0,  18,  0,   0, 18)  /* 6: PV */
    };
    static const int tvids[4][4] = {
        {0, 4, 5, 6}, {4, 5, 6, 3}, {4, 5, 2, 3}, {4, 1, 2, 3}
    };
    static const int64_t D_exp[4] = {81, 27, 36, 48};
    FKZPhi inv_phi2 = fkzp(2, -1); /* phi^(-2) = 2 - phi > 0 */
    FKZPV3 G_num[4][4];

    for (int t = 0; t < 4; t++) {
        FKZPV3 t0 = V[tvids[t][0]], t1 = V[tvids[t][1]], t2 = V[tvids[t][2]], t3 = V[tvids[t][3]];
        FKZPV3 e1 = fkzpv_sub(t1, t0), e2 = fkzpv_sub(t2, t0), e3 = fkzpv_sub(t3, t0);
        FKZPhi det_zp = fkzpv_det(e1, e2, e3);
        FKZPhi d_pure = fkzp_mul(inv_phi2, det_zp);
        if (d_pure.b != 0 || d_pure.a == 0) return 0;
        __int128 sgn = (d_pure.a < 0) ? -1 : 1;
        __int128 d_pos = sgn * d_pure.a;
        if (d_pos != (__int128)24 * D_exp[t]) return 0;
        FKZPhi unit_s = fkzp_scale(sgn, inv_phi2);
        G_num[t][1] = fkzpv_mul(unit_s, fkzpv_cross(e2, e3));
        G_num[t][2] = fkzpv_mul(unit_s, fkzpv_cross(e3, e1));
        G_num[t][3] = fkzpv_mul(unit_s, fkzpv_cross(e1, e2));
        G_num[t][0] = fkzpv_scale(-1, fkzpv_add(G_num[t][1], fkzpv_add(G_num[t][2], G_num[t][3])));
    }

    /* 1. Verify all 9 * 28 = 252 I_h mirror normal-flux triangle Bernstein sums >= 0 in Z[phi] */
    FKZPV3 mdirs[3] = {
        fkzpv3( 1,  0,  -1,  1,   0, -1), /* M1: B - A */
        fkzpv3(-1,  1,   0, -1,   1,  0), /* M2: C - B */
        fkzpv3(-1, -1,   0,  1,  -1,  0)  /* M3: C' - C */
    };
    static const int mir_cfg[9][5] = {
        {0, 0, 1, 2, 0}, {2, 0, 1, 2, 0}, {3, 0, 1, 2, 0},
        {0, 0, 1, 3, 1}, {1, 0, 2, 3, 1}, {3, 0, 1, 3, 1},
        {0, 0, 2, 3, 2}, {1, 1, 2, 3, 2}, {2, 1, 2, 3, 2}
    };
    for (int f = 0; f < 9; f++) {
        int t = mir_cfg[f][0], s0 = mir_cfg[f][1], s1 = mir_cfg[f][2], s2 = mir_cfg[f][3];
        FKZPV3 dir = mdirs[mir_cfg[f][4]];
        FKZPhi gd[4];
        for (int q = 0; q < 4; q++) gd[q] = fkzpv_dot(G_num[t][q], dir);
        for (int m = 0; m < nTri6; m++) {
            int base[4] = {0, 0, 0, 0};
            base[s0] = list3_6[m][0]; base[s1] = list3_6[m][1]; base[s2] = list3_6[m][2];
            FKZPhi sum = fkzp(0, 0);
            for (int q = 0; q < 4; q++) {
                int c[4] = {base[0], base[1], base[2], base[3]};
                c[q]++;
                sum = fkzp_add(sum, fkzp_scale(b_tet[t][idx4[7][c[0]][c[1]][c[2]]], gd[q]));
            }
            if (!fkzp_nonneg(sum)) return 0;
        }
    }

    /* 2. Verify all 3 * 28 = 84 shared-interface outward normal-flux sums >= 0 in Z[phi] */
    static const int sh_cfg[3][10] = {
        {0, 0, 1, 2, 3,  1, 3, 0, 1, 2}, /* (PF, PE, PV): Tet 0 <-> Tet 1 */
        {1, 2, 0, 1, 3,  2, 2, 0, 1, 3}, /* (PF, PE, VV): Tet 1 <-> Tet 2 */
        {2, 1, 0, 2, 3,  3, 1, 0, 2, 3}  /* (PF, VE, VV): Tet 2 <-> Tet 3 */
    };
    for (int sf = 0; sf < 3; sf++) {
        int tA = sh_cfg[sf][0], oppA = sh_cfg[sf][1];
        int a0 = sh_cfg[sf][2], a1 = sh_cfg[sf][3], a2 = sh_cfg[sf][4];
        int tB = sh_cfg[sf][5];
        int c0 = sh_cfg[sf][7], c1 = sh_cfg[sf][8], c2 = sh_cfg[sf][9];
        FKZPV3 p0 = V[tvids[tA][a0]], p1 = V[tvids[tA][a1]], p2 = V[tvids[tA][a2]], pOpp = V[tvids[tA][oppA]];
        FKZPV3 nA = fkzpv_cross(fkzpv_sub(p1, p0), fkzpv_sub(p2, p0));
        if (fkzp_pos(fkzpv_dot(nA, fkzpv_sub(pOpp, p0)))) nA = fkzpv_scale(-1, nA);
        FKZPV3 nB = fkzpv_scale(-1, nA);
        FKZPhi gdA[4], gdB[4];
        for (int q = 0; q < 4; q++) {
            gdA[q] = fkzpv_dot(G_num[tA][q], nA);
            gdB[q] = fkzpv_dot(G_num[tB][q], nB);
        }
        for (int m = 0; m < nTri6; m++) {
            int bAi[4] = {0, 0, 0, 0}, bBi[4] = {0, 0, 0, 0};
            bAi[a0] = list3_6[m][0]; bAi[a1] = list3_6[m][1]; bAi[a2] = list3_6[m][2];
            bBi[c0] = list3_6[m][0]; bBi[c1] = list3_6[m][1]; bBi[c2] = list3_6[m][2];
            FKZPhi sA = fkzp(0, 0), sB = fkzp(0, 0);
            for (int q = 0; q < 4; q++) {
                int ca[4] = {bAi[0], bAi[1], bAi[2], bAi[3]}; ca[q]++;
                int cb[4] = {bBi[0], bBi[1], bBi[2], bBi[3]}; cb[q]++;
                sA = fkzp_add(sA, fkzp_scale(b_tet[tA][idx4[7][ca[0]][ca[1]][ca[2]]], gdA[q]));
                sB = fkzp_add(sB, fkzp_scale(b_tet[tB][idx4[7][cb[0]][cb[1]][cb[2]]], gdB[q]));
            }
            FKZPhi tot = fkzp_add(fkzp_scale(D_exp[tB], sA), fkzp_scale(D_exp[tA], sB));
            if (!fkzp_nonneg(tot)) return 0;
        }
    }
    *out_flux_ok = 1;

    /* 3. Verify all 4 * 286 = 1,144 degree-10 volume PDE checks in Z[phi]! */
    for (int t = 0; t < 4; t++) {
        FKZPhi Gdot[4][4];
        for (int q = 0; q < 4; q++)
            for (int r = 0; r < 4; r++)
                Gdot[q][r] = fkzpv_dot(G_num[t][q], G_num[t][r]);

        FKZPhi l_cur[300], l_nxt[300];
        for (int m = 0; m < cnt4[5]; m++) {
            FKZPhi s = fkzp(0, 0);
            for (int q = 0; q < 4; q++) {
                for (int r = 0; r < 4; r++) {
                    int c[4] = {list4[5][m][0], list4[5][m][1], list4[5][m][2], list4[5][m][3]};
                    c[q]++; c[r]++;
                    s = fkzp_add(s, fkzp_scale(b_tet[t][idx4[7][c[0]][c[1]][c[2]]], Gdot[q][r]));
                }
            }
            l_cur[m] = fkzp_scale(-42, s);
        }
        for (int d = 5; d < 10; d++) {
            for (int m = 0; m < cnt4[d + 1]; m++) {
                int* k = list4[d + 1][m];
                FKZPhi s = fkzp(0, 0);
                if (k[0] > 0) s = fkzp_add(s, fkzp_scale(k[0], l_cur[idx4[d][k[0]-1][k[1]][k[2]]]));
                if (k[1] > 0) s = fkzp_add(s, fkzp_scale(k[1], l_cur[idx4[d][k[0]][k[1]-1][k[2]]]));
                if (k[2] > 0) s = fkzp_add(s, fkzp_scale(k[2], l_cur[idx4[d][k[0]][k[1]][k[2]-1]]));
                if (k[3] > 0) s = fkzp_add(s, fkzp_scale(k[3], l_cur[idx4[d][k[0]][k[1]][k[2]]]));
                l_nxt[m] = s;
            }
            memcpy(l_cur, l_nxt, (size_t)cnt4[d + 1] * sizeof(FKZPhi));
        }

        __int128 p_cur[300], p_nxt[300];
        for (int m = 0; m < cnt4[7]; m++) p_cur[m] = (__int128)b_tet[t][m];
        for (int d = 7; d < 10; d++) {
            for (int m = 0; m < cnt4[d + 1]; m++) {
                int* k = list4[d + 1][m];
                __int128 s = 0;
                if (k[0] > 0) s += (__int128)k[0] * p_cur[idx4[d][k[0]-1][k[1]][k[2]]];
                if (k[1] > 0) s += (__int128)k[1] * p_cur[idx4[d][k[0]][k[1]-1][k[2]]];
                if (k[2] > 0) s += (__int128)k[2] * p_cur[idx4[d][k[0]][k[1]][k[2]-1]];
                if (k[3] > 0) s += (__int128)k[3] * p_cur[idx4[d][k[0]][k[1]][k[2]]];
                p_nxt[m] = s;
            }
            memcpy(p_cur, p_nxt, (size_t)cnt4[d + 1] * sizeof(__int128));
        }

        __int128 rhs_mul = (__int128)lam_num * (__int128)42 * (__int128)D_exp[t] * (__int128)D_exp[t];
        for (int m = 0; m < cnt4[10]; m++) {
            if (p_cur[m] <= 0) return 0;
            FKZPhi diff = fkzp_sub(fkzp_scale(lam_den, l_cur[m]), fkzp(rhs_mul * p_cur[m], 0));
            if (!fkzp_nonneg(diff)) return 0;
        }
    }
    *out_pde_ok = 1;
    return 1;
}

/* Complete Zero-Float Ring-Z & Ring-Z[phi] Certifier proving:
 *   lam1(P_20^*)^3 * |P_20^*|^2 < lam1(Icosahedron)^3 * |Icosahedron|^2! */
static inline int fk_certify_icosahedron_suboptimal_c(
    const int* a_flat,
    int scale_d,
    int q_unit,
    const int* u_fem175,
    const int64_t* w_barta372,
    int lam_ico_num,
    int lam_ico_den,
    int* out_i,
    double* out_d
) {
    memset(out_i, 0, 12 * sizeof(int));
    memset(out_d, 0, 10 * sizeof(double));
    if (!a_flat || !u_fem175 || !w_barta372 || scale_d <= 0 || q_unit <= 0 || lam_ico_num <= 0 || lam_ico_den <= 0)
        return 0;

    const int F = 20;
    const int64_t D = (int64_t)scale_d;
    FKIV3 A[20];
    for (int i = 0; i < F; i++) {
        A[i] = fkiv3(a_flat[3 * i + 0], a_flat[3 * i + 1], a_flat[3 * i + 2]);
        if (A[i].x == 0 && A[i].y == 0 && A[i].z == 0) return 0;
    }

    FKIV3 verts[64];
    int v_inc[64][3];
    int V = 0;
    for (int i = 0; i < F; i++) {
        for (int j = i + 1; j < F; j++) {
            for (int k = j + 1; k < F; k++) {
                __int128 dt = fkidet(A[i], A[j], A[k]);
                if (dt == 0) continue;
                __int128 nx = fkidet(fkiv3(D, A[i].y, A[i].z), fkiv3(D, A[j].y, A[j].z), fkiv3(D, A[k].y, A[k].z));
                __int128 ny = fkidet(fkiv3(A[i].x, D, A[i].z), fkiv3(A[j].x, D, A[j].z), fkiv3(A[k].x, D, A[k].z));
                __int128 nz = fkidet(fkiv3(A[i].x, A[i].y, D), fkiv3(A[j].x, A[j].y, D), fkiv3(A[k].x, A[k].y, D));
                __int128 adt = (dt < 0) ? -dt : dt;
                int sgn = (dt < 0) ? -1 : 1;
                __int128 snx = sgn * nx, sny = sgn * ny, snz = sgn * nz;
                __int128 rhs = (__int128)D * adt;
                int inside = 1, degen = 0;
                for (int m = 0; m < F; m++) {
                    if (m == i || m == j || m == k) continue;
                    __int128 lhs = (__int128)A[m].x * snx + (__int128)A[m].y * sny + (__int128)A[m].z * snz;
                    if (lhs > rhs) { inside = 0; break; }
                    if (lhs == rhs) {
                        int really = 1;
                        for (int m2 = m + 1; m2 < F; m2++) {
                            if (m2 == i || m2 == j || m2 == k) continue;
                            __int128 l2 = (__int128)A[m2].x * snx + (__int128)A[m2].y * sny + (__int128)A[m2].z * snz;
                            if (l2 > rhs) { really = 0; break; }
                        }
                        if (really) degen = 1;
                        inside = 0; break;
                    }
                }
                if (degen) return 0;
                if (inside) {
                    if (V >= 64 || (nx % dt != 0) || (ny % dt != 0) || (nz % dt != 0)) return 0;
                    verts[V] = fkiv3((int64_t)(nx / dt), (int64_t)(ny / dt), (int64_t)(nz / dt));
                    v_inc[V][0] = i; v_inc[V][1] = j; v_inc[V][2] = k;
                    V++;
                }
            }
        }
    }
    if (V != 36) return 0;

    typedef struct { FKIV3 va, vb, vc; int64_t det6; } FKTetZ20;
    FKTetZ20 tets[80];
    int n_tets = 0, deg_sum = 0, f5_cnt = 0, f6_cnt = 0;
    int64_t vol6_sum = 0;
    unsigned __int128 lcm_det = 1;

    for (int i = 0; i < F; i++) {
        int fv[16], nfv = 0;
        for (int v = 0; v < V; v++)
            if (v_inc[v][0] == i || v_inc[v][1] == i || v_inc[v][2] == i) fv[nfv++] = v;
        if (nfv == 5) f5_cnt++;
        else if (nfv == 6) f6_cnt++;
        else return 0;
        deg_sum += nfv;

        int cur = fv[0], nbrs[2], nn = 0;
        for (int q = 1; q < nfv; q++) {
            int cand = fv[q], sh = 0;
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    if (v_inc[cur][a] == v_inc[cand][b]) sh++;
            if (sh == 2) { if (nn >= 2) return 0; nbrs[nn++] = cand; }
        }
        if (nn != 2) return 0;
        int cyc[16];
        cyc[0] = cur;
        cyc[1] = (fkidet(verts[cur], verts[nbrs[0]], verts[nbrs[1]]) > 0) ? nbrs[0] : nbrs[1];
        for (int step = 2; step < nfv; step++) {
            int prev = cyc[step - 2], c = cyc[step - 1], nxt = -1;
            for (int q = 0; q < nfv; q++) {
                int cand = fv[q];
                if (cand == c || cand == prev) continue;
                int sh = 0;
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++)
                        if (v_inc[c][a] == v_inc[cand][b]) sh++;
                if (sh == 2) { nxt = cand; break; }
            }
            if (nxt < 0) return 0;
            cyc[step] = nxt;
        }
        for (int m = 1; m + 1 < nfv; m++) {
            if (n_tets >= 80) return 0;
            FKIV3 va = verts[cyc[0]], vb = verts[cyc[m]], vc = verts[cyc[m + 1]];
            int64_t d6 = (int64_t)fkidet(va, vb, vc);
            if (d6 <= 0) return 0;
            tets[n_tets++] = (FKTetZ20){va, vb, vc, d6};
            vol6_sum += d6;
            lcm_det = fku_lcm128(lcm_det, (unsigned __int128)d6);
            if (lcm_det == 0) return 0;
        }
    }
    int E_cnt = deg_sum / 2;
    if (f5_cnt != 12 || f6_cnt != 8 || deg_sum != 108 || E_cnt != 54 || n_tets != 68 || (vol6_sum % 6 != 0))
        return 0;
    int64_t vol_int = vol6_sum / 6;

    int loc[20][4], mult[20], n_loc = 0;
    static const int f3[4] = {1, 1, 2, 6};
    for (int i0 = 0; i0 <= 3; i0++)
        for (int i1 = 0; i1 <= 3 - i0; i1++)
            for (int i2 = 0; i2 <= 3 - i0 - i1; i2++) {
                int i3 = 3 - i0 - i1 - i2;
                loc[n_loc][0] = i0; loc[n_loc][1] = i1; loc[n_loc][2] = i2; loc[n_loc][3] = i3;
                mult[n_loc] = 6 / (f3[i0] * f3[i1] * f3[i2] * f3[i3]);
                n_loc++;
            }

    FKIV3 dof_pts[200];
    int n_dof = 0, tet_dof[68][20];
    for (int t = 0; t < n_tets; t++) {
        FKIV3 vs[4] = {fkiv3(0, 0, 0), tets[t].va, tets[t].vb, tets[t].vc};
        for (int a = 0; a < 20; a++) {
            if (loc[a][0] == 0) { tet_dof[t][a] = -1; continue; }
            FKIV3 pt3 = fkiv3(0, 0, 0);
            for (int q = 1; q < 4; q++) {
                pt3.x += loc[a][q] * vs[q].x;
                pt3.y += loc[a][q] * vs[q].y;
                pt3.z += loc[a][q] * vs[q].z;
            }
            int found = -1;
            for (int g = 0; g < n_dof; g++) {
                if (dof_pts[g].x == pt3.x && dof_pts[g].y == pt3.y && dof_pts[g].z == pt3.z) {
                    found = g; break;
                }
            }
            if (found < 0) {
                if (n_dof >= 200) return 0;
                found = n_dof++;
                dof_pts[found] = pt3;
            }
            tet_dof[t][a] = found;
        }
    }
    if (n_dof != 175) return 0;

    FKBigU QK_pos, QK_neg, QM_pos, QM_neg;
    fkbu_zero(&QK_pos); fkbu_zero(&QK_neg);
    fkbu_zero(&QM_pos); fkbu_zero(&QM_neg);

    for (int t = 0; t < n_tets; t++) {
        int64_t d6 = tets[t].det6;
        unsigned __int128 k_scale = lcm_det / (unsigned __int128)d6;
        FKIV3 C[4];
        C[1] = fkicross(tets[t].vb, tets[t].vc);
        C[2] = fkicross(tets[t].vc, tets[t].va);
        C[3] = fkicross(tets[t].va, tets[t].vb);
        C[0] = fkiv3(-(C[1].x + C[2].x + C[3].x),
                     -(C[1].y + C[2].y + C[3].y),
                     -(C[1].z + C[2].z + C[3].z));
        __int128 G[4][4];
        for (int q = 0; q < 4; q++)
            for (int r = 0; r < 4; r++)
                G[q][r] = fkidot(C[q], C[r]);

        int64_t c_loc[20];
        for (int a = 0; a < 20; a++)
            c_loc[a] = (tet_dof[t][a] < 0) ? 0 : ((int64_t)mult[a] * (int64_t)u_fem175[tet_dof[t][a]]);

        for (int a = 0; a < 20; a++) {
            if (c_loc[a] == 0) continue;
            for (int b = 0; b < 20; b++) {
                if (c_loc[b] == 0) continue;
                __int128 cc = (__int128)c_loc[a] * (__int128)c_loc[b];
                int64_t m_beta = fk_beta9_int(loc[a][0]+loc[b][0], loc[a][1]+loc[b][1],
                                              loc[a][2]+loc[b][2], loc[a][3]+loc[b][3]);
                __int128 dm = cc * (__int128)d6 * (__int128)m_beta;
                FKBigU bDm;
                if (dm >= 0) {
                    fkbu_from_u128(&bDm, (unsigned __int128)dm);
                    fkbu_add(&QM_pos, &QM_pos, &bDm);
                } else {
                    fkbu_from_u128(&bDm, (unsigned __int128)(-dm));
                    fkbu_add(&QM_neg, &QM_neg, &bDm);
                }

                __int128 kd = 0;
                for (int q = 0; q < 4; q++) {
                    if (loc[a][q] == 0) continue;
                    for (int r = 0; r < 4; r++) {
                        if (loc[b][r] == 0) continue;
                        int s[4] = {loc[a][0]+loc[b][0], loc[a][1]+loc[b][1],
                                    loc[a][2]+loc[b][2], loc[a][3]+loc[b][3]};
                        s[q]--; s[r]--;
                        kd += G[q][r] * (__int128)(loc[a][q] * loc[b][r]) * (__int128)fk_beta9_int(s[0], s[1], s[2], s[3]);
                    }
                }
                if (kd != 0) {
                    int sgn_k = ((cc > 0) == (kd > 0)) ? 1 : -1;
                    unsigned __int128 ucc = (cc < 0) ? (-(unsigned __int128)cc) : (unsigned __int128)cc;
                    unsigned __int128 ukd = (kd < 0) ? (-(unsigned __int128)kd) : (unsigned __int128)kd;
                    FKBigU bCK, bKd, bProd;
                    fkbu_from_u128(&bCK, ucc * k_scale);
                    fkbu_from_u128(&bKd, ukd);
                    fkbu_mul(&bProd, &bCK, &bKd);
                    if (sgn_k > 0) fkbu_add(&QK_pos, &QK_pos, &bProd);
                    else           fkbu_add(&QK_neg, &QK_neg, &bProd);
                }
            }
        }
    }
    if (fkbu_cmp(&QK_pos, &QK_neg) <= 0 || fkbu_cmp(&QM_pos, &QM_neg) <= 0) return 0;
    FKBigU bQK, bQM;
    fkbu_sub(&bQK, &QK_pos, &QK_neg);
    fkbu_sub(&bQM, &QM_pos, &QM_neg);

    int pos_ok = 0, flux_ok = 0, pde_ok = 0;
    int barta_ok = fk_verify_icosahedron_barta_zphi(
        w_barta372, (int64_t)lam_ico_num, (int64_t)lam_ico_den,
        &pos_ok, &flux_ok, &pde_ok
    );

    /* Exact 1,016-bit Pure-Integer Cross-Multiplied Cubed Inequality in Z[phi]:
     *   B_big = 9 * (lam_ico_den^3) * (QK^3) * (vol_int^2)
     *   A_big = 400 * (lam_ico_num^3) * ((lcm_det * QM)^3)
     *   Verify: B_big < A_big * (2 + 3*phi) = A_big * (7 + 3*sqrt(5))/2
     *           <=> 2*B_big <= 7*A_big  OR  (2*B_big - 7*A_big)^2 < 45 * A_big^2! */
    FKBigU bLcm, bDQM, bDQM2, bDQM3, bQK2, bQK3, bCL, bCR, bBbig, bAbig;
    fkbu_from_u128(&bLcm, lcm_det);
    fkbu_mul(&bDQM, &bLcm, &bQM);
    fkbu_mul(&bDQM2, &bDQM, &bDQM);
    fkbu_mul(&bDQM3, &bDQM2, &bDQM);

    fkbu_mul(&bQK2, &bQK, &bQK);
    fkbu_mul(&bQK3, &bQK2, &bQK);

    unsigned __int128 uCL = (unsigned __int128)9ULL *
        (unsigned __int128)lam_ico_den * (unsigned __int128)lam_ico_den * (unsigned __int128)lam_ico_den *
        (unsigned __int128)vol_int * (unsigned __int128)vol_int;
    unsigned __int128 uCR = (unsigned __int128)400ULL *
        (unsigned __int128)lam_ico_num * (unsigned __int128)lam_ico_num * (unsigned __int128)lam_ico_num;
    fkbu_from_u128(&bCL, uCL);
    fkbu_from_u128(&bCR, uCR);
    fkbu_mul(&bBbig, &bQK3, &bCL);
    fkbu_mul(&bAbig, &bDQM3, &bCR);

    FKBigU b2, b7, b45, b2B, b7A;
    fkbu_from_u128(&b2, 2ULL);
    fkbu_from_u128(&b7, 7ULL);
    fkbu_from_u128(&b45, 45ULL);
    fkbu_mul(&b2B, &b2, &bBbig);
    fkbu_mul(&b7A, &b7, &bAbig);

    int ineq_ok = 0;
    if (fkbu_cmp(&b2B, &b7A) <= 0) {
        ineq_ok = 1;
    } else {
        FKBigU bDiff, bDiff2, bA2, b45A2;
        fkbu_sub(&bDiff, &b2B, &b7A);
        fkbu_mul(&bDiff2, &bDiff, &bDiff);
        fkbu_mul(&bA2, &bAbig, &bAbig);
        fkbu_mul(&b45A2, &b45, &bA2);
        ineq_ok = (fkbu_cmp(&bDiff2, &b45A2) < 0) ? 1 : 0;
    }
    int strict_beat = (barta_ok && ineq_ok) ? 1 : 0;

    out_i[0] = F;
    out_i[1] = V;
    out_i[2] = E_cnt;
    out_i[3] = n_tets;
    out_i[4] = n_dof;
    out_i[5] = pos_ok;
    out_i[6] = flux_ok;
    out_i[7] = pde_ok;
    out_i[8] = strict_beat;
    out_i[9] = f5_cnt;
    out_i[10] = f6_cnt;

    double sf = (double)scale_d / (double)q_unit;
    double vol_unit = (double)vol_int / (sf * sf * sf);
    double lam_chal_scaled = fkbu_to_double(&bQK) / fkbu_to_double(&bDQM);
    double lam_chal_unit   = lam_chal_scaled * (sf * sf);
    double cub_chal = lam_chal_unit * lam_chal_unit * lam_chal_unit * vol_unit * vol_unit;
    double phi_chal = cbrt(cub_chal);

    double gold = (1.0 + sqrt(5.0)) * 0.5;
    double lam_ico = (double)lam_ico_num / (double)lam_ico_den;
    double cub_ico = lam_ico * lam_ico * lam_ico * (400.0 / 9.0) * (2.0 + 3.0 * gold);
    double phi_ico = cbrt(cub_ico);

    out_d[0] = vol_unit;
    out_d[1] = lam_chal_unit;
    out_d[2] = phi_chal;
    out_d[3] = cub_chal;
    out_d[4] = lam_ico;
    out_d[5] = phi_ico;
    out_d[6] = cub_ico;
    out_d[7] = cub_ico - cub_chal;

    return strict_beat;
}

/* Format zero-division Lean 4 structural mesh, p=3 lattice & collar4 maps for F = 20 */
static inline int fk_format_lean_f20_defs_c(const int* a_flat, int scale_d, char* out_buf, int cap) {
    if (!a_flat || !out_buf || cap < 32768 || scale_d <= 0) return 0;
    out_buf[0] = '\0';
    const int F = 20;
    const int64_t D = (int64_t)scale_d;
    FKIV3 A[20];
    for (int i = 0; i < F; i++) {
        A[i] = fkiv3(a_flat[3 * i + 0], a_flat[3 * i + 1], a_flat[3 * i + 2]);
        if (A[i].x == 0 && A[i].y == 0 && A[i].z == 0) return 0;
    }

    FKIV3 verts[64];
    int v_inc[64][3];
    int V = 0;
    for (int i = 0; i < F; i++) {
        for (int j = i + 1; j < F; j++) {
            for (int k = j + 1; k < F; k++) {
                __int128 dt = fkidet(A[i], A[j], A[k]);
                if (dt == 0) continue;
                __int128 nx = fkidet(fkiv3(D, A[i].y, A[i].z), fkiv3(D, A[j].y, A[j].z), fkiv3(D, A[k].y, A[k].z));
                __int128 ny = fkidet(fkiv3(A[i].x, D, A[i].z), fkiv3(A[j].x, D, A[j].z), fkiv3(A[k].x, D, A[k].z));
                __int128 nz = fkidet(fkiv3(A[i].x, A[i].y, D), fkiv3(A[j].x, A[j].y, D), fkiv3(A[k].x, A[k].y, D));
                __int128 adt = (dt < 0) ? -dt : dt;
                int sgn = (dt < 0) ? -1 : 1;
                __int128 snx = sgn * nx, sny = sgn * ny, snz = sgn * nz;
                __int128 rhs = (__int128)D * adt;
                int inside = 1, degen = 0;
                for (int m = 0; m < F; m++) {
                    if (m == i || m == j || m == k) continue;
                    __int128 lhs = (__int128)A[m].x * snx + (__int128)A[m].y * sny + (__int128)A[m].z * snz;
                    if (lhs > rhs) { inside = 0; break; }
                    if (lhs == rhs) {
                        int really = 1;
                        for (int m2 = m + 1; m2 < F; m2++) {
                            if (m2 == i || m2 == j || m2 == k) continue;
                            __int128 l2 = (__int128)A[m2].x * snx + (__int128)A[m2].y * sny + (__int128)A[m2].z * snz;
                            if (l2 > rhs) { really = 0; break; }
                        }
                        if (really) degen = 1;
                        inside = 0; break;
                    }
                }
                if (degen) return 0;
                if (inside) {
                    if (V >= 64 || (nx % dt != 0) || (ny % dt != 0) || (nz % dt != 0)) return 0;
                    verts[V] = fkiv3((int64_t)(nx / dt), (int64_t)(ny / dt), (int64_t)(nz / dt));
                    v_inc[V][0] = i; v_inc[V][1] = j; v_inc[V][2] = k;
                    V++;
                }
            }
        }
    }
    if (V != 36) return 0;

    int cycs[20][16], cyc_len[20];
    int tet_idx[68][3];
    int64_t tet_d6[68];
    int n_tets = 0, deg_sum = 0;
    int64_t vol6_sum = 0;
    unsigned __int128 lcm_det = 1;

    for (int i = 0; i < F; i++) {
        int fv[16], nfv = 0;
        for (int v = 0; v < V; v++)
            if (v_inc[v][0] == i || v_inc[v][1] == i || v_inc[v][2] == i) fv[nfv++] = v;
        if (nfv != 5 && nfv != 6) return 0;
        deg_sum += nfv;
        int cur = fv[0], nbrs[2], nn = 0;
        for (int q = 1; q < nfv; q++) {
            int cand = fv[q], sh = 0;
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < 3; b++)
                    if (v_inc[cur][a] == v_inc[cand][b]) sh++;
            if (sh == 2) { if (nn >= 2) return 0; nbrs[nn++] = cand; }
        }
        if (nn != 2) return 0;
        cycs[i][0] = cur;
        cycs[i][1] = (fkidet(verts[cur], verts[nbrs[0]], verts[nbrs[1]]) > 0) ? nbrs[0] : nbrs[1];
        for (int step = 2; step < nfv; step++) {
            int prev = cycs[i][step - 2], c = cycs[i][step - 1], nxt = -1;
            for (int q = 0; q < nfv; q++) {
                int cand = fv[q];
                if (cand == c || cand == prev) continue;
                int sh = 0;
                for (int a = 0; a < 3; a++)
                    for (int b = 0; b < 3; b++)
                        if (v_inc[c][a] == v_inc[cand][b]) sh++;
                if (sh == 2) { nxt = cand; break; }
            }
            if (nxt < 0) return 0;
            cycs[i][step] = nxt;
        }
        cyc_len[i] = nfv;
        for (int m = 1; m + 1 < nfv; m++) {
            if (n_tets >= 68) return 0;
            int ia = cycs[i][0], ib = cycs[i][m], ic = cycs[i][m + 1];
            int64_t d6 = (int64_t)fkidet(verts[ia], verts[ib], verts[ic]);
            if (d6 <= 0) return 0;
            tet_idx[n_tets][0] = ia; tet_idx[n_tets][1] = ib; tet_idx[n_tets][2] = ic;
            tet_d6[n_tets] = d6;
            n_tets++;
            vol6_sum += d6;
            lcm_det = fku_lcm128(lcm_det, (unsigned __int128)d6);
            if (lcm_det == 0) return 0;
        }
    }
    if (deg_sum != 108 || n_tets != 68 || (vol6_sum % 6 != 0)) return 0;
    int64_t vol_int = vol6_sum / 6;

    int loc10[10][4], nl10 = 0;
    for (int i0 = 1; i0 <= 3; i0++)
        for (int i1 = 0; i1 <= 3 - i0; i1++)
            for (int i2 = 0; i2 <= 3 - i0 - i1; i2++) {
                loc10[nl10][0] = i0; loc10[nl10][1] = i1;
                loc10[nl10][2] = i2; loc10[nl10][3] = 3 - i0 - i1 - i2;
                nl10++;
            }

    FKIV3 dof_pts[200];
    int n_dof = 0, tet_dof10[68][10];
    for (int t = 0; t < 68; t++) {
        FKIV3 va = verts[tet_idx[t][0]], vb = verts[tet_idx[t][1]], vc = verts[tet_idx[t][2]];
        for (int a = 0; a < 10; a++) {
            FKIV3 pt3 = fkiv3(
                loc10[a][1] * va.x + loc10[a][2] * vb.x + loc10[a][3] * vc.x,
                loc10[a][1] * va.y + loc10[a][2] * vb.y + loc10[a][3] * vc.y,
                loc10[a][1] * va.z + loc10[a][2] * vb.z + loc10[a][3] * vc.z
            );
            int found = -1;
            for (int g = 0; g < n_dof; g++)
                if (dof_pts[g].x == pt3.x && dof_pts[g].y == pt3.y && dof_pts[g].z == pt3.z) {
                    found = g; break;
                }
            if (found < 0) {
                if (n_dof >= 200) return 0;
                found = n_dof++;
                dof_pts[found] = pt3;
            }
            tet_dof10[t][a] = found;
        }
    }
    if (n_dof != 175) return 0;

    int pts372[372][3], tet_map[4][120];
    if (fk_build_ico_collar4_map(pts372, tet_map) != 372) return 0;

    int pos = 0;
    pos = fk_append_str(out_buf, cap, pos, "def c36LcmDet : Int := ");
    pos = fk_append_u128(out_buf, cap, pos, lcm_det);
    pos = fk_append_str(out_buf, cap, pos, "\ndef c36VolInt : Int := ");
    pos = fk_append_li(out_buf, cap, pos, vol_int);

    pos = fk_append_str(out_buf, cap, pos, "\n\ndef c36Verts36 : List (IV3 × Nat × Nat × Nat) := [\n  ");
    for (int v = 0; v < 36; v++) {
        if (v > 0) pos = fk_append_str(out_buf, cap, pos, (v % 3 == 0) ? ",\n  " : ", ");
        pos = fk_append_str(out_buf, cap, pos, "(");
        pos = fk_append_iv3(out_buf, cap, pos, verts[v]);
        char inc_s[64];
        snprintf(inc_s, sizeof(inc_s), ", %d, %d, %d)", v_inc[v][0], v_inc[v][1], v_inc[v][2]);
        pos = fk_append_str(out_buf, cap, pos, inc_s);
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef c36Cycles20 : List (Nat × List Nat) := [\n  ");
    for (int f = 0; f < 20; f++) {
        if (f > 0) pos = fk_append_str(out_buf, cap, pos, (f % 4 == 0) ? ",\n  " : ", ");
        char hd[32];
        snprintf(hd, sizeof(hd), "(%d, [", f);
        pos = fk_append_str(out_buf, cap, pos, hd);
        for (int k = 0; k < cyc_len[f]; k++) {
            char vs[24];
            snprintf(vs, sizeof(vs), "%s%d", (k == 0) ? "" : ", ", cycs[f][k]);
            pos = fk_append_str(out_buf, cap, pos, vs);
        }
        pos = fk_append_str(out_buf, cap, pos, "])");
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef c36DofPts175 : List IV3 := [\n  ");
    for (int g = 0; g < 175; g++) {
        if (g > 0) pos = fk_append_str(out_buf, cap, pos, (g % 5 == 0) ? ",\n  " : ", ");
        pos = fk_append_iv3(out_buf, cap, pos, dof_pts[g]);
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef c36Tets68 : List (Nat × Nat × Nat × Int × List Nat) := [\n  ");
    for (int t = 0; t < 68; t++) {
        if (t > 0) pos = fk_append_str(out_buf, cap, pos, ",\n  ");
        unsigned __int128 ks = lcm_det / (unsigned __int128)tet_d6[t];
        char thd[64];
        snprintf(thd, sizeof(thd), "(%d, %d, %d, ", tet_idx[t][0], tet_idx[t][1], tet_idx[t][2]);
        pos = fk_append_str(out_buf, cap, pos, thd);
        pos = fk_append_u128(out_buf, cap, pos, ks);
        pos = fk_append_str(out_buf, cap, pos, ", [");
        for (int a = 0; a < 10; a++) {
            char gs[24];
            snprintf(gs, sizeof(gs), "%s%d", (a == 0) ? "" : ", ", tet_dof10[t][a]);
            pos = fk_append_str(out_buf, cap, pos, gs);
        }
        pos = fk_append_str(out_buf, cap, pos, "])");
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n\ndef icoPts372 : List (Nat × Nat × Nat) := [\n  ");
    for (int g = 0; g < 372; g++) {
        if (g > 0) pos = fk_append_str(out_buf, cap, pos, (g % 8 == 0) ? ",\n  " : ", ");
        char ps[48];
        snprintf(ps, sizeof(ps), "(%d, %d, %d)", pts372[g][0], pts372[g][1], pts372[g][2]);
        pos = fk_append_str(out_buf, cap, pos, ps);
    }
    pos = fk_append_str(out_buf, cap, pos, "\n]\n");
    for (int t = 0; t < 4; t++) {
        char mhd[64];
        snprintf(mhd, sizeof(mhd), "\ndef icoMap%d : List Nat := [\n  ", t);
        pos = fk_append_str(out_buf, cap, pos, mhd);
        for (int m = 0; m < 120; m++) {
            if (m > 0) pos = fk_append_str(out_buf, cap, pos, (m % 15 == 0) ? ",\n  " : ", ");
            char ms[24];
            snprintf(ms, sizeof(ms), "%d", tet_map[t][m]);
            pos = fk_append_str(out_buf, cap, pos, ms);
        }
        pos = fk_append_str(out_buf, cap, pos, "\n]\n");
    }
    return (pos < cap - 64) ? 1 : 0;
}

/* ----------------------------------------------------------------------------
 * PART 3: Fast Double p-FEM (p = 1..6) Discovery & Shape Optimizer Engine
 * ---------------------------------------------------------------------------- */
typedef struct { double x, y, z; } FKV3;
static inline FKV3 fkv3(double x, double y, double z) { return (FKV3){x, y, z}; }
static inline FKV3 fkvadd(FKV3 a, FKV3 b) { return fkv3(a.x+b.x, a.y+b.y, a.z+b.z); }
static inline FKV3 fkvsub(FKV3 a, FKV3 b) { return fkv3(a.x-b.x, a.y-b.y, a.z-b.z); }
static inline FKV3 fkvmul(FKV3 a, double s) { return fkv3(a.x*s, a.y*s, a.z*s); }
static inline double fkvdot(FKV3 a, FKV3 b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
static inline FKV3 fkvcross(FKV3 a, FKV3 b) {
    return fkv3(a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x);
}
static inline double fkvdet(FKV3 a, FKV3 b, FKV3 c) { return fkvdot(a, fkvcross(b, c)); }
static inline double fkvlen(FKV3 a) { return sqrt(fkvdot(a, a)); }

#define FK_MAX_F 32
#define FK_MAX_TETS 128

typedef struct {
    FKV3 v[4];
    double vol6;
    FKV3 grad_lam[4];
} FKMacroTet;

typedef struct {
    int n_verts;
    int f_active;
    int n_tets;
    FKMacroTet tets[FK_MAX_TETS];
    double volume;
} FKPolyMesh;

static inline double fk_fact_d(int k) {
    static const double ft[20] = {
        1.0, 1.0, 2.0, 6.0, 24.0, 120.0, 720.0, 5040.0, 40320.0, 362880.0,
        3628800.0, 39916800.0, 479001600.0, 6227020800.0, 87178291200.0,
        1307674368000.0, 20922789888000.0, 355687428096000.0,
        6402373705728000.0, 121645100408832000.0
    };
    return ft[k];
}

static inline double fk_tet_beta_d(int a0, int a1, int a2, int a3) {
    return (fk_fact_d(a0) * fk_fact_d(a1) * fk_fact_d(a2) * fk_fact_d(a3)) /
           fk_fact_d(a0 + a1 + a2 + a3 + 3);
}

static inline int fk_build_poly_mesh(int F, const FKV3* U, FKPolyMesh* pm) {
    memset(pm, 0, sizeof(*pm));
    if (F < 4 || F > FK_MAX_F) return 0;
    FKV3 f_verts[FK_MAX_F][24];
    int f_nv[FK_MAX_F] = {0};
    FKV3 all_v[160];
    int n_all = 0;

    for (int i = 0; i < F; i++) {
        double un2 = fkvdot(U[i], U[i]);
        if (un2 < 1e-18) continue;
        FKV3 n = fkvmul(U[i], 1.0 / sqrt(un2));
        FKV3 p0 = fkvmul(U[i], 1.0 / un2);
        FKV3 ref = (fabs(n.x) < 0.8) ? fkv3(1, 0, 0) : fkv3(0, 1, 0);
        FKV3 e1 = fkvcross(n, ref); e1 = fkvmul(e1, 1.0 / fkvlen(e1));
        FKV3 e2 = fkvcross(n, e1);
        const double M = 40.0;
        double px[32] = {-M, M, M, -M}, py[32] = {-M, -M, M, M};
        int np = 4;
        for (int j = 0; j < F && np >= 3; j++) {
            if (j == i) continue;
            double ax = fkvdot(U[j], e1), ay = fkvdot(U[j], e2), rhs = 1.0 - fkvdot(U[j], p0);
            double nx[32], ny[32]; int nnp = 0;
            for (int k = 0; k < np; k++) {
                int k2 = (k + 1) % np;
                double d1 = ax*px[k] + ay*py[k] - rhs, d2 = ax*px[k2] + ay*py[k2] - rhs;
                if (d1 <= 1e-12) { nx[nnp] = px[k]; ny[nnp] = py[k]; nnp++; }
                if ((d1 < -1e-12 && d2 > 1e-12) || (d1 > 1e-12 && d2 < -1e-12)) {
                    double t = d1 / (d1 - d2);
                    nx[nnp] = px[k] + t*(px[k2]-px[k]);
                    ny[nnp] = py[k] + t*(py[k2]-py[k]);
                    nnp++;
                }
            }
            np = nnp;
            memcpy(px, nx, (size_t)np * sizeof(double));
            memcpy(py, ny, (size_t)np * sizeof(double));
        }
        if (np >= 3) {
            int m = 0;
            for (int k = 0; k < np; k++) {
                FKV3 pt = fkvadd(p0, fkvadd(fkvmul(e1, px[k]), fkvmul(e2, py[k])));
                if (fkvlen(pt) > 35.0 || m >= 24) return 0;
                if (m > 0 && fkvlen(fkvsub(pt, f_verts[i][m - 1])) < 1e-9) continue;
                f_verts[i][m++] = pt;
            }
            if (m >= 3 && fkvlen(fkvsub(f_verts[i][0], f_verts[i][m - 1])) < 1e-9) m--;
            if (m >= 3) {
                f_nv[i] = m; pm->f_active++;
                for (int k = 0; k < m; k++) {
                    int found = -1;
                    for (int q = 0; q < n_all; q++)
                        if (fkvlen(fkvsub(all_v[q], f_verts[i][k])) < 1e-7) { found = q; break; }
                    if (found < 0) {
                        if (n_all >= 160) return 0;
                        found = n_all++;
                        all_v[found] = f_verts[i][k];
                    }
                    f_verts[i][k] = all_v[found];
                }
            }
        }
    }
    if (pm->f_active < 4 || n_all < 4) return 0;
    pm->n_verts = n_all;

    FKV3 apex = fkv3(0, 0, 0);
    int nt = 0; double vol_tot = 0.0;
    for (int i = 0; i < F; i++) {
        int m = f_nv[i];
        if (m < 3) continue;
        for (int k = 1; k + 1 < m; k++) {
            if (nt >= FK_MAX_TETS) return 0;
            FKV3 a = apex, b = f_verts[i][0], c = f_verts[i][k], d = f_verts[i][k + 1];
            double det = fkvdet(fkvsub(b, a), fkvsub(c, a), fkvsub(d, a));
            if (det < 0.0) { FKV3 tmp = c; c = d; d = tmp; det = -det; }
            if (det < 1e-13) continue;
            FKMacroTet* T = &pm->tets[nt++];
            T->v[0] = a; T->v[1] = b; T->v[2] = c; T->v[3] = d;
            T->vol6 = det;
            vol_tot += det / 6.0;
            FKV3 e1 = fkvsub(b, a), e2 = fkvsub(c, a), e3 = fkvsub(d, a);
            T->grad_lam[1] = fkvmul(fkvcross(e2, e3), 1.0 / det);
            T->grad_lam[2] = fkvmul(fkvcross(e3, e1), 1.0 / det);
            T->grad_lam[3] = fkvmul(fkvcross(e1, e2), 1.0 / det);
            T->grad_lam[0] = fkvmul(fkvadd(T->grad_lam[1], fkvadd(T->grad_lam[2], T->grad_lam[3])), -1.0);
        }
    }
    pm->n_tets = nt;
    pm->volume = vol_tot;
    return (nt >= 4 && vol_tot > 1e-12) ? 1 : 0;
}

static inline int fk_eval_pfem_c(int F, const double* u_flat, int p, int* out_i, double* out_d) {
    memset(out_i, 0, 6 * sizeof(int));
    memset(out_d, 0, 6 * sizeof(double));
    if (F < 4 || F > FK_MAX_F || p < 1 || p > 6) return 0;

    FKV3 U[FK_MAX_F];
    for (int i = 0; i < F; i++) U[i] = fkv3(u_flat[3*i], u_flat[3*i+1], u_flat[3*i+2]);
    FKPolyMesh* pm = (FKPolyMesh*)malloc(sizeof(FKPolyMesh));
    if (!fk_build_poly_mesh(F, U, pm)) { free(pm); return 0; }

    int loc[90][4], n_loc = 0;
    for (int i0 = 0; i0 <= p; i0++)
        for (int i1 = 0; i1 <= p - i0; i1++)
            for (int i2 = 0; i2 <= p - i0 - i1; i2++) {
                loc[n_loc][0] = i0; loc[n_loc][1] = i1;
                loc[n_loc][2] = i2; loc[n_loc][3] = p - i0 - i1 - i2;
                n_loc++;
            }

    double mult[90], ref_M[90][90], ref_D[90][90][4][4];
    for (int a = 0; a < n_loc; a++) {
        mult[a] = fk_fact_d(p) / (fk_fact_d(loc[a][0]) * fk_fact_d(loc[a][1]) *
                                  fk_fact_d(loc[a][2]) * fk_fact_d(loc[a][3]));
        for (int b = a; b < n_loc; b++) {
            double m = fk_tet_beta_d(loc[a][0]+loc[b][0], loc[a][1]+loc[b][1],
                                     loc[a][2]+loc[b][2], loc[a][3]+loc[b][3]);
            ref_M[a][b] = ref_M[b][a] = m;
            for (int q = 0; q < 4; q++)
                for (int r = 0; r < 4; r++) {
                    int aq = loc[a][q], br = loc[b][r];
                    double val = 0.0;
                    if (aq > 0 && br > 0) {
                        int s[4] = {loc[a][0]+loc[b][0], loc[a][1]+loc[b][1],
                                    loc[a][2]+loc[b][2], loc[a][3]+loc[b][3]};
                        s[q]--; s[r]--;
                        val = (double)(aq * br) * fk_tet_beta_d(s[0], s[1], s[2], s[3]);
                    }
                    ref_D[a][b][q][r] = val;
                    ref_D[b][a][r][q] = val;
                }
        }
    }

    FKV3* dof_pos = (FKV3*)malloc(2048 * sizeof(FKV3));
    int n_dof = 0, tet_dof[FK_MAX_TETS][90];
    for (int t = 0; t < pm->n_tets; t++) {
        const FKMacroTet* T = &pm->tets[t];
        for (int a = 0; a < n_loc; a++) {
            if (loc[a][0] == 0) { tet_dof[t][a] = -1; continue; }
            FKV3 pt = fkvmul(fkvadd(fkvmul(T->v[0], loc[a][0]),
                             fkvadd(fkvmul(T->v[1], loc[a][1]),
                             fkvadd(fkvmul(T->v[2], loc[a][2]),
                                    fkvmul(T->v[3], loc[a][3])))), 1.0 / (double)p);
            int found = -1;
            for (int g = 0; g < n_dof; g++)
                if (fkvlen(fkvsub(dof_pos[g], pt)) < 1e-7) { found = g; break; }
            if (found < 0) {
                if (n_dof >= 2048) { free(dof_pos); free(pm); return 0; }
                found = n_dof++;
                dof_pos[found] = pt;
            }
            tet_dof[t][a] = found;
        }
    }
    free(dof_pos);
    if (n_dof < 1) { free(pm); return 0; }

    double* K = (double*)calloc((size_t)(n_dof * n_dof), sizeof(double));
    double* M = (double*)calloc((size_t)(n_dof * n_dof), sizeof(double));
    for (int t = 0; t < pm->n_tets; t++) {
        const FKMacroTet* T = &pm->tets[t];
        double Gdot[4][4];
        for (int q = 0; q < 4; q++)
            for (int r = 0; r < 4; r++)
                Gdot[q][r] = fkvdot(T->grad_lam[q], T->grad_lam[r]);
        for (int a = 0; a < n_loc; a++) {
            int ga = tet_dof[t][a]; if (ga < 0) continue;
            for (int b = 0; b < n_loc; b++) {
                int gb = tet_dof[t][b]; if (gb < 0) continue;
                double mm = mult[a] * mult[b] * T->vol6;
                M[ga * n_dof + gb] += mm * ref_M[a][b];
                double kd = 0.0;
                for (int q = 0; q < 4; q++)
                    for (int r = 0; r < 4; r++)
                        kd += Gdot[q][r] * ref_D[a][b][q][r];
                K[ga * n_dof + gb] += mm * kd;
            }
        }
    }

    double* L = (double*)malloc((size_t)(n_dof * n_dof) * sizeof(double));
    memcpy(L, K, (size_t)(n_dof * n_dof) * sizeof(double));
    for (int i = 0; i < n_dof; i++) {
        for (int j = 0; j <= i; j++) {
            double s = L[i * n_dof + j];
            for (int k = 0; k < j; k++) s -= L[i * n_dof + k] * L[j * n_dof + k];
            L[i * n_dof + j] = (i == j) ? sqrt(fmax(s, 1e-18)) : (s / L[j * n_dof + j]);
        }
    }

    double* u = (double*)malloc((size_t)n_dof * sizeof(double));
    double* rhs = (double*)malloc((size_t)n_dof * sizeof(double));
    double* y = (double*)malloc((size_t)n_dof * sizeof(double));
    for (int i = 0; i < n_dof; i++) u[i] = 1.0;

    double lam = 0.0;
    for (int it = 0; it < 80; it++) {
        for (int i = 0; i < n_dof; i++) {
            double s = 0.0;
            for (int j = 0; j < n_dof; j++) s += M[i * n_dof + j] * u[j];
            rhs[i] = s;
        }
        for (int i = 0; i < n_dof; i++) {
            double s = rhs[i];
            for (int k = 0; k < i; k++) s -= L[i * n_dof + k] * y[k];
            y[i] = s / L[i * n_dof + i];
        }
        for (int i = n_dof - 1; i >= 0; i--) {
            double s = y[i];
            for (int k = i + 1; k < n_dof; k++) s -= L[k * n_dof + i] * u[k];
            u[i] = s / L[i * n_dof + i];
        }
        double uKu = 0.0, uMu = 0.0;
        for (int i = 0; i < n_dof; i++) {
            double ku = 0.0, mu = 0.0;
            for (int j = 0; j < n_dof; j++) { ku += K[i*n_dof+j]*u[j]; mu += M[i*n_dof+j]*u[j]; }
            uKu += u[i] * ku; uMu += u[i] * mu;
        }
        lam = uKu / uMu;
        double inv = 1.0 / sqrt(uMu);
        for (int i = 0; i < n_dof; i++) u[i] *= inv;
    }

    double vol = pm->volume;
    double phi = lam * pow(vol, 2.0 / 3.0);
    double cub = lam * lam * lam * vol * vol;

    out_i[0] = pm->f_active;
    out_i[1] = pm->n_verts;
    out_i[2] = pm->n_tets;
    out_i[3] = n_dof;
    out_d[0] = vol;
    out_d[1] = lam;
    out_d[2] = phi;
    out_d[3] = cub;

    free(K); free(M); free(L); free(u); free(rhs); free(y); free(pm);
    return 1;
}

static inline void fk_fill_d2d8_flat(double a1, double b1, double a2, double b2, double* u_flat) {
    double tmp[24] = {
         a1, 0.0,  b1,   -a1, 0.0,  b1,
        0.0,  a1, -b1,   0.0, -a1, -b1,
         a2, 0.0, -b2,   -a2, 0.0, -b2,
        0.0,  a2,  b2,   0.0, -a2,  b2
    };
    memcpy(u_flat, tmp, sizeof(tmp));
}

static inline int fk_optimize_d2d8_c(double b1, double a2, double b2, int deg_p, double* out_par4) {
    int oi[6]; double od[6], u24[24];
    fk_fill_d2d8_flat(1.0, b1, a2, b2, u24);
    if (!fk_eval_pfem_c(8, u24, deg_p, oi, od) || oi[0] != 8 || oi[1] != 12) return 0;
    double best = od[2];
    double pars[3] = {b1, a2, b2};
    double step = 0.04;
    for (int round = 0; round < 16; round++) {
        for (int d = 0; d < 3; d++) {
            for (int sgn = -1; sgn <= 1; sgn += 2) {
                double tp[3] = {pars[0], pars[1], pars[2]};
                tp[d] += sgn * step;
                fk_fill_d2d8_flat(1.0, tp[0], tp[1], tp[2], u24);
                if (fk_eval_pfem_c(8, u24, deg_p, oi, od) && oi[0] == 8 && oi[1] == 12) {
                    if (od[2] < best) {
                        best = od[2];
                        pars[0] = tp[0]; pars[1] = tp[1]; pars[2] = tp[2];
                    }
                }
            }
        }
        step *= 0.70;
    }
    out_par4[0] = pars[0]; out_par4[1] = pars[1]; out_par4[2] = pars[2]; out_par4[3] = best;
    return 1;
}

static inline void fk_fill_d2h_c36_flat(
    double hz, double rx, double ax, double ay,
    double ry, double z1, double bx, double by, double z2,
    double* u_flat
) {
    int k = 0;
    u_flat[k++] = 0.0; u_flat[k++] = 0.0; u_flat[k++] =  hz;
    u_flat[k++] = 0.0; u_flat[k++] = 0.0; u_flat[k++] = -hz;
    u_flat[k++] =  rx; u_flat[k++] = 0.0; u_flat[k++] = 0.0;
    u_flat[k++] = -rx; u_flat[k++] = 0.0; u_flat[k++] = 0.0;
    for (int sx = -1; sx <= 1; sx += 2)
        for (int sy = -1; sy <= 1; sy += 2) {
            u_flat[k++] = sx * ax; u_flat[k++] = sy * ay; u_flat[k++] = 0.0;
        }
    for (int sy = -1; sy <= 1; sy += 2)
        for (int sz = -1; sz <= 1; sz += 2) {
            u_flat[k++] = 0.0; u_flat[k++] = sy * ry; u_flat[k++] = sz * z1;
        }
    for (int sx = -1; sx <= 1; sx += 2)
        for (int sy = -1; sy <= 1; sy += 2)
            for (int sz = -1; sz <= 1; sz += 2) {
                u_flat[k++] = sx * bx; u_flat[k++] = sy * by; u_flat[k++] = sz * z2;
            }
}

static inline int fk_optimize_c36_c(double hz0, double r_sh0, double z_sh0, int deg_p, double* out_u60) {
    const double s3_2 = sqrt(3.0) * 0.5;
    double pars[8] = {hz0, 0.5, s3_2, r_sh0, z_sh0, r_sh0 * s3_2, r_sh0 * 0.5, z_sh0};
    int oi[6]; double od[6], u60[60];
    fk_fill_d2h_c36_flat(pars[0], 1.0, pars[1], pars[2], pars[3], pars[4], pars[5], pars[6], pars[7], u60);
    if (!fk_eval_pfem_c(20, u60, deg_p, oi, od) || oi[0] != 20 || oi[1] != 36) return 0;
    double best = od[2];
    double step = 0.025;
    for (int round = 0; round < 10; round++) {
        for (int d = 0; d < 8; d++) {
            for (int sgn = -1; sgn <= 1; sgn += 2) {
                double tp[8];
                memcpy(tp, pars, sizeof(tp));
                tp[d] += sgn * step;
                fk_fill_d2h_c36_flat(tp[0], 1.0, tp[1], tp[2], tp[3], tp[4], tp[5], tp[6], tp[7], u60);
                if (fk_eval_pfem_c(20, u60, deg_p, oi, od) && oi[0] == 20 && oi[1] == 36) {
                    if (od[2] < best) {
                        best = od[2];
                        memcpy(pars, tp, sizeof(pars));
                    }
                }
            }
        }
        step *= 0.68;
    }
    fk_fill_d2h_c36_flat(pars[0], 1.0, pars[1], pars[2], pars[3], pars[4], pars[5], pars[6], pars[7], out_u60);
    return 1;
}

/* ----------------------------------------------------------------------------
 * PART 4: Embedded Exact-Integer Ring-Z Certified Proof Witnesses
 * ---------------------------------------------------------------------------- */
static const int FK_WITNESS_D2D8_D = 540;
static const int FK_WITNESS_D2D8_A[8 * 3] = {
      9,   0,  12,    -9,   0,  12,
      0,   9, -12,     0,  -9, -12,
     15,   0,  -4,   -15,   0,  -4,
      0,  15,   4,     0, -15,   4
};

static const int FK_WITNESS_D2D8_UFEM55[55] = {
     -1675,   3053,  -1406,   9945,   3328,  -1282,   9050,   9247,   8986,   8894,  -1705,
      4947,   3164,   9020,  -1681,   4966,  -1709,   9952,   3168,   9084,   9039,   3054,
     -1721,   3051,  -1425,   9959,   3308,  -1296,   9047,   9251,   9001,  -1720,   5096,
      3137,   8988,  -1761,   5155,  -1761,  10000,   3291,   9000,   8954,   3226,    472,
      9738,   8002,    415,   8017,    424,   9790,    468,   8108,   8098,   8123,   8125
};

static const int64_t FK_WITNESS_OCT_BARTA204[204] = {
         146453027LL,    54537543753LL,   108932158061LL,   158642019737LL,   198554864552LL,   222952150640LL,
      228265185704LL,   212711253021LL,      115288031LL,    54515902591LL,   104894051365LL,   146511894340LL,
      173058142939LL,   180426251525LL,   165970865467LL,      115070451LL,    44071812279LL,    81334599362LL,
      106419321586LL,   114763229853LL,   103749591126LL,      115723191LL,    25147545247LL,    43508056367LL,
       51321457925LL,    45322576124LL,      113764970LL,     6308379713LL,    11826967679LL,    10077081636LL,
         119639632LL,     3242621398LL,     4431507554LL,      102015646LL,      108372685LL,      154887604LL,
      217746399844LL,   272123013397LL,   319601448369LL,   354625864115LL,   372576262669LL,   371701634865LL,
      352874504610LL,   217730119622LL,   264066389374LL,   298748825023LL,   316306434794LL,   315101721624LL,
      296368693513LL,   175953758374LL,   204907979029LL,   220237083536LL,   219389692026LL,   203637144382LL,
      100256690248LL,   110490124640LL,   108943078157LL,    99361352995LL,    24900028110LL,    27950298693LL,
       25874896686LL,    12636994849LL,    11856485212LL,      100000000LL,   435277274389LL,   485700121577LL,
      522232561057LL,   541361325964LL,   541476954256LL,   522367517569LL,   434419679731LL,   469114149375LL,
      486175594227LL,   484974780139LL,   465014787173LL,   348555652256LL,   364501497620LL,   363503218051LL,
      345458913837LL,   197720134587LL,   197953325396LL,   185645720122LL,    46310595554LL,    44602355411LL,
       18929912605LL,   637624069301LL,   681563375772LL,   706894100843LL,   710850425598LL,   694401288422LL,
      637607789080LL,   660525790538LL,   662760796648LL,   644703564531LL,   525477882129LL,   526219615899LL,
      507906492424LL,   312222262263LL,   296463008248LL,    60025357361LL,   813405715515LL,   844452499227LL,
      854136771224LL,   842492363670LL,   813389435293LL,   820998303348LL,   807401064565LL,   688398742277LL,
      672773444366LL,   438345135046LL,   937617270697LL,   953171338222LL,   947340872320LL,   937580137442LL,
      929825054282LL,   813449966224LL,   999873600906LL,   999863906102LL,   999669643383LL,  1000000000000LL,
         123428142LL,    54524042702LL,   104977713279LL,   146520034451LL,   173066283050LL,   180441872403LL,
      165979005577LL,      100000000LL,    51825441781LL,    95755087198LL,   124522615554LL,   135523264578LL,
      122493759204LL,      100000000LL,    40132309226LL,    66705989182LL,    79876578882LL,    70442576461LL,
         100000000LL,    20516439340LL,    32100286027LL,    27298486920LL,      100000000LL,     5921694744LL,
        4799979705LL,      100000000LL,     1945351421LL,      100000000LL,      108140111LL,    51883807625LL,
       95786257000LL,   124878235203LL,   135569216932LL,   122574124880LL,      100000000LL,    47024837127LL,
       78638351159LL,    94578263991LL,    83388962860LL,      100000000LL,    30343772218LL,    49467662047LL,
       42124288975LL,      100000000LL,    16091902732LL,    12876809377LL,      100000000LL,     1418554367LL,
         100000000LL,      108140111LL,    47054326888LL,    78736466742LL,    94685646481LL,    83572568500LL,
         100000000LL,    36734923529LL,    58496034892LL,    49804779248LL,      100000000LL,    23291366789LL,
       20077889535LL,      100000000LL,     3215249090LL,      100000000LL,      108140111LL,    36743063640LL,
       58504175003LL,    50217054333LL,      100000000LL,    26787621993LL,    23714732093LL,      100000000LL,
        5738423150LL,      100000000LL,      108140111LL,    27068146883LL,    24231873335LL,      100000000LL,
        6915101449LL,      100000000LL,      108140111LL,     7238031942LL,      100000000LL,      108140111LL
};

static const int FK_WITNESS_C36_D = 138060;
static const int FK_WITNESS_C36_QUNIT = 15;
static const int FK_WITNESS_C36_A[20 * 3] = {
       0,    0,   15,      0,    0,  -15,
      15,    0,    0,    -15,    0,    0,
      -8,  -13,    0,     -8,   13,    0,
       8,  -13,    0,      8,   13,    0,
       0,  -12,   -9,      0,  -12,    9,
       0,   12,   -9,      0,   12,    9,
     -10,   -5,  -10,    -10,   -5,   10,
     -10,    5,  -10,    -10,    5,   10,
      10,   -5,  -10,     10,   -5,   10,
      10,    5,  -10,     10,    5,   10
};

static const int FK_WITNESS_C36_UFEM175[175] = {
      1373,   2505,   1091,   4749,   2228,   1289,   9922,   9768,   9425,   9258,   1161,
      2560,   6336,   9639,   1224,   2219,   5287,   9528,   1374,   2583,   2616,   9892,
      1212,   2572,   1362,   5271,   2601,   1275,   9571,   9909,   9454,   1146,   2212,
      6327,   9689,   1361,   2547,   4752,   9941,   1070,   2486,   2217,   9809,    981,
      2719,   1523,   5623,   2752,   1045,   9541,   9664,   9443,    910,   1815,   6509,
      9666,   1525,   2697,   4720,   9685,    836,   2648,   1816,   9801,   1507,   2620,
       807,   4715,   1798,   1024,   9723,   9856,   9486,    888,   2680,   6502,   9729,
       962,   1800,   5607,   9600,   1504,   2703,   2726,   9703,    788,   3154,   1088,
      6358,   2697,   9707,   9936,    821,   1088,   6897,   9643,   1116,   3194,   4864,
      9911,   2583,   1124,   2629,   4819,   9896,    837,   3213,   6890,   9607,    800,
      1103,   6353,   9685,   1063,   3159,   2662,  10000,   1155,   2622,   4878,   9866,
      3213,   6905,   6370,   1129,   3173,   2735,   9892,   3189,   1136,   6336,   2702,
      9878,   6870,   1190,   3242,   4839,   9781,   2668,   2630,   5015,   6091,   2734,
      6124,   2763,   5019,   2662,   6084,   2698,   4971,   2675,   2706,   4980,   6087,
      2728,   5741,   5743,   3432,   3442,   5780,   5655,   5731,   5702,   5658,   5742,
      3461,   5675,   5656,   5573,   5712,   3469,   5661,   5718,   5730,   5620
};

static const int64_t FK_WITNESS_ICO_BARTA372[372] = {
       152322902360LL,    186125908414LL,    215917683942LL,    240558688812LL,    259452162532LL,    272187791542LL,
       278577583246LL,    278578108563LL,    197393835847LL,    229369329955LL,    256004430762LL,    276506164342LL,
       290377001679LL,    297336043246LL,    297336568563LL,    240028086739LL,    268559995400LL,    290425461497LL,
       305163365322LL,    312595585454LL,    312596110771LL,    278070890368LL,    301228576455LL,    316719915749LL,
       324476657885LL,    324477183203LL,    308948063898LL,    325133463947LL,    333241548912LL,    333242074229LL,
       330528856045LL,    338973159867LL,    338978210797LL,    341788186556LL,    341788711873LL,    341789222711LL,
       274627003533LL,    321569927454LL,    361872765148LL,    393654559533LL,    415215410059LL,    425910222121LL,
       425910610243LL,    337217827509LL,    379144854702LL,    412248488120LL,    434754716137LL,    445961739539LL,
       445963280523LL,    393120789181LL,    427367292333LL,    450870716820LL,    462571467962LL,    462571856084LL,
       438783052132LL,    463105301452LL,    475248910632LL,    475249298754LL,    471212976640LL,    483678562129LL,
       483678950251LL,    487834016040LL,    487834404162LL,    487834792284LL,    444471774154LL,    497531161790LL,
       539694814721LL,    568680756457LL,    583398528612LL,    583407971432LL,    515217883083LL,    558150313990LL,
       587637039252LL,    602566272308LL,    602574562267LL,    572461383040LL,    602132281521LL,    616997131675LL,
       616997519797LL,    612022839762LL,    626683897561LL,    626689675139LL,    631571175575LL,    631571563697LL,
       631571951819LL,    636446118388LL,    684647831932LL,    717566978541LL,    733945586180LL,    733945974302LL,
       700715328529LL,    733877827169LL,    750386151541LL,    750386539663LL,    744932252131LL,    761511209500LL,
       761511597622LL,    767037787370LL,    767085599734LL,    767101795936LL,    810845232652LL,    845675690936LL,
       863073107017LL,    863073495139LL,    857286102446LL,    874678953149LL,    874690244869LL,    880476828799LL,
       880477216921LL,    880477605043LL,    936866690913LL,    954313888024LL,    954314276146LL,    960129879143LL,
       960130267265LL,    960130655387LL,    999994919416LL,    999995307538LL,    999995695660LL,   1000000000000LL,
             100000LL,      1948921581LL,      9555267526LL,     24483626966LL,     46787840619LL,     76063852513LL,
       111554673083LL,      1949058776LL,     15278066866LL,     36656359757LL,     65279235493LL,    100337908425LL,
       140977706516LL,     20975608038LL,     47404737555LL,     81732656306LL,    122139355150LL,    167265794655LL,
        56803703977LL,     96347073015LL,    141045452910LL,    189526536353LL,    109655720744LL,    157170471788LL,
       207530884471LL,    170238300052LL,    220946785797LL,    229466378695LL,      1949440240LL,     17454584876LL,
        40808419606LL,     71444116236LL,    108429519144LL,    150785643075LL,     23686857521LL,     53999523381LL,
        90570530143LL,    132754563396LL,    179441554841LL,     65695190298LL,    107598225065LL,    154028768252LL,
       203915871434LL,    123065250659LL,    172172524761LL,    223756451525LL,    186723288573LL,    238474402984LL,
       247750355761LL,     25764617468LL,     58396816721LL,     97069257862LL,    140924041460LL,    188996990373LL,
        71948940915LL,    116076323133LL,    164379066762LL,    215624034204LL,    132746880332LL,    184014130340LL,
       236943514171LL,    199641639804LL,    252662302786LL,    262558608809LL,     76466651379LL,    122412270305LL,
       172197667277LL,    224499974229LL,    140625780392LL,    193416902856LL,    247241255809LL,    210161588719LL,
       263831208322LL,    274218915378LL,    146736790607LL,    200490240131LL,    254834337488LL,    218236747012LL,
       272278595682LL,    283089403420LL,    224152585038LL,    278093607161LL,    289352491812LL,    293105789094LL,
             100000LL,          100000LL,          100000LL,          100000LL,          100000LL,          100000LL,
             617496LL,      9545597411LL,     14765954503LL,     18562650663LL,     21500539090LL,     22989871421LL,
        22990388917LL,     33507380341LL,     43735347767LL,     50966030662LL,     54486673436LL,     54487190932LL,
        74548384688LL,     86795654814LL,     92864204812LL,     92864722308LL,    127079308836LL,    135798531540LL,
       135799049036LL,    181597574323LL,    181598274747LL,    229466896192LL,     10258954172LL,     15865010277LL,
        20453382323LL,     23746162433LL,     25414646410LL,     25415163906LL,     39280897150LL,     52128010837LL,
        60868125532LL,     65151492358LL,     65152009854LL,     86317708163LL,    100481144104LL,    107513325349LL,
       107523425558LL,    142466086149LL,    152197775734LL,    152198293230LL,    199091042683LL,    199091812978LL,
       247750873257LL,     43833933467LL,     57869684327LL,     67546359518LL,     72323907850LL,     72327420752LL,
        94176167588LL,    109451165247LL,    117068157900LL,    117068675396LL,    153583376690LL,    164086600550LL,
       164088530308LL,    212836531575LL,    212855751222LL,    262559126305LL,    100751148569LL,    117040820380LL,
       125143453695LL,    125143971191LL,    162951845282LL,    174176067659LL,    174216111346LL,    224011681866LL,
       224046503453LL,    274219432874LL,    170398616855LL,    182283664019LL,    182332505955LL,    232650974402LL,
       232662332678LL,    283089920916LL,    239164248312LL,    239172811342LL,    289359043459LL,    293106306591LL,
             444997LL,          100000LL,       831467771LL,      2520911925LL,      2994100835LL,      3232969698LL,
         3233487194LL,          329998LL,          100000LL,          100000LL,          100000LL,          100000LL,
             617496LL,          368331LL,          100000LL,          100000LL,          100000LL,          617496LL,
             355554LL,          100000LL,          100000LL,          617496LL,         1134992LL,          100000LL,
             617496LL,          100000LL,          617496LL,         1134992LL,     13029137147LL,     21935561746LL,
        28108783354LL,     32650310792LL,     34977703444LL,     34982214816LL,     25020023178LL,     33618739538LL,
        39255818478LL,     42055529481LL,     42056046977LL,     36485323322LL,     42391493530LL,     45366194801LL,
        45366712297LL,     44360561930LL,     47658486160LL,     47659003657LL,     48758139235LL,     48769193418LL,
        48773223143LL,     49857383798LL,     66636162014LL,     77665736074LL,     83090805289LL,     83094318191LL,
        72229433084LL,     84296621012LL,     90212875615LL,     90213393111LL,     88462834091LL,     95246839325LL,
        95289697930LL,     97508519400LL,     97535326015LL,     97544606551LL,    108898998567LL,    126969685523LL,
       135953418554LL,    135965667049LL,    133046881317LL,    142995937619LL,    143068600280LL,    146312634717LL,
       146313152213LL,    146313669710LL,    178286237268LL,    190967865611LL,    191012980551LL,    195195420056LL,
       195200569012LL,    195203266754LL,    244168481067LL,    244168998563LL,    244169516059LL,    293106824087LL
};

#endif /* CARP_FABER_KRAHN_RUNTIME_H */
