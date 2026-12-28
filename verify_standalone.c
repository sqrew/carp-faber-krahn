/* ============================================================================
 * carp-faber-krahn / verify_standalone.c
 * Zero-Dependency C99 Verifier for Both Continuum Platonic Refutation Proofs:
 *   1. F = 8 : Plato's Regular Octahedron  vs 2-Digit Integer D_2d 8-Hedron
 *   2. F = 20: Plato's Regular Icosahedron vs 2-Digit Integer D_2h C_36 Fullerene
 *
 * Build & run (< 5 ms on any POSIX/C99 compiler, zero external dependencies):
 *   cc -O3 -Wall -Wextra verify_standalone.c -o verify_standalone -lm && ./verify_standalone
 * ============================================================================ */

#include "faber_krahn_runtime.h"

int main(void) {
    int oi8[12], oi20[12];
    double od8[10], od20[10];

    int ok8 = fk_certify_octahedron_suboptimal_c(
        FK_WITNESS_D2D8_A, FK_WITNESS_D2D8_D,
        FK_WITNESS_D2D8_UFEM55, FK_WITNESS_OCT_BARTA204,
        587, 25, oi8, od8
    );

    int ok20 = fk_certify_icosahedron_suboptimal_c(
        FK_WITNESS_C36_A, FK_WITNESS_C36_D, FK_WITNESS_C36_QUNIT,
        FK_WITNESS_C36_UFEM175, FK_WITNESS_ICO_BARTA372,
        3901, 1000, oi20, od20
    );

    printf("====================================================================================\n");
    printf("  carp-faber-krahn: Zero-Float Ring-Z & Ring-Z[phi] Standalone C99 Proof Verifier\n");
    printf("====================================================================================\n\n");

    printf("[Theorem 1 | F = 8  | ok = %d] Challenger 60*P_8* (F=%d V=%d E=%d Tets=%d p=3 DOFs=%d)\n",
           ok8, oi8[0], oi8[1], oi8[2], oi8[3], oi8[4]);
    printf("  Barta checks : pos=%d, mirror/shared_flux=%d, deg10_pde=%d, strict_beat=%d\n",
           oi8[5], oi8[6], oi8[7], oi8[8]);
    printf("  Challenger   : lam1^3 * |P_8*|^2 <= %.6f  (Phi <= %.6f)\n", od8[3], od8[2]);
    printf("  Octahedron   : lam1^3 * |Oct|^2  >= %.6f  (Phi >= %.6f, lam1 >= 587/25 = 23.48)\n", od8[6], od8[5]);
    printf("  Cubed margin : +%.6f\n\n", od8[7]);

    printf("[Theorem 2 | F = 20 | ok = %d] Challenger 9204*P_20* (F=%d V=%d E=%d f5=%d f6=%d Tets=%d p=3 DOFs=%d)\n",
           ok20, oi20[0], oi20[1], oi20[2], oi20[9], oi20[10], oi20[3], oi20[4]);
    printf("  Barta checks : pos=%d, mirror/shared_flux=%d, deg10_pde=%d, strict_beat=%d\n",
           oi20[5], oi20[6], oi20[7], oi20[8]);
    printf("  Challenger   : lam1^3 * |P_20*|^2 <= %.6f  (Phi <= %.6f)\n", od20[3], od20[2]);
    printf("  Icosahedron  : lam1^3 * |Ico|^2   >= %.6f  (Phi >= %.6f, lam1 >= 3901/1000 = 3.901)\n", od20[6], od20[5]);
    printf("  Cubed margin : +%.6f\n", od20[7]);

    return (ok8 == 1 && ok20 == 1) ? 0 : 1;
}
