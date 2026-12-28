# `carp-faber-krahn`

**Zero-GC Carp + C99 + `carp-kanren` + `carp-lean` Engine for the 3D Polyhedral Rayleigh–Faber–Krahn Inequality — Proving in Pure Ring-$\mathbb{Z}$ / Ring-$\mathbb{Z}[\varphi]$ Arithmetic and Zero-Axiom Lean 4 that BOTH Non-Simple 3D Platonic Solids ($F = 8$ Regular Octahedron and $F = 20$ Regular Icosahedron) Are Spectrally Suboptimal.**

$$\Phi_F \;=\; \inf_{P \in \mathcal{P}_F} \lambda_1(P)\,|P|^{2/3}, \qquad \Phi_F^3 \;=\; \inf_{P \in \mathcal{P}_F} \lambda_1(P)^3\,|P|^2$$

## Main Theorems: Refutation of 3D Platonic Spectral Optimality at $F = 8$ and $F = 20$

While Pólya & Szegő (1951) conjectured that the regular $N$-gon minimizes $\lambda_1(\Omega)|\Omega|$ for every $N \ge 3$ in 2D—and Plato's three trivalent simple solids ($F=4$ Tetrahedron, $F=6$ Cube, $F=12$ Dodecahedron) are conjectured to win in 3D—**Plato's two non-simple solids ($F = 8$ 4-valent Regular Octahedron and $F = 20$ 5-valent Regular Icosahedron) are strictly suboptimal** among convex polyhedra with the same number of faces (previously observed only numerically in floating-point `Gmsh` simulations by Díaz-Avalos & Laurain, `arXiv:2607.25419`, Aug 2026).

We prove both continuum $\mathbb{R}^3$ inequalities with **zero FEM mesh-truncation constants, zero floating-point operations, zero external Lean imports, and zero Lean axioms**:

### Theorem 1 ($F = 8$): Plato's Regular Octahedron $\mathcal{O}$ Loses to a 2-Digit Integer $D_{2d}$ Snub 8-Hedron $P_8^*$

1. **Challenger $60 \cdot P_8^*$ ($D_{2d}$ Snub-Disphenoid Dual: $4$ Quads + $4$ Pentagons, $F=8, V=12, E=18$)**:
   $$60 \cdot P_8^* \;=\; \Big\{ (X, Y, Z) \in \mathbb{R}^3 \;:\; 9|X| + 12 Z \le 540,\;\; 9|Y| - 12 Z \le 540,\;\; 15|X| - 4 Z \le 540,\;\; 15|Y| + 4 Z \le 540 \Big\}$$
   - Exact volume $|60 \cdot P_8^*| = 295{,}680$ ($|P_8^*| = \frac{308}{225}$). Conforming $55$-DOF $p = 3$ Rayleigh–Ritz polynomial (`v == 0` on all 8 faces) on 20 macro-tetrahedra gives:
     $$\lambda_1(P_8^*)^3 \, |P_8^*|^2 \;\le\; \mathbf{22{,}631.2328} \quad (\Phi(P_8^*) \le \mathbf{28.285861}; \text{ and at } p = 6,\; \Phi \le \mathbf{28.139053}).$$
2. **Plato's Regular Octahedron $\mathcal{O} = \{|x|+|y|+|z| \le 1\}$ (2-Tet Coxeter-48 Bernstein–Picone–Barta)**:
   - Splitting $\Delta_{48}$ ($1/48$th of $\mathcal{O}$) at $(0, \tfrac{3}{8}, \tfrac{3}{8})$ and certifying a 204-integer degree-7 $\to$ degree-10 piecewise polynomial $\phi > 0$ (`168` mirror/shared flux sums $\ge 0$, `572` volume PDE inequalities $-\Delta\phi \ge \frac{587}{25}\phi$) proves:
     $$\lambda_1(\mathcal{O}) \;\ge\; \frac{587}{25} \;=\; \mathbf{23.48} \quad\Longrightarrow\quad \lambda_1(\mathcal{O})^3 \, |\mathcal{O}|^2 \;\ge\; \mathbf{23{,}012.9212} \;>\; \mathbf{22{,}631.2328} \quad (\text{margin } \mathbf{+381.6884}).$$

### Theorem 2 ($F = 20$): Plato's Regular Icosahedron $\mathcal{I}_{20}$ Loses to a 2-Digit Integer $D_{2h}$ $C_{36}$ Fullerene $P_{20}^*$

1. **Challenger $9204 \cdot P_{20}^*$ ($D_{2h}$ $C_{36}$ Fullerene: $12$ Pentagons + $8$ Hexagons, $F=20, V=36, E=54$)**:
   $$9204 \cdot P_{20}^* \;=\; \Big\{ (X, Y, Z) \in \mathbb{R}^3 \;:\; 15|Z| \le D,\;\; 15|X| \le D,\;\; 8|X| + 13|Y| \le D,\;\; 12|Y| + 9|Z| \le D,\;\; 10|X| + 5|Y| + 10|Z| \le D \Big\}, \quad D = 138{,}060$$
   - All 20 plane normals are 1- and 2-digit integers $\le 15$, and all 36 trivalent vertices lie on the exact integer lattice $\mathbb{Z}^3$ ($|9204 \cdot P_{20}^*| = 3{,}810{,}096{,}970{,}368$). Conforming $175$-DOF $p = 3$ Rayleigh–Ritz polynomial (`v == 0` on all 20 faces) across 68 macro-tetrahedra gives:
     $$\lambda_1(P_{20}^*)^3 \, |P_{20}^*|^2 \;\le\; \mathbf{18{,}075.0293} \quad (\Phi(P_{20}^*) \le \mathbf{26.243777}; \text{ and optimized } D_{2h}\; C_{36}\text{ hits } \Phi \le \mathbf{26.160645}).$$
2. **Plato's True Regular Icosahedron $\mathcal{I}_{20}$ over $\mathbb{Z}[\varphi]$ ($\varphi = \frac{1+\sqrt{5}}{2},\; \varphi^2 = \varphi + 1$)**:
   - Because $\mathcal{I}_{20}$ (edge length $s = 2$, exact vertices $(0, \pm 1, \pm\varphi)$ cyclic, exact volume $|\mathcal{I}_{20}| = \frac{20}{3}(1 + \varphi) \implies |\mathcal{I}_{20}|^2 = \frac{400}{9}(2 + 3\varphi)$) cannot be realized in $\mathbb{Q}^3$, we work **100% exactly** in the quadratic integer ring $\mathbb{Z}[\varphi]$.
   - Decomposing the $I_h$ Coxeter fundamental simplex $\Delta_{120}$ ($1/120$th of $\mathcal{I}_{20}$) via a 4-tetrahedron parallel boundary collar at $\tau = \frac{3}{4}$ (`scale = 24`, where multiplying by the fundamental unit $\varphi^{-2} = 2 - \varphi > 0$ reduces all 4 tetrahedral gradient denominators to pure 2-digit integers $\{81, 27, 36, 48\}$!) and certifying a 372-integer degree-7 $\to$ degree-10 `C^0` piecewise polynomial $\phi > 0$ (`336` mirror/shared flux checks $\ge 0$ + `1,144` volume PDE checks $-\Delta\phi \ge \frac{3901}{1000}\phi$ in $\mathbb{Z}[\varphi]$) proves:
     $$\lambda_1(\mathcal{I}_{20}) \;\ge\; \frac{3901}{1000} \;=\; \mathbf{3.901} \quad\Longrightarrow\quad \lambda_1(\mathcal{I}_{20})^3 \, |\mathcal{I}_{20}|^2 \;\ge\; \left(\frac{3901}{1000}\right)^3 \cdot \frac{400}{9}(2 + 3\varphi) \;=\; \mathbf{18{,}084.0581} \;>\; \mathbf{18{,}075.0293} \quad (\text{margin } \mathbf{+9.0288}).$$

## Architecture

| File | Role |
|---|---|
| `faber_krahn_runtime.h` | Zero-float C99 `__int128` + 1,536-bit `FKBigU` + quadratic-ring `FKZPhi` ($\mathbb{Z}[\varphi]$) Rayleigh–Ritz & Coxeter-48 / Coxeter-120 Bernstein–Barta certifiers, Lean 4 structural mesh/DOF serializers, and closed-form simplex beta-integral $p$-FEM (`p = 1..6`) shape optimizers |
| `faber_krahn_engine.carp` | Zero-GC Carp bindings (`FKEval`, `FKOctProofCert`, `FKIcoProofCert`, `eval-pfem`, `optimize-d2d-8hedron`, `optimize-c36-fullerene`, `certify-embedded-octahedron-proof`, `certify-embedded-icosahedron-proof`) |
| `faber_krahn_kanren.carp` | [`carp-kanren`](../carp-kanren) 64-bit `clp(FD)` simple $F=8$ & $F=20$ face-degree spectrum solver ($3f_3 + 2f_4 + f_5 = 12$), unique `(0 4 4 0)` & `(0 0 12 8)` $C_{36}$ fullerene derivations, 4-valent/5-valent Platonic pruner, and Plotkin anti-unification law inducer |
| `faber_krahn_lean.carp` | [`carp-lean`](../carp-lean) zero-import, zero-axiom Lean 4 emitter (`lean/OctahedronSuboptimal.lean` & `lean/IcosahedronSuboptimal.lean`) verified via pure constructive kernel `by rfl` (`#print axioms`: `"does not depend on any axioms"`) |
| `discover.carp` | End-to-end discovery, $p$-FEM survey, Ring-$\mathbb{Z}$ / Ring-$\mathbb{Z}[\varphi]$ proof report, and live Lean 4 kernel audit CLI |
| `test/faber_krahn_test.carp` | Zero-leak (`carp.sh -x --log-memory`) 19-assertion verification suite |

## Quick Start

```bash
# 1. Run zero-leak (--log-memory) 19-assertion test suite + live Lean 4 zero-axiom proof audits
cd /home/sqrew/Desktop/Carp-fork
./scripts/carp.sh -x --log-memory /home/sqrew/Desktop/carp-faber-krahn/test/faber_krahn_test.carp

# 2. Run full discovery & exact Ring-Z / Ring-Z[phi] / Lean 4 proof report
./scripts/carp.sh -x /home/sqrew/Desktop/carp-faber-krahn/discover.carp
```
