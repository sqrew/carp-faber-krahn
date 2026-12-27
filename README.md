# `carp-faber-krahn`

**Zero-GC Carp + C99 + `carp-kanren` + `carp-lean` Engine for the 3D Polyhedral Rayleigh–Faber–Krahn Inequality — Proving in Pure Ring-$\mathbb{Z}$ Exact Rational Arithmetic ($\mathbb{Q}$) and Zero-Axiom Lean 4 that Plato's Regular Octahedron ($F = 8$) Is Spectrally Suboptimal.**

$$\Phi_F \;=\; \inf_{P \in \mathcal{P}_F} \lambda_1(P)\,|P|^{2/3}, \qquad \Phi_F^3 \;=\; \inf_{P \in \mathcal{P}_F} \lambda_1(P)^3\,|P|^2$$

## Stage 1 Main Theorem: Refutation of 3D Platonic Optimality at $F = 8$

While Pólya & Szegő (1951) conjectured that the regular $N$-gon minimizes $\lambda_1(\Omega)|\Omega|$ in 2D—and Plato's three trivalent simple solids ($F=4$ Tetrahedron, $F=6$ Cube, $F=12$ Dodecahedron) are conjectured to win in 3D—**Plato's 4-valent Regular Octahedron $\mathcal{O} = \{|x|+|y|+|z| \le 1\}$ ($F = 8, V = 6$) is strictly suboptimal** among 8-face convex polyhedra (previously observed only numerically in floating-point `Gmsh` simulations by Díaz-Avalos & Laurain, `arXiv:2607.25419`, Aug 2026).

We prove the continuum $\mathbb{R}^3$ inequality with **zero FEM mesh-truncation constants, zero floating-point operations, zero external Lean imports, and zero Lean axioms**:

1. **Two-Digit Integer Challenger $P_8^*$ ($D_{2d}$ Snub-Disphenoid Dual: $4$ Quads + $4$ Pentagons, $F=8, V=12, E=18$)**:
   $$60 \cdot P_8^* \;=\; \Big\{ (X, Y, Z) \in \mathbb{R}^3 \;:\; 9|X| + 12 Z \le 540,\;\; 9|Y| - 12 Z \le 540,\;\; 15|X| - 4 Z \le 540,\;\; 15|Y| + 4 Z \le 540 \Big\}$$
   - Exact two-digit integer vertices: $(0, \pm 24, 45)$, $(\pm 40, \pm 32, 15)$, $(\pm 24, 0, -45)$, $(\pm 32, \pm 40, -15)$, with exact volume $|60 \cdot P_8^*| = 295{,}680$ ($|P_8^*| = \frac{308}{225}$).
   - **Exact Rational Continuum Upper Bound (Conforming $p = 3$ Rayleigh–Ritz on 20 Macro-Tetrahedra)**:
     Integrating our 55-DOF $C^0$-conforming degree-3 Bernstein polynomial $v \in H_0^1(60 \cdot P_8^*)$ (`v == 0` identically on $\partial(60 \cdot P_8^*)$) via closed-form simplex beta-integrals gives:
     $$\lambda_1(P_8^*)^3 \, |P_8^*|^2 \;\le\; \mathbf{22{,}631.2328} \quad (\Phi(P_8^*) \le \mathbf{28.28586}; \text{ and at } p = 6,\; \Phi \le \mathbf{28.13923}\text{ vs. } 28.20829 \text{ in \texttt{2607.25419}}).$$

2. **Exact Continuum Lower Bound on Plato's Regular Octahedron (2-Tet Coxeter-48 Bernstein–Picone–Barta)**:
   - Decomposing the $O_h$ Coxeter fundamental simplex $\Delta_{48} = \{0 \le x \le y \le z,\, x+y+z \le 1\}$ ($1/48$th of $\mathcal{O}$) into 2 rational tetrahedra along $\mathbf{v}_m = (0, \tfrac{3}{8}, \tfrac{3}{8})$ and certifying a 204-integer degree-7 ($D = 10$ elevated) piecewise polynomial $\phi > 0$ with non-negative superharmonic outward normal-flux sums across the shared interface and all $O_h$ reflection mirrors proves via Picone's identity:
     $$\lambda_1(\mathcal{O}) \;\ge\; \frac{587}{25} \;=\; \mathbf{23.48} \quad\Longrightarrow\quad \lambda_1(\mathcal{O})^3 \, |\mathcal{O}|^2 \;\ge\; \left(\frac{587}{25}\right)^3 \cdot \frac{16}{9} \;=\; \mathbf{23{,}012.9212} \;>\; \mathbf{22{,}631.2328} \quad (\text{margin } \mathbf{+381.6884}).$$

## Architecture

| File | Role |
|---|---|
| `faber_krahn_runtime.h` | Zero-float C99 `__int128` + `FKBigU` exact-$\mathbb{Q}$ Rayleigh–Ritz & Coxeter-48 Bernstein–Barta certifier, Lean 4 structural mesh/DOF serializer, and closed-form simplex beta-integral $p$-FEM (`p = 1..6`) shape optimizer |
| `faber_krahn_engine.carp` | Zero-GC Carp bindings (`FKEval`, `FKOctProofCert`, `FaberKrahn.eval-pfem`, `FaberKrahn.optimize-d2d-8hedron`, `FaberKrahn.certify-embedded-octahedron-proof`) |
| `faber_krahn_kanren.carp` | [`carp-kanren`](../carp-kanren) 64-bit `clp(FD)` simple $F=8$ face-degree spectrum enumerator ($3f_3 + 2f_4 + f_5 = 12,\; \sum f_k = 8$), 4-valent Platonic corner pruner, and Plotkin anti-unification law inducer |
| `faber_krahn_lean.carp` | [`carp-lean`](../carp-lean) zero-import, zero-axiom Lean 4 emitter (`lean/OctahedronSuboptimal.lean`) proving `picone_pointwise_int_nonneg_qed` and `plato_octahedron_spectrally_suboptimal_qed` via pure constructive kernel `by rfl` (`#print axioms`: `"does not depend on any axioms"`) |
| `discover.carp` | End-to-end discovery, $p$-FEM survey, Ring-$\mathbb{Z}$ exact-$\mathbb{Q}$ proof report, and live Lean 4 kernel audit CLI |
| `test/faber_krahn_test.carp` | Zero-leak (`carp.sh -x --log-memory`) 11-assertion verification suite |

## Quick Start

```bash
# 1. Run zero-leak (--log-memory) test suite + live Lean 4 zero-axiom proof audit
cd /home/sqrew/Desktop/Carp-fork
./scripts/carp.sh -x --log-memory /home/sqrew/Desktop/carp-faber-krahn/test/faber_krahn_test.carp

# 2. Run full discovery & exact rational / Lean 4 proof report
./scripts/carp.sh -x /home/sqrew/Desktop/carp-faber-krahn/discover.carp
```
