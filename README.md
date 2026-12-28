# `carp-faber-krahn`

**Zero-GC Carp + C99 + [`carp-kanren`](https://github.com/sqrew/carp-kanren) + [`carp-lean`](https://github.com/sqrew/carp-lean) Engine for the 3D Polyhedral Rayleigh–Faber–Krahn Inequality — Proving in Zero-Float Ring-$\mathbb{Z}$ / Ring-$\mathbb{Z}[\varphi]$ Arithmetic and Zero-Axiom Lean 4 (`4.37.1`) that Both Non-Simple 3D Platonic Solids ($F = 8$ Regular Octahedron and $F = 20$ Regular Icosahedron) Are Spectrally Suboptimal.**

$$\Phi_F \;=\; \inf_{P \in \mathcal{P}_F} \lambda_1(P)\,|P|^{2/3}, \qquad \Phi_F^3 \;=\; \inf_{P \in \mathcal{P}_F} \lambda_1(P)^3\,|P|^2$$

---

## Overview & Main Results

In two dimensions, Pólya & Szegő (1951) conjectured that the regular $N$-gon minimizes $\lambda_1(\Omega)|\Omega|$ among all $N$-gons for every $N \ge 3$ (proved for $N = 3, 4$). In three dimensions, among the five Platonic solids, the three **simple** (trivalent) solids—Tetrahedron ($F=4$), Cube ($F=6$), and Regular Dodecahedron ($F=12$)—are conjectured to minimize $\lambda_1(P)|P|^{2/3}$ for their face counts, whereas numerical finite-element experiments by Díaz-Avalos & Laurain (*"A Numerical Investigation of the Rayleigh–Faber–Krahn Inequality for Polyhedral Domains"*, `arXiv:2607.25419`, Aug 2026) indicated that the two **non-simple** Platonic solids—the 4-valent **Regular Octahedron ($F = 8$)** and 5-valent **Regular Icosahedron ($F = 20$)**—lose to trivalent simple polyhedra.

This repository provides **rigorous, self-contained continuum $\mathbb{R}^3$ proofs** dethroning **both** non-simple Platonic solids, with **zero FEM mesh-truncation error constants, zero floating-point arithmetic in the proof kernel, zero external Lean packages (`0` imports), and zero Lean axioms** (`#print axioms` reports `"does not depend on any axioms"`):

| Face Count | Platonic Solid | Rigorous Platonic Lower Bound | Certified Integer Challenger | Rigorous Challenger Upper Bound ($p=3$) | High-$p$ ($p=5,6$) Upper Bound | Lean 4 Proof (`0` Imports, `0` Axioms) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **$F = 8$** | **Regular Octahedron** ($V=6$, 4-valent) | $\Phi \ge \mathbf{28.443994}$ ($\Phi^3 \ge 23{,}012.9212$) | **$D_{2d}$ Snub 8-Hedron $P_8^*$** ($V=12$, $4$ quads + $4$ pentagons) | $\Phi \le \mathbf{28.285861}$ ($\Phi^3 \le 22{,}631.2328$) | $\Phi \le \mathbf{28.139053}$ *(vs `28.20829` in `2607.25419`)* | [`lean/OctahedronSuboptimal.lean`](lean/OctahedronSuboptimal.lean) |
| **$F = 20$** | **Regular Icosahedron** ($V=12$, 5-valent) | $\Phi \ge \mathbf{26.248146}$ ($\Phi^3 \ge 18{,}084.0581$) | **$D_{2h}$ $C_{36}$ Fullerene $P_{20}^*$** ($V=36$, $12$ pentagons + $8$ hexagons) | $\Phi \le \mathbf{26.243777}$ ($\Phi^3 \le 18{,}075.0293$) | $\Phi \le \mathbf{26.160645}$ | [`lean/IcosahedronSuboptimal.lean`](lean/IcosahedronSuboptimal.lean) |

Full analytical derivations linking the continuum $\mathbb{R}^3$ variational definitions to the Lean 4 integer kernel reductions are given in [`PROOF.md`](PROOF.md).

---

## Theorem 1 ($F = 8$): Plato's Regular Octahedron $\mathcal{O}$

1. **Two-Digit Integer Challenger $60 \cdot P_8^*$ ($D_{2d}$ Snub-Disphenoid Dual: $4$ Quads + $4$ Pentagons, $F=8, V=12, E=18$)**:
   $$60 \cdot P_8^* \;=\; \Big\{ (X, Y, Z) \in \mathbb{R}^3 \;:\; 9|X| + 12 Z \le 540,\;\; 9|Y| - 12 Z \le 540,\;\; 15|X| - 4 Z \le 540,\;\; 15|Y| + 4 Z \le 540 \Big\}$$
   - Exact two-digit integer vertices: $(0, \pm 24, 45)$, $(\pm 40, \pm 32, 15)$, $(\pm 24, 0, -45)$, $(\pm 32, \pm 40, -15)$; exact volume $|60 \cdot P_8^*| = 295{,}680$ ($|P_8^*| = \frac{308}{225}$).
   - Integrating our 55-DOF $C^0$-conforming degree-3 Bernstein polynomial $u_h \in H_0^1(60 \cdot P_8^*)$ (`u_h == 0` identically on all 8 faces) via exact simplex beta-integrals across 20 macro-tetrahedra gives $\lambda_1(P_8^*)^3 |P_8^*|^2 \le \mathbf{22{,}631.2328}$.
2. **2-Tet Coxeter-48 Bernstein–Picone–Barta Lower Bound on $\mathcal{O} = \{|x|+|y|+|z| \le 1\}$**:
   - Splitting the $O_h$ fundamental simplex $\Delta_{48} = \{0 \le x \le y \le z,\, x+y+z \le 1\}$ ($1/48$th of $\mathcal{O}$) at $(0, \tfrac{3}{8}, \tfrac{3}{8})$ and certifying a 204-integer degree-7 $\to$ degree-10 piecewise polynomial $\phi > 0$ (`168` mirror/interface outward normal-flux sums $\ge 0$ and `572` volume PDE inequalities $-\Delta\phi \ge \frac{587}{25}\phi$) proves:
     $$\lambda_1(\mathcal{O}) \;\ge\; \frac{587}{25} \;=\; 23.48 \quad\Longrightarrow\quad \lambda_1(\mathcal{O})^3 \, |\mathcal{O}|^2 \;\ge\; \left(\frac{587}{25}\right)^3 \cdot \frac{16}{9} \;=\; \mathbf{23{,}012.9212} \;>\; \mathbf{22{,}631.2328} \quad (\text{margin } \mathbf{+381.6884}).$$

---

## Theorem 2 ($F = 20$): Plato's Regular Icosahedron $\mathcal{I}_{20}$

1. **Two-Digit Integer Challenger $9204 \cdot P_{20}^*$ ($D_{2h}$ $C_{36}$ Fullerene: $12$ Pentagons + $8$ Hexagons, $F=20, V=36, E=54$)**:
   $$9204 \cdot P_{20}^* \;=\; \Big\{ (X, Y, Z) \in \mathbb{R}^3 \;:\; 15|Z| \le D,\;\; 15|X| \le D,\;\; 8|X| + 13|Y| \le D,\;\; 12|Y| + 9|Z| \le D,\;\; 10|X| + 5|Y| + 10|Z| \le D \Big\}, \quad D = 138{,}060$$
   - All 20 plane normals have integer entries $\le 15$, and all 36 trivalent vertices lie on $\mathbb{Z}^3$ ($|9204 \cdot P_{20}^*| = 3{,}810{,}096{,}970{,}368$).
   - Integrating our 175-DOF $C^0$-conforming degree-3 Bernstein polynomial $u_h \in H_0^1(9204 \cdot P_{20}^*)$ (`u_h == 0` identically on all 20 faces) across 68 macro-tetrahedra gives $\lambda_1(P_{20}^*)^3 |P_{20}^*|^2 \le \mathbf{18{,}075.0293}$.
2. **Exact Quadratic-Ring $\mathbb{Z}[\varphi]$ 4-Tet Coxeter-120 Collar Barta Lower Bound on $\mathcal{I}_{20}$**:
   - Working directly in $\mathbb{Z}[\varphi]$ ($\varphi = \frac{1+\sqrt{5}}{2},\; \varphi^2 = \varphi + 1$) on Plato's true Regular Icosahedron $\mathcal{I}_{20}$ of edge length $s = 2$ (vertices $(0, \pm 1, \pm\varphi)$ cyclic, $|\mathcal{I}_{20}|^2 = \frac{400}{9}(2 + 3\varphi)$), we decompose the $I_h$ fundamental simplex $\Delta_{120}$ ($1/120$th of $\mathcal{I}_{20}$) with a 4-tetrahedron parallel boundary collar at $\tau = \frac{3}{4}$ (`scale = 24`).
   - Multiplying by the positive fundamental unit $\varphi^{-2} = 2 - \varphi \in \mathbb{Z}[\varphi]$ reduces all 4 tetrahedral gradient denominators to pure 2-digit integers $\{81, 27, 36, 48\}$. Certifying `372` integer degree-7 $\to$ degree-10 weights (`336` mirror/interface outward normal-flux sums $\ge 0$ and `1,144` volume PDE inequalities $-\Delta\phi \ge \frac{3901}{1000}\phi$ in $\mathbb{Z}[\varphi]$) proves:
     $$\lambda_1(\mathcal{I}_{20}) \;\ge\; \frac{3901}{1000} \;=\; 3.901 \quad\Longrightarrow\quad \lambda_1(\mathcal{I}_{20})^3 \, |\mathcal{I}_{20}|^2 \;\ge\; \left(\frac{3901}{1000}\right)^3 \cdot \frac{400}{9}(2 + 3\varphi) \;=\; \mathbf{18{,}084.0581} \;>\; \mathbf{18{,}075.0293} \quad (\text{margin } \mathbf{+9.0288}).$$

---

## Independent Verification (3 Ways)

### 1. Standalone Lean 4 Kernel Audit (`0` Imports, `0` Axioms — No Carp or Mathlib Needed)

Both generated Lean 4 files depend solely on Lean's built-in `Init` prelude (no `lake` build or external packages required; tested on Lean `4.37.1`):

```bash
lean lean/OctahedronSuboptimal.lean
lean lean/IcosahedronSuboptimal.lean
```

Expected `#print axioms` output from Lean's kernel:

```text
'PlatoOctahedronSuboptimal.picone_pointwise_int_nonneg_qed' does not depend on any axioms
'PlatoOctahedronSuboptimal.plato_octahedron_spectrally_suboptimal_qed' does not depend on any axioms
'PlatoIcosahedronSuboptimal.picone_pointwise_int_nonneg_qed' does not depend on any axioms
'PlatoIcosahedronSuboptimal.plato_icosahedron_spectrally_suboptimal_qed' does not depend on any axioms
```

### 2. Standalone Zero-Dependency C99 Verifier (`< 5 ms` — Only `cc` / `gcc` / `clang` Needed)

```bash
cc -O3 -Wall -Wextra verify_standalone.c -o verify_standalone -lm
./verify_standalone
```

### 3. Full Carp + `carp-kanren` + `carp-lean` Discovery & Zero-Leak Suite

With [`Carp`](https://github.com/carp-lang/Carp) and sibling directories [`../carp-kanren`](https://github.com/sqrew/carp-kanren) and [`../carp-lean`](https://github.com/sqrew/carp-lean) present:

```bash
# Run 19-assertion zero-leak (--log-memory) test suite + live Lean 4 proof regeneration
carp -x --log-memory test/faber_krahn_test.carp

# Run full clp(FD) discovery, p-FEM optimization survey, and exact proof report
carp -x discover.carp
```

---

## Repository Layout

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete analytical reduction from continuum $\mathbb{R}^3$ PDEs to finite $\mathbb{Z}$ and $\mathbb{Z}[\varphi]$ checks |
| [`lean/OctahedronSuboptimal.lean`](lean/OctahedronSuboptimal.lean) | Zero-import, zero-axiom Lean 4 proof dethroning Plato's Regular Octahedron ($F = 8$) |
| [`lean/IcosahedronSuboptimal.lean`](lean/IcosahedronSuboptimal.lean) | Zero-import, zero-axiom Lean 4 proof dethroning Plato's Regular Icosahedron ($F = 20$) |
| [`verify_standalone.c`](verify_standalone.c) | Zero-dependency standalone C99 verifier (`< 5 ms`) |
| [`faber_krahn_runtime.h`](faber_krahn_runtime.h) | Single-header C99 `__int128` + 1,536-bit `FKBigU` + `FKZPhi` ($\mathbb{Z}[\varphi]$) certifiers, Lean serializers, and closed-form $p$-FEM (`p = 1..6`) optimizers |
| [`faber_krahn_engine.carp`](faber_krahn_engine.carp) | Zero-GC Carp bindings & proof certificate types |
| [`faber_krahn_kanren.carp`](faber_krahn_kanren.carp) | `carp-kanren` 64-bit `clp(FD)` simple $F=8$ & $F=20$ face-degree spectrum solver, unique `(0 4 4 0)` & `(0 0 12 8)` $C_{36}$ derivations, and Platonic corner pruner |
| [`faber_krahn_lean.carp`](faber_krahn_lean.carp) | `carp-lean` `LeanDoc` emitter & live `#print axioms` kernel auditor |
| [`discover.carp`](discover.carp) | End-to-end discovery, $p$-FEM survey, and formal proof CLI |
| [`test/faber_krahn_test.carp`](test/faber_krahn_test.carp) | 19-assertion zero-leak (`--log-memory`) verification suite |
| [`LICENSE`](LICENSE) | MIT License |
