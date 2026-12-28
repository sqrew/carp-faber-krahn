# Analytical Reduction from Continuum $\mathbb{R}^3$ Dirichlet Eigenvalues to Zero-Axiom Integer Arithmetic

This document records the complete analytical bridge linking the continuum Dirichlet Laplacian on convex polyhedra in $\mathbb{R}^3$ to the finite integer and quadratic-integer ($\mathbb{Z}[\varphi]$) computations verified by Lean 4's constructive kernel (`by rfl`, zero imports, zero axioms) in [`lean/OctahedronSuboptimal.lean`](lean/OctahedronSuboptimal.lean) and [`lean/IcosahedronSuboptimal.lean`](lean/IcosahedronSuboptimal.lean).

---

## 1. Scale-Invariant Cubed Functional

For any bounded open Lipschitz domain $\Omega \subset \mathbb{R}^3$ of volume $|\Omega|$, let $\lambda_1(\Omega) > 0$ denote the principal Dirichlet eigenvalue of $-\Delta$:

$$\lambda_1(\Omega) \;=\; \inf_{w \in H_0^1(\Omega)\setminus\{0\}} \frac{\int_\Omega |\nabla w(x)|^2 \, dx}{\int_\Omega w(x)^2 \, dx} \;=\; \inf_{w \in C_c^\infty(\Omega)\setminus\{0\}} \frac{\int_\Omega |\nabla w(x)|^2 \, dx}{\int_\Omega w(x)^2 \, dx}.$$

Under uniform dilation $s\Omega$ ($s > 0$), $\lambda_1(s\Omega) = s^{-2}\lambda_1(\Omega)$ and $|s\Omega| = s^3|\Omega|$. Thus the Rayleigh–Faber–Krahn shape functional $\Phi(\Omega) = \lambda_1(\Omega)|\Omega|^{2/3}$ is scale-invariant, and cubing eliminates fractional exponents:

$$\Phi(\Omega)^3 \;=\; \lambda_1(\Omega)^3 \, |\Omega|^2, \qquad \Phi(P_1) < \Phi(P_2) \;\Longleftrightarrow\; \lambda_1(P_1)^3 \, |P_1|^2 \;<\; \lambda_1(P_2)^3 \, |P_2|^2.$$

---

## 2. Exact Continuum Upper Bounds on $P_8^*$ and $P_{20}^*$ ($C^0$-Conforming $p = 3$ Rayleigh–Ritz)

Let $P = \{x \in \mathbb{R}^3 : A_f \cdot x \le D \;\forall f \in \{0, \dots, F-1\}\}$ with integer normals $A_f \in \mathbb{Z}^3 \setminus \{0\}$ and integer right-hand side $D \in \mathbb{Z}_{>0}$ (so $\mathbf{0} \in \operatorname{int}(P)$).

### 2.1 Self-Certified Star Partition $P = \bigcup_{t=1}^{N_{\text{tet}}} T_t$

Both Lean proofs verify constructively on the vertex list $\mathcal{V} = \{(v_m, f_{m,0}, f_{m,1}, f_{m,2})\}_{m=0}^{V-1}$ and face cycle list $\{\mathcal{C}_f\}_{f=0}^{F-1}$ that:

1. **Exact Trivalent Extreme Vertices**: For each $m$, $f_{m,0} < f_{m,1} < f_{m,2} < F$, $\det(A_{f_{m,0}}, A_{f_{m,1}}, A_{f_{m,2}}) \ne 0$, $A_{f_{m,r}} \cdot v_m = D$ for $r \in \{0,1,2\}$, and $A_j \cdot v_m < D$ strictly for all $j \notin \{f_{m,0}, f_{m,1}, f_{m,2}\}$, with all $v_m \in \mathbb{Z}^3$ pairwise distinct.
2. **Closed Orientable Polyhedral 2-Manifold Boundary**: Every face cycle $\mathcal{C}_f = (v_{i_0}, \dots, v_{i_{d_f-1}})$ consists of $d_f \ge 3$ pairwise-distinct vertices incident to face $f$, consecutive vertices share $2$ incident planes, no directed half-edge $(u, w)$ is repeated across $\bigcup_{f=0}^{F-1} \mathcal{C}_f$, and every directed half-edge $(u, w)$ cancels 1-to-1 with its opposite half-edge $(w, u)$.
3. **Positive-Determinant Fan**: Triangulating each convex planar polygon $F_f \subset \{A_f \cdot x = D\}$ from $v_{i_0}$ produces $N_{\text{tet}}$ macro-tetrahedra $T_t = \operatorname{conv}(\mathbf{0}, v_{a_t}, v_{b_t}, v_{c_t})$ with $d_{6,t} := \det(v_{a_t}, v_{b_t}, v_{c_t}) > 0$.

Because $\Sigma = \bigcup_{t} \operatorname{conv}(v_{a_t}, v_{b_t}, v_{c_t})$ is a closed orientable polyhedral surface ($\partial\Sigma = \emptyset$) of strictly positive star determinants around $\mathbf{0}$ whose facets lie entirely on the $F$ supporting planes $\{A_f \cdot x = D\}$ of the convex polytope $P$, radial projection from $\mathbf{0}$ has constant degree $1$, so $\{T_t\}_{t=1}^{N_{\text{tet}}}$ partitions $P$ with pairwise-disjoint interiors and exact volume:

$$|P| \;=\; \frac{1}{6} \sum_{t=1}^{N_{\text{tet}}} d_{6,t}.$$

### 2.2 Global $H_0^1(P)$ Conformity and Closed-Form Simplex Beta Integrals

On each macro-tetrahedron $T_t = \operatorname{conv}(\mathbf{0}, v_a, v_b, v_c)$ with barycentric coordinates $(\lambda_0, \lambda_1, \lambda_2, \lambda_3)$ ($\lambda_0 = 1 - \lambda_1 - \lambda_2 - \lambda_3$, so $\{\lambda_0 = 0\} = \operatorname{conv}(v_a, v_b, v_c) \subset \partial P$), define the cubic polynomial:

$$u_h|_{T_t}(x) \;=\; \sum_{\substack{i_0 + i_1 + i_2 + i_3 = 3 \\ i_0 \ge 1}} \frac{6}{i_0!\,i_1!\,i_2!\,i_3!}\, U(i_1 v_a + i_2 v_b + i_3 v_c)\, \lambda_0^{i_0}\lambda_1^{i_1}\lambda_2^{i_2}\lambda_3^{i_3},$$

where $U : \mathcal{L}_3^{\text{int}} \to \mathbb{Z}$ assigns an integer weight to each distinct interior degree-3 lattice point $3x = i_1 v_a + i_2 v_b + i_3 v_c \in \mathbb{Z}^3$ ($i_0 \ge 1$).

- **Homogeneous Dirichlet Boundary ($u_h|_{\partial P} \equiv 0$)**: Every term has $i_0 \ge 1$ (`c_loc == 0` whenever $i_0 = 0$), so $u_h$ vanishes identically on $\{\lambda_0 = 0\}$ for every $t$, hence $u_h|_{\partial P} \equiv 0$.
- **Global $C^0(\overline{P})$ Continuity ($u_h \in H_0^1(P)$)**: Both Lean proofs check that the global lattice table `dofPts` has pairwise-distinct 3D coordinates and that every local node $(i_0, i_1, i_2, i_3)$ ($i_0 \ge 1$) maps to `gid` satisfying `dofPts[gid] == i1*va + i2*vb + i3*vc`. On any shared interior triangle $\operatorname{conv}(\mathbf{0}, v_p, v_q)$, edge, or vertex, the restricted degree-3 Bernstein control weights depend solely on the 3D spatial lattice points and therefore agree identically from both sides. Hence $u_h \in C^0(\overline{P}) \cap H_0^1(P)$.

Using the exact 3D simplex beta-integral identity for non-negative integers $(a_0, a_1, a_2, a_3)$:

$$\int_{T_t} \lambda_0^{a_0}\lambda_1^{a_1}\lambda_2^{a_2}\lambda_3^{a_3}\, dx \;=\; d_{6,t}\, \frac{a_0!\,a_1!\,a_2!\,a_3!}{(a_0 + a_1 + a_2 + a_3 + 3)!}$$

and exact barycentric gradients $\nabla\lambda_q = C_{t,q} / d_{6,t}$ where $C_{t,1} = v_b \times v_c$, $C_{t,2} = v_c \times v_a$, $C_{t,3} = v_a \times v_b$, $C_{t,0} = -(C_{t,1} + C_{t,2} + C_{t,3}) \in \mathbb{Z}^3$, let $\beta_9(a_0,a_1,a_2,a_3) := 9!\, \frac{a_0!a_1!a_2!a_3!}{(a_0+a_1+a_2+a_3+3)!} \in \mathbb{Z}$ (since $\sum a_q \le 6 \implies \sum a_q + 3 \le 9$) and choose $L_{\det} \in \mathbb{Z}_{>0}$ with $k_t \cdot d_{6,t} = L_{\det}$ ($k_t \in \mathbb{Z}_{>0}$) for every $t$. Multiplying both numerator and denominator by $9!$ gives the exact integer ratio:

$$\lambda_1(P) \;\le\; \frac{\int_P |\nabla u_h|^2 \, dx}{\int_P u_h^2 \, dx} \;=\; \frac{Q_K}{L_{\det} \, Q_M},$$

with $Q_M > 0$ (certifying $u_h \not\equiv 0$) and $Q_K > 0$ computed purely by integer additions and multiplications.

---

## 3. Exact Continuum Lower Bounds on $\mathcal{O}$ and $\mathcal{I}_{20}$ (Distributional Picone–Barta Identity)

### 3.1 Picone Identity Across Piecewise-Polynomial Simplicial Partitions

Let $\Omega \subset \mathbb{R}^3$ be partitioned into finitely many tetrahedra $\{\mathcal{T}_k\}_{k=1}^M$ (obtained by reflecting the fundamental simplex mesh across the finite Coxeter reflection group $G \in \{O_h, I_h\}$ of order $|O_h| = 48$ or $|I_h| = 120$). Suppose $\phi \in C^0(\overline{\Omega})$ is strictly positive on $\overline{\Omega}$ ($\phi(x) > 0$ everywhere on $\overline{\Omega}$, including $\partial\Omega$), smooth on each $\mathcal{T}_k$, and satisfies:

1. **Volume PDE Lower Bound**: $-\Delta(\phi|_{\mathcal{T}_k})(x) \ge \underline{\lambda}\,\phi(x)$ on each $\mathcal{T}_k$;
2. **Superharmonic Interface & Mirror Flux**: Across every interior face $F = \mathcal{T}_a \cap \mathcal{T}_b$ (which, for a $G$-invariant extension of $\phi$, reduces on each Coxeter reflection mirror $H \subset \partial\Delta_{|G|}$ to $2\,\nabla\phi_a \cdot \mathbf{n}_{a,\text{out}} \ge 0$, i.e. $\nabla\phi_a \cdot \mathbf{n}_{a,\text{out}} \ge 0$!), the sum of outward normal derivatives is pointwise non-negative:
   $$\nabla\phi_a \cdot \mathbf{n}_{a,\text{out}} + \nabla\phi_b \cdot \mathbf{n}_{b,\text{out}} \;\ge\; 0 \quad \text{on } F.$$

Then for **every** smooth compactly supported test function $w \in C_c^\infty(\Omega) \setminus \{0\}$ (notice $w \equiv 0$ in a neighborhood of $\partial\Omega$, so $w^2/\phi \in C_c^\infty(\overline{\Omega}\setminus\partial\Omega)$ vanishes identically on $\partial\Omega$ with zero corner or edge regularity assumptions!), the pointwise algebraic Picone identity (proved constructively in Lean as `picone_pointwise_int_nonneg_qed`):

$$|\nabla w|^2 - \nabla\cdot\!\left(\frac{w^2}{\phi}\nabla\phi_k\right) \;=\; \left|\nabla w - \frac{w}{\phi}\nabla\phi_k\right|^2 + \frac{w^2}{\phi}(-\Delta\phi_k) \;\ge\; \underline{\lambda}\,w^2$$

integrates over $\Omega = \bigcup_{k=1}^M \mathcal{T}_k$ via the divergence theorem on each simplex $\mathcal{T}_k$ to yield:

$$\int_\Omega |\nabla w|^2\,dx \;=\; \sum_{k=1}^M \int_{\mathcal{T}_k} \left|\nabla w - \frac{w}{\phi}\nabla\phi_k\right|^2 dx + \sum_{k=1}^M \int_{\mathcal{T}_k} \frac{w^2}{\phi}(-\Delta\phi_k)\,dx + \sum_{F \not\subset \partial\Omega} \int_F \frac{w^2}{\phi}\left(\nabla\phi_a\cdot\mathbf{n}_{a,\text{out}} + \nabla\phi_b\cdot\mathbf{n}_{b,\text{out}}\right) dS \;\ge\; \underline{\lambda}\int_\Omega w^2\,dx.$$

Taking the infimum over $w \in C_c^\infty(\Omega)\setminus\{0\}$ (which is dense in $H_0^1(\Omega)$) gives the exact continuum lower bound $\lambda_1(\Omega) \ge \underline{\lambda}$.

### 3.2 Bernstein Positivity and Degree Elevation ($N = 7 \to D_{\text{elev}} = 10$)

On each simplex $\mathcal{T}_k$, $\phi|_{\mathcal{T}_k}(x) = \sum_{|i|=7} b_{k,i} B_i^7(\lambda)$ where $B_i^d(\lambda) = \frac{d!}{i_0!i_1!i_2!i_3!}\lambda_0^{i_0}\lambda_1^{i_1}\lambda_2^{i_2}\lambda_3^{i_3} \ge 0$ and $\sum_{|i|=d} B_i^d(\lambda) \equiv 1$:

- Checking $b_{k,i} \ge 1$ for all $|i|=7$ certifies $\phi \ge 1 > 0$ everywhere on $\overline{\Omega}$.
- On any face $\{\lambda_{\text{opp}} = 0\}$, $\nabla\phi_k \cdot \mathbf{n}_{\text{out}} = 7 \sum_{|j|=6} \left(\sum_{q=0}^3 (\nabla\lambda_q \cdot \mathbf{n}_{\text{out}})\, b_{k, j + e_q}\right) B_j^6(\lambda)$; non-negativity of all $28$ degree-6 triangle coefficients certifies pointwise non-negative flux across the entire face.
- Similarly, $-\Delta\phi_k = -42 \sum_{|m|=5} \left(\sum_{q,r=0}^3 (\nabla\lambda_q \cdot \nabla\lambda_r)\, b_{k, m + e_q + e_r}\right) B_m^5(\lambda)$. Elevating $-\Delta\phi_k$ five steps ($5 \to 10$, unscaled factor $6\cdot 7\cdot 8\cdot 9\cdot 10 = 30{,}240$) and $\phi_k$ three steps ($7 \to 10$, unscaled factor $8\cdot 9\cdot 10 = 720$, ratio $30{,}240 / 720 = 42$) reduces $-\Delta\phi_k - \frac{\lambda_{\text{num}}}{\lambda_{\text{den}}}\phi_k \ge 0$ to $286$ degree-10 Bernstein coefficient inequalities per simplex.

---

## 4. Exact Quadratic-Ring $\mathbb{Z}[\varphi]$ Arithmetic on Plato's Regular Icosahedron

Plato's Regular Icosahedron $\mathcal{I}_{20}$ of edge length $s = 2$ has exact vertices $(0, \pm 1, \pm\varphi)$, $(\pm 1, \pm\varphi, 0)$, $(\pm\varphi, 0, \pm 1)$ where $\varphi = \frac{1 + \sqrt{5}}{2}$ ($\varphi^2 = \varphi + 1$), and exact volume:

$$|\mathcal{I}_{20}| \;=\; \frac{20}{3}(1 + \varphi) \;=\; \frac{20}{3}\varphi^2 \quad\Longrightarrow\quad |\mathcal{I}_{20}|^2 \;=\; \frac{400}{9}\varphi^4 \;=\; \frac{400}{9}(2 + 3\varphi).$$

All computations on $\mathcal{I}_{20}$ are performed in the exact quadratic integer ring $\mathbb{Z}[\varphi] = \{a + b\varphi : a, b \in \mathbb{Z}\}$:

1. **Constructive Sign Test**: Since $2\varphi - 1 = \sqrt{5} > 0$, $2(a + b\varphi) = (2a + b) + b\sqrt{5} = A + B\sqrt{5}$ with $A = 2a + b, B = b \in \mathbb{Z}$, whose sign is decided purely by comparing $A^2$ and $5B^2$ over $\mathbb{Z}$.
2. **Fundamental Unit Determinant Reduction**: On the $I_h$ Coxeter-120 fundamental simplex $\Delta_{120} = \operatorname{conv}(\mathbf{0}, v_F, v_E, v_V)$ scaled by $24$ and split at $\tau = \frac{3}{4}$ into $4$ tetrahedra, every determinant has the form $\det(\mathcal{T}_k) = (24 \, d_k)\,\varphi^2$ with $d_k \in \{81, 27, 36, 48\} \subset \mathbb{Z}_{>0}$. Multiplying numerator and denominator of $\nabla\lambda_q = 24(\mathbf{e}_r \times \mathbf{e}_s)/\det(\mathcal{T}_k)$ by the positive fundamental unit $\varphi^{-2} = (\varphi - 1)^2 = 2 - \varphi \in \mathbb{Z}[\varphi]$ collapses all four gradient denominators to pure 2-digit integers $\{81, 27, 36, 48\}$.
3. **Final Cubed Comparison**: With $\underline{\lambda}(\mathcal{I}_{20}) = \frac{3901}{1000}$ and $P_{20}^* = \frac{1}{9204}(9204\cdot P_{20}^*)$:
   $$\frac{Q_K^3 \, \text{Vol}_{\text{int}}^2}{(L_{\det} Q_M)^3} \;<\; \left(\frac{3901}{1000}\right)^3 \cdot \frac{400}{9}(2 + 3\varphi) \;\Longleftrightarrow\; (2A - B) + 3A\,\varphi \;>\; 0 \quad \text{in } \mathbb{Z}[\varphi],$$
   where $A = 400 \cdot 3901^3 \cdot (L_{\det} Q_M)^3 \in \mathbb{Z}_{>0}$ and $B = 9 \cdot 1000^3 \cdot Q_K^3 \cdot \text{Vol}_{\text{int}}^2 \in \mathbb{Z}_{>0}$.
