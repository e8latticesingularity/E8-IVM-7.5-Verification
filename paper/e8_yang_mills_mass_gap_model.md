# Yang–Mills Existence & Mass Gap Model in the $E_8 \times \text{IVM}$ Lattice

**Author:** Dr. György Zbigniew Csonka (Independent Researcher)  
**Archive:** Zenodo Concept DOI `10.5281/zenodo.22111500` (`https://doi.org/10.5281/zenodo.22111500`)  
**Companion Files:** `e8_yang_mills_mass_gap_model.pdf` | `E8YangMillsMassGap.lean` (pure core Lean 4 v4.37.1, 12 theorems, zero Mathlib, zero `sorry`)

> **Three-Tier Epistemic Boundary:**
> - **Tier 1 (Unconditional Math):** Exact $E_8$/$SU(3)$ Lie-algebraic invariants ($\dim(E_8) = 248$, $|r|_{\min}^2 = 2$, $h^\vee(E_8) = 30$, $h^\vee(SU(3)) = 3$), 1-loop QCD asymptotic freedom ($3b_0 = 33 - 2N_f > 0$ for $N_f \le 16$), $D_4$ nearest-slice OS topology ($24 = 6+12+6$), and Viazovska's 8D packing bracket ($0.2536 < \pi^4/384 < 0.2537$).
> - **Tier 2 (Conditional `v20.md` Model):** Non-perturbative UV-finite existence on the compact $D_4$/$\text{IVM}_{64}$ lattice, strict IR mass gap $\Delta > 0$ enforced by the $E_8$ minimal root norm $|r|_{\min}^2 = 2$, and nilpotent BRST cohomology filtering ($\mathfrak{s}^2 = 0$).
> - **Tier 3 (Explicit Boundary):** Proving continuum 4D Yang–Mills existence and mass gap ($\Delta > 0$ as $a \to 0$ in $\mathbb{R}^4$) unconditionally in ZFC remains an open Clay Millennium Prize Problem.

---

## 1. Tier 1 — Unconditional Gauge-Group & Lattice Invariants

In 4D non-Abelian Yang–Mills theory, quantum fluctuations break classical scale invariance via dimensional transmutation, governed at 1-loop by:

$$b_0(SU(3), N_f) = 11 - \frac{2}{3}N_f \implies 3b_0 = 33 - 2N_f > 0 \qquad (\forall N_f \le 16)$$

| Gauge / Lattice Invariant | Exact Value | Mathematical Origin |
| :--- | :---: | :--- |
| $E_8$ Adjoint Dimension | 248 | $8$ Cartan generators $+ 240$ minimal roots |
| $E_8$ Minimal Root Norm Squared ($|r|_{\min}^2$) | 2 | Even unimodular lattice: $\forall v \in E_8 \setminus \{0\},\ |v|^2 \ge 2$ |
| Dual Coxeter Numbers $h^\vee(E_8),\ h^\vee(SU(3))$ | $30,\ 3$ | Ratio $h^\vee(E_8) / h^\vee(SU(3)) = 10$ |
| Pure $SU(3)$ 1-Loop Beta Coefficient ($b_0$) | 11 | $(11/3) C_A$ with $C_A = 3$ (asymptotically free; $b_0 = 7$ at $N_f = 6$) |
| $D_4$ Nearest-Slice Topology | $24 = 6 + 12 + 6$ | Exact nearest-slice couplings $\to$ OS reflection positivity |

---

## 2. Tier 2 — Conditional `v20.md` $E_8 \times \text{IVM}$ Mass-Gap Resolution

1. **UV-Finite Existence & OS Positivity on $D_4$:** Compact $D_4$ Brillouin zone $\text{BZ}(D_4) \cong \mathbb{T}^4$ + compact gauge group $G$ + exact nearest-slice chronon couplings ($24 = 6\text{ down} + 12\text{ spatial } A_3 + 6\text{ up}$) yield an unconditionally UV-finite lattice path integral with Osterwalder–Schrader reflection positivity and self-adjoint Hamiltonian $\hat{H} \ge 0$.
2. **Strict Mass Gap ($\Delta > 0$) from $|r|_{\min}^2 = 2$:** Every non-vacuum BRST-physical excitation above the zero-entropy Vector Equilibrium ground state ($E_{\text{vac}} = 0$) requires at least one minimal $E_8$ root quantum ($|r|_{\min}^2 = 2$), enforcing:
   $$\forall |\Psi\rangle \in H^*(\mathfrak{s}) \setminus \{|\Omega_{\text{VE}}\rangle\}, \qquad \langle \Psi | \hat{H} | \Psi \rangle \ge \Delta_{\min} > 0$$
3. **BRST & Viazovska Filtering:** Synchronized by $240 \bmod (32 \times 7.5) = 0$, unphysical ghost modes fail $\mathfrak{s}|\Psi_{\text{ghost}}\rangle = 0$ ($\mathfrak{s}^2 = 0$) and UV field singularities are excluded by $\Delta_{E_8} = \pi^4/384 \approx 0.25367$.

---

## 3. Tier 3 — Explicit Continuum Boundary & Formal Verification

The companion pure-core module `E8YangMillsMassGap.lean` (Lean 4 v4.37.1, zero external dependencies, zero `sorry`, zero `native_decide`, standard axioms only) formally verifies **12 theorems**: (i) the $E_8$/$SU(3)$ Lie-algebraic invariants ($248 = 8 + 240$, $|r|_{\min}^2 = 2 > 0$, $h^\vee(E_8)/h^\vee(SU(3)) = 10$, $\dim SU(3) = \operatorname{rank} E_8 = 8$); (ii) 1-loop asymptotic freedom ($33 - 2N_f > 0$ for all $N_f \le 16$); (iii) the $D_4$ nearest-slice partition ($6 + 12 + 6 = 24$), slice symmetry ($6 = 6$), $\kappa = 7.5$ modulo lock ($240 \bmod 240 = 0$), and Viazovska's density bracket ($0.2536 < \pi^4/384 < 0.2537$); and (iv) the conditional Tier 2 mass-gap theorem guaranteeing $\Delta > 0$ for every non-vacuum BRST-physical excitation. Taking the continuum limit $a \to 0$ in smooth $\mathbb{R}^4$ is **not** proved here.
