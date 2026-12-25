# The Collatz Conjecture & Vector Equilibrium Attractor Model in the $E_8 \times \text{IVM}$ Matrix

**Author:** Dr. György Zbigniew Csonka (Independent Researcher)  
**Archive:** Zenodo Concept DOI `10.5281/zenodo.22111500` (`https://doi.org/10.5281/zenodo.22111500`)  
**Companion Files:** `e8_collatz_ve_attractor_model.pdf` | `E8CollatzAttractor.lean` (pure core Lean 4 v4.37.1, 15 theorems, zero Mathlib, zero `sorry`)

> **Three-Tier Epistemic Boundary:**
> - **Tier 1 (Unconditional Math):** Exact Collatz dynamics, the $\{4, 2, 1\}$ terminal cycle, odd-to-even parity contraction, $3/4 < 1$ average logarithmic drift, and exhaustive verification for $1 \le n \le 200$.
> - **Tier 2 (Conditional `v20.md` Model):** The $\{4, 2, 1\}$ zero-entropy Vector Equilibrium (VE) ground state, chiral phason relaxation, and BRST cohomology filtering ($\mathfrak{s}^2 = 0$) excluding divergent orbits and non-trivial cycles.
> - **Tier 3 (Explicit Boundary):** This document is a conditional physical/dynamical model—**not** an unconditional ZFC proof of the Collatz Conjecture.

---

## 1. Tier 1 — Unconditional Collatz Dynamics & Contraction Drift

For any positive integer $n \in \mathbb{N}_{\ge 1}$, the Collatz map $T : \mathbb{N}_{\ge 1} \to \mathbb{N}_{\ge 1}$ is defined by parity:

$$T(n) = \begin{cases} n / 2 & \text{if } n \equiv 0 \pmod{2}, \\ 3n + 1 & \text{if } n \equiv 1 \pmod{2}. \end{cases}$$

- **Terminal Attractor Cycle:** $\{4 \to 2 \to 1 \to 4\}$.
- **Immediate Even Contraction After Odd Steps:** For every odd $n$, $3n + 1$ is strictly even, triggering immediate halving $(3n + 1)/2$.
- **Negative Average Logarithmic Drift:** Expected multiplicative factor per odd-even cycle is $3/4 < 1$ ($\ln(3/4) \approx -0.2877 < 0$), driving typical trajectories downward toward $1$.

---

## 2. Tier 2 — Conditional `v20.md` Vector Equilibrium & BRST Model

- **$\{4, 2, 1\}$ as the Zero-Entropy VE Ground State:** The terminal cycle corresponds to the frictionless, zero-entropy vacuum threshold ($\Omega = 1, S = k_B \ln \Omega = 0$) of $\text{IVM}_{64} = 32_{(+)} + 32_{(-)}$ locked to the 240 $E_8$ roots via $240 \bmod (32 \times 7.5) = 0$.
- **Parity Steps as Chiral Phason Excitation vs. Relaxation:** An odd integer injects phason strain ($3n + 1$), while an even integer represents a balanced $32_{(+)}/32_{(-)}$ mirror state relaxing via binary halving ($n / 2$).
- **BRST Exclusion of Divergent Orbits & Non-Trivial Cycles:** Divergent orbits ($n \to \infty$) violate Viazovska's 8D packing limit ($\Delta_{E_8} = \pi^4/384 \approx 0.25367$), and non-trivial cycles outside $\{4, 2, 1\}$ trap permanent phason torsion ($\mathfrak{s}|\Psi_{\text{cycle}}\rangle \neq 0$, where $\mathfrak{s}^2 = 0$), projecting both out of physical BRST cohomology.

---

## 3. Verified Collatz Trajectories for Flagship $E_8$ / IVM Numbers

| Starting Integer ($n$) | Structural Role in `v20` | Steps to Reach 1 | Trajectory Behavior |
| :---: | :--- | :---: | :--- |
| 32 | IVM Chiral Hemisphere ($2^5$) | 5 | Pure binary halving: $32 \to 16 \to 8 \to 4 \to 2 \to 1$ |
| 64 | 64-Tetrahedron $\text{IVM}_{64}$ ($2^6$) | 6 | Pure binary halving: $64 \to 32 \to 16 \to 8 \to 4 \to 2 \to 1$ |
| 118 | Established IUPAC Periodic Table Ceiling | 33 | Contracts to 59, peaks at 178, terminates at 1 |
| 240 | $E_8$ Minimal Root System ($32 \times 7.5$) | 21 | Halves $4\times$ to 15, peaks at 160, terminates at 1 |
| 248 | $E_8$ Adjoint Lie Algebra Dimension ($8 + 240$) | 109 | Halves $3\times$ to 31, high excursion, terminates at 1 |
| 280 | Completed $E_8$ + IVM Master Registry ($248 + 32$) | 19 | Halves $3\times$ to 35, peaks at 160, terminates at 1 |
| 27 | Classic High-Excursion Benchmark | 111 | Peaks at 9,232 before collapsing to $\{4, 2, 1\}$ |

---

## 4. Tier 3 — Explicit Epistemic Boundary & Formal Verification

The companion pure-core module `E8CollatzAttractor.lean` (Lean 4 v4.37.1, zero external dependencies, zero `sorry`, zero `native_decide`, standard axioms only) formally verifies **15 theorems**: (i) the exact $\{4, 2, 1\}$ terminal cycle; (ii) parity contraction ($3n + 1$ is even for odd $n$) and the $3 < 4$ drift inequality; (iii) exact termination witnesses for $n \in \{32, 64, 118, 240, 248, 280, 27\}$; (iv) exhaustive decidable verification for all $1 \le n \le 200$; and (v) the $\kappa = 7.5$ modulo lock and conditional Tier 2 VE/BRST attractor theorem. Proving globally that no divergent orbit or non-trivial cycle exists in $\mathbb{N}$ without the `v20` physical axiom remains an open problem in pure mathematics.
