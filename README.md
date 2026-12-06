# E8-IVM-7.5-Verification

[![Verification CI](https://github.com/e8latticesingularity/E8-IVM-7.5-Verification/actions/workflows/verify.yml/badge.svg)](https://github.com/e8latticesingularity/E8-IVM-7.5-Verification/actions/workflows/verify.yml)
[![Official Website](https://img.shields.io/badge/Website-e8latticesingularity.com-0ea5e9.svg)](https://e8latticesingularity.com/)
[![Companion Manuscript DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24789023.svg)](https://doi.org/10.5281/zenodo.24789023)
[![License: E8-PEL](https://img.shields.io/badge/License-E8--PEL-blue.svg)](LICENSE)

**Reproducible Symbolic & Numerical Proof Archive & 28-Page arXiv-Style Preprint PDF (24 Formal Theorems across 10 Modules)** for the $E_8 \to H_4^\parallel \oplus H_4^\perp$ cut-and-project geometry, the binary icosian ring $\mathbb{I} \cong \Gamma_8$, Construction A from the extended Hamming code $H_8$, $E_8$ Epstein zeta & Viazovska's sphere-packing Fourier kernels, the unimodular Golden Inflation automorphism $\mathbf{T}_\Phi$, the $E_8 \to F_4$ / $\mathrm{Spin}(2)$ **$7.5^\circ$ ($\frac{\pi}{24}$) quantization**, the **Discrete Graph Laplacian ($\Delta_{\mathrm{VE}}, \Delta_{64}$, Gosset $4_{21}$) eigenvalue, Kirchhoff spanning-tree & isospectrality checks**, octonionic $Cl_{8,0}$ & $G_2$ Fano calibration, $E_8$ VOA character $j(\tau)^{1/3}$ & Ramanujan modular equations, continuous 3D Jitterbug kinematics, IVM Brillouin CFL stability, Rodrigues inversion, Twistor/MERA geometry, Conway--Sloane $O(1)$ $E_8$ CVP, BRST nilpotency, Milnor's 16D isospectral tori, Green--Schwarz anomaly factorization, Zamolodchikov's 8-particle $E_8$ mass spectrum, the Turyn Leech lattice $\Lambda_{24}$ from $E_8^{\oplus 3}$, Heegner $d=-163$, and Ramanujan's mock theta function $f(q)$ accompanying [*The E8 Lattice Singularity: The Geometric Architecture of our Universe*](https://doi.org/10.5281/zenodo.24789023) (Dr. Csonka György Zbigniew).

- **Official Webpage:** [https://e8latticesingularity.com/](https://e8latticesingularity.com/)
- **arXiv-Style Preprint PDF (24 Formal Theorems, 28 pages, 8 figures):** [paper/E8_IVM_7_5_ArXiv_Preprint.pdf](paper/E8_IVM_7_5_ArXiv_Preprint.pdf) ([LaTeX source](paper/E8_IVM_7_5_ArXiv_Preprint.tex))

> **Epistemic Scope & arXiv Standards:** Every check in this repository strictly separates **(A) exact algebraic, group-theoretic, and spectral theorems**—verified symbolically via SymPy and numerically to IEEE-754 precision ($\le 10^{-13}$)—from **(B) numerical dynamical projection benchmarks** and **negative-control falsification tests**. No assertions are hardcoded or mocked; every number and figure is recomputed from first principles.

---

## Verified Theorems & Audit Summary

| Module | Mathematical Statement Verified | Method | Key Measured Result |
| :--- | :--- | :--- | :--- |
| **1. $E_8$ Root System & Modular Phase** (`src/e8_root_system.py`) | 240 roots ($112\,D_8 + 128\,S^+$), $\|\alpha\|^2 = 2$, kissing degree $56$ ($6720$ edges), Weyl-reflection closure, exact simple-root Cartan matrix $\det C(E_8) = 1$, Coxeter order $h(E_8) = 30$, $8 \times 30$-gon Coxeter plane, theta shells $\Theta_{\Gamma_8} = E_4$ ($N(0)=1, N(2)=240, N(4)=2160$), Ramanujan $\Delta(\tau) = \eta(\tau)^{24}$, and $\eta(\tau+1)/\eta(\tau) = e^{i\pi/12} = e^{2i(\pi/24)}$. | SymPy + NumPy | $\det C = 1$ (exact), $\|w^{30}-I\|_\infty = 0.0$, $8 \times 30$ rings, $\eta(T)$ phase error $= 1.11 \times 10^{-16}$ ($15^\circ = 2 \times 7.5^\circ$). |
| **2. $E_8 \to H_4^\parallel \oplus H_4^\perp$ Cut-and-Project** (`src/e8_h4_cut_and_project.py`) | Exact integer symmetric involution $S \in \mathbb{Z}^{8\times 8}$ ($S^T=S, S^2=5I_8, \mathrm{Tr}(S)=0$) defines exact $\mathbb{Q}(\sqrt{5})$ orthogonal projectors $P_\parallel = \frac{1}{2}(I_8 + S/\sqrt{5})$, $P_\perp = \frac{1}{2}(I_8 - S/\sqrt{5})$. For all 240 roots, $\alpha^T S \alpha \in \{-2, +2\}$, proving symbolically $\|\Pi^\parallel(\alpha)\|^2 \in \{1 \pm \frac{1}{\sqrt{5}}\} = \{R_1^2, R_2^2\}$, exact norm conservation $\|\Pi^\parallel\|^2 + \|\Pi^\perp\|^2 = 2$, dual regular 4D 600-cells ($V=120, E=720, F=1200$, deg $12$), exact Galois shell swap, and Acceptance Window $W = \{\|y\|^2 \le 2/\phi^2\}$ selecting all 120 outer roots. | SymPy $\mathbb{Q}(\sqrt{5})$ + $SO(8)$ NumPy | $S^2 = 5I_8$ (exact), $\|Q^T Q - I_8\|_\infty = 3.33 \times 10^{-16}$, max 600-cell radius error $= 4.44 \times 10^{-16}$, $W$ selects exact $120/240$ outer roots. |
| **3. $E_8 \to F_4$ Folding & $7.5^\circ$ ($\pi/24$) Quantization** (`src/f4_7_5_rotation.py`) | Orthogonal folding $P_{\text{fold}} = \frac{1}{\sqrt{2}}[I_4; I_4]$ maps $\Delta(E_8)$ onto the exact 48-root $F_4$ system ($24$ long $\mathcal{C}_{24}$ + $24$ short $\mathcal{C}_{24}^*$, Weyl-closed). The Dynkin-reversal outer duality $T_{\text{dual}} \in SO(4)$ swaps $\mathcal{C}_{24}/\sqrt{2} \leftrightarrow \mathcal{C}_{24}^*$; the half-Coxeter automorphism $h_{1/2} = T_{\text{dual}} w_{\text{odd}} \in SO(4)$ has exact order $24$ and rotates the $F_4$ Coxeter plane by exact angle $\Delta\theta_{\text{vec}} = \frac{\pi}{12} = 15^\circ$ (matching all 24 rays of $F_4$ and $\eta(\tau+1)$). Lifting $R(\pi/12) \in SO(2)$ to its chiral double cover $\mathrm{Spin}(2)$ gives the exact order-$48$ spinor rotation $\tilde{h}_{1/2} = e^{i(\pi/24)\sigma_3}$ with eigen-angle **$\theta_{\text{spin}} = \pm \frac{\pi}{24} = \pm 7.5^\circ$** ($\tilde{h}_{1/2}^{24} = -I_2$, $\tilde{h}_{1/2}^{48} = +I_2$). Exact gear identities: $\kappa = \frac{240}{32} = \frac{120}{48}\cdot 3 = \frac{15}{2} = 7.5$, $48 \times 7.5^\circ = 360^\circ$. | SymPy + NumPy | $\|P_{\text{fold}}^T P_{\text{fold}} - I_4\|_\infty = 2.22 \times 10^{-16}$, $\|h_{1/2}^{24} - I_4\|_\infty = 5.02 \times 10^{-15}$, Coxeter ray spacing error $= 0.0^\circ$, $\mathrm{Spin}(2)$ exact symbolic adjoint & order 48 verified. |
| **4. Discrete IVM Graph Laplacians & Isospectrality** (`src/ivm_laplacian.py`) | $D_4 \subset E_8$ sliced by $\sum_{i=1}^4 z_i = 0$ yields the 12-vertex $A_3$ Vector Equilibrium. Exact symbolic factorization of the 13-node VE Laplacian: $\det(\lambda I_{13} - \Delta_{\mathrm{VE}}) = \lambda(\lambda-3)^3(\lambda-5)^3(\lambda-7)^5(\lambda-13)$ ($\mathrm{Tr}=72$, $A_{1g}$ breathing mode $\lambda_4=13$). Full Frequency-2 64-tetrahedron IVM complex has $V=63, E=240$, exact $64$ regular $K_4$ tetrahedra, $14$ complete interior octahedra, $\mathrm{Tr}(\Delta_{64})=480$, Fiedler $\lambda_2 \approx 1.1720073$. All 48 $O_h$ operations commute identically with $\Delta_{\mathrm{VE}}$ and $\Delta_{64}$. Across all 48 steps ($\theta_k = k \cdot 7.5^\circ$), rigid $SO(3)$ rotation + phason permutation $\Delta' = P\Delta P^T$ preserves all 63 eigenvalues and heat-kernel traces $\mathrm{Tr}(e^{-t\Delta})$; negative control (1 severed bond) immediately breaks isospectrality. | SymPy + NumPy | VE charpoly exact in $\mathbb{Z}[\lambda]$, all $48$ $O_h$ matrices commute with `0` error, 48-step spectral drift $= 2.84 \times 10^{-14}$, heat-kernel drift $= 1.10 \times 10^{-13}$, broken-bond control shift $= 0.3483$ ($\Delta\mathrm{Tr}=-2$). |
| **5. $S$-Duality, $Cl_{8,0}$, Triality & BRST** (`src/extended_manuscript_proofs.py`) | Modular $S$-duality at $\tau_\phi = i\frac{\ln\phi}{2\pi}$ ($q_\phi = \phi^{-1}, \tilde{q}_\phi \approx 2.35\times 10^{-36}$) for $E_2, E_4=\Theta_{\Gamma_8}, \eta, \mathrm{ch}_{V_{\Gamma_8}} = j^{1/3}$; exact $\mathbb{Q}(\sqrt{5})$ Golden-Pi packing $\Delta_{8,\phi} = (3-\sqrt{5})/3$ & $240\Delta_{8,\phi}\phi^2=160$; exact integer $16\times 16$ octonionic $Cl_{8,0}$ ($\Gamma_9 = \mathrm{diag}(I_8,-I_8)$), order-3 $\mathrm{Spin}(8)$ triality $T^3 = I_8$ preserving all 240 roots, $128 = 64_+ \oplus 64_-$, and unique BRST nilpotency $(c_\perp, a) = (24, 1)$ & $A_3 \cong D_3$. | SymPy + 50-digit `mpmath` | 400-term $q$-series vs. $S$-dual rel.\ err $\le 2.54 \times 10^{-50}$, $Cl_{8,0}$ exact integer (`0` err), $\|T^3 - I_8\|_\infty = 0.0$, $64$ mixed $D_8 \leftrightarrow S^+$ 3-cycles, unique BRST $(24, 1)$. |
| **6. Fano $G_2$ Calibration & Icosian Ring $\mathbb{I} \cong \Gamma_8$** (`src/fano_g2_and_icosian.py`) | Exact 21-variable polynomial proof of the $G_2$ calibration associator law $\|[x,y,z]\|^2 = 4(\|x\wedge y\wedge z\|^2 - |\varphi(x,y,z)|^2)$ on $\mathrm{Im}(\mathbb{O})$, 7 Fano lines + 28 anti-lines ($\sum\|[\cdot]\|^2 = 112 = |\Phi(D_8)|$), Fano incidence $M_{\mathcal{F}}M_{\mathcal{F}}^T = 2I_7 + J_7$ ($|\det M_{\mathcal{F}}| = 24$, $|\mathrm{Aut}(\mathrm{PG}(2,2))| = 168$), $4+3$ partition rigidity ($[e_5,e_6,e_7]=+2e_4$); binary icosian group $I_{120}\cong 2I$ closure and exact Hermite Normal Form proof of the Conway--Sloane weighted-trace ring isomorphism $(\mathbb{I},\langle\cdot,\cdot\rangle_{\mathbb{E}}) \cong \Gamma_8$. | SymPy (21-var + HNF) + NumPy | 21-var $G_2$ residual `0`, $|\det M_{\mathcal{F}}| = 24$, $|\mathrm{Aut}| = 168$, $I_{120}$ closure $= 1.11 \times 10^{-16}$, HNF $\det G_{\mathbb{I}} = 1$, $240$ roots $= I_{120}\cup\phi^{-1}I_{120}$. |
| **7. $E_8$ VOA $j(\tau)^{1/3}$, Ramanujan ODEs & Congruences** (`src/voa_ramanujan_and_modular.py`) | Exact $q^{25}$ series $\mathrm{ch}_{V_{\Gamma_8}}^3 = j(\tau)$, $\mathrm{SL}(2,\mathbb{Z})$ $S$-invariance and $120^\circ$ $T$-triality phase, Chowla--Selberg fixed points $\tau=i,\rho$ ($\mathrm{ch}(i)=12, j(i)=1728$), exact $E_2$ cancellation in $U(\beta) = -\frac{1}{3}E_6/E_4$ ($C_V(2\pi) = \Gamma(1/4)^8/(32\pi^4)$); Ramanujan $(E_2,E_4,E_6)$ ODEs and Golden-Pi perturbation at $\tau_0 = i$; Rogers--Ramanujan $R(e^{-2\pi}) = \sqrt{\phi+2}-\phi$; $E_4^3 - E_{12} = \frac{432000}{691}\Delta$, $\tau(n)\equiv\sigma_{11}(n)\pmod{691}$, and partition congruences mod $5, 7, 11$. | SymPy + 60-digit `mpmath` | Exact through $q^{25}$ / $n\le 350$, fixed-point err $\le 5.26\times 10^{-57}$, $j(q_\phi)$ perturbation err $= 8.33\times 10^{-11}$, $R(e^{-2\pi})$ err $= 3.89\times 10^{-62}$. |
| **8. Jitterbug, $A_2$ Projection, IVM CFL, Rodrigues, Twistor & $E_8$ CVP** (`src/jitterbug_ivm_and_geometry.py`) | Exact 3D rigid-triangle Jitterbug $V_{\mathrm{syn}}(\theta) = 16\cos\theta + 4\cos 3\theta + \frac{4}{\sqrt{3}}\sin 3\theta$, peak $7.219^\circ$, Golden-Pi icosahedral lock $V = 20\cos\theta_{\mathrm{icosa}} = 5\sqrt{2}\phi^2$; $[1,1,1]$ $A_2$ projection ($63\to 49$ sites), $Q_6\to\mathbb{Z}^3$ ($64$), Maxwell rigidity ($+57$), 4th-order $\ell^2/48$ IVM dispersion & Brillouin ceiling $\lambda_{\max} = 8/\ell^2$ ($1.5\times$ CFL gain); $\mathfrak{so}(3)$ Rodrigues inverse $(I_3-S)^{-1}$ ($\det\Xi_{\mathrm{crit}}=\phi^{-1}, \mathrm{Tr}=\sqrt{5}$), 5 Master Golden-Pi closures, Penrose Klein quadric, Fibonacci MERA ($\Delta S = 0$), Conway--Sloane $O(1)$ $E_8$ CVP, and Rokhlin $\sigma(E_8)=8$. | SymPy + SciPy + NumPy | Convex-hull err $= 1.07\times 10^{-14}$, $49$ $A_2$ sites, exact $\lambda_{\max}=8/\ell^2$, Rodrigues & 5 closures exact, CVP `0/1000` mismatches ($R_{\mathrm{cov}}=1$). |
| **9. Hamming $H_8$, Epstein/Viazovska, Golden Inflation & Gosset/Kirchhoff** (`src/e8_spectral_inflation_and_codes.py`) | Extended binary Hamming code $H_8=[8,4,4]_2$ (self-dual, $W_{H_8}=x^8+14x^4y^4+y^8$, Construction A $\det G_A=1$, Jacobi abstruse identity, triple $\Theta_{\Gamma_8}=E_4=\frac{1}{2}(\vartheta_2^8+\vartheta_3^8+\vartheta_4^8)=W_{H_8}(\vartheta_3(2\tau),\vartheta_2(2\tau))$); $E_8$ Epstein zeta $\zeta_{E_8}(s)=240\cdot 2^{-s}\zeta(s)\zeta(s-3)$, functional equation $\xi_{E_8}(s)=\xi_{E_8}(4-s)$, Viazovska's Fourier kernels $\varphi_0=(E_2E_4-E_6)^2/\Delta$ & $\psi_I=128(\vartheta_3^4+\vartheta_4^4)/\vartheta_2^8$; unimodular Golden Inflation $\mathbf{T}_\Phi=\frac{1}{2}(I_8+S)$ ($\mathbf{T}_\Phi^2-\mathbf{T}_\Phi-I_8=0$, $\det=1$, exact 600-cell bijection + 4D hypervolumes $5\phi, 5\phi^{-3}$); Gosset $4_{21}$ Laplacian spectrum $\{0^1, 28^8, 48^{35}, 58^{112}, 60^{84}\}$, exact $\mathbb{Z}[x]$ 8-factor $\det(xI-\Delta_{64})$, and exact Kirchhoff spanning trees $\tau(\mathrm{VE})=56{,}723{,}625$ & $\tau(\mathcal{G}_{64})\approx 3.708\times 10^{48}$. | SymPy (HNF + `DomainMatrix`) + 65-digit `mpmath` + NumPy | Construction A $\det=1$, Epstein/Viazovska err $\le 1.03\times 10^{-59}$, $\mathbf{T}_\Phi$ exact bijection, Gosset int err $3.13\times 10^{-13}$, exact $\mathbb{Z}[x]$ $P_{64}(x)$ & Kirchhoff prime factorizations. |
| **10. Sublattices, Milnor, Green--Schwarz, Zamolodchikov, Turyn $\Lambda_{24}$, Heegner & Mock Theta** (`src/e8_sublattices_zamolodchikov_and_moonshine.py`) | Orthogonal $E_8$ slices ($E_7=126$, $E_6=72$, $D_5=40$, $A_4=20$, $D_4\oplus D_4=48+192$) and Milnor's 16D isospectral non-isometric tori $\Theta_{\Gamma_8\oplus\Gamma_8}=\Theta_{D_{16}^+}=E_4^2=E_8$; exact 8-variable $\mathbb{Q}[h_1,\dots,h_8]$ Green--Schwarz trace $\mathrm{Tr}_{\mathbf{248}}(H^4)=\frac{1}{100}(\mathrm{Tr}_{\mathbf{248}}(H^2))^2$ and Zamolodchikov's 8 $E_8$ Perron--Frobenius masses ($m_2/m_1=\phi$) matching the 8 Coxeter rings; $E_8/2E_8$ orbit split ($1+120+135=256$), octonionic Fano $T^2+T+2I_8=0$, and explicit $24\times 24$ HNF Turyn Leech lattice $\Lambda_{24}$ ($\det G=1$, even, rootless, $\Theta_{\Lambda_{24}}=E_4^3-720\Delta$); Heegner $d=-163$ ($j=-640{,}320^3$), Ramanujan $1/\pi$, nested radical $=3$, Taxicab $1729$, and mock theta $f(q)\to 4/3$ AM--GM proof. | SymPy (8-var + 24D HNF) + 65-digit `mpmath` + NumPy | Green--Schwarz exact `0` residual, Zamolodchikov–Coxeter err $= 1.78\times 10^{-15}$, Turyn $\Lambda_{24}$ $\det=1$ rootless, Heegner rel.\ err $<10^{-55}$, Ramanujan $1/\pi$ err $= 4.6\times 10^{-65}$. |

---

## Verification Figures

### Figure 1: $E_8$ Coxeter Plane ($h=30$) & $F_4 \subset E_8$ Coxeter Plane ($15^\circ$ / $\mathrm{Spin}(2)\ 7.5^\circ$)
![Figure 1](results/fig1_e8_coxeter_and_f4_duality.png)

### Figure 2: Discrete Graph Laplacian Spectra ($\Delta_{\mathrm{VE}}, \Delta_{64}$) & 48-Step Isospectrality vs. Negative Control
![Figure 2](results/fig2_laplacian_spectra_and_isospectrality.png)

### Figure 3: Exact $E_8 \to H_4^\parallel \oplus H_4^\perp$ Galois Shell Swap & 48-Step Coupled Stroboscopic Trajectory
![Figure 3](results/fig3_h4_shells_and_48step_trajectory.png)

### Figure 4: 50-Digit Modular $S$-Duality Convergence at $q_\phi = \phi^{-1}$ & Oriented Fano Plane $\mathrm{PG}(2,2)$
![Figure 4](results/fig4_modular_sduality_and_fano.png)

### Figure 5: Exact Continuous 3D Jitterbug Kinematics & $[1,1,1]$ Hexagonal $A_2$ Projection of $\mathrm{IVM}_{64}$
![Figure 5](results/fig5_jitterbug_and_ivm_a2_projection.png)

### Figure 6: $E_8$ VOA Thermodynamics around $\tau = i$ & 3D IVM vs. Cartesian Brillouin Dispersion ($1.5\times$ CFL)
![Figure 6](results/fig6_voa_thermodynamics_and_brillouin.png)

### Figure 7: Gosset $4_{21}$ $E_8$ Root-Graph Laplacian Spectrum & Zamolodchikov–Coxeter $E_8$ Mass Coincidence
![Figure 7](results/fig7_gosset_and_zamolodchikov.png)

### Figure 8: $E_8$ Epstein Zeta Functional Symmetry $\xi_{E_8}(s)=\xi_{E_8}(4-s)$ & Ramanujan Mock Theta $f(q)$ Boundary Asymmetry
![Figure 8](results/fig8_epstein_heegner_and_mock_theta.png)

---

## Reproducing All Proofs Locally

```bash
git clone https://github.com/e8latticesingularity/E8-IVM-7.5-Verification.git
cd E8-IVM-7.5-Verification
python3 -m pip install -r requirements.txt

# 1. Run all 10 symbolic + numerical verification modules & generate all 8 figures + SHA-256 manifest
python3 verify_all.py --figures

# 2. Run strict unittest verification suite
python3 -m unittest discover -s tests -v

# 3. Verify archival artifact checksums
(cd results && sha256sum -c sha256_manifest.txt)
```

---

## Repository Layout

```text
E8-IVM-7.5-Verification/
├── verify_all.py                        # Single-command reproducible verification runner
├── src/
│   ├── e8_root_system.py                # Module 1: E8 roots, Cartan det=1, Coxeter h=30, E_4 & Dedekind eta
│   ├── e8_h4_cut_and_project.py         # Module 2: Exact integer S (S^2=5I), dual 600-cells, Acceptance Window W
│   ├── f4_7_5_rotation.py               # Module 3: E8->F4 folding, order-24 h_{1/2} (15°), Spin(2) 7.5° (order 48)
│   ├── ivm_laplacian.py                 # Module 4: D4->A3 slice, exact VE & 64-tet Laplacians, Oh=48, isospectrality
│   ├── extended_manuscript_proofs.py    # Module 5: Modular S-duality, Golden-Pi packing, Cl_{8,0}, Spin(8) triality, BRST
│   ├── fano_g2_and_icosian.py           # Module 6: 21-var G2 calibration, Fano spectrum/4+3, binary icosians I~=E8
│   ├── voa_ramanujan_and_modular.py     # Module 7: VOA j^(1/3), Ramanujan ODEs, tau=i perturbation, R(e^-2pi), congruences
│   ├── jitterbug_ivm_and_geometry.py    # Module 8: Jitterbug lock, A2 projection, IVM CFL, Rodrigues, Twistor/MERA, E8 CVP
│   ├── e8_spectral_inflation_and_codes.py           # Module 9: Hamming H8, Epstein/Viazovska, T_Phi inflation, Gosset & Kirchhoff
│   ├── e8_sublattices_zamolodchikov_and_moonshine.py # Module 10: Sublattices, Milnor, Green-Schwarz, Zamolodchikov, Turyn Lambda_24, Heegner/mock theta
│   └── generate_figures.py              # Publication-grade 300-DPI figure generator (8 figures)
├── paper/
│   ├── E8_IVM_7_5_ArXiv_Preprint.tex    # arXiv-ready LaTeX source (24 formal theorems, 28 pages)
│   └── E8_IVM_7_5_ArXiv_Preprint.pdf    # Compiled 28-page preprint PDF (zero warnings/overfulls)
├── tests/
│   └── test_verification_suite.py       # Strict unittest suite (10 test modules covering all 24 theorems)
├── results/
│   ├── verification_report.json         # Full machine-readable verification audit report
│   ├── laplacian_64tet_spectrum.csv     # Exact 63 eigenvalues of Delta_64
│   ├── stroboscopic_48_step.csv         # 48-step coupled E8 <-> IVM trajectory log
│   ├── sha256_manifest.txt              # SHA-256 verification hashes of all artifacts
│   └── fig1..fig8_*.png                 # Eight 300-DPI verification plots
├── .github/workflows/verify.yml         # Automated GitHub Actions CI verification on every push/release
├── .zenodo.json                         # Zenodo archive metadata (auto-ingested on GitHub Release)
├── CITATION.cff                         # Machine-readable Citation File Format metadata
├── requirements.txt                     # Python dependencies
└── LICENSE                              # E8 Public Ethical License (E8-PEL)
```

---

## Archiving with GitHub–Zenodo (Minting a Permanent DOI)

This repository already includes `.zenodo.json` and `CITATION.cff` formatted for automatic Zenodo ingestion:

1. Log in to [Zenodo](https://zenodo.org/) using your GitHub account and open **Settings → GitHub** (`https://zenodo.org/account/settings/github/`).
2. Click **Sync now** (if needed) and toggle **`e8latticesingularity/E8-IVM-7.5-Verification`** to **ON**.
3. Create a GitHub Release tagged **`v1.0.0`** (either in the GitHub Releases UI or via `gh release create v1.0.0 --title "v1.0.0 — Initial Zenodo Verification Archive" --notes "Initial peer-review verification archive."`).
4. Zenodo will automatically archive the release tarball, read `.zenodo.json`, and mint a permanent citable DOI.

---

## Citation

If you reference these verification scripts or computational proofs, please cite both this software archive (`CITATION.cff`) and the companion manuscript:

- Dr. Csonka György Zbigniew (2026). *The E8 Lattice Singularity: The Geometric Architecture of our Universe*. Zenodo. https://doi.org/10.5281/zenodo.24789023 (Concept DOI: `10.5281/zenodo.22111500`)
