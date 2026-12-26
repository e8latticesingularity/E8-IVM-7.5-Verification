# E8-IVM-7.5-Verification

[![Verification CI](https://github.com/e8latticesingularity/E8-IVM-7.5-Verification/actions/workflows/verify.yml/badge.svg)](https://github.com/e8latticesingularity/E8-IVM-7.5-Verification/actions/workflows/verify.yml)
[![Lean 4 Kernel Verified](https://img.shields.io/badge/Lean_4_+_Mathlib4-1%2C314_+_302_Theorems_Verified-7c3aed.svg)](lean/README.md)
[![Official Website](https://img.shields.io/badge/Website-e8latticesingularity.com-0ea5e9.svg)](https://e8latticesingularity.com/)
[![YouTube Channel](https://img.shields.io/badge/YouTube-@E8LatticeSingularity-ff0000.svg?logo=youtube&logoColor=white)](https://www.youtube.com/@E8LatticeSingularity/playlists)
[![Companion Manuscript DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25647122.svg)](https://doi.org/10.5281/zenodo.25647122)
[![License: E8-PEL](https://img.shields.io/badge/License-E8--PEL-blue.svg)](LICENSE)

**Lean 4 (`v4.37.1`) + Mathlib4 Formal Kernel Proof Suite (1,314 Machine-Verified Theorems across 22 Modules & 7 Exact Integer Certificates) + Complete Six-Pillar, Quantum Regge Gravity & Discrete Millennium/Number-Theory Archive (`v26`/`v27`, 17 Standalone Zero-Mathlib Core Lean 4 Modules = 302 Theorems), Audited 248-State $E_8$ Particle Mass Ledger (`v24`) & 248-State Individual Particle Mass Catalog (`v25`), 51-Page Consolidated Formal Monograph PDF (`e8math.pdf`, `v23`), Reproducible Symbolic & Numerical Proof Archive, 37-Page `v20`-Synced arXiv-Style Manuscript PDF (33 Formal Theorems across 12 Modules), & Two-Component Dark-Sector Experimental Verification Blueprints** for the $E_8 \to H_4^\parallel \oplus H_4^\perp$ cut-and-project geometry, the binary icosian ring $\mathbb{I} \cong \Gamma_8$, Construction A from the extended Hamming code $H_8$, $E_8$ Epstein zeta & Viazovska's sphere-packing Fourier kernels, the unimodular Golden Inflation automorphism $\mathbf{T}_\Phi$, the $E_8 \to F_4$ / $\mathrm{Spin}(2)$ **$7.5^\circ$ ($\frac{\pi}{24}$) quantization**, the **Discrete Graph Laplacian ($\Delta_{\mathrm{VE}}, \Delta_{64}$, Gosset $4_{21}$) eigenvalue, Kirchhoff spanning-tree & isospectrality checks**, octonionic $Cl_{8,0}$ & $G_2$ Fano calibration, $E_8$ VOA character $j(\tau)^{1/3}$ & Ramanujan modular equations, continuous 3D Jitterbug kinematics, IVM Brillouin CFL stability, Rodrigues inversion, Twistor/MERA geometry, Conway--Sloane $O(1)$ $E_8$ CVP, BRST nilpotency, Milnor's 16D isospectral tori, Green--Schwarz anomaly factorization, Zamolodchikov's 8-particle $E_8$ mass spectrum, the Turyn Leech lattice $\Lambda_{24}$ from $E_8^{\oplus 3}$, Heegner $d=-163$, Ramanujan's mock theta function $f(q)$, discrete/analytic foundations of the Millennium-problem chapters (Hardy $Z(t)$ 20 critical-line zeros, simplicial $\mathcal{K}_{64}$ Hodge homology $\beta_2=14$ & discrete Navier--Stokes regularity, $\mathrm{Spin}(7)$ Cayley 4-form, proven BSD for $E_{32}$ & $E_{37}$, $\mathrm{SU}(2)$ lattice Wilson string tension, Syracuse--Collatz drift & 3-SAT $\le_p$ Subset-Sum), and mathematical-physics foundations (root-level $E_8 \supset \mathrm{SM}$ anomaly cancellation & $\sin^2\theta_W^{\mathrm{GUT}}=\frac{3}{8}$, flat IVM Regge calculus & Gauss--Bonnet $=4\pi$, Tsirelson CHSH $2\sqrt{2}$, Berry phase $-\pi$, exact LQG horizon roots, Koide $45^\circ$, Dirac $Z\le 137$, $\mathcal{G}_{64}$ max-flow/min-cut, & Golden-Pi Hawking radiation Smarr invariance with the two-tier $1729 \to 144$ black hole floor) accompanying [*The E8 Lattice Singularity: Discrete Geometry, Cut-and-Project Field Theory, and Formal Verification* (`v28` — Unified `v21` Single-Book Edition with 25 Ramanujan Pillars across Parts 15–17, Three-Tier `E8-PEL` Part IX Engineering Architecture, and Academic 12-Plane Cut-and-Project WebGL Visualizer)](https://doi.org/10.5281/zenodo.25647122) (Dr. Csonka György Zbigniew).

- **Official Webpage:** [https://e8latticesingularity.com/](https://e8latticesingularity.com/)
- **YouTube Channel:** [https://www.youtube.com/@E8LatticeSingularity/playlists](https://www.youtube.com/@E8LatticeSingularity/playlists)
- **Master Executive Guide & 12-Test Falsification Scorecard (`v26`, Recommended Entry Point):** [paper/e8_master_executive_guide_and_falsification_scorecard.pdf](paper/e8_master_executive_guide_and_falsification_scorecard.pdf) ([Markdown](paper/e8_master_executive_guide_and_falsification_scorecard.md) | [`E8MasterScorecard.lean` (18 thms)](lean/E8MasterScorecard.lean))
- **Lean 4 + Mathlib4 Formal Kernel Proofs (1,314 Mathlib4 Theorems + 302 Standalone Pure-Core Theorems, Zero `sorry` / `native_decide` / Custom Axioms):** [lean/](lean/README.md) ([Compile-Time Kernel Axiom Auditor](lean/E8IVM/AxiomAudit.lean))
- **Pillar 1 — Consolidated Formal Monograph (`v23`, 51 pages):** [paper/e8math.pdf](paper/e8math.pdf) ([Markdown / Obsidian source](paper/e8math.md))
- **Pillar 2 — Particle Physics (`v24`/`v25`/`v26`):** [248-State Mass Ledger PDF](paper/e8_248_particle_mass_ledger.pdf) ([MD](paper/e8_248_particle_mass_ledger.md) | [`E8ParticleSpectrum.lean` (55 thms)](lean/E8ParticleSpectrum.lean)) · [Complete 248-State Individual Particle Mass Catalog PDF](paper/Complete%20248-State%20Individual%20E8%20Particle%20Mass%20Catalog%20v3final.pdf) · [Pillar 2 v2.0 Finite Modular Forms PDF](paper/e8_pillar2_v2_modular_forms.pdf) ([MD](paper/e8_pillar2_v2_modular_forms.md) | [`E8ModularForms.lean` (18 thms)](lean/E8ModularForms.lean))
- **Pillar 3 — Astrophysics & Cosmology Audited Ledger (`v26`):** [paper/e8_astrophysics_cosmology_ledger.pdf](paper/e8_astrophysics_cosmology_ledger.pdf) ([MD](paper/e8_astrophysics_cosmology_ledger.md) | [`E8Astrophysics.lean` (20 thms)](lean/E8Astrophysics.lean))
- **Pillar 4 — Speculative Tech, Biophysics & Benchtop Testbeds (`v26`, E8-PEL):** [paper/e8_pillar4_engineering_biophysics_testbeds.pdf](paper/e8_pillar4_engineering_biophysics_testbeds.pdf) ([MD](paper/e8_pillar4_engineering_biophysics_testbeds.md) | [`E8Engineering.lean` (14 thms)](lean/E8Engineering.lean))
- **Pillar 5 — Discrete Lattice Models of Open Mathematical Problems (`v26`, Remark 15.5):** [paper/e8_pillar5_discrete_millennium_models.pdf](paper/e8_pillar5_discrete_millennium_models.pdf) ([MD](paper/e8_pillar5_discrete_millennium_models.md) | [`E8MillenniumDiscrete.lean` (16 thms)](lean/E8MillenniumDiscrete.lean))
- **Pillar 6 — 280-Element Extended Periodic Table & $E_8$/IVM Architecture (`v26`):** [paper/e8_pillar6_280_periodic_table.pdf](paper/e8_pillar6_280_periodic_table.pdf) ([MD](paper/e8_pillar6_280_periodic_table.md) | [`E8PeriodicTable280.lean` (28 thms)](lean/E8PeriodicTable280.lean))
- **Quantum Gravity Supplements I & II (`v26`, Unimodular $D_4$/$E_8$ Continuum Synthesis & Non-Perturbative Path Integral / $\Lambda_{\text{eff}}$):** [Continuum QG Synthesis PDF](paper/e8_quantum_gravity_continuum_synthesis.pdf) ([MD](paper/e8_quantum_gravity_continuum_synthesis.md) | [`E8QuantumGravity.lean` (19 thms)](lean/E8QuantumGravity.lean)) · [Non-Perturbative QG & $\Lambda_{\text{eff}}$ PDF](paper/e8_nonperturbative_qg_and_lambda_derivation.pdf) ([MD](paper/e8_nonperturbative_qg_and_lambda_derivation.md) | [`E8NonPerturbativeQG.lean` (15 thms)](lean/E8NonPerturbativeQG.lean))
- **Discrete Millennium & Number-Theory Supplements (`v27`, 8 Three-Tier Audited Models & 99 Pure-Core Lean 4 Theorems):** [Collatz VE Attractor PDF](paper/e8_collatz_ve_attractor_model.pdf) ([MD](paper/e8_collatz_ve_attractor_model.md) | [`E8CollatzAttractor.lean` (15)](lean/E8CollatzAttractor.lean)) · [Epstein Zeta Spectral PDF](paper/e8_epstein_zeta_spectral_model.pdf) ([MD](paper/e8_epstein_zeta_spectral_model.md) | [`E8EpsteinZetaSpectral.lean` (15)](lean/E8EpsteinZetaSpectral.lean)) · [Goldbach Chiral PDF](paper/e8_goldbach_chiral_resolution.pdf) ([MD](paper/e8_goldbach_chiral_resolution.md) | [`E8GoldbachChiral.lean` (13)](lean/E8GoldbachChiral.lean)) · [Hodge & K3 Cohomology PDF](paper/e8_hodge_k3_cohomology_model.pdf) ([MD](paper/e8_hodge_k3_cohomology_model.md) | [`E8HodgeCohomology.lean` (10)](lean/E8HodgeCohomology.lean)) · [Discrete Navier–Stokes PDF](paper/e8_navier_stokes_ivm_regularization.pdf) ([MD](paper/e8_navier_stokes_ivm_regularization.md) | [`E8NavierStokesIVM.lean` (8)](lean/E8NavierStokesIVM.lean)) · [P vs NP & $E_8$ CVP PDF](paper/e8_p_vs_np_ivm_complexity_model.pdf) ([MD](paper/e8_p_vs_np_ivm_complexity_model.md) | [`E8PvsNPComplexity.lean` (11)](lean/E8PvsNPComplexity.lean)) · [Twin Prime Doublets PDF](paper/e8_twin_prime_ivm_model.pdf) ([MD](paper/e8_twin_prime_ivm_model.md) | [`E8TwinPrimeIVM.lean` (15)](lean/E8TwinPrimeIVM.lean)) · [Yang–Mills Mass Gap PDF](paper/e8_yang_mills_mass_gap_model.pdf) ([MD](paper/e8_yang_mills_mass_gap_model.md) | [`E8YangMillsMassGap.lean` (12)](lean/E8YangMillsMassGap.lean))
- **arXiv-Style Manuscript `v20` Synced (33 Formal Theorems, 37 pages):** [paper/E8 IVM 7.5 ArXiv Manuscript v20 Synced.pdf](paper/E8%20IVM%207.5%20ArXiv%20Manuscript%20v20%20Synced.pdf) ([LaTeX source](paper/e8_ivm_7_5_arxiv_manuscript_v20_synced.tex) | [Markdown edition](paper/E8_IVM_7_5_ArXiv_v20.md))
- **Experimental Verification Blueprint (`376.6 ueV` Phason Axion at `91.05 GHz` MADMAX & `19.603 TeV` $E_\perp$ Relic at CTAO):** [blueprints/Experimental Verification Blueprint The 376.6 ueV E8 Phason Axion at 91.05 GHz.pdf](blueprints/Experimental%20Verification%20Blueprint%20The%20376.6%20ueV%20E8%20Phason%20Axion%20at%2091.05%20GHz.pdf) ([LaTeX source](blueprints/experimental_verification_blueprint_the_376_6_uev_e8_phason_axion_at_91_05_ghz.tex) | [Markdown edition](blueprints/experimental_verification_blueprint_e8_two_component_dark_sector.md))
- **Compiled Preprint PDF with Embedded High-Res Figures (33 Theorems, 38 pages, 10 figures):** [paper/E8_IVM_7_5_ArXiv_Preprint.pdf](paper/E8_IVM_7_5_ArXiv_Preprint.pdf) ([LaTeX source](paper/E8_IVM_7_5_ArXiv_Preprint.tex))
- **Version 21 Addendum (Poincaré Conjecture, $E_8$ Smoothness Obstruction, & 4D Topology):** [paper/the_e8_lattice_singularity_v21_poincare_conjecture_and_e8_obstruction.md](paper/the_e8_lattice_singularity_v21_poincare_conjecture_and_e8_obstruction.md)

> **Epistemic Scope & arXiv Standards:** Every check in this repository strictly separates **(A) exact algebraic, group-theoretic, and spectral theorems**—verified symbolically via SymPy and numerically to IEEE-754 precision ($\le 10^{-13}$)—from **(B) numerical dynamical projection benchmarks** and **negative-control falsification tests**. No assertions are hardcoded or mocked; every number and figure is recomputed from first principles.

---

## Lean 4 + Mathlib4 Formal Kernel Verification (`lean/`)

The [`lean/`](lean/README.md) directory provides a complete, standalone **Lean 4 (`v4.37.1`) + Mathlib4 (`v4.37.1`)** formalization containing **1,314 kernel-verified theorems** across **22 modules** (`Module01`–`Module22` + `Foundations.lean`) and **7 deterministic exact integer certificates** (`CertIcosianHamming`, `CertLeech24`, `CertIVMSpectra`, `CertL64Charpoly`, `CertL64Kirchhoff`, `CertSimplicialHodge`, `CertE8Chevalley240`):

- **Complete Mathematical Coverage:** Covers all 33 formal preprint theorems (`Module01`–`Module12`), the `v21` 4D smoothness and Poincaré homology sphere obstructions (`Module13`), and every remaining machine-provable mathematical and mathematical-physics theorem across Parts I–IX, Appendices A–H, Discoveries `D1–D126`, and both experimental blueprints (`Module14`–`Module22`), including the full 248-dimensional $\mathfrak{e}_8$ Chevalley `LieRing` / `LieAlgebra R` over any commutative ring `R`, universal Conway–Sloane $\rho(E_8)=1$, 24D rootless Leech lattice $\Lambda_{24}$, exact $H^*(\mathcal{K}_{64};\mathbb{Z})$, CPTP Kraus No-Signaling, Peres–Mermin Kochen–Specker, Fano Octonions & Moufang laws, order-3 $\operatorname{Spin}(8)$ Triality on 240 roots, 240-root charge-trace sum rules, Rogers–Ramanujan & Watson 5th-order mock theta identities, Lawvere/Gödel diagonalization, Pisano period $\pi(9)=24$, and the universal `D126` Galois Bridge invariant.
- **Strict Kernel Trust Policy:** Compile-time verification via [`lean/E8IVM/AxiomAudit.lean`](lean/E8IVM/AxiomAudit.lean) runs `Lean.collectAxioms` over every constant in `E8IVM.*` and fails the build unless every theorem uses **only** standard Lean kernel axioms `{propext, Classical.choice, Quot.sound}` — mechanically guaranteeing **zero `sorry` (`sorryAx`), zero `native_decide` (`Lean.ofReduceBool`), and zero custom `axiom` declarations**.
- **Epistemic Boundary:** Empirical CODATA/PDG/Planck/Gaia/NuFIT measurements, open Clay Millennium / global Collatz / Twin Prime / Goldbach conjectures, and the treatise's three explicitly flagged open foundational problems (dynamical selection of $\Lambda_{\text{eff}}/M_P^2$, VOA ground-state proof of $\varphi = 2/9\text{ rad}$, and the non-perturbative 4D quantum Regge measure) are strictly separated and never asserted as Lean theorems.
- **Full 22-Module Table & Certificate Index:** See [`lean/README.md`](lean/README.md).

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
| **11. Discrete, Analytic & Arithmetic Millennium Foundations** (`src/e8_millennium_discrete_theorems.py`) | Riemann $\xi(s)=\xi(1-s)$, Mellin--$\Theta_{\Gamma_8}$ modular-inversion integral, Hardy $Z(t)$ IVT proof of the first 20 critical-line zeros on $\mathrm{Re}(s)=\frac{1}{2}$, Berry--Keating formal symmetry; simplicial Hodge--de Rham complex $\mathcal{K}_{64}$ ($f=(63,240,256,64)$, $\chi=15$, $\beta=(1,0,14,0)$ proving 14 interior octahedral voids) and global discrete Navier--Stokes energy/enstrophy decay; 8D Hodge star $\star_8^2=+I_{70}$ ($35+35$), $\mathrm{Spin}(7)$ self-dual Cayley 4-form calibration, proven BSD for $E_{32}: y^2=x^3-x$ ($j=1728$, $L(E_{32},1)=\Gamma(\frac{1}{4})^2/(8\sqrt{2\pi})$) and rank-1 $E_{37}$; $\mathrm{SU}(2)$ Wilson gauge invariance & strong-coupling string tension $\sigma(\beta)=-\ln(I_2/I_1)>0$; Collatz audit ($n\le 50{,}000$, $n=27\to 9232$ non-monotonicity) & Syracuse drift $\frac{1}{2}\ln(3/4)$; 3-SAT $\le_p$ Subset-Sum bijection. *(Explicitly separated from unsolved Clay Millennium problems.)* | SymPy + 65-digit `mpmath` + NumPy | $\xi$ err $5.4\times 10^{-65}$, $|\zeta|\le 1.7\times 10^{-64}$, $\beta_2=14$, $E_{32}$ BSD err $1.19\times 10^{-61}$, Haar err $2.7\times 10^{-51}$, exact 6-for-6 3-SAT reduction. |
| **12. Mathematical-Physics Foundations & Non-Proof Empirical Audit** (`src/e8_mathematical_physics_foundations.py`) | Exact root-level branching $E_8\supset E_6\times\mathrm{SU}(3)\supset\mathrm{SO}(10)\supset\mathrm{SU}(5)\supset\mathrm{SM}$ ($\mathbf{16}$-multiplet), exact rational cancellation of all four chiral/gravitational anomalies ($\sum Y=\sum Y^3=\sum T_3^2 Y=\sum T_2^2 Y=0$), and $\sin^2\theta_W^{\mathrm{GUT}}=\frac{3}{8}$; flat discrete Regge calculus on $\mathrm{IVM}_{64}$ ($\arccos(\frac{1}{3})+\arccos(-\frac{1}{3})=\pi$, 36 zero-deficit interior hinges), Cayley--Menger $V_{\mathrm{oct}}=4V_{\mathrm{tet}}$, discrete Gauss--Bonnet $=4\pi$; Tsirelson CHSH SOS bound $2\sqrt{2}$ vs.\ classical $2$, spin-$\frac{1}{2}$ Berry phase $-\pi$, exact 55-digit LQG horizon roots ($\gamma_M, \gamma_{\mathrm{GM}}, \gamma_{\mathrm{DL}}, \gamma_\phi$); Koide $45^\circ$ cone identity, Dirac--Coulomb $Z_{\max}=137$, $\mathcal{G}_{64}$ exact Edmonds--Karp max-flow/min-cut ($12, 84, 24$), plus a strictly separated non-proof CODATA/PDG/Planck empirical audit. | Exact `Fraction` + SymPy + 55-digit `mpmath` + SciPy | All 4 SM anomalies exact `0`, $\sin^2\theta_W^{\mathrm{GUT}}=\frac{3}{8}$, 36 flat hinges (`0.0`), GB $=4\pi$ ($1.3\times 10^{-15}$), Tsirelson SOS `0`, LQG err $\le 8.2\times 10^{-56}$. |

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

### Figure 9: Hardy's $Z(t)$ First 20 Critical-Line Zeros & Exact $\mathrm{SU}(2)$ Lattice Wilson String Tension $\sigma(\beta)$
![Figure 9](results/fig9_riemann_dec_and_yang_mills.png)

### Figure 10: Exact $E_8 \supset \mathrm{SO}(10) \supset \mathrm{SM}$ $\mathbf{16}$-Multiplet Anomaly Cancellation & Dirac–Coulomb $Z\le 137$ / Collatz Inset
![Figure 10](results/fig10_e8_sm_and_dirac_collatz.png)

---

## Reproducing All Proofs Locally

```bash
git clone https://github.com/e8latticesingularity/E8-IVM-7.5-Verification.git
cd E8-IVM-7.5-Verification
python3 -m pip install -r requirements.txt

# 1. Run all 12 symbolic + numerical verification modules & generate all 10 figures + SHA-256 manifest
python3 verify_all.py --figures

# 2. Run strict unittest verification suite
python3 -m unittest discover -s tests -v

# 3. Verify archival artifact checksums
(cd results && sha256sum -c sha256_manifest.txt)

# 4. Build & audit the 22-module Lean 4 + Mathlib4 suite (1,314 theorems) & all 17 standalone pure-core modules (302 theorems)
cd lean
lake exe cache get
lake build && lake build E8IVM.AxiomAudit && lake exe e8_ivm_audit
lean E8ParticleSpectrum.lean && lean E8ModularForms.lean && lean E8Astrophysics.lean
lean E8Engineering.lean && lean E8MillenniumDiscrete.lean && lean E8PeriodicTable280.lean
lean E8QuantumGravity.lean && lean E8NonPerturbativeQG.lean && lean E8MasterScorecard.lean
lean E8CollatzAttractor.lean && lean E8EpsteinZetaSpectral.lean && lean E8GoldbachChiral.lean
lean E8HodgeCohomology.lean && lean E8NavierStokesIVM.lean && lean E8PvsNPComplexity.lean
lean E8TwinPrimeIVM.lean && lean E8YangMillsMassGap.lean
```

---

## Repository Layout

```text
E8-IVM-7.5-Verification/
├── verify_all.py                        # Single-command reproducible verification runner
├── lean/                                # Lean 4 (v4.37.1) + Mathlib4 suite (1,314 thms) + 17 standalone core modules (302 thms)
│   ├── README.md                        # Complete 22-module + 17-standalone-module table, 7 certificates & epistemic scope
│   ├── E8ParticleSpectrum.lean          # Standalone zero-Mathlib core Lean 4: Pillar 2 v1.0 (55 theorems)
│   ├── E8ModularForms.lean              # Standalone zero-Mathlib core Lean 4: Pillar 2 v2.0 Modular Forms (18 theorems)
│   ├── E8Astrophysics.lean              # Standalone zero-Mathlib core Lean 4: Pillar 3 Astrophysics v20 (20 theorems)
│   ├── E8Engineering.lean               # Standalone zero-Mathlib core Lean 4: Pillar 4 Testbeds & E8-PEL (14 theorems)
│   ├── E8MillenniumDiscrete.lean        # Standalone zero-Mathlib core Lean 4: Pillar 5 Discrete Models (16 theorems)
│   ├── E8PeriodicTable280.lean          # Standalone zero-Mathlib core Lean 4: Pillar 6 280-Element Table (28 theorems)
│   ├── E8QuantumGravity.lean            # Standalone zero-Mathlib core Lean 4: QG Continuum Synthesis (19 theorems)
│   ├── E8NonPerturbativeQG.lean         # Standalone zero-Mathlib core Lean 4: QG Non-Perturbative & Lambda_eff (15 theorems)
│   ├── E8MasterScorecard.lean           # Standalone zero-Mathlib core Lean 4: Master Executive Scorecard (18 theorems)
│   ├── E8CollatzAttractor.lean          # Standalone zero-Mathlib core Lean 4: v27 Collatz VE Attractor (15 theorems)
│   ├── E8EpsteinZetaSpectral.lean       # Standalone zero-Mathlib core Lean 4: v27 E8 Epstein Zeta Spectral (15 theorems)
│   ├── E8GoldbachChiral.lean            # Standalone zero-Mathlib core Lean 4: v27 Goldbach Chiral Resolution (13 theorems)
│   ├── E8HodgeCohomology.lean           # Standalone zero-Mathlib core Lean 4: v27 Hodge & K3 Cohomology (10 theorems)
│   ├── E8NavierStokesIVM.lean           # Standalone zero-Mathlib core Lean 4: v27 Discrete Navier-Stokes IVM (8 theorems)
│   ├── E8PvsNPComplexity.lean           # Standalone zero-Mathlib core Lean 4: v27 P vs NP & E8 CVP (11 theorems)
│   ├── E8TwinPrimeIVM.lean              # Standalone zero-Mathlib core Lean 4: v27 Twin Prime Hexagonal Doublets (15 theorems)
│   ├── E8YangMillsMassGap.lean          # Standalone zero-Mathlib core Lean 4: v27 Yang-Mills Mass Gap Model (12 theorems)
│   ├── lean-toolchain                   # Pinned toolchain: leanprover/lean4:v4.37.1
│   ├── lakefile.lean                    # Lake project definition (E8IVM lib + e8_ivm_audit exe)
│   ├── lake-manifest.json               # Exact Mathlib4 dependency lockfile
│   ├── E8IVM.lean                       # Root library importing Foundations, 7 Certs & Module01..Module22
│   ├── Main.lean                        # CLI audit summary executable (lake exe e8_ivm_audit)
│   ├── E8IVM/
│   │   ├── Foundations.lean             # Matrix, QSqrt5/QSqrt2, Quat, Octonion & q-series infrastructure
│   │   ├── AxiomAudit.lean              # Compile-time MetaM kernel axiom auditor ({propext, choice, Quot})
│   │   ├── Module01..Module22_*.lean    # 22 machine-checked theorem modules (1,314 verified theorems)
│   │   └── Certificates/Cert*.lean      # 7 deterministic exact integer certificates (incl. Chevalley 240)
│   └── scripts/gen_certificates.py      # Deterministic exact integer certificate generator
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
│   ├── e8_millennium_discrete_theorems.py           # Module 11: Hardy Z(t) 20 zeros, K_64 Betti/Navier-Stokes, Cayley 4-form, BSD E32/E37, SU(2) Wilson, Collatz/3-SAT
│   ├── e8_mathematical_physics_foundations.py       # Module 12: E8->SM branching & anomalies, IVM Regge/Gauss-Bonnet, Tsirelson/Berry/LQG, Koide/Dirac/min-cut
│   └── generate_figures.py              # Publication-grade 300-DPI figure generator (10 figures)
├── paper/
│   ├── e8_master_executive_guide_and_falsification_scorecard.{pdf,md} # v26 Master Executive Guide & 12-Test Falsification Scorecard
│   ├── e8_248_particle_mass_ledger.{pdf,md}       # Audited 11-page v24 248-state E8 particle mass ledger (PDG 2026 / NuFIT 6.0)
│   ├── Complete 248-State Individual E8 Particle Mass Catalog v3final.pdf # v25 state-by-state 248-particle catalog
│   ├── e8_pillar2_v2_modular_forms.{pdf,md}       # v26 Pillar 2 v2.0 Finite Modular Forms & Yukawa Prefactors
│   ├── e8_astrophysics_cosmology_ledger.{pdf,md}  # v26 Pillar 3 Astrophysics & Cosmology Audited Ledger (Complete v20)
│   ├── e8_pillar4_engineering_biophysics_testbeds.{pdf,md} # v26 Pillar 4 Benchtop Testbeds, Speculative Tech & E8-PEL
│   ├── e8_pillar5_discrete_millennium_models.{pdf,md}      # v26 Pillar 5 Discrete Lattice Models of Open Math Problems
│   ├── e8_pillar6_280_periodic_table.{pdf,md}     # v26 Pillar 6 280-Element Extended Periodic Table & E8/IVM Shells
│   ├── e8_quantum_gravity_continuum_synthesis.{pdf,md}     # v26 QG Supplement I: Unimodular D4/E8 Continuum Quantum Regge Synthesis
│   ├── e8_nonperturbative_qg_and_lambda_derivation.{pdf,md} # v26 QG Supplement II: Non-Perturbative 4D Path Integral & Lambda_eff
│   ├── e8_collatz_ve_attractor_model.{pdf,md}     # v27 Collatz Conjecture & Vector Equilibrium Attractor Model
│   ├── e8_epstein_zeta_spectral_model.{pdf,md}    # v27 E8 Epstein Zeta Function & IVM Critical-Strip Spectral Model
│   ├── e8_goldbach_chiral_resolution.{pdf,md}     # v27 Goldbach Conjecture Chiral Resolution Model in IVM64
│   ├── e8_hodge_k3_cohomology_model.{pdf,md}      # v27 Hodge Conjecture & E8/K3 Lattice Cohomology Model
│   ├── e8_navier_stokes_ivm_regularization.{pdf,md} # v27 Discrete Navier-Stokes Regularization & Smoothness Model
│   ├── e8_p_vs_np_ivm_complexity_model.{pdf,md}   # v27 P vs NP Physical Complexity & E8/IVM CVP Model
│   ├── e8_twin_prime_ivm_model.{pdf,md}           # v27 Twin Prime Conjecture & E8/IVM Hexagonal Doublet Model
│   ├── e8_yang_mills_mass_gap_model.{pdf,md}      # v27 Yang-Mills Existence & Mass Gap Model in E8 x IVM
│   ├── e8math.pdf                                 # Consolidated 51-page v23 formal monograph PDF, 1:1 aligned with Lean 4 v4.37.1
│   ├── e8math.md                                  # Markdown / Obsidian source of the v23 formal monograph
│   ├── e8_ivm_7_5_arxiv_manuscript_v20_synced.tex # v20-synced arXiv LaTeX source (33 formal theorems, 37 pages)
│   ├── E8 IVM 7.5 ArXiv Manuscript v20 Synced.pdf # Compiled v20-synced manuscript PDF (37 pages)
│   ├── E8_IVM_7_5_ArXiv_v20.md                    # Markdown edition of the 33-theorem v20 manuscript
│   ├── the_e8_lattice_singularity_v21_poincare_conjecture_and_e8_obstruction.md # v21 Addendum: Poincaré Conjecture, E8 obstruction & 4D smoothness
│   ├── E8_IVM_7_5_ArXiv_Preprint.tex              # Illustrated 33-theorem LaTeX source
│   └── E8_IVM_7_5_ArXiv_Preprint.pdf              # Compiled 38-page PDF with 10 embedded high-res figures
├── blueprints/
│   ├── experimental_verification_blueprint_e8_two_component_dark_sector.md             # MADMAX 91.05 GHz axion + CTAO 19.603 TeV relic blueprint (MD)
│   ├── experimental_verification_blueprint_the_376_6_uev_e8_phason_axion_at_91_05_ghz.tex # Experimental verification blueprint (LaTeX)
│   └── Experimental Verification Blueprint The 376.6 ueV E8 Phason Axion at 91.05 GHz.pdf # Compiled 5-page experimental verification PDF
├── tests/
│   └── test_verification_suite.py       # Strict unittest suite (12 test modules covering all 32 theorems)
├── results/
│   ├── verification_report.json         # Full machine-readable verification audit report
│   ├── laplacian_64tet_spectrum.csv     # Exact 63 eigenvalues of Delta_64
│   ├── stroboscopic_48_step.csv         # 48-step coupled E8 <-> IVM trajectory log
│   ├── sha256_manifest.txt              # SHA-256 verification hashes of all artifacts
│   └── fig1..fig10_*.png                # Ten 300-DPI verification plots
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

- Dr. Csonka György Zbigniew (2026). *The E8 Lattice Singularity: Discrete Geometry, Cut-and-Project Field Theory, and Formal Verification* (`v28`). Zenodo. https://doi.org/10.5281/zenodo.25647122 (Concept DOI: `10.5281/zenodo.22111500`)
