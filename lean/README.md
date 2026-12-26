# Lean 4 + Mathlib4 Machine Verification Suite (`E8IVM`)

Formal machine-checked proofs in **Lean 4 (`v4.37.1`) + Mathlib4 (`v4.37.1`)** covering the complete mathematical theorem core of *The $E_8$ Lattice Singularity* — encompassing:
- All **12 Python verification modules** (`src/*.py`) and all **33 formal `\begin{theorem}` statements** in `paper/E8_IVM_7_5_ArXiv_Preprint.tex` (`Module01`–`Module12`),
- The **v21 4D smoothness & Poincaré homology sphere obstructions** in `paper/the_e8_lattice_singularity_v21_poincare_conjecture_and_e8_obstruction.md` (`Module13`), and
- Every remaining machine-provable mathematical and mathematical-physics theorem across the full treatise (`Parts I–IX`, `Extensions I.A–XII.A`, `Appendices A–H`, `Discoveries D1–D126`) and both experimental verification blueprints (`blueprints/*.md`, `blueprints/*.tex`) (`Module14`–`Module22`).

## Strict Kernel Trust Policy

Every theorem in the `E8IVM.*` namespace is verified directly by the Lean 4 kernel with:

- **Zero unfinished proofs** (`sorryAx` forbidden),
- **Zero compiler-trusted reductions** (`Lean.ofReduceBool` / `Lean.trustCompiler` forbidden),
- **Zero custom postulates** (no `axiom` declarations anywhere in `E8IVM.*`),
- **Standard Lean kernel axioms only**: `{propext, Classical.choice, Quot.sound}`.

This invariant is enforced automatically at compile time by [`E8IVM/AxiomAudit.lean`](E8IVM/AxiomAudit.lean), which inspects every theorem constant in `E8IVM.*` via `Lean.collectAxioms` and fails the build on any violation.

## Epistemic Boundary (What Is — and Is Not — Proved)

This Lean suite maintains a strict separation between formal mathematics and empirical physics / open problems:

1. **Empirical Measurements Are Not Mathematical Proofs:** Comparisons of closed-form geometric ratios against CODATA 2022, PDG 2024, Planck 2018, Gaia DR3, or NuFIT measurements (`is_mathematical_proof = false` in `src/e8_mathematical_physics_foundations.py`) are empirical phenomenology, not formal mathematical proofs, and are never asserted as theorems here.
2. **Open Conjectures & Foundational Problems Remain Open:**
   - **Clay Millennium Prize Problems & Classical Open Number-Theory Conjectures:** `Module11` and `Module20` prove genuine discrete, algebraic, analytic, modular-wheel, and finite-range theorems (Berry–Keating symmetry, exact $H^*(\mathcal{K}_{64};\mathbb{Z})$, discrete Navier–Stokes dissipation, $\operatorname{Spin}(7)$ Cayley calibration, $E_{32}/E_{37}$ curves, universal $\mathrm{SU}(2)$ Wilson plaquette invariance, Collatz $1 \le n \le 1000$, Twin Prime mod-6/mod-30 wheel + 35 pairs $<1000$, Goldbach $4 \le 2n \le 2000$, Lawvere/Gödel diagonalization). **None of these claims a resolution of the open Clay Millennium Problems, global Collatz, global Twin Primes, or global Goldbach.**
   - **The Treatise's Three Explicitly Flagged Open Foundational Problems:** Dynamical selection of the final cosmological integration constant $\Lambda_{\text{eff}}/M_P^2 = 2.848 \times 10^{-122}$ (Weinberg's no-go theorem), an operator proof locking the $E_8$ VOA ground state to the Koide lepton phase $\varphi = 2/9\text{ rad}$, and constructing the non-perturbative 4D quantum Regge path-integral measure remain explicitly open.

## Quickstart & Reproduction

```bash
cd lean
lake exe cache get          # Downloads precompiled Mathlib4 v4.37.1 .olean cache
lake build                  # Compiles all 22 modules + exact certificates
lake build E8IVM.AxiomAudit # Runs compile-time MetaM kernel axiom audit over E8IVM.*
lake exe e8_ivm_audit       # Prints 22-module verification summary

# Verify all 17 standalone zero-Mathlib pure-core Lean 4 (v4.37.1) modules (302 theorems):
lean E8ParticleSpectrum.lean
lean E8ModularForms.lean
lean E8Astrophysics.lean
lean E8Engineering.lean
lean E8MillenniumDiscrete.lean
lean E8PeriodicTable280.lean
lean E8QuantumGravity.lean
lean E8NonPerturbativeQG.lean
lean E8MasterScorecard.lean
lean E8CollatzAttractor.lean
lean E8EpsteinZetaSpectral.lean
lean E8GoldbachChiral.lean
lean E8HodgeCohomology.lean
lean E8NavierStokesIVM.lean
lean E8PvsNPComplexity.lean
lean E8TwinPrimeIVM.lean
lean E8YangMillsMassGap.lean
```

## Complete 22-Module Architecture

| Lean Module | Scope / Reference | Key Machine-Verified Results |
| :--- | :--- | :--- |
| [`E8IVM/Foundations.lean`](E8IVM/Foundations.lean) | Core infrastructure | Dense/sparse integer matrix soundness, lower-triangular congruence `det`/pos-def, `QSqrt5`, `QSqrt2`, `Quat`, `Octonion`, companion `charpoly`, truncated integer $q$-series |
| [`E8IVM/Module01_E8RootSystem.lean`](E8IVM/Module01_E8RootSystem.lean) | Preprint Thm 1 (`e8_root_system.py`) | 240 roots ($112 + 128$), universal Weyl reflection closure, kissing number 56 (6,720 edges), $C_{E_8}$ even/unimodular/pos-def, Coxeter order 30 ($\Phi_{30}(w)=0$), $N(4)=2160$, $\tau(1\dots 6)$ |
| [`E8IVM/Module02_H4CutAndProject.lean`](E8IVM/Module02_H4CutAndProject.lean) | Preprint Thm 8 (`e8_h4_cut_and_project.py`) | Involutory $S$ ($S^2=5I_8, \det=625$), orthogonal projectors $P_\parallel, P_\perp$, $R_1^2+R_2^2=2$, acceptance window separation, dual 600-cells ($V=120, E=720, F=1200$) |
| [`E8IVM/Module03_F4And75Rotation.lean`](E8IVM/Module03_F4And75Rotation.lean) | Preprint Thm 13 (`f4_7_5_rotation.py`) | $E_8 \to F_4$ folding ($48 = 24+24$), $\det C_{F_4} = 1$, $w_{F_4}$ order 12, $\mathbb{Q}(\sqrt{2})$ duality $T_{\mathrm{dual}}$ & half-Coxeter $h_{1/2}$ order 24, $\operatorname{Spin}(2)$ $7.5^\circ$ double cover order 48 |
| [`E8IVM/Module04_IVMLaplacian.lean`](E8IVM/Module04_IVMLaplacian.lean) | Preprint Thm 14 (`ivm_laplacian.py`) | $D_4 \to A_3$ VE slice ($24 \to 12$), 13-node $\Delta_{\mathrm{VE}}$ `charpoly` & breathing mode $\lambda=13$, $\mathrm{IVM}_{64}$ ($V=63, E=240, K_4=64, \mathrm{Oct}=14$), 48-element $O_h$ isospectrality |
| [`E8IVM/Module05_GoldenPiCliffordBRST.lean`](E8IVM/Module05_GoldenPiCliffordBRST.lean) | Preprint Thms 2, 3, 11, 24 | Modular S-duality ($\tilde{q}_\phi < 10^{-35}$), $\pi_\phi = 4/\sqrt{\phi}$ ($\pi_\phi \ne \pi$), $16\times 16$ $\mathrm{Cl}_{8,0}$ & $\operatorname{Spin}(8)$ triality on 240 roots, nilpotent BRST $Q^2=0$, $A_3 = D_3$ |
| [`E8IVM/Module06_FanoG2AndIcosians.lean`](E8IVM/Module06_FanoG2AndIcosians.lean) | Preprint Thms 10, 12 | Universal 21-variable $G_2$ calibration norm identity, Fano $\mathrm{PG}(2,2)$ ($|\mathrm{GL}_3(\mathbb{F}_2)|=168$), binary icosian group $I_{120}$ (14,400 products), weighted-trace $\mathbb{I} \cong E_8$ |
| [`E8IVM/Module07_VOARamanujanModular.lean`](E8IVM/Module07_VOARamanujanModular.lean) | Preprint Thms 4, 5 | $E_8$ VOA character $\mathrm{ch}_{V_{E_8}} = j^{1/3}$, $E_2$ cancellation, $\mathrm{SL}(2,\mathbb{Z})$ $T$-triality, Ramanujan ODEs & $1/R - R = 2\phi$, $E_4^3 - E_{12} = \frac{432000}{691}\Delta$, partition congruences mod 5, 7, 11 |
| [`E8IVM/Module08_JitterbugTwistorCVP.lean`](E8IVM/Module08_JitterbugTwistorCVP.lean) | Preprint Thms 16, 17, 22, 23 | 3D Jitterbug rigid edges & IVT volumetric peak, Golden-Pi icosahedral lock, $[1,1,1]$ projection (49 sites), $Q_6$, Rodrigues $\mathrm{SO}(3)$, twistor Plücker quadric, **universal Conway–Sloane $\rho(E_8) = 1$** |
| [`E8IVM/Module09_GoldenInflationHammingEpstein.lean`](E8IVM/Module09_GoldenInflationHammingEpstein.lean) | Preprint Thms 6, 7, 9, 15 | Unimodular $T_\Phi$, 600-cell hypervolumes, **exact $240\times 240$ Gosset spectrum**, **exact $63\times 63$ $L_{64}$ 8-factor `charpoly`**, **49-digit Kirchhoff $\tau(\mathcal{G}_{64})$**, Hamming $[8,4,4]_2 \to E_8$, Broué–Enguehard |
| [`E8IVM/Module10_SublatticesLeechMoonshine.lean`](E8IVM/Module10_SublatticesLeechMoonshine.lean) | Preprint Thms 18–21 | Sublattices $E_7/E_6/D_5/A_4/D_4^2$, Milnor 16D, **universal 8-var Green–Schwarz**, Zamolodchikov, **24D rootless Leech lattice $\Lambda_{24}$ ($\forall x\ne 0, x^T G x \ge 4$)**, Taxicab 1729, mock theta $1 \le f_N(q) < 4/3$ |
| [`E8IVM/Module11_MillenniumDiscreteFoundations.lean`](E8IVM/Module11_MillenniumDiscreteFoundations.lean) | Preprint Thms 25–28 | Berry–Keating symmetry, **exact $H^*(\mathcal{K}_{64};\mathbb{Z}) \cong (\mathbb{Z},0,\mathbb{Z}^{14},0)$**, discrete Navier–Stokes, $\star_8^2 = I_{70}$ & $\operatorname{Spin}(7)$ Cayley 4-form, $E_{32}/E_{37}$, $\mathrm{SU}(2)$ Wilson plaquette, Collatz $1..1000$, 3-SAT $\le_p$ Subset-Sum |
| [`E8IVM/Module12_MathPhysicsAndHawking.lean`](E8IVM/Module12_MathPhysicsAndHawking.lean) | Preprint Thms 29–33 | $E_8 \to \mathrm{SM}$ anomalies & $\sin^2\theta_W = 3/8$, Regge flatness, Cayley–Menger, Gauss–Bonnet $4\pi$, Tsirelson CHSH SOS ($2\sqrt{2}$), Berry $-\pi$, Koide $Q \equiv 2/3$, Max-Flow/Min-Cut, Hawking Smarr & Page invariance |
| [`E8IVM/Module13_V21PoincareObstruction.lean`](E8IVM/Module13_V21PoincareObstruction.lean) | v21 Smoothness Addendum | Rokhlin $16 \nmid 8$, Donaldson non-diagonalizability ($E_8, E_8\oplus E_8$), 22D K3 intersection lattice ($\det=-1, \sigma=-16$), perfect $[I_{120},I_{120}] = I_{120}$, Kervaire–Milnor $|\Theta_7|=28$ |
| [`E8IVM/Module14_E8LieAlgebraChevalley.lean`](E8IVM/Module14_E8LieAlgebraChevalley.lean) | Part I §1.3 & App. C | **Full 248-dimensional $\mathfrak{e}_8$ Chevalley `LieRing` & `LieAlgebra R` over ANY `CommRing R`** (Frenkel–Kac–Segal 2-cocycle $\varepsilon$, algebraic Weyl-reflection root addition, exact Killing form $\kappa = 60 C_{E_8}$, Magic Square, 3 real forms, $248\otimes 248$) |
| [`E8IVM/Module15_ChiralityYukawaAndQuantumFoundations.lean`](E8IVM/Module15_ChiralityYukawaAndQuantumFoundations.lean) | Part I §1.2–1.3 | Origin chirality no-go vs. shifted $\mathbf{w}_0$, 16-root $\mathrm{SO}(10)$ anomalies & Witten parity on explicit $E_8$ roots, $D_4$ spherical 5-design & 6th-order light-cone factorization, OS positivity, compact BZ UV bound, Regge bounce, unimodular BF, triple-Gaussian Yukawa, Lindblad & $T_c$ peak, Channel A vs. B, Born $L_2$ vs. $L_1$, **universal bipartite CPTP Kraus No-Signaling**, **Peres–Mermin Kochen–Specker** |
| [`E8IVM/Module16_PageCurveChrononsAndHiddenForces.lean`](E8IVM/Module16_PageCurveChrononsAndHiddenForces.lean) | Parts II–III & App. C.3 | Horizon facet calibration ($\ell_{\text{IVM}} = \sqrt{16\ln\phi/\sqrt{3}}\,\ell_P$), unitary Fibonacci Page curve, $18.55\times 7.5 = 139.125\text{ kHz}$ & Monster order $|\mathbb{M}|$, Fano Octonions (Degen 8-square, alternativity & all 3 Moufang laws), Appendix C.3 order-3 $\operatorname{Spin}(8)$ Triality $T$ on 240 roots ($12$ $\mathfrak{g}_2^2$ fixed roots, $64\to 64\to 64$ cycle), $\mathcal{C}\ell(3,1)$, **universal $\mathrm{SU}(3)_{\text{fam}}$ $T_8$ $U(2)_q$ GIM/FCNC suppression** |
| [`E8IVM/Module17_Lisi248AtlasAndMassOperators.lean`](E8IVM/Module17_Lisi248AtlasAndMassOperators.lean) | Part IV §4.1–4.3 & App. E | Lisi $226+22=248$ atlas & **exact 240-root charge-trace sum rules** ($\operatorname{Tr}(YQ_X) = +16-16=0$, $\operatorname{Tr}(QQ_X)=+8-8=0$, $\operatorname{Tr}(Q^2,Y^2,Q_X^2)=(80,200,300)$), Weinberg $\frac{3}{8}\cdot\frac{16}{27}=\frac{2}{9}$, modular S-duality $f_a^2=M_P M_{\text{mod}}$, Coleman–Weinberg stationary shift, $3\times 3$ Hermitian $\operatorname{Spin}(8)$ triality circulant lepton operator ($Q = 2/3$), **universal $3\times 3$ unitary CKM/PMNS & closed-form Jarlskog invariant**, **Type-I Seesaw $D_R$ cancellation** |
| [`E8IVM/Module18_AxionLeptogenesisInflationAndBlueprints.lean`](E8IVM/Module18_AxionLeptogenesisInflationAndBlueprints.lean) | Part I §1.1, Part IV §4.2 & Blueprints | $\mathbb{Z}_{48}$ axion Strong CP & PQ quality ($<10^{-100}$), Davidson–Ibarra failure at $244.57\text{ TeV}$ vs. Pilaftsis–Underwood Breit–Wigner saturation $1/2$, **universal Sommerfeld $S(z) > \max(1, z)$**, $93.6\%/6.4\%$ DM budget, MADMAX $91.05\text{ GHz}$ & CTAO $19.6\text{ TeV}$ blueprint laws, **hyperbolic Kähler Poincaré-disk canonical normalization (`HasDerivAt`)**, $M_{\text{pole}} \equiv f_a$, CMB odd/even baryon-loading asymmetry |
| [`E8IVM/Module19_CosmicOvoidEinastoAndAstrophysics.lean`](E8IVM/Module19_CosmicOvoidEinastoAndAstrophysics.lean) | Parts V–VI | 7-Belt ovoid $147c$, $\sigma_O = 49/45$, cosmic energy census $= 1$, $155{,}520 / 311{,}040$ cycles, **compact Einasto log-slope `HasDerivAt`** ($-2$ at $r_{-2}$, $<-3$ outer cutoff) vs. outer Keplerian slope $-1/2$, DESI thawing quadrant ($w_0 > -1, w_a < 0$), GZK cross-scale bridge |
| [`E8IVM/Module20_RamanujanMockThetaAndLogicFoundations.lean`](E8IVM/Module20_RamanujanMockThetaAndLogicFoundations.lean) | Part VII §7.1–7.2 | **Rogers–Ramanujan 1st & 2nd identities** & **Watson–Ramanujan 5th-order mock theta identity** $\chi_0(q) + \phi_0(-q) \equiv 2 F_0(q) \pmod{q^{26}}$, Hardy–Ramanujan $8\sqrt{5} = 8(2\phi-1)$, $\Gamma(7)/2\cdot 432 = 155{,}520$, Heegner $163$ (40 Euler primes), **Ramanujan 1914 $1/\pi$ 7-digit bound**, **universal Twin Prime mod-6/mod-30 wheel** + 35 pairs $<1000$, **certified Goldbach $[4, 2000]$**, **Lawvere diagonal fixed-point & Gödel–Tarski stepped meta-frame consistency** |
| [`E8IVM/Module21_BiophysicsWeylVocabularyAndTesla369.lean`](E8IVM/Module21_BiophysicsWeylVocabularyAndTesla369.lean) | Part VIII & Part IX §9.1 | $|W(E_6)|=51{,}840$, $|W(E_7)|=2{,}903{,}040$, $|W(E_8)|=696{,}729{,}600$, $51{,}840{,}000$, universal Cassini identity & microtubule seam, 64-codon hypercube bijection, $\phi^{34}$, Tesla $3\text{–}6\text{–}9$ in $\mathbb{Z}/9\mathbb{Z}$, **universal inductive Pisano minimal period $\pi(9) = 24$**, bifilar cancellation, Casimir $\pi_\phi^2/240 = 1/(15\phi)$ (`D111`) |
| [`E8IVM/Module22_PropulsionMetricSlipAndMasterLedger.lean`](E8IVM/Module22_PropulsionMetricSlipAndMasterLedger.lean) | Part IX §9.2 & App. A, D.5, G | All 5 Appendix D.5 Golden-Pi closure identities ($160, 14{,}400=|W(H_4)|, 864, 37.5, 150$) & `D125` ($6\Delta\theta_\phi\sqrt{\phi}=1$), `D31–D35/D84` propulsion/Lorentz/metric-slip/Lyapunov, $\text{Y}_9\text{Mg}_{34}\text{Zn}_{57}$ ($e/a=2.09$), all 4 proofs of $D_{\text{jump}}=147$, **`D126` universal Galois Bridge invariant** ($\Delta R_{\text{pinch}}(N)\Delta w_\perp(N) = \ell_{\text{Galois}}^2$), $|\Phi(E_7)|=126$ closure, Appendix A certified constant bounds |

## Exact Certificates (`E8IVM/Certificates/`)

All exact integer certificates are deterministically generated and verified inside the Lean 4 kernel with zero floating-point arithmetic:

- `CertIcosianHamming.lean` — $C_{E_8}$, $C_{E_8}^{-1}$, icosian HNF Gram, Hamming Construction A Gram + lower-triangular congruences.
- `CertLeech24.lean` — Turyn $T, \bar{T}$, 32-column generator, 24D HNF $H_{\Lambda_{24}}$, span matrix $M_{\mathrm{span}}$, $G_{\Lambda_{24}}$, $G_{\Lambda_{24}}^{-1}$, lower-triangular congruence.
- `CertIVMSpectra.lean` — Sorted 63 vertices, $\Delta_{\mathrm{VE}}$ companion similarity, 12D Kirchhoff congruence, $L_{64}$, and 3 integer max-flow/min-cut witnesses.
- `CertL64Charpoly.lean` — Exact $63\times 63$ integer companion similarity $(B_{64}, Q_{64}, R_{64}, s_{64})$ for the 8-factor characteristic polynomial.
- `CertL64Kirchhoff.lean` — Exact $62\times 62$ lower-triangular congruence certifying the 49-digit Kirchhoff tree count $\tau(\mathcal{G}_{64})$.
- `CertSimplicialHodge.lean` — Sparse $\{-1,0,+1\}$ coboundaries $d_0, d_1, d_2$ and integral chain-homotopy operators ($D_1=D_2=D_3=1$) certifying $H^*(\mathcal{K}_{64};\mathbb{Z}) \cong (\mathbb{Z},0,\mathbb{Z}^{14},0)$.
- `CertE8Chevalley240.lean` — All 240 $E_8$ roots in the simple-root $\mathbb{Z}^8$ basis, negation involution, $8\times 8$ simple-to-doubled basis matrix $M_S$ ($M_S^T M_S = 4 C_{E_8}$), and 240-root bijection `perm240_arr`.

## Standalone Zero-Dependency Core Lean 4 Suite (17 Modules — 302 Theorems)

Alongside the 22-module Mathlib4 suite (`E8IVM.*`, 1,314 theorems), seventeen standalone **zero-Mathlib pure core Lean 4 (`v4.37.1`)** modules accompany the v24–v28 Six-Pillar, Quantum-Gravity, Discrete Millennium & Number-Theory, and Unified `v21` Treatise archive in [`../paper/`](../paper/) and on [Zenodo v28 (`10.5281/zenodo.25647122`)](https://doi.org/10.5281/zenodo.25647122) (Concept DOI `10.5281/zenodo.22111500`; **1,616 total kernel-checked theorems**: `1,314` Mathlib4 `E8IVM` + `302` standalone pure-core). Every module compiles in seconds with `lean <file>.lean` and audits **100% of its theorems (`302 / 302`)** via `#print axioms` using strictly standard axioms `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero `native_decide`, zero custom axioms):

| Standalone Module | Theorems | Companion PDF Ledger | Verified Scope |
| :--- | :---: | :--- | :--- |
| [`E8ParticleSpectrum.lean`](E8ParticleSpectrum.lean) | 55 | [`e8_248_particle_mass_ledger.pdf`](../paper/e8_248_particle_mass_ledger.pdf) | Pillar 2 v1.0: 240 $E_8$ roots, $SU(3)_F \times E_6$ 248-state closure, 10 $E_6$ anomalies, Koide $m_\tau$, modular Yukawas, $Z'_\psi$, 2-loop beta symmetry, CKM/PMNS, leptogenesis, LZ 248 keV kinematics, $\Phi_{30}(W)=0$, $\text{IVM}_{64}$ $\operatorname{Tr}(D^2)=3008$ |
| [`E8ModularForms.lean`](E8ModularForms.lean) | 18 | [`e8_pillar2_v2_modular_forms.pdf`](../paper/e8_pillar2_v2_modular_forms.pdf) | Pillar 2 v2.0: exact $SL(2,\mathbb{Z})$ $S,T$ matrix algebra, $\Gamma'_3 \cong T'$ (24), $\Gamma'_4 \cong 2O$ (48, locking to $7.5^\circ$ phason), $\Gamma'_5 \cong 2I$ (120), Clebsch–Gordan closures, near-$\tau=i$ $\mathcal{O}(1)$ prefactors $c_f \in [0.61, 1.99]$ |
| [`E8Astrophysics.lean`](E8Astrophysics.lean) | 20 | [`e8_astrophysics_cosmology_ledger.pdf`](../paper/e8_astrophysics_cosmology_ledger.pdf) | Pillar 3 (Complete v20): Fixed-$\hbar$/Fixed-$h$ Hawking scaling, unitary Page curve, 1729/144-face Two-Tier Black Hole Floor, 7-Belt horn-torus dynamics, JWST Discovery 109, Gaia DR4/DR5 wide binaries, dark-sector closure, $248+2=250$ graviton |
| [`E8Engineering.lean`](E8Engineering.lean) | 14 | [`e8_pillar4_engineering_biophysics_testbeds.pdf`](../paper/e8_pillar4_engineering_biophysics_testbeds.pdf) | Pillar 4: Tier 2 cryogenic $1.58\text{ K}$ Si matter-wave interferometry brackets ($26.5\%$ dip), 48-step $7.5^\circ$ closure, nilpotent BRST $Q^2=0$, causal speed cap, chiral torsion involution (arithmetic only; Tier 3 quarantined under E8-PEL) |
| [`E8MillenniumDiscrete.lean`](E8MillenniumDiscrete.lean) | 16 | [`e8_pillar5_discrete_millennium_models.pdf`](../paper/e8_pillar5_discrete_millennium_models.pdf) | Pillar 5 (Remark 15.5): $K_{64}$ disjoint faces ($256$), f-vector/Betti Euler match ($\chi=15$), $\operatorname{Tr}(L_3)=256$, $\operatorname{Tr}(D_{\text{IVM}}^2)=3008$, Rokhlin $\sigma(E_8)=8 \not\equiv 0 \pmod{16}$, critical-line reflection, finite Collatz ($n=7, 27$) |
| [`E8PeriodicTable280.lean`](E8PeriodicTable280.lean) | 28 | [`e8_pillar6_280_periodic_table.pdf`](../paper/e8_pillar6_280_periodic_table.pdf) | Pillar 6: $248+32=280$ Master Registry ($118+162$), Pauli subshell capacities $s$–$h$, Janet–Madelung Period 1–10 capacities & Period 10 truncation ($34$ subshells), Dirac $Z=137$ in $5g$, QED diving $Z=173$ in $6g$, Bohr–Wheeler fissility thresholds |
| [`E8QuantumGravity.lean`](E8QuantumGravity.lean) | 19 | [`e8_quantum_gravity_continuum_synthesis.pdf`](../paper/e8_quantum_gravity_continuum_synthesis.pdf) | QG Supplement I: $D_4$ nearest-slice partition ($24=6+12+6$), regular 4-simplex fatness bracket, $a_1^{\text{tot}}$ antiscreening, weakly coupled $\mathbf{T}_\Phi$ UV fixed point ($\tilde{g}_* \in (0.0439, 0.0440)$), 2-loop $<0.11\%$, bounce deficit ceiling, 7-belt $\Lambda_{\text{eff}}$ prefactor |
| [`E8NonPerturbativeQG.lean`](E8NonPerturbativeQG.lean) | 15 | [`e8_nonperturbative_qg_and_lambda_derivation.pdf`](../paper/e8_nonperturbative_qg_and_lambda_derivation.pdf) | QG Supplement II: unimodular $10=9+1$ DOFs, 4D 2-planes ($6$), all-loop convergence $\epsilon_{\text{loop}}<1/900$ & shift $<0.12\%$, $1440 = 6 \times 240 = |W(H_4)|/10$, Golden-Pi Jacobian $90 \times 16 = 1440$, Hartle–Hawking $n=1$ dominance & $n \ge 1$ floor |
| [`E8MasterScorecard.lean`](E8MasterScorecard.lean) | 18 | [`e8_master_executive_guide_and_falsification_scorecard.pdf`](../paper/e8_master_executive_guide_and_falsification_scorecard.pdf) | Master Executive Guide: 6-pillar closure, `203` standalone core theorem total, $248+2=250$ graviton, $\text{IVM}_{64}$ Euler characteristic, and exact arithmetic brackets across all 12 experimental falsification scorecard tests |
| [`E8CollatzAttractor.lean`](E8CollatzAttractor.lean) | 15 | [`e8_collatz_ve_attractor_model.pdf`](../paper/e8_collatz_ve_attractor_model.pdf) | Collatz dynamics, `{4,2,1}` terminal cycle, `3n+1` parity contraction, `3 < 4` drift, flagship $E_8$/IVM trajectories, exhaustive $1 \le n \le 200$, conditional VE/BRST attractor |
| [`E8EpsteinZetaSpectral.lean`](E8EpsteinZetaSpectral.lean) | 15 | [`e8_epstein_zeta_spectral_model.pdf`](../paper/e8_epstein_zeta_spectral_model.pdf) | $\sigma_3(1..4)$, $E_8$ shell counts (`240, 2160, 6720, 17520`), critical-strip shift reflection ($1/2 \leftrightarrow 7/2$, midpoint $2$), functional-equation zero trap, conditional BRST reflection |
| [`E8GoldbachChiral.lean`](E8GoldbachChiral.lean) | 13 | [`e8_goldbach_chiral_resolution.pdf`](../paper/e8_goldbach_chiral_resolution.pdf) | $32+32=64$ chiral split, $\kappa=7.5$ zero-remainder lock, Viazovska density bracket, chiral mirror identity, prime-pair witnesses for $\{32,64,118,240,248,280\}$, exhaustive $4 \le 2n \le 200$, conditional BRST physicality |
| [`E8HodgeCohomology.lean`](E8HodgeCohomology.lean) | 10 | [`e8_hodge_k3_cohomology_model.pdf`](../paper/e8_hodge_k3_cohomology_model.pdf) | K3 intersection lattice rank (`22`), signature (`-16`), Rokhlin divisibility (`-16 mod 16 = 0`), Hodge sum (`1+20+1=22`), Euler characteristic (`24`), chiral $(p,p)$ balance, conditional BRST algebraicity |
| [`E8NavierStokesIVM.lean`](E8NavierStokesIVM.lean) | 8 | [`e8_navier_stokes_ivm_regularization.pdf`](../paper/e8_navier_stokes_ivm_regularization.pdf) | Discrete energy monotonicity by induction ($E_n \le E_0$), compact Brillouin-zone UV enstrophy bound ($\Omega_n \le k_{\max}^2 E_0$), $\text{IVM}_{64}$ / Viazovska brackets, conditional discrete global regularity |
| [`E8PvsNPComplexity.lean`](E8PvsNPComplexity.lean) | 11 | [`e8_p_vs_np_ivm_complexity_model.pdf`](../paper/e8_p_vs_np_ivm_complexity_model.pdf) | Inductive $2^n > n$ ($\forall n \ge 1$), polynomial separation witnesses for $k \in \{2,3,4,8\}$ ($2^{44} > 44^8$), $E_8$ dimension-8 CVP invariants, conditional physical $P_{\text{phys}} \ne NP_{\text{phys}}$ separation |
| [`E8TwinPrimeIVM.lean`](E8TwinPrimeIVM.lean) | 15 | [`e8_twin_prime_ivm_model.pdf`](../paper/e8_twin_prime_ivm_model.pdf) | Universal $6k \pm 1$ midpoint theorem ($(p+1) \bmod 6 = 0$ for all twin primes $p > 3$), witnesses $(3,5)$ through $(281,283)$ including $(239,241)$ straddling $240$, conditional VE/BRST persistence |
| [`E8YangMillsMassGap.lean`](E8YangMillsMassGap.lean) | 12 | [`e8_yang_mills_mass_gap_model.pdf`](../paper/e8_yang_mills_mass_gap_model.pdf) | $\dim(E_8)=248$, $|r|_{\min}^2 = 2 > 0$, $h^\vee(E_8)/h^\vee(SU(3))=10$, 1-loop $SU(3)$ asymptotic freedom ($33 - 2N_f > 0$ for $N_f \le 16$), $D_4$ nearest-slice OS partition ($6+12+6=24$), conditional discrete mass gap $\Delta > 0$ |
