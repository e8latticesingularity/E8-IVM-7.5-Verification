# Experimental Verification Blueprint for the $E_8$ Two-Component Dark Sector

**Exact Calculations for the $376.6\ \mu\text{eV}$ Phason Axion at MADMAX ($91.05\text{ GHz}$) and the $19.603\text{ TeV}$ $E_\perp$ Relic at CTAO**  
*Derived from The $E_8$ Lattice Singularity (`v20`)*  
*December 2026*

---

## Abstract

We present a self-contained, step-by-step calculation of the laboratory and astrophysical electromagnetic signatures of the two-component cold dark matter sector predicted in *The $E_8$ Lattice Singularity* (`v20`): $6.4\%$ $\mathbb{Z}_{48}$-protected QCD phason axions and $93.6\%$ $19.603\text{ TeV}$ $E_\perp$ thermal relics. For the axion component, starting from the modular $S$-dual golden nome $\tilde{q}_\phi = \exp(-4\pi^2/\ln\phi)$, we derive $f_a = 1.5113 \times 10^{10}\text{ GeV}$, $m_a = 376.56\ \mu\text{eV}$, the W-band conversion frequency $\nu_a = 91.052\text{ GHz}$ ($\lambda_a = 3.293\text{ mm}$), the halo linewidth $\Delta\nu_a \approx 37\text{--}91\text{ kHz}$, the photon coupling $g_{a\gamma\gamma}$, and MADMAX dielectric haloscope integration times. For the dominant $19.603\text{ TeV}$ $E_\perp$ component—whose direct-detection cross sections sit $10^4\text{--}10^6\times$ below LUX-ZEPLIN bounds—we derive the Galactic Center gamma-ray annihilation flux, continuum cutoff, monochromatic $\gamma\gamma/\gamma Z$ line signature, and detection sensitivity for the Cherenkov Telescope Array Observatory (CTAO).

---

## 1. First-Principles Derivation of $f_a$ and $m_a$

In *The $E_8$ Lattice Singularity* (`v20`, Part IV, Section 4.2), the Peccei–Quinn scale is fixed without free parameters by the $S$-dual modular nome evaluated at the pure-imaginary golden point $\tau_\phi = i\frac{\ln\phi}{2\pi}$, where $\phi = \frac{1+\sqrt{5}}{2} = 1.6180339887\dots$:

$$\tilde{q}_\phi = \exp\!\left(-\frac{4\pi^2}{\ln\phi}\right) = \exp\!\left(-\frac{39.47841760}{0.4812118251}\right) = \exp(-82.03958302) = 2.34780313 \times 10^{-36}$$

Taking the fourth root (corresponding to the $4$-dimensional $E_\perp$ compactification weight) and multiplying by the Planck mass $M_P = 1.220890 \times 10^{19}\text{ GeV}$ yields the exact axion decay constant:

$$f_a = M_P\,\tilde{q}_\phi^{1/4} = \left(1.220890 \times 10^{19}\text{ GeV}\right) \times \left(1.237846 \times 10^{-9}\right) = 1.5113 \times 10^{10}\text{ GeV}$$

Using the next-to-leading-order QCD chiral perturbation theory mass relation $m_a = 5.691(51)\ \mu\text{eV} \times \left(\frac{10^{12}\text{ GeV}}{f_a}\right)$, the physical mass of the $E_8$ phason axion is:

$$m_a = 5.691\ \mu\text{eV} \times \frac{10^{12}\text{ GeV}}{1.5113 \times 10^{10}\text{ GeV}} = \mathbf{376.56 \pm 3.37\ \mu\text{eV}} \approx \mathbf{376.6\ \mu\text{eV}}$$

The $\pm 0.9\%$ theoretical uncertainty arises purely from the lattice-QCD light-quark mass ratio $z = m_u/m_d$ in the chiral prefactor, not from any free parameter in $f_a$.

---

## 2. Exact Conversion Frequency, Wavelength, and Halo Linewidth

When a non-relativistic dark-matter axion converts into a single photon inside a static magnetic field $\mathbf{B}_e$ via the Primakoff interaction $\mathcal{L}_{a\gamma\gamma} = -\frac{1}{4}g_{a\gamma\gamma}\,a\,F_{\mu\nu}\tilde{F}^{\mu\nu}$, energy conservation fixes the photon frequency to $\nu_a = \frac{m_a c^2}{h}\left(1 + \frac{v^2}{2c^2}\right)$.

### 2.1 Rest-Mass Frequency and Millimeter-Wave Band

Using the exact SI Planck constant $h = 4.135667696 \times 10^{-15}\text{ eV}\cdot\text{s}$ and $c = 2.99792458 \times 10^8\text{ m/s}$:

$$\nu_a = \frac{376.56 \times 10^{-6}\text{ eV}}{4.135667696 \times 10^{-15}\text{ eV}\cdot\text{s}} = \mathbf{91.052 \pm 0.815\text{ GHz}}$$

$$\lambda_a = \frac{c}{\nu_a} = \frac{2.99792458 \times 10^8\text{ m/s}}{9.1052 \times 10^{10}\text{ Hz}} = \mathbf{3.2925\text{ mm}}$$

This places the signal squarely in the **W-band** ($75\text{--}110\text{ GHz}$), inside the $40\text{--}400\ \mu\text{eV}$ ($10\text{--}100\text{ GHz}$) target design window of the MADMAX dielectric haloscope.

### 2.2 Galactic Halo Linewidth and Coherence Length

In the Standard Halo Model (SHM), local dark matter follows a virialized Maxwell–Boltzmann distribution with circular velocity $v_0 \approx 220\text{ km/s}$ and root-mean-square velocity $v_{\text{rms}} = \sqrt{3/2}\,v_0 \approx 270\text{ km/s}$ ($\beta_{\text{rms}} = v_{\text{rms}}/c \approx 9.01 \times 10^{-4}$). The fractional kinetic-energy spread sets the axion quality factor $Q_a \sim 10^6$:

$$\frac{\Delta E}{E} \approx \frac{1}{2}\beta_{\text{rms}}^2 \approx 4.06 \times 10^{-7} \quad \text{to} \quad 1.0 \times 10^{-6}$$

The resulting spectral linewidth and de Broglie coherence length are:

$$\Delta\nu_a \approx \nu_a \times (0.41\text{--}1.0)\times 10^{-6} = \mathbf{37.0\text{--}91.1\text{ kHz}}$$

$$\lambda_{\text{dB}} = \frac{h}{m_a v_{\text{rms}}} \approx \frac{\lambda_a}{\beta_{\text{rms}}} \approx \mathbf{3.65\text{ m}}$$

Because $\lambda_{\text{dB}} \approx 3.65\text{ m}$ is larger than the $\sim 1\text{ m}$ aperture of a dielectric haloscope booster, the axion field oscillates coherently in phase across all dielectric disks simultaneously.

---

## 3. Axion–Photon Coupling $g_{a\gamma\gamma}$ and Relic Fraction Scaling

The physical axion–photon coupling is governed by the electromagnetic-to-color anomaly ratio $E/N$:

$$g_{a\gamma\gamma} = \frac{\alpha}{2\pi f_a}\left(\frac{E}{N} - 1.92(4)\right)$$

Evaluating the universal prefactor at $\alpha^{-1} = 137.035999084$ and $f_a = 1.5113 \times 10^{10}\text{ GeV}$:

$$\frac{\alpha}{2\pi f_a} = \frac{1}{2\pi \times 137.035999 \times 1.5113 \times 10^{10}\text{ GeV}} = \mathbf{7.6847 \times 10^{-14}\text{ GeV}^{-1}}$$

For the canonical $E_8 \supset E_6 \supset SO(10) \supset SU(5)$ grand-unified embedding (DFSZ-type, $E/N = 8/3 \approx 2.6667$, $|C_{a\gamma}| = |E/N - 1.92| = 0.7467$) and the KSVZ benchmark ($E/N = 0$, $|C_{a\gamma}| = 1.92$), we obtain:

$$\left|g_{a\gamma\gamma}\right|_{\text{GUT/DFSZ}} = 7.6847 \times 10^{-14} \times 0.7467 = \mathbf{5.738 \times 10^{-14}\text{ GeV}^{-1}}$$

$$\left|g_{a\gamma\gamma}\right|_{\text{KSVZ}} = 7.6847 \times 10^{-14} \times 1.9200 = \mathbf{1.475 \times 10^{-13}\text{ GeV}^{-1}}$$

### 3.1 Critical Correction: The `v20` $6.4\%$ Sub-Component Relic Density

In `v20`, the cold dark matter budget is a two-component mixture: $93.6\%$ $19.603\text{ TeV}$ $E_\perp$ thermal relics and $f_{\text{DM},a} = 6.4\%$ ($0.064$) QCD phason axions. Since haloscope signal power scales linearly with local axion density $\rho_a = f_{\text{DM},a}\,\rho_{\text{DM,loc}}$, any exclusion or discovery curve plotted assuming $100\%$ axion dark matter ($\rho_{\text{DM,loc}} = 0.3\text{ GeV/cm}^3$) sees an *effective* coupling scaled by $\sqrt{f_{\text{DM},a}} = \sqrt{0.064} = 0.2530$:

$$\left|g_{a\gamma\gamma}^{\text{eff}}\right|_{\text{GUT/DFSZ},\,6.4\%} = 0.2530 \times 5.738 \times 10^{-14}\text{ GeV}^{-1} = \mathbf{1.452 \times 10^{-14}\text{ GeV}^{-1}}$$

$$\left|g_{a\gamma\gamma}^{\text{eff}}\right|_{\text{KSVZ},\,6.4\%} = 0.2530 \times 1.475 \times 10^{-13}\text{ GeV}^{-1} = \mathbf{3.732 \times 10^{-14}\text{ GeV}^{-1}}$$

---

## 4. MADMAX Dielectric Haloscope Signal Power and Integration Time

A dielectric haloscope (MADMAX) places $N \sim 80$ parallel high-permittivity dielectric disks (e.g., $\text{LaAlO}_3$, $\epsilon \approx 24$) of area $A \approx 1\text{ m}^2$ inside a dipole magnetic field $B_e = 9\text{ T}$. Each disk interface emits axion-induced electromagnetic waves that interfere constructively to yield a power boost factor $\beta^2(\nu)$ relative to a single magnetized mirror:

$$P_{\text{sig}} = 1.6 \times 10^{-22}\text{ W} \left(\frac{\beta^2}{5\times 10^4}\right) \left(\frac{A}{1\text{ m}^2}\right) \left(\frac{B_e}{10\text{ T}}\right)^2 \left(\frac{\rho_a}{0.3\text{ GeV/cm}^3}\right) \left|C_{a\gamma}\right|^2$$

Crucially, because $g_{a\gamma\gamma} \propto m_a$ for QCD axions, the ratio $g_{a\gamma\gamma}/m_a$ is independent of $m_a$, so $P_{\text{sig}}$ depends only on $|C_{a\gamma}|^2$, $\rho_a$, and the hardware parameters.

Evaluating $P_{\text{sig}}$ at the MADMAX design parameters ($B_e = 9\text{ T}$, $A = 1\text{ m}^2$, $\beta^2 = 5 \times 10^4$, $\rho_{\text{DM,loc}} = 0.3\text{ GeV/cm}^3$):

* **GUT/DFSZ ($E/N = 8/3$, $C_{a\gamma}^2 = 0.5575$):** $P_{\text{sig}}^{(100\%)} = 7.23 \times 10^{-23}\text{ W}$; $P_{\text{sig}}^{(6.4\%)} = \mathbf{4.62 \times 10^{-24}\text{ W}}$.
* **KSVZ ($E/N = 0$, $C_{a\gamma}^2 = 3.6864$):** $P_{\text{sig}}^{(100\%)} = 4.78 \times 10^{-22}\text{ W}$; $P_{\text{sig}}^{(6.4\%)} = \mathbf{3.06 \times 10^{-23}\text{ W}}$.

### 4.1 Dicke Radiometer Equation and Targeted Integration Time

The signal-to-noise ratio ($\text{SNR}$) for an integration time $t_{\text{int}}$ over bandwidth $\Delta\nu_a$ with system noise temperature $T_{\text{sys}}$ is given by the Dicke radiometer equation:

$$\text{SNR} = \frac{P_{\text{sig}}}{k_B T_{\text{sys}}}\sqrt{\frac{t_{\text{int}}}{\Delta\nu_a}} \implies t_{\text{int}} = \text{SNR}^2\,\Delta\nu_a\left(\frac{k_B T_{\text{sys}}}{P_{\text{sig}}}\right)^2$$

At $\nu_a = 91.052\text{ GHz}$, the standard quantum limit (SQL) noise temperature is $T_{\text{SQL}} = h\nu_a / k_B = 4.37\text{ K}$; a realistic cryogenic HEMT receiver operates at $T_{\text{sys}} = 8.0\text{ K}$ ($k_B T_{\text{sys}} = 1.1045 \times 10^{-22}\text{ J}$). Taking $\text{SNR} = 5$ and $\Delta\nu_a = 91.05\text{ kHz}$ yields the summary benchmarks below:

| Scenario | $\|g_{a\gamma\gamma}^{\text{eff}}\|$ ($\text{GeV}^{-1}$) | $P_{\text{sig}}$ ($\text{W}$) | $t_{\text{int}}$ ($T_{\text{sys}}=8\text{ K}$) | $t_{\text{int}}$ ($T_{\text{SQL}}=4.37\text{ K}$) |
| :--- | :---: | :---: | :---: | :---: |
| **KSVZ ($100\%$ DM)** | $1.475 \times 10^{-13}$ | $4.78 \times 10^{-22}$ | $1.21 \times 10^{5}\text{ s}$ ($1.4\text{ d}$) | $3.62 \times 10^{4}\text{ s}$ ($10.1\text{ hr}$) |
| **GUT/DFSZ ($100\%$ DM)** | $5.738 \times 10^{-14}$ | $7.23 \times 10^{-23}$ | $5.31 \times 10^{6}\text{ s}$ ($61.5\text{ d}$) | $1.59 \times 10^{6}\text{ s}$ ($18.4\text{ d}$) |
| **KSVZ (`v20` $6.4\%$ DM)** | $3.732 \times 10^{-14}$ | $3.06 \times 10^{-23}$ | $2.97 \times 10^{7}\text{ s}$ ($343\text{ d}$) | $8.86 \times 10^{6}\text{ s}$ ($103\text{ d}$) |
| **GUT/DFSZ (`v20` $6.4\%$ DM)** | $1.452 \times 10^{-14}$ | $4.62 \times 10^{-24}$ | $1.30 \times 10^{9}\text{ s}$ (requires $\beta^2\uparrow$) | $3.88 \times 10^{8}\text{ s}$ (requires $\beta^2\uparrow$) |

---

## 5. Falsifiability and Targeted Experimental Strategy

1. **Immediate Discovery Window ($100\%$ or KSVZ-Coupled Branch):** A targeted MADMAX booster configuration tuned to $\nu_a = 91.052 \pm 0.815\text{ GHz}$ can test the full $100\%$ GUT/DFSZ benchmark in $\sim 18\text{--}62\text{ days}$ and the `v20` $6.4\%$ KSVZ branch in $\sim 103\text{ days}$ at the quantum limit.
2. **High-Boost Narrowband Mode for the `v20` $6.4\%$ GUT/DFSZ Branch:** Because a blind broadband scan is unnecessary when the target frequency is fixed to $91.052\text{ GHz}$, increasing the dielectric booster factor by $4\times$ in narrowband mode ($\beta^2 \approx 2\times 10^5$, which increases $P_{\text{sig}}$ by $4\times$ and cuts $t_{\text{int}}$ by $16\times$) combined with single-photon counting (evading the $4.37\text{ K}$ SQL via Rydberg-atom or kinetic-inductance detectors) brings even the $6.4\%$ GUT/DFSZ sub-component within a multi-month dedicated stare.
3. **Unambiguous Smoking-Gun Signature:** A genuine $E_8$ phason axion detection must satisfy four simultaneous checks:
   * Narrow asymmetric Maxwellian line at $91.052 \pm 0.815\text{ GHz}$ with $\Delta\nu_a \sim 37\text{--}91\text{ kHz}$;
   * Strict $B_e^2$ power scaling (vanishing when $B_e = 0$);
   * Annual frequency modulation ($\sim \pm 10\text{ kHz}$) from Earth's orbital velocity around the Sun;
   * Persistence across independent dielectric disk spacings.

---

## 6. Companion Indirect-Detection Blueprint: The $19.603\text{ TeV}$ $E_\perp$ Relic at CTAO

While direct-detection experiments such as LUX-ZEPLIN (2024) are blind to the dominant $93.6\%$ dark matter component in `v20`—because its loop-suppressed spin-independent nucleon cross sections ($\sigma_{\text{SI}}^{(X^0)} = 1.33 \times 10^{-52}\text{ cm}^2$ and $\sigma_{\text{SI}}^{(H)} = 9.08 \times 10^{-51}\text{ cm}^2$) sit $4.42 \times 10^6\times$ and $6.48 \times 10^4\times$ below current bounds—the $M_\chi = 19.603\text{ TeV}$ $E_\perp$ thermal relic sits dead-center in the $1\text{--}100\text{ TeV}$ sensitivity window of the **Cherenkov Telescope Array Observatory (CTAO)**.

### 6.1 Differential Gamma-Ray Flux and Compact Einasto $J$-Factor

For self-conjugate thermal-relic dark matter of mass $M_\chi = 19.603\text{ TeV}$ comprising a fraction $f_{\text{DM},\chi} = 0.936$ of the local and Galactic Center halo, the differential gamma-ray flux from pair annihilation ($\chi\chi \to \text{SM}$) within a solid angle $\Delta\Omega$ is:

$$\frac{d\Phi_\gamma}{dE_\gamma} = \frac{f_{\text{DM},\chi}^2\,\langle\sigma v\rangle}{8\pi M_\chi^2}\,J(\Delta\Omega)\,\frac{dN_\gamma}{dE_\gamma}, \qquad J(\Delta\Omega) = \int_{\Delta\Omega} d\Omega \int_{\text{l.o.s.}} \rho_{\text{DM}}^2(r(s,\Omega))\,ds$$

Evaluating the prefactor with $f_{\text{DM},\chi}^2 = 0.936^2 = 0.8761$, $M_\chi^2 = (1.9603 \times 10^4\text{ GeV})^2 = 3.8428 \times 10^8\text{ GeV}^2$, and the canonical thermal freeze-out cross section $\langle\sigma v\rangle_{\text{th}} \approx 2.4 \times 10^{-26}\text{ cm}^3/\text{s}$:

$$\frac{f_{\text{DM},\chi}^2\,\langle\sigma v\rangle_{\text{th}}}{8\pi M_\chi^2} = \frac{0.8761 \times 2.4 \times 10^{-26}\text{ cm}^3/\text{s}}{8\pi \times 3.8428 \times 10^8\text{ GeV}^2} = \mathbf{2.177 \times 10^{-36}\text{ cm}^3\,\text{s}^{-1}\,\text{GeV}^{-2}}$$

In `v20`, the Milky Way dark matter sits in a **compact, steeply truncated Einasto halo** ($M_{\text{DM}} = 1.41 \times 10^{11}\,M_\odot$, saturating inside $r_{\text{IV}}^{\text{MW}} \approx 16\text{--}20\text{ kpc}$). Because the truncation occurs well outside the inner Galactic Center ($r \lesssim 1\text{ kpc}$), the inner-Galaxy $J$-factor within CTAO's standard Galactic Center survey region ($\Delta\Omega \sim 10^{-2}\text{ sr}$, $\alpha_E \approx 0.17$) remains at the benchmark Einasto scale:

$$J_{\text{GC}}^{\text{Einasto}} \approx \mathbf{1.0 \times 10^{22}\text{ GeV}^2\,\text{cm}^{-5}} \quad (\text{range } 3\times 10^{21}\text{--}2\times 10^{22}\text{ GeV}^2\,\text{cm}^{-5})$$

### 6.2 Continuum Cutoff and Monochromatic $19.603\text{ TeV}$ Line Signature

Multiplying the particle-physics prefactor by $J_{\text{GC}}^{\text{Einasto}}$ gives the characteristic integrated gamma-ray flux scale $\Phi_0 \approx 2.18 \times 10^{-14}\text{ cm}^{-2}\text{s}^{-1}$ per unit photon yield $N_\gamma$:

1. **Prompt Continuum Spectrum ($\chi\chi \to W^+W^-, Z^0Z^0, H^0H^0, t\bar{t}$):** Secondary hadronization and $\pi^0 \to \gamma\gamma$ decays produce a broad gamma-ray bump peaking at $E_\gamma \sim 0.05\text{--}0.10\,M_\chi \approx \mathbf{1.0\text{--}2.0\text{ TeV}}$ (yielding $N_\gamma(E_\gamma > 1\text{ TeV}) \sim 10\text{--}20$ photons per annihilation, or $\Phi_{\text{cont}}(>1\text{ TeV}) \sim \mathbf{2\text{--}4 \times 10^{-13}\text{ cm}^{-2}\text{s}^{-1}}$) followed by a sharp kinematic endpoint strictly at **$E_{\max} = 19.603\text{ TeV}$**.
2. **Monochromatic Loop-Induced Lines ($\chi\chi \to \gamma\gamma$ and $\chi\chi \to \gamma Z$):** One-loop gauge-boson exchange produces a razor-sharp spectral line at $E_\gamma = M_\chi = \mathbf{19.603\text{ TeV}}$ (and a nearly degenerate $\gamma Z$ line at $E_\gamma = M_\chi(1 - M_Z^2 / (4M_\chi^2)) = 19.603\text{ TeV}$, separated by only $0.11\text{ GeV}$, well below CTAO's $\sim 6\text{--}8\%$ energy resolution at $20\text{ TeV}$). The loop-suppressed cross section scales as $\langle\sigma v\rangle_{\gamma\gamma} \sim \frac{\alpha^2}{16\pi^2}\langle\sigma v\rangle_{\text{th}} \sim 10^{-29}\text{--}10^{-28}\text{ cm}^3/\text{s}$, giving a line flux $\Phi_{\text{line}} \sim 10^{-17}\text{--}10^{-16}\text{ cm}^{-2}\text{s}^{-1}$.

| Annihilation Channel | Spectral Feature | Predicted $\langle\sigma v\rangle$ ($\text{cm}^3/\text{s}$) | CTAO 500 hr Sensitivity |
| :--- | :--- | :---: | :---: |
| **Continuum ($W^+W^-/Z^0Z^0/t\bar{t}$)** | Peak $1\text{--}2\text{ TeV}$, cutoff $19.60\text{ TeV}$ | $2.4 \times 10^{-26}$ | $\sim 1.5\text{--}3.0 \times 10^{-26}$ (Testable) |
| **Monochromatic ($\gamma\gamma / \gamma Z$)** | Narrow line at $19.603\text{ TeV}$ | $10^{-29}\text{--}10^{-28}$ | $\sim 10^{-28}$ (Borderline / Enhanced) |

### 6.3 Joint Two-Component Discovery Criterion

Together, MADMAX and CTAO provide a clean, orthogonal falsification test of the `v20` dark sector: detecting a narrow $91.052\text{ GHz}$ W-band line in MADMAX alongside a $1\text{--}2\text{ TeV}$ Galactic Center gamma-ray continuum cutting off sharply at $19.603\text{ TeV}$ in CTAO—with null results in LUX-ZEPLIN—would simultaneously confirm both halves of the $E_8$ dark matter budget.