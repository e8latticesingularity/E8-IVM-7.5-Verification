#!/usr/bin/env python3
"""
Master Reproducible Verification Runner for E8-IVM-7.5-Verification.

Executes all twelve independent symbolic & numerical verification modules (32 formal theorems):
  1. E8 Root System, Unimodularity, Coxeter Spectrum, and Modular Invariants
  2. Exact Algebraic E8 -> H4 (+) H4 Orthogonal Cut-and-Project Decomposition
  3. Exact E8 -> F4 Folding, F4 Half-Coxeter 15 deg / Spin(2) 7.5 deg (pi/24)
     Quantization, and 48-Step Coupled E8 <-> IVM Benchmark
  4. D4 -> A3 Vector Equilibrium Slice, 64-Tetrahedron IVM Complex, Exact
     Symbolic/Numerical Discrete Laplacians, and 48-Step Isospectrality Proof
  5. Modular S-Duality at the Golden Nome, Golden-Pi Packing, Cl_{8,0}/Spin(8)
     Triality, and BRST/A3=D3 Algebra
  6. Octonionic G2 Calibration 3-Form, Fano Spectral & 4+3 Selection Theorems,
     and Binary Icosian Group I_120 / Isometric Ring Isomorphism I ~= E8
  7. E8 VOA Character j^(1/3), Ramanujan ODEs, Self-Dual tau=i & Golden-Pi
     Modular Perturbation, Rogers-Ramanujan R(e^-2pi), and Congruences
  8. Exact 3D Jitterbug Kinematics & Icosahedral Phase-Lock, [1,1,1] A2
     Projection, IVM 4th-Order Dispersion/CFL, Rodrigues Inversion, Twistor/MERA,
     and Conway-Sloane O(1) E8 CVP Quantizer
  9. Golden Inflation Automorphism T_Phi & 600-Cell Hypervolumes, Gosset 240
     & Exact Z[x] L_64 Charpoly/Kirchhoff Trees, Hamming [8,4,4] Construction A
     & Jacobi Theta Triple Identity, and E8 Epstein Zeta & Viazovska Kernels
 10. Exceptional Sublattices (E7, E6, D5, A4) & Milnor 16D Tori, 8-Variable
     Green-Schwarz & Zamolodchikov E8 Spectrum, Explicit 24D Turyn Leech
     Lattice Lambda_24, and Heegner 163 / Ramanujan 1/pi / Mock Theta f(q)
 11. Discrete, Analytic & Arithmetic Theorems Underlying Millennium Sections
     (Riemann xi/Mellin/20 Zeros, K_64 Hodge & Discrete Navier-Stokes, 8D
     Cayley 4-Form & Proven BSD E_32/E_37, SU(2) Wilson Gap & Collatz/3-SAT)
 12. Mathematical-Physics Foundations (E8->E6xSU(3)->SO(10)->SM Branching &
     Anomaly Cancellation, IVM Regge & Gauss-Bonnet, Tsirelson/Berry/LQG,
     and Koide 45 deg / Dirac Z<=137 / G_64 Min-Cut + Empirical Audit)

Exports deterministic archival artifacts in results/:
  - verification_report.json
  - laplacian_64tet_spectrum.csv
  - stroboscopic_48_step.csv
  - sha256_manifest.txt
  - (with --figures) publication-grade PNG verification figures
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import platform
import sys
from pathlib import Path

import numpy as np
import scipy
import sympy as sp

from src.e8_h4_cut_and_project import verify_e8_h4_cut_and_project
from src.e8_mathematical_physics_foundations import (
    verify_mathematical_physics_foundations,
)
from src.e8_millennium_discrete_theorems import verify_millennium_discrete_theorems
from src.e8_root_system import verify_e8_root_system
from src.e8_spectral_inflation_and_codes import verify_e8_spectral_inflation_and_codes
from src.e8_sublattices_zamolodchikov_and_moonshine import (
    verify_e8_sublattices_zamolodchikov_and_moonshine,
)
from src.extended_manuscript_proofs import verify_extended_manuscript_proofs
from src.f4_7_5_rotation import verify_f4_and_7_5_rotation
from src.fano_g2_and_icosian import verify_fano_g2_and_icosian
from src.ivm_laplacian import verify_ivm_laplacian
from src.jitterbug_ivm_and_geometry import verify_jitterbug_ivm_and_geometry
from src.voa_ramanujan_and_modular import verify_voa_ramanujan_and_modular


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_all(generate_figs: bool = False) -> dict:
    root_dir = Path(__file__).resolve().parent
    results_dir = root_dir / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    m1 = verify_e8_root_system()
    m2 = verify_e8_h4_cut_and_project()
    m3 = verify_f4_and_7_5_rotation()
    m4 = verify_ivm_laplacian()
    m5 = verify_extended_manuscript_proofs()
    m6 = verify_fano_g2_and_icosian()
    m7 = verify_voa_ramanujan_and_modular()
    m8 = verify_jitterbug_ivm_and_geometry()
    m9 = verify_e8_spectral_inflation_and_codes()
    m10 = verify_e8_sublattices_zamolodchikov_and_moonshine()
    m11 = verify_millennium_discrete_theorems()
    m12 = verify_mathematical_physics_foundations()

    all_passed = all(m["passed"] for m in (m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12))

    # Separate large per-step trajectory into CSV and keep report crisp
    traj = m3.pop("stroboscopic_48_step_trajectory")
    spec64 = m4["ivm_64_tetrahedron"]["spectrum"]

    csv_traj = results_dir / "stroboscopic_48_step.csv"
    with csv_traj.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(traj[0].keys()))
        writer.writeheader()
        writer.writerows(traj)

    csv_spec = results_dir / "laplacian_64tet_spectrum.csv"
    with csv_spec.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["mode_index", "eigenvalue"])
        for idx, val in enumerate(spec64, start=1):
            writer.writerow([idx, f"{val:.10f}"])

    generated_figs: list[str] = []
    if generate_figs:
        from src.generate_figures import generate_all_figures

        for fig_path in generate_all_figures(results_dir):
            generated_figs.append(fig_path.name)

    report = {
        "schema_version": "1.3.0",
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "sympy": sp.__version__,
        },
        "all_modules_passed": all_passed,
        "modules": {
            "1_e8_root_system": m1,
            "2_e8_h4_cut_and_project": m2,
            "3_f4_7_5_rotation": m3,
            "4_ivm_laplacian": m4,
            "5_extended_manuscript_proofs": m5,
            "6_fano_g2_and_icosian": m6,
            "7_voa_ramanujan_and_modular": m7,
            "8_jitterbug_ivm_and_geometry": m8,
            "9_e8_spectral_inflation_and_codes": m9,
            "10_e8_sublattices_zamolodchikov_and_moonshine": m10,
            "11_e8_millennium_discrete_theorems": m11,
            "12_e8_mathematical_physics_foundations": m12,
        },
        "artifacts": {
            "trajectory_csv": csv_traj.name,
            "spectrum_csv": csv_spec.name,
            "figures": generated_figs,
        },
    }

    report_path = results_dir / "verification_report.json"
    report_path.write_text(json.dumps(report, indent=2, sort_keys=False) + "\n", encoding="utf-8")

    # Write deterministic SHA-256 manifest for archival reproducibility
    manifest_files = sorted(
        p for p in results_dir.iterdir() if p.is_file() and p.name != "sha256_manifest.txt"
    )
    manifest_lines = [f"{_sha256_file(p)}  {p.name}" for p in manifest_files]
    (results_dir / "sha256_manifest.txt").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

    # Print clean arXiv-style verification table
    print("=" * 78)
    print(" E8-IVM-7.5-VERIFICATION : SYMBOLIC & NUMERICAL AUDIT SUMMARY")
    print("=" * 78)
    rows = [
        (
            "1. E8 Root System & Modular",
            m1["passed"],
            f"240 roots, det(C)=1, h=30, N(4)=2160, eta(T)=exp(2i*pi/24)",
        ),
        (
            "2. E8 -> H4 (+) H4 Cut-Project",
            m2["passed"],
            f"S^2=5I exact, ||Q^TQ-I||={m2['so8_orthonormality_error']:.1e}, 4x600-cells, W=120",
        ),
        (
            "3. E8->F4 & 7.5 deg (pi/24)",
            m3["passed"],
            f"48 F4 roots, h_1/2 ord=24 (15 deg), Spin(2) ord=48 (7.5 deg)",
        ),
        (
            "4. IVM Discrete Laplacians",
            m4["passed"],
            f"VE exact charpoly, 64-tet V=63/E=240/T=64, Oh=48, drift={m4['isospectrality_48_steps_7_5_deg']['max_eigenvalue_drift']:.1e}",
        ),
        (
            "5. S-Duality, Cl80, Triality",
            m5["passed"],
            f"S-dual err={m5['modular_s_duality_golden_nome']['ch_VOA_rel_error']:.1e}, Cl80 exact, T^3=I, BRST (24,1)",
        ),
        (
            "6. Fano G2 & Icosian I~=E8",
            m6["passed"],
            f"21-var G2 exact, |det(MF)|=24, |Aut|=168, I_120 closed, det(G_HNF)=1",
        ),
        (
            "7. VOA j^(1/3) & Ramanujan",
            m7["passed"],
            f"ch_V^3=j, ch(i)=12, E2 cancels, R(e^-2pi) err={m7['ramanujan_odes_and_identities']['rogers_ramanujan_50digit']['R_vs_sqrt_phi_plus_2_minus_phi_err']:.1e}",
        ),
        (
            "8. Jitterbug, IVM CFL & CVP",
            m8["passed"],
            f"hull err={m8['jitterbug_kinematics']['max_convex_hull_volume_error']:.1e}, 49 A2 sites, lam_max=8/l^2, CVP 0/1000 err",
        ),
        (
            "9. T_Phi, P_64, H8 & Viazovska",
            m9["passed"],
            f"T_Phi bij, P_64 Z[x] exact, tau(G64) exact, H8 det=1, Viazovska err={m9['epstein_zeta_and_viazovska']['viazovska_phi0_S_transform_rel_err']:.1e}",
        ),
        (
            "10. E7/E6, GS/Zamo, Leech, 163",
            m10["passed"],
            f"8-var GS exact, Zamo err={m10['green_schwarz_and_zamolodchikov']['zamolodchikov_E8_spectrum']['max_coxeter_ring_ratio_vs_zamo_err']:.1e}, Leech det=1, 1/pi err={m10['heegner_ramanujan_and_mock_theta']['ramanujan_1914_inv_pi_8term_err']:.1e}",
        ),
        (
            "11. Discrete Millennium Thms",
            m11["passed"],
            f"20 zeros IVT, K64 b2=14, BSD E32 err={m11['hodge_cayley_proven_bsd']['e32_bsd_rel_err']:.1e}, SU(2) gap>0",
        ),
        (
            "12. Math-Phys & E8->SM Audit",
            m12["passed"],
            f"E8->SM 16 anom=0 (sin2W=3/8), Regge=0/GB=4pi, CHSH=2sqrt2, Z<=137",
        ),
    ]
    for name, ok, detail in rows:
        status = "PASS" if ok else "FAIL"
        print(f" [{status}] {name:<32s} | {detail}")
    print("-" * 78)
    print(f" Overall Status : {'ALL CHECKS PASSED' if all_passed else 'FAILURE DETECTED'}")
    print(f" Report Written : {report_path}")
    print("=" * 78)

    return report


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run full symbolic and numerical E8-IVM 7.5-degree & Laplacian verification."
    )
    parser.add_argument(
        "--figures",
        action="store_true",
        help="Also generate 300-DPI publication figures in results/.",
    )
    args = parser.parse_args()
    report = run_all(generate_figs=args.figures)
    return 0 if report["all_modules_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
