#!/usr/bin/env python3
"""
Master Reproducible Verification Runner for E8-IVM-7.5-Verification.

Executes all four independent symbolic & numerical verification modules:
  1. E8 Root System, Unimodularity, Coxeter Spectrum, and Modular Invariants
  2. Exact Algebraic E8 -> H4 (+) H4 Orthogonal Cut-and-Project Decomposition
  3. Exact E8 -> F4 Folding, F4 Half-Coxeter 15 deg / Spin(2) 7.5 deg (pi/24)
     Quantization, and 48-Step Coupled E8 <-> IVM Benchmark
  4. D4 -> A3 Vector Equilibrium Slice, 64-Tetrahedron IVM Complex, Exact
     Symbolic/Numerical Discrete Laplacians, and 48-Step Isospectrality Proof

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
from src.e8_root_system import verify_e8_root_system
from src.extended_manuscript_proofs import verify_extended_manuscript_proofs
from src.f4_7_5_rotation import verify_f4_and_7_5_rotation
from src.ivm_laplacian import verify_ivm_laplacian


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

    all_passed = all(m["passed"] for m in (m1, m2, m3, m4, m5))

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
        "schema_version": "1.0.0",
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
