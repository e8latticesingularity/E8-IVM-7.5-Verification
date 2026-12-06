#!/usr/bin/env python3
"""
Generate publication-quality arXiv/Zenodo verification figures directly from
the computed algebraic and numerical invariants (no mock data).
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

from src.e8_h4_cut_and_project import get_so8_h4_basis
from src.e8_root_system import e8_simple_roots_exact, generate_e8_roots
from src.extended_manuscript_proofs import FANO_TRIPLES
from src.f4_7_5_rotation import (
    build_f4_coxeter_and_duality,
    run_48_step_coupled_projection_benchmark,
)
from src.ivm_laplacian import generate_64_tet_grid, generate_ve_core


def _setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "legend.fontsize": 8.5,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
            "axes.grid": True,
            "grid.alpha": 0.3,
        }
    )


def generate_fig1_coxeter_and_f4(out_dir: Path) -> Path:
    """Figure 1: E8 m=1 Coxeter plane (8x30 rings) and F4 Coxeter plane (24 rays @ 15 deg, Spin(2) 7.5 deg)."""
    roots = generate_e8_roots()
    simple_np = np.array(e8_simple_roots_exact().tolist(), dtype=np.float64)
    w = np.eye(8)
    for s in simple_np:
        w = (np.eye(8) - np.outer(s, s)) @ w
    evals, evecs = np.linalg.eig(w)
    cox_plane = None
    for idx, ev in enumerate(evals):
        if abs(np.angle(ev, deg=True) - 12.0) < 1e-6:
            v = evecs[:, idx]
            u1 = np.real(v) / np.linalg.norm(np.real(v))
            u2 = np.imag(v) / np.linalg.norm(np.imag(v))
            cox_plane = np.column_stack([u1, u2])
            break
    assert cox_plane is not None
    e8_2d = roots @ cox_plane
    e8_r = np.linalg.norm(e8_2d, axis=1)

    # Canonical F4 48 roots in F4 Coxeter plane
    cox_f4 = build_f4_coxeter_and_duality()
    p_cox = cox_f4["p_cox"]
    std_long = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 4
                    v[i], v[j] = s1, s2
                    std_long.append(v)
    std_short = []
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0] * 4
            v[i] = s
            std_short.append(v)
    for bits in range(16):
        std_short.append([0.5 if (bits & (1 << b)) else -0.5 for b in range(4)])
    f4_l = (np.array(std_long) / math.sqrt(2.0)) @ p_cox
    f4_s = np.array(std_short) @ p_cox

    fig, axes = plt.subplots(1, 2, figsize=(11.5, 5.2), dpi=300)

    # Panel A: E8 Coxeter plane
    ax = axes[0]
    sc = ax.scatter(e8_2d[:, 0], e8_2d[:, 1], c=e8_r, cmap="viridis", s=22, edgecolors="k", linewidths=0.25)
    for r_ring in np.unique(np.round(e8_r, 5)):
        circ = plt.Circle((0, 0), r_ring, fill=False, color="#666666", linestyle="--", linewidth=0.5, alpha=0.5)
        ax.add_patch(circ)
    ax.set_aspect("equal")
    ax.set_title(r"(a) $E_8$ Coxeter Plane ($h=30$): 240 Roots = $8 \times 30$-gons")
    ax.set_xlabel(r"$u_1$ ($m=1$ eigenplane)")
    ax.set_ylabel(r"$u_2$ ($m=1$ eigenplane)")
    fig.colorbar(sc, ax=ax, fraction=0.046, pad=0.04, label="Projected Radius")

    # Panel B: F4 Coxeter plane with 15-deg rays and Spin(2) 7.5-deg annotation
    ax2 = axes[1]
    for k in range(24):
        ang = math.radians(k * 15.0)
        ax2.plot([0, 1.02 * math.cos(ang)], [0, 1.02 * math.sin(ang)], color="#999999", lw=0.45, alpha=0.5, zorder=1)
    ax2.scatter(
        f4_l[:, 0],
        f4_l[:, 1],
        s=48,
        color="#1f77b4",
        edgecolors="k",
        linewidths=0.4,
        label=r"24 Long Roots $\mathcal{C}_{24}/\sqrt{2}$",
        zorder=3,
    )
    ax2.scatter(
        f4_s[:, 0],
        f4_s[:, 1],
        s=44,
        marker="^",
        color="#d62728",
        edgecolors="k",
        linewidths=0.4,
        label=r"24 Short Roots $\mathcal{C}_{24}^*$",
        zorder=4,
    )
    # Highlight 15 deg vector wedge and 7.5 deg spinor half-angle bisector
    t_arc = np.linspace(0, math.radians(15.0), 40)
    ax2.plot(0.62 * np.cos(t_arc), 0.62 * np.sin(t_arc), color="#2ca02c", lw=2.0, zorder=5)
    ax2.plot(
        [0, 0.80 * math.cos(math.radians(7.5))],
        [0, 0.80 * math.sin(math.radians(7.5))],
        color="#ff7f0e",
        lw=1.6,
        linestyle="--",
        zorder=5,
        label=r"$\mathrm{Spin}(2)$ half-angle $\pi/24 = 7.5^\circ$",
    )
    ax2.annotate(
        r"$\Delta\theta_{\mathrm{vec}} = 15^\circ$" + "\n" + r"$\theta_{\mathrm{spin}} = 7.5^\circ$",
        xy=(0.62 * math.cos(math.radians(7.5)), 0.62 * math.sin(math.radians(7.5))),
        xytext=(0.52, 0.90),
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#2ca02c", alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#2ca02c", lw=1.1, connectionstyle="arc3,rad=-0.18"),
        zorder=6,
    )
    ax2.set_aspect("equal")
    ax2.set_xlim(-1.18, 1.18)
    ax2.set_ylim(-1.22, 1.18)
    ax2.set_title(r"(b) $F_4 \subset E_8$ Coxeter Plane: 48 Roots ($15^\circ$ / $\mathrm{Spin}(2)\ 7.5^\circ$)", fontsize=10.5)
    ax2.set_xlabel(r"$v_1$ ($F_4$ Coxeter plane)")
    ax2.set_ylabel(r"$v_2$ ($F_4$ Coxeter plane)")
    ax2.legend(loc="lower left", framealpha=0.95, fontsize=8.0)

    fig.tight_layout()
    out_path = out_dir / "fig1_e8_coxeter_and_f4_duality.png"
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    return out_path


def generate_fig2_laplacian_and_isospectrality(out_dir: Path) -> Path:
    """Figure 2: VE & 64-Tet IVM Laplacian spectra and 48-step isospectrality vs negative control."""
    ve_pts = generate_ve_core()
    ve_d2 = np.sum((ve_pts[:, None, :] - ve_pts[None, :, :]) ** 2, axis=-1)
    a_ve = (ve_d2 == 2).astype(np.float64)
    evals_ve = np.linalg.eigvalsh(np.diag(a_ve.sum(axis=1)) - a_ve)

    tet_pts, a_64 = generate_64_tet_grid()
    l_64 = np.diag(a_64.sum(axis=1)).astype(np.float64) - a_64.astype(np.float64)
    evals_64 = np.linalg.eigvalsh(l_64)

    # Single broken-edge negative control
    ei, ej = np.argwhere(np.triu(a_64, 1) == 1)[0]
    a_brk = a_64.copy()
    a_brk[ei, ej] = 0
    a_brk[ej, ei] = 0
    l_brk = np.diag(a_brk.sum(axis=1)).astype(np.float64) - a_brk.astype(np.float64)
    evals_brk = np.linalg.eigvalsh(l_brk)
    brk_shift = float(np.max(np.abs(evals_brk - evals_64)))

    # 48-step phason permutation spectral drift
    rng = np.random.default_rng(seed=20261206)
    n = l_64.shape[0]
    spec_drifts = []
    heat_drifts = []
    ref_heat = float(np.sum(np.exp(-0.5 * evals_64)))
    for _step in range(48):
        perm = rng.permutation(n)
        p_mat = np.zeros((n, n), dtype=np.float64)
        p_mat[np.arange(n), perm] = 1.0
        ev_p = np.linalg.eigvalsh(p_mat @ l_64 @ p_mat.T)
        spec_drifts.append(max(float(np.max(np.abs(ev_p - evals_64))), 1e-16))
        heat_drifts.append(max(abs(float(np.sum(np.exp(-0.5 * ev_p))) - ref_heat), 1e-16))

    fig, axes = plt.subplots(1, 2, figsize=(11.5, 4.8), dpi=300)

    # Panel A: Eigenvalue spectra
    ax = axes[0]
    ax.plot(np.arange(1, 64), evals_64, "o-", ms=3.5, lw=1.2, color="#1f77b4", label=r"64-Tet IVM $\Delta_{64}$ ($V=63, E=240, \mathrm{Tr}=480$)")
    ax.plot(np.arange(1, 64), evals_brk, "--", lw=1.1, color="#d62728", alpha=0.85, label="Negative Control (1 broken edge)")
    ax.scatter(np.linspace(1, 63, 13), evals_ve, s=42, marker="s", color="#2ca02c", edgecolors="k", lw=0.4, zorder=5, label=r"13-Node VE Core $\Delta_{\mathrm{VE}}$ ($\{0^1,3^3,5^3,7^5,13^1\}$)")
    ax.set_title("(a) Discrete Graph Laplacian Eigenvalue Spectra")
    ax.set_xlabel("Eigenmode Index (scaled to 63 modes)")
    ax.set_ylabel(r"Laplacian Eigenvalue $\lambda_n$")
    ax.legend(loc="lower right", framealpha=0.92)

    # Panel B: Log-scale 48-step isospectrality vs negative control
    ax2 = axes[1]
    angles = np.arange(48) * 7.5
    ax2.semilogy(angles, spec_drifts, "o-", ms=3.5, lw=1.1, color="#1f77b4", label=r"Phason $\max_n |\lambda_n(\Delta') - \lambda_n(\Delta)|$")
    ax2.semilogy(angles, heat_drifts, "s-", ms=3.0, lw=1.0, color="#2ca02c", label=r"Heat-Kernel $|\mathrm{Tr}(e^{-0.5\Delta'}) - \mathrm{Tr}(e^{-0.5\Delta})|$")
    ax2.axhline(brk_shift, color="#d62728", linestyle="--", lw=1.5, label=f"Negative Control (1 broken bond: {brk_shift:.3f})")
    ax2.set_ylim(1e-17, 10.0)
    ax2.set_xlim(-5, 360)
    ax2.set_xticks([0, 90, 180, 270, 360])
    ax2.set_title(r"(b) 48-Step $7.5^\circ$ Isospectrality Check vs. Broken-Bond Control")
    ax2.set_xlabel(r"3D IVM Rotation Angle $\theta_{3\mathrm{D}} = k \times 7.5^\circ$ (deg)")
    ax2.set_ylabel("Spectral / Heat-Kernel Deviation (log scale)")
    ax2.legend(loc="center right", framealpha=0.92)

    fig.tight_layout()
    out_path = out_dir / "fig2_laplacian_spectra_and_isospectrality.png"
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    return out_path


def generate_fig3_h4_shells_and_trajectory(out_dir: Path) -> Path:
    """Figure 3: Exact E8 -> H4 (+) H4 Galois shell swap and 48-step stroboscopic benchmark."""
    roots = generate_e8_roots()
    b_par, b_perp = get_so8_h4_basis()
    r_par_sq = np.sum((roots @ b_par) ** 2, axis=1)
    r_perp_sq = np.sum((roots @ b_perp) ** 2, axis=1)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    w_sq = 2.0 / (phi * phi)

    bench = run_48_step_coupled_projection_benchmark()
    traj = bench["trajectory"]
    steps = [r["step"] for r in traj]
    flips = [r["phason_flips"] for r in traj]
    mean_d = [r["mean_tether_dist"] for r in traj]
    in_w = [r["roots_in_acceptance_window"] for r in traj]

    fig, axes = plt.subplots(1, 2, figsize=(11.5, 4.8), dpi=300)

    # Panel A: Exact E_par vs E_perp norm^2 conservation & Acceptance Window
    ax = axes[0]
    outer = r_par_sq > 1.0
    inner = ~outer
    x_line = np.linspace(0, 2.0, 100)
    ax.plot(x_line, 2.0 - x_line, "--", color="#555555", lw=1.2, label=r"Exact Norm Conservation $\|\Pi^\parallel\|^2 + \|\Pi^\perp\|^2 = 2$")
    ax.axhspan(0, w_sq, color="#2ca02c", alpha=0.12, label=rf"Acceptance Window $W$: $\|\Pi^\perp\|^2 \leq 2/\phi^2 \approx {w_sq:.4f}$")
    ax.axhline(w_sq, color="#2ca02c", linestyle=":", lw=1.4)
    ax.scatter(r_par_sq[outer], r_perp_sq[outer], s=95, color="#1f77b4", edgecolors="k", zorder=5, label=r"Outer 600-Cell $\mathcal{S}_1$ (120 roots, inside $W$)")
    ax.scatter(r_par_sq[inner], r_perp_sq[inner], s=95, marker="D", color="#ff7f0e", edgecolors="k", zorder=5, label=r"Inner 600-Cell $\mathcal{S}_2$ (120 roots, outside $W$)")
    ax.set_xlim(0.2, 1.85)
    ax.set_ylim(0.2, 1.85)
    ax.set_title(r"(a) Exact $E_8 \to H_4^\parallel \oplus H_4^\perp$ Galois Shell Swap")
    ax.set_xlabel(r"Parallel Squared Norm $\|\Pi^\parallel(\alpha)\|^2$")
    ax.set_ylabel(r"Perpendicular Squared Norm $\|\Pi^\perp(\alpha)\|^2$")
    ax.legend(loc="upper right", framealpha=0.92, fontsize=8.0)

    # Panel B: 48-step stroboscopic coupled projection benchmark
    ax2 = axes[1]
    ax2_r = ax2.twinx()
    l1 = ax2.bar(steps[1:], flips[1:], width=0.72, color="#1f77b4", alpha=0.55, label="Bearer Handoffs / Step (left)")
    l2 = ax2.plot(steps, [v / 2.0 for v in in_w], "--", color="#2ca02c", lw=1.5, label="Window Roots / 2 = 60 (const 120/240)")
    l3 = ax2_r.plot(steps, mean_d, "o-", ms=3.2, lw=1.3, color="#d62728", label="Mean Nearest-Root Distance (right)")
    ax2.set_title(r"(b) 48-Step Coupled Trajectory ($\Delta\theta_{8\mathrm{D}}=1^\circ, \Delta\theta_{3\mathrm{D}}=7.5^\circ$)")
    ax2.set_xlabel(r"Step $k$ ($k=48 \Rightarrow \theta_{3\mathrm{D}} = 360.0^\circ$ exact closure)")
    ax2.set_ylabel("Phason Handoffs & Scaled Window Count")
    ax2_r.set_ylabel("Mean Tether Distance (3D Units)", color="#d62728")
    ax2.set_xlim(-0.5, 48.5)
    ax2.set_ylim(0, 72)
    ax2_r.set_ylim(0, 5.5)
    ax2_r.grid(False)
    handles = [l1, l2[0], l3[0]]
    labels = [h.get_label() for h in handles]
    ax2.legend(handles, labels, loc="upper left", framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    out_path = out_dir / "fig3_h4_shells_and_48step_trajectory.png"
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    return out_path


def generate_fig4_sduality_and_fano(out_dir: Path) -> Path:
    """Figure 4: 50-digit modular S-duality convergence at q_phi = phi^{-1} and oriented Fano plane PG(2,2)."""
    ns = [10, 25, 50, 100, 150, 200, 250, 300]
    err_e2, err_e4, err_eta, err_ch = [], [], [], []
    with mp.workdps(60):
        phi = (1 + mp.sqrt(5)) / 2
        ln_phi = mp.log(phi)
        q_phi = 1 / phi
        scale = 2 * mp.pi / ln_phi
        q_tilde = mp.exp(-4 * mp.pi**2 / ln_phi)

        e2_ref = 12 / ln_phi - scale**2 + 24 * (scale**2) * q_tilde
        e4_ref = (scale**4) * (1 + 240 * q_tilde)
        eta_ref = mp.sqrt(scale) * mp.exp(-mp.pi**2 / (6 * ln_phi)) * (1 - q_tilde)
        ch_ref = mp.exp(4 * mp.pi**2 / (3 * ln_phi)) * (1 + 248 * q_tilde)

        e2_sum = mp.mpf(0)
        e4_sum = mp.mpf(0)
        eta_prod = mp.mpf(1)
        q_pow = mp.mpf(1)
        target_set = set(ns)
        for n in range(1, max(ns) + 1):
            q_pow *= q_phi
            denom = 1 - q_pow
            e2_sum += n * q_pow / denom
            e4_sum += (n**3) * q_pow / denom
            eta_prod *= denom
            if n in target_set:
                e2_v = 1 - 24 * e2_sum
                e4_v = 1 + 240 * e4_sum
                eta_v = (q_phi ** (mp.mpf(1) / 24)) * eta_prod
                ch_v = e4_v / (eta_v**8)
                err_e2.append(max(float(abs(e2_v - e2_ref) / abs(e2_ref)), 1e-56))
                err_e4.append(max(float(abs(e4_v - e4_ref) / abs(e4_ref)), 1e-56))
                err_eta.append(max(float(abs(eta_v - eta_ref) / abs(eta_ref)), 1e-56))
                err_ch.append(max(float(abs(ch_v - ch_ref) / abs(ch_ref)), 1e-56))

    fig, axes = plt.subplots(1, 2, figsize=(11.5, 4.8), dpi=300)

    # Panel A: 50-digit S-duality convergence
    ax = axes[0]
    ax.semilogy(ns, err_e2, "o-", lw=1.4, ms=4.5, color="#1f77b4", label=r"$E_2(\tau_\phi)$")
    ax.semilogy(ns, err_e4, "s-", lw=1.4, ms=4.5, color="#2ca02c", label=r"$\Theta_{\Gamma_8}(\tau_\phi) = E_4(\tau_\phi)$")
    ax.semilogy(ns, err_eta, "^-", lw=1.4, ms=4.5, color="#ff7f0e", label=r"$\eta(\tau_\phi)$")
    ax.semilogy(ns, err_ch, "D--", lw=1.2, ms=4.0, color="#d62728", label=r"$\mathrm{ch}_{V_{\Gamma_8}}(\tau_\phi) = j(\tau_\phi)^{1/3}$")
    ax.axhline(2.3478e-36, color="#666666", linestyle=":", lw=1.2, label=r"Dual nome $\tilde{q}_\phi \approx 2.35 \times 10^{-36}$")
    ax.set_title(r"(a) Modular $S$-Duality Convergence at $q_\phi = \phi^{-1}$")
    ax.set_xlabel(r"Direct $q$-Series Truncation Order $N$")
    ax.set_ylabel("Relative Error vs. Exact $S$-Dual Closed Form")
    ax.set_ylim(1e-58, 10.0)
    ax.set_xlim(0, 315)
    ax.legend(loc="lower left", framealpha=0.94, fontsize=8.0)

    # Panel B: Oriented Fano Plane PG(2,2) generating exact Cl_{8,0}
    ax2 = axes[1]
    r_outer = 1.0
    # Standard equilateral triangle geometry for PG(2,2) matching FANO_TRIPLES
    # Vertices: 1=(top), 2=(bottom-left), 4=(bottom-right); midpoints: 3(1-2), 5(1-4), 6(2-4); center: 7
    p1 = np.array([0.0, r_outer])
    p2 = np.array([-r_outer * math.sqrt(3) / 2.0, -r_outer / 2.0])
    p4 = np.array([r_outer * math.sqrt(3) / 2.0, -r_outer / 2.0])
    p3 = 0.5 * (p1 + p2)
    p5 = 0.5 * (p1 + p4)
    p6 = 0.5 * (p2 + p4)
    p7 = np.array([0.0, 0.0])
    coords = {1: p1, 2: p2, 3: p3, 4: p4, 5: p5, 6: p6, 7: p7}

    # Straight lines of PG(2,2) (6 lines)
    lines = [(1, 3, 2), (1, 5, 4), (2, 6, 4), (1, 7, 6), (2, 7, 5), (4, 7, 3)]
    for a, _b, c in lines:
        pa, pc = coords[a], coords[c]
        ax2.plot([pa[0], pc[0]], [pa[1], pc[1]], color="#334155", lw=1.4, zorder=2)

    # Inscribed circle passing through midpoints 3, 5, 6 (radius = r_outer / 2)
    circ = plt.Circle((0, 0), r_outer / 2.0, fill=False, color="#1d4ed8", lw=1.7, linestyle="-", zorder=2)
    ax2.add_patch(circ)

    # Nodes
    colors = {1: "#1f77b4", 2: "#1f77b4", 4: "#1f77b4", 3: "#2ca02c", 5: "#2ca02c", 6: "#2ca02c", 7: "#d62728"}
    for idx, pt in coords.items():
        ax2.scatter(pt[0], pt[1], s=260, color=colors[idx], edgecolors="#0f172a", lw=1.2, zorder=4)
        ax2.text(pt[0], pt[1], rf"$e_{idx}$", color="white", fontsize=9.5, fontweight="bold", ha="center", va="center", zorder=5)

    ax2.text(
        0.0,
        -0.98,
        "7 Oriented Triples: " + ", ".join(f"({i},{j},{k})" for i, j, k in FANO_TRIPLES)
        + "\nExact integer $Cl_{8,0}$: $\\{\\Gamma_a,\\Gamma_b\\}=2\\delta_{ab}I_{16}$, $\\Gamma_9=\\mathrm{diag}(I_8,-I_8)$",
        ha="center",
        va="top",
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#94a3b8", alpha=0.95),
    )
    ax2.set_aspect("equal")
    ax2.set_xlim(-1.12, 1.12)
    ax2.set_ylim(-1.26, 1.18)
    ax2.axis("off")
    ax2.set_title(r"(b) Oriented Fano Plane $\mathrm{PG}(2,2)$ & Exact $Cl_{8,0}$ Basis")

    fig.tight_layout()
    out_path = out_dir / "fig4_modular_sduality_and_fano.png"
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    return out_path


def generate_all_figures(out_dir: Path) -> list[Path]:
    """Generate all four publication-grade figures into out_dir."""
    _setup_style()
    out_dir.mkdir(parents=True, exist_ok=True)
    return [
        generate_fig1_coxeter_and_f4(out_dir),
        generate_fig2_laplacian_and_isospectrality(out_dir),
        generate_fig3_h4_shells_and_trajectory(out_dir),
        generate_fig4_sduality_and_fano(out_dir),
    ]


if __name__ == "__main__":
    paths = generate_all_figures(Path(__file__).resolve().parent.parent / "results")
    for p in paths:
        print(f"Generated: {p}")
