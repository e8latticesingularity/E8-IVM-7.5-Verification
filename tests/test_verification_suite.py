#!/usr/bin/env python3
"""
Strict unittest suite for E8-IVM-7.5-Verification.
Run via: python3 -m unittest discover -s tests -v
"""

from __future__ import annotations

import unittest

from src.e8_h4_cut_and_project import verify_e8_h4_cut_and_project
from src.e8_root_system import verify_e8_root_system
from src.extended_manuscript_proofs import verify_extended_manuscript_proofs
from src.f4_7_5_rotation import verify_f4_and_7_5_rotation
from src.ivm_laplacian import verify_ivm_laplacian


class TestE8IVMVerificationSuite(unittest.TestCase):
    def test_module1_e8_root_system_and_modular(self) -> None:
        r = verify_e8_root_system()
        self.assertTrue(r["passed"])
        self.assertEqual(r["root_count"], 240)
        self.assertEqual(r["cartan_det_exact"], 1)
        self.assertEqual(r["kissing_number"], 56)
        self.assertEqual(r["root_graph_edges"], 6720)
        self.assertTrue(r["weyl_reflection_closed"])
        self.assertTrue(r["eight_concentric_30gons"])
        self.assertEqual(r["theta_series_shells"]["N(4)_enumerated"], 2160)
        self.assertEqual(r["ramanujan_tau"][2], -24)
        self.assertAlmostEqual(r["dedekind_eta_T_phase"]["angle_deg"], 15.0, places=10)
        self.assertAlmostEqual(r["dedekind_eta_T_phase"]["spinor_half_angle_deg"], 7.5, places=10)

    def test_module2_e8_h4_cut_and_project(self) -> None:
        r = verify_e8_h4_cut_and_project()
        self.assertTrue(r["passed"])
        sym = r["symbolic_S_checks"]
        self.assertTrue(sym["S_sq_equals_5I"])
        self.assertTrue(sym["P_par_P_perp_zero"])
        self.assertTrue(sym["R1_sq_exact_Q_sqrt5"])
        self.assertTrue(sym["R2_sq_exact_Q_sqrt5"])
        self.assertEqual(sym["exact_alphaT_S_alpha_values"], [-2, 2])
        self.assertEqual(sym["exact_shell_counts"], [120, 120])
        self.assertLess(r["so8_orthonormality_error"], 1e-14)
        self.assertLess(r["max_norm_conservation_error"], 1e-14)
        self.assertTrue(r["galois_shell_swap_exact"])
        self.assertTrue(r["acceptance_window"]["matches_outer_600_cell_exact"])
        for sh in r["six_hundred_cells"].values():
            self.assertEqual(sh["vertices"], 120)
            self.assertEqual(sh["edges"], 720)
            self.assertEqual(sh["triangles"], 1200)
            self.assertTrue(sh["uniform_degree_12"])

    def test_module3_f4_folding_and_7_5_quantization(self) -> None:
        r = verify_f4_and_7_5_rotation()
        self.assertTrue(r["passed"])
        fold = r["e8_to_f4_folding"]
        self.assertEqual(fold["total_roots"], 48)
        self.assertEqual(fold["long_roots_c24"], 24)
        self.assertEqual(fold["short_roots_c24_dual"], 24)
        self.assertTrue(fold["weyl_reflection_closed"])
        self.assertLess(fold["crystallographic_integrality_error"], 1e-14)

        cox = r["f4_coxeter_and_duality_quantization"]
        self.assertTrue(cox["T_dual_swaps_c24_and_dual"])
        self.assertTrue(cox["h_half_preserves_48_unit_roots"])
        self.assertLess(cox["h_half_order_24_error"], 1e-13)
        self.assertAlmostEqual(abs(cox["h_half_coxeter_plane_angle_deg"]), 15.0, places=10)
        self.assertEqual(cox["coxeter_plane_unique_rays"], 24)

        spin = r["spin2_double_cover_7_5_deg_exact"]
        self.assertEqual(spin["theta_spin_deg"], 7.5)
        self.assertEqual(spin["spin_order"], 48)
        self.assertTrue(spin["h_tilde_pow_24_equals_minus_I"])
        self.assertTrue(spin["h_tilde_pow_48_equals_plus_I"])
        self.assertTrue(spin["adjoint_double_cover_exact"])

        bench = r["stroboscopic_48_step_benchmark"]
        self.assertLess(bench["ivm_360_closure_error"], 1e-14)
        self.assertTrue(bench["acceptance_window_constant_120_roots"])

    def test_module4_ivm_laplacian_and_isospectrality(self) -> None:
        r = verify_ivm_laplacian()
        self.assertTrue(r["passed"])
        self.assertTrue(r["d4_to_a3_slice"]["verified"])

        ve = r["ve_core_13"]
        self.assertTrue(ve["symbolic_charpoly_exact_match"])
        self.assertTrue(ve["a1g_breathing_eigenvalue_13_exact"])
        self.assertEqual(ve["trace"], 72)
        self.assertLess(ve["max_spectral_error_vs_exact"], 1e-13)
        self.assertTrue(ve["oh_48_automorphism_exact"])

        ivm = r["ivm_64_tetrahedron"]
        self.assertEqual(ivm["vertices"], 63)
        self.assertEqual(ivm["edges"], 240)
        self.assertEqual(ivm["regular_k4_tetrahedra"], 64)
        self.assertEqual(ivm["complete_interior_octahedra"], 14)
        self.assertEqual(ivm["trace"], 480)
        self.assertEqual(ivm["zero_modes"], 1)
        self.assertTrue(ivm["oh_48_automorphism_exact"])

        iso = r["isospectrality_48_steps_7_5_deg"]
        self.assertTrue(iso["all_48_adjacency_exact"])
        self.assertLess(iso["max_edge_length_distortion"], 1e-13)
        self.assertLess(iso["max_eigenvalue_drift"], 1e-13)
        self.assertLess(iso["max_heat_kernel_trace_drift"], 1e-11)

        neg = r["negative_control_single_broken_edge"]
        self.assertTrue(neg["break_detected"])
        self.assertEqual(neg["trace_delta"], -2)
        self.assertGreater(neg["max_eigenvalue_shift"], 0.1)

    def test_module5_extended_manuscript_proofs(self) -> None:
        r = verify_extended_manuscript_proofs()
        self.assertTrue(r["passed"])

        sd = r["modular_s_duality_golden_nome"]
        self.assertLess(sd["E2_rel_error"], 1e-45)
        self.assertLess(sd["E4_rel_error"], 1e-45)
        self.assertLess(sd["eta_rel_error"], 1e-45)
        self.assertLess(sd["ch_VOA_rel_error"], 1e-45)

        gp = r["golden_pi_packing_identities"]
        self.assertTrue(gp["kepler_pythagoras_exact"])
        self.assertTrue(gp["delta8_phi_symbolic_verified"])
        self.assertTrue(gp["integer_lock_240_delta8_phi2_eq_160"])

        cl = r["clifford_cl80_and_spin8_triality"]
        self.assertTrue(cl["octonionic_Cl07_exact"])
        self.assertTrue(cl["Cl80_16x16_exact"])
        self.assertTrue(cl["Gamma9_diag_I8_minusI8_exact"])
        self.assertEqual(cl["unique_triality_dimensions"], [8])
        self.assertTrue(cl["spin8_triality_preserves_240_roots"])
        self.assertLess(cl["spin8_triality_order3_error"], 1e-14)
        self.assertEqual(cl["spinor_bifurcation"]["sector_64_plus"], 64)
        self.assertEqual(cl["spinor_bifurcation"]["sector_64_minus"], 64)

        br = r["brst_and_a3_d3_algebra"]
        self.assertTrue(br["brst_unique_verified"])
        self.assertTrue(br["a3_cartan_iso_d3_exact"])
        self.assertTrue(br["vol_O1_equals_4_vol_T1"])


if __name__ == "__main__":
    unittest.main()
