#!/usr/bin/env python3
"""
Strict unittest suite for E8-IVM-7.5-Verification.
Run via: python3 -m unittest discover -s tests -v
"""

from __future__ import annotations

import unittest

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

    def test_module6_fano_g2_and_icosian_e8(self) -> None:
        r = verify_fano_g2_and_icosian()
        self.assertTrue(r["passed"])

        fg = r["fano_g2_calibration"]
        self.assertTrue(fg["associator_totally_alternating_343_triples"])
        self.assertTrue(fg["g2_calibration_21var_symbolic_exact"])
        self.assertEqual(fg["fano_lines_count"], 7)
        self.assertEqual(fg["non_associative_anti_lines_count"], 28)
        self.assertEqual(fg["total_associator_norm_sq_sum"], 112)
        self.assertTrue(fg["fano_incidence_M_MT_eq_2I_plus_J"])
        self.assertEqual(fg["fano_incidence_abs_det"], 24)
        self.assertEqual(fg["fano_incidence_gram_trace"], 21)
        self.assertEqual(fg["aut_pg22_order"], 168)
        self.assertTrue(fg["gravity_bridge_products_exact"])
        self.assertTrue(fg["assoc_e5_e6_e7_eq_plus_2e4"])

        ic = r["icosian_group_and_e8_ring"]
        self.assertEqual(ic["icosian_group_order"], 120)
        self.assertTrue(ic["group_closure_verified"])
        self.assertEqual(ic["center_order"], 2)
        self.assertEqual(ic["quotient_A5_order"], 60)
        self.assertEqual(ic["hnf_zbasis_gram_det"], 1)
        self.assertTrue(ic["hnf_zbasis_even_integer"])
        self.assertTrue(ic["hnf_zbasis_positive_definite"])
        self.assertEqual(ic["icosian_e8_root_count"], 240)
        self.assertEqual(ic["pairwise_inner_products"], [-2, -1, 0, 1, 2])
        self.assertTrue(ic["weight_factors_match_600cell_radii_exact"])

    def test_module7_voa_ramanujan_and_modular(self) -> None:
        r = verify_voa_ramanujan_and_modular()
        self.assertTrue(r["passed"])

        voa = r["voa_character_and_fixed_points"]
        self.assertTrue(voa["ch_V_cubed_equals_j_exact"])
        self.assertEqual(voa["ch_V_first_8_coeffs"][:5], [1, 248, 4124, 34752, 213126])
        self.assertTrue(voa["e2_quasi_modular_cancellation_exact"])
        self.assertLess(voa["sl2z_S_invariance_rel_error"], 1e-50)
        self.assertLess(voa["sl2z_T_triality_phase_rel_error"], 1e-50)
        fp = voa["fixed_point_tau_i_50digit"]
        self.assertLess(fp["ch_V_i_vs_12_err"], 1e-50)
        self.assertLess(fp["j_i_vs_1728_err"], 1e-50)
        self.assertLess(fp["E4_i_chowla_selberg_err"], 1e-50)

        ram = r["ramanujan_odes_and_identities"]
        self.assertTrue(ram["ramanujan_odes_exact_q25"])
        self.assertTrue(ram["symbolic_tau_i_derivatives_exact"])
        pert = ram["golden_pi_perturbation_at_tau_i"]
        self.assertLess(pert["ln_eta_quad_err"], 1e-9)
        self.assertLess(pert["eta_linear_corrected_rel_err"], 1e-9)
        self.assertLess(pert["j_cubic_rel_err"], 1e-9)
        rr = ram["rogers_ramanujan_50digit"]
        self.assertLess(rr["R_vs_sqrt_phi_plus_2_minus_phi_err"], 1e-55)
        self.assertLess(rr["modular_eta_quotient_identity_err"], 1e-55)
        ar = ram["arithmetic_identities"]
        self.assertTrue(ar["E4_cubed_minus_E12_eq_432000_691_Delta"])
        self.assertTrue(ar["tau_congruence_mod_691_n1_to_25"])
        self.assertTrue(ar["partition_congruence_mod_5_n350"])
        self.assertTrue(ar["partition_congruence_mod_7_n350"])
        self.assertTrue(ar["partition_congruence_mod_11_n350"])

    def test_module8_jitterbug_ivm_and_geometry(self) -> None:
        r = verify_jitterbug_ivm_and_geometry()
        self.assertTrue(r["passed"])

        jb = r["jitterbug_kinematics"]
        self.assertTrue(jb["rigid_24_triangle_edges_exact"])
        self.assertTrue(jb["hinge_continuity_exact"])
        self.assertTrue(jb["circumradius_formula_exact"])
        self.assertTrue(jb["V_syn_symbolic_triangulation_exact"])
        self.assertLess(jb["max_convex_hull_volume_error"], 1e-12)
        self.assertEqual(jb["V_syn_VE_at_0"], 20)
        self.assertEqual(jb["V_syn_Oct_at_60deg"], 4)
        ic = jb["icosahedral_phase_lock"]
        self.assertTrue(ic["golden_pi_trig_locks_exact"])
        self.assertTrue(ic["V_syn_icosa_eq_20_cos_exact"])
        self.assertTrue(ic["regular_icosahedron_30_equal_edges"])

        pr = r["ivm_projection_and_dispersion"]
        self.assertEqual(pr["ivm_111_projection"]["distinct_2d_sites"], 49)
        self.assertEqual(pr["hexeract_Q6_projection"]["total_Q6_vertices"], 64)
        self.assertEqual(pr["maxwell_rigidity"]["excess_self_stress_states"], 57)
        self.assertTrue(pr["ivm_4th_order_dispersion_and_cfl"]["fourth_order_48_denominator_exact"])
        self.assertEqual(pr["ivm_4th_order_dispersion_and_cfl"]["brillouin_lambda_max_ell_sq"], 8)

        aux = r["rodrigues_twistor_mera_and_cvp"]
        self.assertTrue(aux["rodrigues_so3_inversion"]["closed_form_inverse_exact"])
        self.assertTrue(aux["rodrigues_so3_inversion"]["golden_pi_crit_det_eq_phinv"])
        self.assertTrue(aux["rodrigues_so3_inversion"]["golden_pi_crit_trace_eq_sqrt5"])
        self.assertTrue(all(aux["master_golden_pi_closure"].values()))
        self.assertTrue(aux["twistor_and_mera"]["plucker_klein_quadric_exact"])
        self.assertLess(aux["twistor_and_mera"]["mera_unitary_entropy_drift"], 1e-13)
        self.assertEqual(aux["conway_sloane_e8_cvp"]["mismatches_vs_exhaustive_voronoi"], 0)
        self.assertAlmostEqual(aux["conway_sloane_e8_cvp"]["deep_hole_covering_radius"], 1.0, places=12)

    def test_module9_spectral_inflation_and_codes(self) -> None:
        r = verify_e8_spectral_inflation_and_codes()
        self.assertTrue(r["passed"])

        inf = r["golden_inflation_and_600cell"]
        self.assertTrue(inf["T_phi_module2"]["inner_to_outer_bijection_120"])
        self.assertTrue(inf["T_phi_manuscript_Hs"]["inner_to_outer_bijection_120"])
        self.assertTrue(inf["hypervolume_600cell_locks"]["V_sum_eq_15_over_phi_eq_15_16_pi_phi2"])

        gos = r["gosset_and_l64_kirchhoff"]
        self.assertEqual(gos["gosset_240_laplacian_spectrum"], {0: 1, 28: 8, 48: 35, 58: 112, 60: 84})
        self.assertTrue(gos["L64_exact_Zx_8factor_charpoly"])
        self.assertEqual(gos["kirchhoff_tau_VE"], 56723625)
        self.assertTrue(gos["kirchhoff_tau_G64_prime_factorization_exact"])

        ham = r["hamming_construction_a_jacobi"]
        self.assertTrue(ham["H8_self_dual_exact"])
        self.assertTrue(ham["macwilliams_self_duality_exact"])
        self.assertEqual(ham["construction_A_gram_det"], 1)
        self.assertEqual(ham["construction_A_root_count"], 240)
        self.assertLess(ham["theta_E8_jacobi_rel_err"], 1e-55)
        self.assertLess(ham["broue_enguehard_rel_err"], 1e-55)

        eps = r["epstein_zeta_and_viazovska"]
        self.assertLess(eps["epstein_functional_eq_complex_rel_err"], 1e-55)
        self.assertLess(eps["epstein_residue_s4_err"], 1e-55)
        self.assertLess(eps["viazovska_phi0_S_transform_rel_err"], 1e-55)
        self.assertLess(eps["viazovska_psi_I_identity_rel_err"], 1e-55)

    def test_module10_sublattices_zamolodchikov_and_moonshine(self) -> None:
        r = verify_e8_sublattices_zamolodchikov_and_moonshine()
        self.assertTrue(r["passed"])

        sub = r["sublattices_and_milnor_16d"]
        self.assertEqual(sub["sublattice_root_counts"]["E7"], 126)
        self.assertEqual(sub["sublattice_root_counts"]["E6"], 72)
        self.assertEqual(sub["sublattice_root_counts"]["D5"], 40)
        self.assertEqual(sub["sublattice_root_counts"]["A4"], 20)
        self.assertTrue(sub["milnor_16d"]["E4_sq_equals_E8_q25"])

        gsz = r["green_schwarz_and_zamolodchikov"]
        self.assertTrue(gsz["green_schwarz_8var_symbolic"]["100_Tr_H4_eq_Tr_H2_sq"])
        self.assertLess(gsz["zamolodchikov_E8_spectrum"]["max_pf_eigenvector_vs_exact_err"], 1e-13)
        self.assertLess(gsz["zamolodchikov_E8_spectrum"]["max_coxeter_ring_ratio_vs_zamo_err"], 1e-13)

        lch = r["turyn_leech_lattice_24d"]
        self.assertEqual(lch["e8_mod_2e8_cosets"]["disjoint_total_nonzero"], 255)
        self.assertTrue(lch["octonionic_turyn_operator_T"]["T_sq_plus_T_plus_2I_eq_0"])
        self.assertEqual(lch["turyn_leech_24x24"]["exact_gram_det"], 1)
        self.assertEqual(lch["turyn_leech_24x24"]["min_basis_diag_norm_sq"], 4)
        self.assertTrue(lch["turyn_leech_24x24"]["sylvester_positive_definite"])
        self.assertEqual(lch["turyn_leech_24x24"]["theta_leech_first_5_coeffs"][:4], [1, 0, 196560, 16773120])

        ram = r["heegner_ramanujan_and_mock_theta"]
        self.assertLess(ram["heegner_163"]["j_tau163_vs_minus_640320_cubed_rel_err"], 1e-55)
        self.assertLess(ram["ramanujan_1914_inv_pi_8term_err"], 1e-60)
        self.assertLess(ram["ramanujan_nested_radical_3_err"], 1e-50)
        self.assertEqual(ram["taxicab_1729"]["smallest_double_cube"], 1729)
        self.assertTrue(ram["mock_theta_3rd_order_f"]["monotone_bounded_by_4_thirds"])

    def test_module11_millennium_discrete_theorems(self) -> None:
        r = verify_millennium_discrete_theorems()
        self.assertTrue(r["passed"])

        rm = r["riemann_mellin_hardy_bk"]
        self.assertLess(rm["xi_functional_eq_max_rel_err"], 1e-58)
        self.assertLess(rm["mellin_theta_e8_bridge_max_rel_err"], 1e-55)
        self.assertTrue(rm["all_20_hardy_Z_ivt_sign_changes"])
        self.assertLess(rm["max_abs_zeta_at_20_zeros"], 1e-50)
        self.assertTrue(rm["berry_keating_eigenfunction_exact"])
        self.assertTrue(rm["berry_keating_formal_symmetry_exact"])

        dec = r["ivm64_dec_navier_stokes"]
        self.assertEqual(dec["f_vector"], {"V": 63, "E": 240, "F": 256, "T": 64})
        self.assertEqual(dec["euler_characteristic"], 15)
        self.assertEqual(dec["betti_numbers"], {"b0": 1, "b1": 0, "b2": 14, "b3": 0})
        self.assertTrue(dec["coboundary_nilpotent"])
        self.assertTrue(dec["hodge_1_orthogonal_and_complete"])
        self.assertLessEqual(dec["max_energy_bound_violation"], 1e-12)
        self.assertLessEqual(dec["max_enstrophy_bound_violation"], 1e-12)

        hb = r["hodge_cayley_proven_bsd"]
        self.assertTrue(hb["star8_sq_is_identity"])
        self.assertEqual(hb["dim_self_dual_omega4_plus"], 35)
        self.assertEqual(hb["cayley_4form_norm2"], 14)
        self.assertTrue(hb["cayley_4form_self_dual"])
        self.assertTrue(hb["cayley_14_planes_calibrated"])
        self.assertLess(hb["e32_bsd_rel_err"], 1e-50)
        self.assertTrue(hb["e37_nagell_lutz_infinite_order"])

        yc = r["ym_lattice_collatz_complexity"]
        self.assertLess(yc["su2_wilson_gauge_inv_err"], 1e-14)
        self.assertLess(yc["su2_haar_bessel_max_rel_err"], 1e-45)
        self.assertTrue(yc["all_string_tensions_positive"])
        self.assertEqual(yc["collatz_verified_up_to"], 50000)
        self.assertEqual(yc["collatz_27_peak"], 9232)
        self.assertTrue(yc["sat_to_subset_sum_exact"])

    def test_module12_mathematical_physics_foundations(self) -> None:
        r = verify_mathematical_physics_foundations()
        self.assertTrue(r["passed"])

        sm = r["e8_sm_branching"]
        self.assertEqual(sm["e6_roots_plus_cartan"], 78)
        self.assertEqual(sm["su3_f_roots_plus_cartan"], 8)
        self.assertTrue(sm["su3_f_weights_all_dim_27"])
        self.assertEqual(sm["anomaly_grav_sum_Y"], "0")
        self.assertEqual(sm["anomaly_u1_cubed_sum_Y3"], "0")
        self.assertEqual(sm["anomaly_su3_sq_Y"], "0")
        self.assertEqual(sm["anomaly_su2_sq_Y"], "0")
        self.assertEqual(sm["sin2_thetaW_gut_exact"], "3/8")

        rg = r["regge_gauss_bonnet"]
        self.assertTrue(rg["dihedral_sum_exact_pi"])
        self.assertTrue(rg["regge_deficit_symbolic_zero"])
        self.assertEqual(rg["interior_flat_edges_count"], 36)
        self.assertLess(rg["max_interior_regge_deficit"], 1e-15)
        self.assertAlmostEqual(rg["ve_gauss_bonnet_over_pi"], 4.0, places=12)

        tb = r["tsirelson_berry_lqg"]
        self.assertTrue(tb["tsirelson_sos_exact"])
        self.assertTrue(tb["tsirelson_chsh_eigs_exact"])
        self.assertEqual(tb["classical_lhv_ceiling"], 2)
        self.assertTrue(tb["berry_equatorial_minus_pi"])
        self.assertTrue(tb["lqg_golden_fibonacci_eq_exact"])

        kd = r["koide_dirac_mincut_audit"]
        self.assertTrue(kd["koide_45_deg_cone_exact"])
        self.assertTrue(kd["koide_foot_parametrization_exact"])
        self.assertTrue(kd["dirac_coulomb_1s_exact"])
        self.assertEqual(kd["dirac_Z_max_floor_alpha_inv"], 137)
        self.assertEqual(kd["g64_mincut_center_to_outer"], 12)
        self.assertTrue(kd["g64_maxflow_mincut_exact"])
        self.assertFalse(kd["empirical_phenomenological_audit"]["is_mathematical_proof"])


if __name__ == "__main__":
    unittest.main()
