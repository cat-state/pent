module

public import Pentagon
public import Pentagon.Impossibility

/-!
# Axiom Audit for All Formalized Results

Verifies that every main theorem (both the constructive `β₀(S₁) = 1` path-connected
4-copy regular pentagon dissection and all five impossibility theorems) depends ONLY
on standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) —
with ZERO `sorryAx` and ZERO `Lean.ofReduceBool` / `native_decide`!
-/

#print axioms Pentagon.dissection_certificate_valid
#print axioms Pentagon.connectivity_certificate_valid
#print axioms Pentagon.isPathConnected_prototypePart
#print axioms Pentagon.isConnected_prototypePart
#print axioms Pentagon.exists_connected_regularPentagon_four_congruent_dissection
#print axioms Pentagon.Impossibility.no_d5_subset_four_tiling
#print axioms Pentagon.Impossibility.mirror_crossing_obstruction
#print axioms Pentagon.Impossibility.universal_reflex_corner_bound
#print axioms Pentagon.Impossibility.no_four_simple_darts_convex_ngon
#print axioms Pentagon.Impossibility.pentagon_reflex_bounds
#print axioms Pentagon.Impossibility.golden_ratio_collinearity_obstruction
#print axioms Pentagon.Impossibility.no_positive_hole_area_of_descent
#print axioms Pentagon.Impossibility.halfPentagon_symmetry_trivial
#print axioms Pentagon.Impossibility.no_translation_bilateral_pair_of_unique_jump
#print axioms Pentagon.Impossibility.no_half_turn_bilateral_pair_of_unique_jump
#print axioms Pentagon.Impossibility.pentagonVertex_recurrence
#print axioms Pentagon.Impossibility.eq_or_eq_neg_of_abs_dot_pentagonVertex
#print axioms Pentagon.Impossibility.halfPentagon_no_parallel_edges
#print axioms Pentagon.Impossibility.halfPentagon_diagonals_unequal_area
#print axioms Pentagon.Impossibility.no_four_spoke_boundary_congruence
#print axioms Pentagon.Impossibility.no_finite_shift_tiling_of_unique_jump
#print axioms Pentagon.Impossibility.no_same_x_parallel_mirror_tiling
#print axioms Pentagon.Impossibility.bipartite_bend_mod_four_balance
#print axioms Pentagon.Impossibility.nonbend_mod_four_parity
#print axioms Pentagon.Impossibility.reflectAcrossDiag02_outside_regularPentagon
#print axioms Pentagon.Impossibility.pentagonDiagonalLength_sq
#print axioms Pentagon.Impossibility.pentagonSideLength_sq
#print axioms Pentagon.Impossibility.regularPentagon_dist_le_diag
#print axioms Pentagon.Impossibility.regularPentagon_dist_eq_diag_iff
#print axioms Pentagon.Impossibility.exists_nonadj_vertices_of_isometry_diag
#print axioms Pentagon.Impossibility.even_boundary_multiplicity_of_zero_tjunctions
#print axioms Pentagon.Impossibility.odd_boundary_multiplicity_of_single_tjunction
#print axioms Pentagon.Impossibility.disconnected_cut_mod_two_balance
#print axioms Pentagon.Impossibility.mod_four_adjacent_pair_balance
#print axioms Pentagon.Impossibility.mod_two_mixed_adjacent_pair_parity
#print axioms Pentagon.Impossibility.mid20_non_1111_impossible
#print axioms Pentagon.Impossibility.single_chain_zero_reflex_no_three_block
#print axioms Pentagon.Impossibility.mid18_all_k_impossible
#print axioms Pentagon.Impossibility.no_odd_order_zmod_alternating_coloring
#print axioms Pentagon.Impossibility.k14_alternating_boundary_sum_obstruction
#print axioms Pentagon.Impossibility.k14_no_mirror_angle_ninety_or_fiftyfour
#print axioms Pentagon.Impossibility.chirality_40_directed_mod_four
#print axioms Pentagon.Impossibility.chirality_22_directed_eq_mod_two
#print axioms Pentagon.Impossibility.chirality_31_directed_mod_eight
#print axioms Pentagon.Impossibility.palindromic_unit_tagged_mod_four_balance
#print axioms Pentagon.Impossibility.single_tjunction_odd_unit_forces_L0_eq_one
#print axioms Pentagon.Impossibility.mid20_ac1111_no_eight_108_arbitrary_reals
#print axioms Pentagon.Impossibility.mid20_ac1111_all_k_impossible
#print axioms Pentagon.Impossibility.mid31_t0_all_k_impossible
#print axioms Pentagon.Impossibility.k4_opposite_edge_differences
#print axioms Pentagon.Impossibility.k4_opposite_edge_mod4_reduction
#print axioms Pentagon.Impossibility.mid41_t0_r2_no_six_classes
#print axioms Pentagon.Impossibility.mid41_t0_unit_edge_flow_relations
#print axioms Pentagon.Impossibility.mid41_t0_k_odd
#print axioms Pentagon.Impossibility.mid41_t0_boundary_length_spectrum
