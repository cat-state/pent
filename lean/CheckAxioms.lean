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
