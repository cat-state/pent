# Lean 4 Formalization: Connected 4-Copy Regular Pentagon Dissection ($\beta_0 = 1$) & Impossibility Theorems

This directory contains a **zero-`sorry`, zero-floating-point, kernel-checked Lean 4 + Mathlib** formalization in the standard 2-dimensional real Euclidean plane `Plane = EuclideanSpace ℝ (Fin 2)` (built on Lean `v4.37.1`, fully compatible with [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection)).

## Main Machine-Checked Theorems

### 1. Constructive Single-Connected-Component Dissection (`Pentagon.lean`)
- **`Pentagon.dissection_certificate_valid`** (`Pentagon/Data.lean`): Pure kernel reduction (`rfl`, zero `native_decide`) verifying all `217` exact convex $\mathbb{Z}[\tau] \times \mathbb{Z}[\tau]$ (`1/8` grid) pieces of our pure Depth-4 tile $S_1$ (`84` interior-connected polygons, `402` merged edges) and its unified `2,066`-split / `2,067`-leaf triangle BSP decomposition of the regular pentagon.
- **`Pentagon.connectivity_certificate_valid`** (`Pentagon/Data.lean`): Pure kernel reduction (`rfl`) verifying the `216`-edge BFS spanning-tree contact certificate on the `1/8` $\mathbb{Z}[\tau] \times \mathbb{Z}[\tau]$ lattice joining all `217` convex pieces into one component.
- **`Pentagon.isPathConnected_prototypePart`** & **`Pentagon.isConnected_prototypePart`**: Unconditional proof in `EuclideanSpace ℝ (Fin 2)` that the `217`-piece tile $S_1$ is **path-connected** (hence connected, $\beta_0(S_1) = 1$).
- **`Pentagon.exists_connected_regularPentagon_four_congruent_dissection`**: Existence of a compact, closed, **path-connected** finite union of closed convex polygons in `EuclideanSpace ℝ (Fin 2)` and four Euclidean metric isometries (`Plane ≃ᵢ Plane`) whose images are all path-connected, cover `convexHull ℝ (Set.range pentagonVertex)` pointwise (including boundaries), and have pairwise disjoint topological interiors.

### 2. Impossibility Theorems (`Pentagon/Impossibility.lean` — 36 Theorems)
- **`no_d5_subset_four_tiling`** (Theorem 2): No 4-element subset of `DihedralGroup 5` (all 210 combinations of rotations/reflections of the regular pentagon) can partition any $D_5$-orbit into 4 disjoint translates ($4 \nmid |D_5| = 10$).
- **`mirror_crossing_obstruction`** (Theorem 1a): Any set $S \subset \mathbb{R}^2$ with connected interior (`IsConnected (interior S)`) disjoint from its mirror image `reflectIsometry '' S` cannot cross the reflection axis $y = 0$.
- **`halfPentagon_symmetry_trivial`**, **`halfPentagon_no_parallel_edges`**, & **`halfPentagon_diagonals_unequal_area`** (Theorem 1b): Exact $\mathbb{Q}(\tau)$ geometry of the half-pentagon $Q$: trivial symmetry group (killing involutions $h^2 = I$), zero parallel edges (killing pure translations), and unequal diagonal area splits (killing glide reflections).
- **`no_translation_bilateral_pair_of_unique_jump`** & **`no_half_turn_bilateral_pair_of_unique_jump`** (Theorem 1c–d): Complete analytic `Filter.Tendsto` proofs that unique jump discontinuities forbid all bilateral-pair translations and $180^\circ$ rotations.
- **`no_finite_shift_tiling_of_unique_jump`** & **`no_same_x_parallel_mirror_tiling`** (Theorems 4 Case `(N, 0)` & 4b): Elementary zero-Fourier jump-maximality & pigeonhole proof ruling out ALL $N \ge 2$ pure translations and ALL $N \ge 3$ parallel-mirror reflections + translations across any pentagon symmetry axis (arbitrary measurable sets!).
- **`pentagonVertex_recurrence`**, **`golden_ratio_collinearity_obstruction`**, & **`eq_or_eq_neg_of_abs_dot_pentagonVertex`** (Theorem 4): Exact algebraic/geometric lemmas powering the $(3, 1)$ and $(2, 2)$ Fourier impossibility theorems on the regular pentagon.
- **`universal_reflex_corner_bound`**, **`no_four_simple_darts_convex_ngon`**, **`pentagon_reflex_bounds`**, & **`no_four_spoke_boundary_congruence`** (Theorem 6): Exact bound $8 m_{\mathrm{ref}} + 6 + n \le 4 k$ killing all 4-copy simple dart dissections ($k = 4, m_{\mathrm{ref}} \ge 1$) of *every* convex $n$-gon ($n \ge 3$), exact reflex ceilings for the regular pentagon, and the universal boundary-congruence obstruction killing the entire infinite $K_{1,4}$ 4-spoke pinwheel family for all $k \ge 3$.
- **`bipartite_bend_mod_four_balance`**, **`nonbend_mod_four_parity`**, & **`reflectAcrossDiag02_outside_regularPentagon`** (Theorem 7a–c — All-$k$, $k \to \infty$): Exact mod-4 non-bend balance $c_K - r_K = 4(|K_C| - |K_R|)$ across arbitrary degree-2 bends ($N_{\mathrm{nb}} - 2 r_{\mathrm{int}} \equiv 0 \pmod 4$) and the $D_5$-Rigidity Lemma proving that reflecting any point on the 3rd consecutive pentagon side across diagonal $V_0 V_2$ exits `regularPentagon` strictly.
- **`pentagonDiagonalLength_sq`**, **`pentagonSideLength_sq`**, **`regularPentagon_dist_le_diag`**, **`regularPentagon_dist_eq_diag_iff`**, & **`exists_nonadj_vertices_of_isometry_diag`** (Theorem 7f — Euclidean Diameter-$\varphi$ Obstruction): Exact characterization of the unique maximum diameter $2\sin(2\pi/5)$ on `regularPentagon` (achieved iff $\{p, q\}$ is a non-adjacent pair of pentagon vertices), forcing every congruent tile in a 4-copy dissection to contain two non-adjacent pentagon vertices whenever any one does.
- **`even_boundary_multiplicity_of_zero_tjunctions`**, **`odd_boundary_multiplicity_of_single_tjunction`**, & **`disconnected_cut_mod_two_balance`** (Theorem 7d — Unit-Side & Disconnected-Cut Parity): Exact mod-2 boundary multiplicity constraints for $t = 0$ and $t = 1$ dissections and bend-cancelling balance across disconnected cuts.
- **`mod_four_adjacent_pair_balance`**, **`mod_two_mixed_adjacent_pair_parity`**, & **`mid20_non_1111_impossible`** (Theorem 7g — Mod-4 / Mod-2 Adjacent-Pair Angle-Class Invariants): Exact adjacent-pair cancellation across arbitrary bend chains ($k \to \infty$), proving all non-`(1,1,1,1)` configurations of `mid = 20` ($K_{1,4}$) impossible for all $k \ge 3$.
- **`single_chain_zero_reflex_no_three_block`**, **`mid18_all_k_impossible`**, & **`no_odd_order_zmod_alternating_coloring`** (Theorem 7d–e — Single-Chain & Mod-3 Odd-Order Cycle Obstructions): Complete all-$k$ elimination of `mid = 18` and the odd-order `ZMod m` alternating-coloring obstruction powering the all-$k$ elimination of `mid = 15`.
- **`k14_alternating_boundary_sum_obstruction`** & **`k14_no_mirror_angle_ninety_or_fiftyfour`** (Theorem 7g — $K_{1,4}$ Boundary-Triple Obstructions): Exact exclusion of all 4 opposite-pair orientation matches and $90^\circ / 54^\circ$ mirror angles on `mid = 20` (`ac = (1,1,1,1)`).
- **`no_positive_hole_area_of_descent`**: Hole-free congruent tiling descent lemma.

## Build & Verify Locally

```bash
cd lean
lake exe cache get   # downloads prebuilt Mathlib oleans (~1-2 min)
lake build           # compiles Pentagon, Pentagon.Impossibility, and CheckAxioms (~3m38s kernel rfl)
```

`CheckAxioms.lean` runs `#print axioms` on all **41** main theorems (`5` constructive + `36` impossibility) above to confirm only standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx` and zero `Lean.ofReduceBool`.

## Attribution

The Mathlib-free `ZTau`/`QPoint`/BSP kernel framework and `EuclideanSpace ℝ (Fin 2)` soundness bridge (`Pentagon/{Core,Plane,Algebra,Geometry,Certificate}.lean`) build directly upon [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection), extended here with BFS spanning-tree path-connectivity certification (`ConnEdge`, `checkBfsConnected`, `checkBfsConnected_sound`), our 217-piece (84-interior-polygon) $\beta_0(S_1) = 1$ pure Depth-4 tile (`Pentagon/Data.lean`), `exists_connected_regularPentagon_four_congruent_dissection` (`Pentagon.lean`), and the impossibility suite (`Pentagon/Impossibility.lean`).
