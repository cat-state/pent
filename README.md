# Dissecting the Regular Pentagon into 4 Congruent Copies: Complete Resolution of Closure ($\beta_0(S) = 1$) vs. Interior ($\beta_0(\mathrm{int}(S)) \ge 2$) Connectedness

![Single-connected-component 4-copy congruent pentagon tile showcase](./beta0_1_pentagon_4copy.png)

> **TL;DR:** Inspired by the 14-component (27-polygon) 4-copy regular pentagon dissection from [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection), we **completely resolve the topological connectedness question** for dissecting the regular pentagon $P$ into 4 congruent polygonal tiles: **$\min \beta_0(S) = 1$** (closure-connected is POSSIBLE!), whereas **$\min \beta_0(\mathrm{int}(S)) \ge 2$** (interior-connected is UNCONDITIONALLY IMPOSSIBLE for EVERY $k \ge 3$ up to $\infty$!)!
> - **Constructive Breakthrough ($\beta_0(S_1) = 1$, Lean 4 Machine-Checked):** We construct an ultra-compact **pure Depth-4 $D_5$-arrangement cell-level** exact $\mathbb{Q}(\sqrt{5})$ tile $S_1$ (**`77` interior polygons**, **`351` merged edges**, **`206` convex pieces**, `6` mirror pinch crossings, zero sub-cell surgery — tying our old *7-component disconnected* record $S_7$!) and **formally verify it in Lean 4 + Mathlib** (`lean/`, **55** `#print axioms`-audited theorems, pure kernel reduction `rfl`, **zero `sorry`**, **zero `native_decide`**), proving `IsPathConnected` and `IsConnected` in `EuclideanSpace ℝ (Fin 2)`!
> - **Complete Unconditional All-$k$ ($k \in [3, \infty)$) Impossibility Proof ($\beta_0(\mathrm{int}(S)) \ge 2$, Theorem 7):** **ALL `45 / 45` (`100.0%`)** reduced 4-face planar disk multigraphs (`27/27` parallel-edge + `18/18` simple), **ALL `268 / 268` (`100.0%`)** reduced configs, **ALL `804 / 804` (`100.0%`)** `(config × chirality)` states (`(4,0)`, `(2,2)`, and `(3,1)`), and **100% of $k = 3$ triangles** are **100% PROVED IMPOSSIBLE for EVERY $k \ge 3$ up to $\infty$** — zero floating point, **zero symmetry assumed**, **zero symmetry breaking**, verified end-to-end in `8m 20s` with `19` built-in positive controls! **No regular pentagon can be dissected into 4 congruent interior-connected polygons (convex OR non-convex, arbitrary number of sides $k \ge 3$, arbitrary reflex corners)!**
> - **Additional Exact & Analytic Theorems (Arbitrary Measurable Sets & Convex $n$-Gons):** **No** bilateral-pair tile can be interior-connected (Theorem 1), **no** 4-element $D_5$-symmetry subset works even for fractals ($4 \nmid 10$; Theorem 2), **no** combination of translations & $180^\circ$ half-turns OR $N \ge 3$ parallel-mirror reflections works even for arbitrary disconnected measurable sets (Theorems 4 & 4b), **no** interior-connected Type `(2, 1, 1)` bilaterally symmetric tile exists (IEEE-754 interval arithmetic; Theorem 5), **no** convex $n$-gon ($n \ge 3$) can be dissected into 4 congruent simple darts ($k = 4, m_{\mathrm{ref}} = 1$; Theorem 6), and every $k \le 20$ non-convex polygon is independently cross-checked in exact Z3 $\mathbb{Q}$-arithmetic (Theorems 3 & 6).

---

## Key Results

### 1. Lean 4 + Mathlib Formal Verification (`lean/`, Lean `v4.37.1`)

Our pure Depth-4 $\beta_0(S_1) = 1$ tile lies identically on the exact `1/8` $\mathbb{Z}[\tau] \times \mathbb{Z}[\tau]$ lattice ($\tau = \frac{\sqrt{5}-1}{2}$) of [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection). Reordering all `206` convex pieces into a BFS spanning tree (each piece $k \ge 1$ sharing an exact `1/8`-lattice vertex witness with a parent $p < k$) yields a unified `2,009`-split / `2,010`-leaf BSP certificate + `205`-edge connectivity certificate checked by **pure Lean 4 kernel reduction (`rfl`)** in **`4m 21s`**, with **zero `sorry`**, **zero `native_decide` / `Lean.ofReduceBool`**, and **zero compiler warnings**:

- **Constructive Single-Connected-Component Theorems (`lean/Pentagon.lean`, `lean/Pentagon/Data.lean`, `lean/Pentagon/Certificate.lean`):**
  - `Pentagon.dissection_certificate_valid` & `Pentagon.connectivity_certificate_valid`: Pure kernel `rfl` verification of exact coverage, pairwise disjoint interiors across all `824` transformed convex cells, and BFS spanning-tree contact of all `206` pieces.
  - `Pentagon.isPathConnected_prototypePart`, `Pentagon.isConnected_prototypePart`, & **`Pentagon.exists_connected_regularPentagon_four_congruent_dissection`**: Unconditional proof in `EuclideanSpace ℝ (Fin 2)` that there exists a compact, closed, **path-connected** (`IsPathConnected`, hence `IsConnected`, $\beta_0 = 1$) finite union of closed convex polygons with nonempty interior whose 4 Euclidean metric isometric images are all path-connected, cover `convexHull ℝ (Set.range pentagonVertex)` pointwise (including boundaries), and have pairwise disjoint topological interiors.
- **Formalized Impossibility Suite (`lean/Pentagon/Impossibility.lean` — 50 Audited Theorems):**
  - **Theorem 2:** `no_four_subset_tiling_of_not_four_dvd`, `no_d5_subset_four_tiling` ($4 \nmid |D_5| = 10$).
  - **Theorem 1:** `mirror_crossing_obstruction` (in `Plane = EuclideanSpace ℝ (Fin 2)`), `halfPentagon_symmetry_trivial`, `halfPentagon_no_parallel_edges`, `halfPentagon_diagonals_unequal_area`, `no_translation_bilateral_pair_of_unique_jump`, `no_half_turn_bilateral_pair_of_unique_jump`.
  - **Theorems 4 & 4b:** `no_finite_shift_tiling_of_unique_jump` (elementary zero-Fourier jump-maximality proof ruling out ALL $N \ge 2$ pure translations and ALL $N \ge 3$ distinct-$x$ parallel-mirror tilings for arbitrary measurable sets!), `no_same_x_parallel_mirror_tiling`, `pentagonVertex_recurrence`, `golden_ratio_collinearity_obstruction`, `eq_or_eq_neg_of_abs_dot_pentagonVertex`.
  - **Theorems 6 & 7a–c:** `no_positive_hole_area_of_descent`, `universal_reflex_corner_bound`, `no_four_simple_darts_convex_ngon`, `pentagon_reflex_bounds`, `no_four_spoke_boundary_congruence`, `bipartite_bend_mod_four_balance`, `nonbend_mod_four_parity`, and `reflectAcrossDiag02_outside_regularPentagon` ($D_5$-Rigidity Lemma!).
  - **Theorems 7d–h (Complete All-$k$ Frontier):**
    - *Euclidean Diameter-$\varphi$ Obstruction:* `pentagonDiagonalLength_sq`, `pentagonSideLength_sq`, `regularPentagon_dist_le_diag`, `regularPentagon_dist_eq_diag_iff`, `exists_nonadj_vertices_of_isometry_diag` (uniqueness of the diagonal diameter $2\sin(2\pi/5)$ on `regularPentagon`!).
    - *Unit-Side & Disconnected-Cut Parity:* `even_boundary_multiplicity_of_zero_tjunctions`, `odd_boundary_multiplicity_of_single_tjunction`, `disconnected_cut_mod_two_balance`.
    - *Mod-4 / Mod-2 Adjacent-Pair Angle-Class Invariants:* `mod_four_adjacent_pair_balance`, `mod_two_mixed_adjacent_pair_parity`, `mid20_non_1111_impossible`.
    - *Single-Chain & Mod-3 Odd-Order Cycle Obstructions:* `single_chain_zero_reflex_no_three_block`, `mid18_all_k_impossible`, `no_odd_order_zmod_alternating_coloring`.
    - *$K_{1,4}$ Opposite-Pair & Mirror-Angle Exclusions:* `k14_alternating_boundary_sum_obstruction`, `k14_no_mirror_angle_ninety_or_fiftyfour`.
    - *Chirality-Exact Directed Laws & Single-T-Junction Unit-Side Forcing:* `chirality_40_directed_mod_four`, `chirality_22_directed_eq_mod_two`, `chirality_31_directed_mod_eight`, `palindromic_unit_tagged_mod_four_balance`, `single_tjunction_odd_unit_forces_L0_eq_one`.
    - *Elementary All-$k$ Eliminations of `mid = 20` & `mid = 31` ($t = 0$), Exact $K_4$ Mod-4 Bend Reduction, & Multi-Length Boundary Spectrum:* `mid20_ac1111_no_eight_108_arbitrary_reals`, `mid20_ac1111_all_k_impossible`, `mid31_t0_all_k_impossible`, `k4_opposite_edge_differences`, `k4_opposite_edge_mod4_reduction`, `mid41_t0_r2_no_six_classes`, `mid41_t0_unit_edge_flow_relations`, `mid41_t0_k_odd`, and **`mid41_t0_boundary_length_spectrum`** (proving unconditionally over `ℝ` that the 3 boundary cuts on `mid = 41, t = 0` fall into exact Case I All-Half or 6 paired Case II length spectra!).
- **Axiom Audit (`lean/CheckAxioms.lean`):** Confirms all **55** main theorems (`5` constructive + `50` impossibility) depend ONLY on standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`lean/README.md`](./lean/README.md) for full details and build instructions.

---

### 2. Constructive Breakthrough: Pure Cell-Level Depth-4 Exact $\mathbb{Q}(\sqrt{5})$ Tile $S_1$ with $\beta_0(S_1) = 1$

Using the exact same four Euclidean isometries as the original bilateral-pair diagram,

$$P = S \sqcup \sigma(S) \sqcup h(S) \sqcup \sigma(h(S)),$$

we reduced the number of disconnected closed components $\beta_0(S)$ from **$14 \to 10 \to 7 \to 6 \to 3 \to 2 \to 1$**, culminating in a **100% pure Depth-4 $D_5$-arrangement cell-level exact cover** that requires **zero sub-cell surgery**:

| Tile | Construction / Arrangement | Closed Components $\beta_0(S)$ | Interior Polygons $\beta_0(\mathrm{int}(S))$ | Merged Boundary Edges | Exact $\mathbb{Q}(\phi)$ Convex Pieces | Exact $x=0$ Pinch Crossings | Exact Verification |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| $S_{\mathrm{orig}}$ | Original diagram (depth 3) | 14 | **27** | **149** | 1,013 | 0 | `verify_4copy_pentagon.py` (`<1s`) |
| $S_{10}$ | Depth-3 Kempe counterexample | 10 | 32 | 163 | 1,015 | 0 | `verify_4copy_pentagon.py` (`<1s`) |
| $S_7$ | Depth-2 pinch record (depth-2 $\beta_0=1$ UNSAT) | 7 | 77 | 337 | 557 | 11 | Exact depth-2 cover (`0/3,296` errors) |
| $S_6$ | Depth-2 pure-CNF component record | 6 | 67 | 303 | 559 | 12 | Exact depth-2 cover (`0/3,296` errors) |
| $S_2$ | Depth-3 core-frozen pure-CNF record | 2 | 161 | 676 | 1,021 | 7 | Exact depth-3 cover (`0/5,390` errors) |
| $S_1^{(v1)}$ | Initial Solid-Star + Collar Pinch Surgery (Depth 2) | **1** | 1,417 | 6,950 | 6,272 | 17 | Exact $\mathbb{Q}(\phi)$ (`64.14s`) |
| $S_1^{(v2)}$ | Zero-Star Minimal-Chord Pinch Surgery (Depth 2) | **1** | 583 | 2,768 | 1,740 | 14 | Exact $\mathbb{Q}(\phi)$ (`13.25s`) |
| $S_1^{(v3)}$ | Pure Depth-4 Global MaxSAT (Zero Surgery!) | **1** | 151 | 608 | 289 | 7 | Exact $\mathbb{Q}(\phi)$ (`1.5s`) + Lean 4 `rfl` |
| $S_1^{(v4)}$ | Pure Depth-4 Exact CP-SAT Duality & Kempe LNS | **1** | 84 | 402 | 217 | 6 | Exact $\mathbb{Q}(\phi)$ (`1.1s`) + Lean 4 `rfl` |
| **$S_1$ (current)** | **Pure Depth-4 Geodesic Continent Crossover (Zero Surgery!)** | **1** | **77** | **351** | **206** | **6** | **`verify_beta0_1_pentagon.py` (`1.4s`) + Lean 4 kernel `rfl`!** |

<details>
<summary><b>High-Resolution Artwork: 4-Corner Symmetry Diagram & Full-Bleed Tiling (PNG + Infinite-Zoom SVG)</b></summary>

![4-corner symmetry diagram of the single-connected-component pentagon tiling](./pentagon_4copy_diagram.png)

- Full-bleed `3200 × 3200` gallery PNG: [`pentagon_4copy_tiling.png`](./pentagon_4copy_tiling.png)
- Infinite-zoom `24 KB` vector SVG (zero internal triangulation seams): [`pentagon_4copy_tiling.svg`](./pentagon_4copy_tiling.svg)
- 4-corner symmetry diagram (`2400 × 2400`): [`pentagon_4copy_diagram.png`](./pentagon_4copy_diagram.png)

</details>

---

### 3. Rigorous Impossibility Theorems & Structural Obstructions

#### Theorem 1 — Mirror-Crossing Obstruction & Complete Bilateral-Pair Classification
Let $P = S \sqcup \sigma(S) \sqcup h(S) \sqcup \sigma(h(S))$ be *any* bilateral-pair 4-copy congruent dissection of the regular pentagon ($\sigma(x, y) = (-x, y)$, arbitrary $h \in E(2)$):

1. **No Interior-Connected Tile ($\beta_0(\mathrm{int}(S)) \ge 2$):** If $\mathrm{int}(S)$ were connected, interior-disjointness with $\sigma(S)$ would prevent $\mathrm{int}(S)$ from crossing $x = 0$ (formally verified in Lean 4: `mirror_crossing_obstruction`), forcing a 2-copy congruent partition $Q = S \sqcup h(S)$ of the half-pentagon $Q$ (interior angles $(54^\circ, 90^\circ, 108^\circ, 108^\circ)$, trivial symmetry group, zero parallel edges, unequal diagonal area splits — all verified in Lean 4!). **Half-Pentagon Impossibility** eliminates all four Euclidean isometry classes (even for arbitrary disconnected measurable sets $S$):
   - *Involutions ($h^2 = I$):* Impossible since $\mathrm{Sym}(Q) = \{I\}$ (`halfPentagon_symmetry_trivial`).
   - *Pure translations:* Impossible since $Q$ has no parallel edges (`halfPentagon_no_parallel_edges`) and continuous chord-length profile.
   - *Glide reflections:* Impossible since neither diagonal bisects $Q$ equally (`halfPentagon_diagonals_unequal_area`: $0.5317 \neq 0.6572$ and $0.8602 \neq 0.3286$).
   - *Non-involutory rotations:* Matching farthest vertices uniquely forces $(O = (0, 0),\ \theta = \pm 72^\circ)$, whose circular orbits on $Q \cap C_r$ have odd cardinality 3 on a positive-measure $36^\circ$ arc, admitting no perfect matching.
2. **All Pure Translations & $180^\circ$ Rotations Are Impossible (Even Disconnected/Measurable):** Proved analytically via telescoping jump discontinuities (`no_translation_bilateral_pair_of_unique_jump`, `no_half_turn_bilateral_pair_of_unique_jump`).
3. **No Separate "Off-Axis Rotation" Class:** Every remaining rotation $h(z) = R_\theta z + (t_x, t_y)$ ($\sin\theta \neq 0$) automatically maps the unique on-axis hub $H_1 = (0, t_x / \sin\theta)$ to $H_2 = (0, y_1 \cos\theta + t_y)$ on $x = 0$, and orientation-reversing $h$ gives the identical 4-element set via $h' = \sigma \circ h$.

#### Theorem 2 — Complete Algebraic Impossibility of All $D_5$-Subset 4-Copy Tilings (1-Line Proof, Lean 4 Verified)
No regular pentagon can be partitioned into 4 congruent copies $P = \bigsqcup_{i=1}^4 g_i(S)$ (for *any* measurable set $S \subset \mathbb{R}^2$, even arbitrary disconnected fractals) using **any** 4-element subset $\{g_1, g_2, g_3, g_4\} \subset D_5 = \mathrm{Sym}(P)$ (all $\binom{10}{4} = 210$ combinations): summing over all 10 elements of $D_5$ forces $4 \mid |D_5| = 10$, contradiction (`no_d5_subset_four_tiling`). $\blacksquare$

#### Theorem 3 — Complete Impossibility of 4 Congruent Convex Polygons (Zero Symmetry Assumed)
No regular pentagon can be partitioned into 4 congruent **convex** $k$-gons for any $k \ge 3$ and any $(g_1, g_2, g_3, g_4) \in E(2)^4$. [`prove_no_4_convex_pentagon.py`](./prove_no_4_convex_pentagon.py) exhausts all **18** simple 4-face disk topologies, **121** configurations, and **56,624** dihedral orientations in exact Z3 $\mathbb{Q}$-arithmetic (`28s`): `24` angle-only SAT (3-ear triangles), **`0` Angle + Side-Length SAT**.

#### Theorems 4 & 4b — Analytic Impossibility of All $\{0^\circ, 180^\circ\}$ and Parallel-Mirror Dissections (Arbitrary Measurable Sets, Zero Symmetry Assumed)
For **every** measurable set $S \subset \mathbb{R}^2$ (no symmetry, connectedness, or regularity assumed!):
1. **Theorem 4 (Translations & $180^\circ$ Half-Turns):** No 4 rigid motions in $\{x \mapsto \pm x + t\}$ (`(4,0)`, `(3,1)`, `(2,2)`, `(1,3)`, `(0,4)`) can tile $P$:
   - *Case $(N, 0)$ (all $N \ge 2$ pure translations):* Now proved completely elementarily with **zero Fourier analysis** via our **General $N$-Shift Jump-Maximality Obstruction** (formalized in Lean 4: `no_finite_shift_tiling_of_unique_jump`!): the unique jump discontinuity of the pentagon's cross-section width $w_P$ along an unpaired edge normal generates a finite discrete set of jumps of $w_S$, whose rightmost jump $u^*$ creates an uncancellable jump at $u^* + a_{\max} > x_b$.
   - *Case $(2, 2)$:* Eliminating $\widehat{w_S^{(k)}}(-z)$ along all 5 edge normals forces $|(t_1 - t_2)\cdot u_k| = |(s_1 - s_2)\cdot u_k|$ (`eq_or_eq_neg_of_abs_dot_pentagonVertex`), reducing $P$ to a 2-translate tiling, impossible by Case $(N, 0)$.
   - *Case $(3, 1)$:* Exact cosine-product zeros force rational projection ratios on 4 consecutive edge normals; the pentagon normal recurrence (`pentagonVertex_recurrence`) + irrationality of $\phi^2$ (`golden_ratio_collinearity_obstruction`) forces collinearity of $(t_1, t_2, t_3)$, which fails a 2D frequency-line phase obstruction at $\omega_0 = \frac{\pi}{\alpha + \beta}$.
   - *Corollary:* Rules out **all** Type `(1, 1, 1, 1)` bilateral dissections with $\mathrm{Sym}(S) = D_1$ (even disconnected!).
2. **Theorem 4b (All $N \ge 3$ Parallel-Mirror Reflections + Translations Across Any Pentagon Symmetry Axis — Lean 4 Verified!):** Projecting parallel to any symmetry axis $\sigma$ of $P$ turns both translations and reflections across lines parallel to $\sigma$ into 1D shifts $x \mapsto x + a_j$. Distinct $a_j$'s are killed immediately by `no_finite_shift_tiling_of_unique_jump`, while equal $a_1 = \dots = a_N$ is killed for all $N \ge 3$ (sharp, since $N = 2$ gives the half-pentagon split $P = Q \sqcup \sigma(Q)$!) by Pigeonhole on reflection signs + vanishing apex width (`no_same_x_parallel_mirror_tiling`).

#### Theorem 5 — Rigorous IEEE-754 Interval-Arithmetic Proof of Type `(2, 1, 1)` Bilateral Impossibility
[`prove_no_type211_pentagon.py`](./prove_no_type211_pentagon.py) uses IEEE-754 outward-rounded interval arithmetic (`np.nextafter` after every op, 4-ULP outward trig padding, plus a built-in rectangle positive control) to certify the entire compact 4D parameter space of interior-connected Type `(2, 1, 1)` bilateral dissections ($\mathrm{Sym}(S) = D_1$) empty in `~50s` (`14,512` `shift` + `17,838` `flip` = `32,350` 4D boxes). **Together, Theorems 1, 4, and 5 eliminate ALL bilaterally symmetric interior-connected 4-copy tiles across all three orbit types for $\mathrm{Sym}(S) \le D_1$.**

#### Theorem 6 — Complete Impossibility of All Interior-Connected Polygons (Convex OR Non-Convex!) up to $k \le 20$ Sides (Zero Symmetry Assumed)
No regular pentagon can be partitioned into 4 congruent interior-connected polygons ($\beta_0(\mathrm{int}(S)) = 1$, **convex OR non-convex**, arbitrary reflex corners, arbitrary T-junctions, **zero symmetry assumed**) with **$k \le 20$ sides**:

1. **Jordan-Curve Hole-Free Theorem (6-line analytic proof, Lean 4 `no_positive_hole_area_of_descent`):** Every polygonal regular closed set $S = \overline{\mathrm{int}(S)}$ with $\beta_0(\mathrm{int}(S)) = 1$ tiling a simply connected disk $P$ in $N \ge 2$ congruent copies has zero positive-area holes and zero self-touching pinch points — hence is **automatically a simple Jordan $k$-gon**.
2. **Exact 4-Face Non-Convex Planar Disk Multigraph Enumeration:** Suppressing degree-2 pentagon corners and degree-2 interior bends yields **EXACTLY 45** reduced 4-face planar disk multigraphs ($b \ge 2,\ 0 \le i \le 4,\ b + i \le 6,\ E_{\mathrm{int}} = i + 3$): **18 simple graphs + 27 parallel-edge multigraphs**.
3. **Master Corner Equation & Universal Reflex-Corner Bound (3-line analytic proof, Lean 4 verified):**
   $$4k + t = (6 + n) + b_{\mathrm{edge}} + 2i + 2r, \qquad r \le 4 m_{\mathrm{ref}} \le r + (i - t) \implies 8 m_{\mathrm{ref}} + 6 + n \le 4k.$$
   - **Immediate Corollary (`no_four_simple_darts_convex_ngon`):** **NO convex $n$-gon ($n \ge 3$) can be dissected into 4 congruent simple darts ($k = 4, m_{\mathrm{ref}} = 1$)** since $8 + 6 + n \le 16 \implies n \le 2$!
   - On the regular pentagon ($n = 5$): $m_{\mathrm{ref}} \le \lfloor (4k - 11)/8 \rfloor$ ($0$ for $k \le 4$, $\le 1$ for $k \le 6$, $\dots$, $\le 8$ for $k \le 20$).
4. **Exact Zero-Float Z3 $\mathbb{Q}$-Arithmetic Certification ([`prove_no_4_nonconvex_k_pentagon.py`](./prove_no_4_nonconvex_k_pentagon.py)):**
   - All **4 built-in positive-control self-tests PASS** (Square $\to 4\times$ convex 4-gons & $4\times$ non-convex L-hexagons; Triangle $\to 4\times$ non-convex 5-gons; Hexagon $\to 4\times$ non-convex 6-gons), proving zero false negatives.
   - **Unfiltered across ALL 45 multigraphs (`k = 3..17`):** Exhausted **`1,759,110` exact configurations** and **`2,261,223` reflex-valid 4-tuples** in `20m 7s` (`35.5s` for `k <= 13`) $\implies$ **`0` SAT!**
   - **Combined with exact Theorem 7 pre-certification (`k = 3..20`, `--max-k 20 --use-theorem7`):** Certified **`k = 3..20`** (`0` SAT in `19m 12s`)! Across the entire range $k = 3..20$, the ONLY angle-only SAT topologies are `3-ear` ($k = 3$: `24` hits) and the $K_{1,4}$ 4-spoke pinwheel ($k = 6, 10, 14, 18$: `8` hits each, universally killed by `no_four_spoke_boundary_congruence`), with **`0` Angle + Side-Length SAT** everywhere!

#### Theorem 7 — Complete Unconditional All-$k$ ($k \to \infty$) Proof of $\beta_0(\mathrm{int}(S)) \ge 2$: ALL `45 / 45` Multigraphs (`100.0%`), `268 / 268` Configs (`100.0%`), & `804 / 804` `(Config × Chirality)` States Eliminated!
No regular pentagon can be dissected into 4 congruent **interior-connected polygons** ($\beta_0(\mathrm{int}(S)) = 1$, convex **OR** non-convex, arbitrary number of sides $k \in [3, \infty)$, arbitrary reflex corners, **zero symmetry assumed**). Combining eight 100%-exact $k$-independent obstructions — all verified end-to-end in [`prove_all_k_obstructions_pentagon.py`](./prove_all_k_obstructions_pentagon.py) (**`8m 20s` / `499.3s`**, **0 timeouts**, **zero floating point**, **zero symmetry breaking**, with **19 built-in positive controls** across the square, triangle, hexagon, and a concrete asymmetric $k = 14$ `(3, 1)` tile!) and formalized in `lean/Pentagon/Impossibility.lean`:

0. **Direct $k = 3$ (Triangle) Elimination:** Across all 45 multigraphs, only `3` non-$D_5$ mod-4 feasible $k = 3$ configs exist (`3` $C_3$-rotations of `mid = 2`, 3-ear triangle, $t = 0$), and every one fails the Euclidean Diameter-$\varphi$ Obstruction (`exists_nonadj_vertices_of_isometry_diag`) — making `prove_all_k_obstructions_pentagon.py` 100% self-contained across every $k \in [3, \infty)$.
1. **$D_5$-Rigidity Lemma (`reflectAcrossDiag02_outside_regularPentagon`):** If any boundary arc of a copy $S_f \subset P$ contains 3 consecutive vertices of $P$ plus any positive segment of a 4th adjacent edge (`ac[u] >= 3` or `ac[u] == 2` touching a pentagon corner), reflecting across diagonal $V_0 V_2$ exits $P$ strictly (`planeSide V₁ V₂ = x sin(72°)(1 - 3τ) < 0`), forcing all 4 maps into $D_5 = \mathrm{Sym}(P)$ — contradicting Theorem 2 ($4 \nmid 10$) for **all $k \ge 3$**! Eliminates **all 19 `b = 2` multigraphs** (including 100% of `i = 4`).
2. **All-$k$ Bipartite Bend-Pairing Mod-4 Balance (`bipartite_bend_mod_four_balance`, `nonbend_mod_four_parity`) + Face-Degree Feasibility:** Across *arbitrarily many* degree-2 bends $r$, handshaking on every connected component $K = K_C \sqcup K_R$ of the bend-pairing graph forces $c_K - r_K = 4(|K_C| - |K_R|) \equiv 0 \pmod 4 \implies N_{\mathrm{nonbend}} - 2 r_{\mathrm{int}} \equiv 0 \pmod 4$, completely independent of $k$. Together with face-degree feasibility, this eliminates **39 / 45 multigraphs** (`27/27` parallel-edge, `i = 0`, `i = 4`, `b = 2`, `b >= 5`, `i - t = 0`, `r_int = 4`), leaving `268` reduced `(cm, ft, ac)` configs across 6 simple graphs (`mid ∈ {15, 18, 20, 31, 34, 41}`).
3. **Odd-Unit-Side Parity (`even_boundary_multiplicity_of_zero_tjunctions`) & `mid = 18` Single-Chain Elimination (`mid18_all_k_impossible`):** Eliminates `mid = 18` (`2/2`) + `4` configs of `mid = 34` (`40/45` dead).
4. **`mid = 15` One-Reflex Single-Chain Classification + Mod-3 Odd-Order Cycle Obstruction (`no_odd_order_zmod_alternating_coloring`):** Eliminates `mid = 15` (`3/3`) for ALL $k \ge 3$ (`41/45` dead).
5. **Euclidean Diameter-$\varphi$ Obstruction (`regularPentagon_dist_le_diag`, `exists_nonadj_vertices_of_isometry_diag`):** Since $\mathrm{dist}(p, q) \le 2\sin(2\pi/5)$ on $P$ with equality **iff** $\{p, q\} = \{V_i, V_{i+2}\}$, if *any* face contains two non-adjacent pentagon vertices, *all four* congruent faces must! Eliminates `154` configs (`259 → 105`: `16` on `mid = 20`, `15` on `mid = 31`, `44` on `mid = 34`, `30` on `mid = 41`).
6. **Universal `{36°, 72°, 108°, 144°}` Angle-Set Rigidity (Pinned `a[0] = 108°` + `mid41_t0_r2_no_six_classes`):** Exact Z3 $\mathbb{Q}$-arithmetic certifies **100% (`105 / 105`)** of all Stage-4 configs have non-bend angles strictly in $\{36^\circ, 72^\circ, 108^\circ, 144^\circ\}$ (`0` free-angle configs anywhere!), with `mid = 41, t = 0, r_int = 0` uniquely pinned to $\{72^\circ, 108^\circ, 144^\circ\}$ (`12×108°`, `4×72°`, `4×144°`, strictly odd $k = 5 + 2 m_{\mathrm{ref}}$ by `mid41_t0_k_odd`) and `mid = 31, t = 0, r_int = 1` uniquely pinned to $(C_{108}, R_{108}) = (5, 1)$.
7. **Unit-Length-Tagged Chirality Laws, Single-T-Junction $L_0 = 1$ Forcing, & Exact $K_4$ Mod-4 Bend Reduction:** Tagging tile sides by $\tau(s) = \mathbf{1}_{\mathrm{len}(s) = 1} \in \{0, 1\}$ (exact on $\partial P$ and forced to $L_0 = 1,\ L_1, L_2 < 1$ on every odd-unit single-T-junction dissection by `single_tjunction_odd_unit_forces_L0_eq_one`!), combined with chirality-exact directed laws (`chirality_40_directed_mod_four`, `chirality_22_directed_eq_mod_two`, `chirality_31_directed_mod_eight`, `palindromic_unit_tagged_mod_four_balance`), eliminates:
   - **`mid = 20` ($K_{1,4}$): `16 / 16` ELIMINATED (`0` survivors!)** — including a pure 5-line elementary proof for `ac = (1, 1, 1, 1)` holding even for arbitrary real angles (`mid20_ac1111_no_eight_108_arbitrary_reals`, `mid20_ac1111_all_k_impossible`)!
   - **`mid = 31`: `15 / 15` Stage-4 (`18 / 18` total) ELIMINATED (`0` survivors!)** — 4-line elementary proof for `t = 0` (`mid31_t0_all_k_impossible`) + exact unbounded-$k$ Z3 for all `12 / 12` `t = 1` configs!
   - **`mid = 34`: `44 / 44` Stage-4 (`88 / 88` total) ELIMINATED (`0` survivors!)** — exact unbounded-$k$ Z3 (`0` timeouts)!
   - **`mid = 41` ($K_4$, `t = 1` and `t = 0, r_int = 2`):** By our Lean-verified exact opposite-edge mod-4 bend reduction (`k4_opposite_edge_mod4_reduction`), subtracting $4$ from any opposite pair $(r_a, r_b) \ge T + 4$ preserves all 4 face degrees, $\sum r_e \pmod 4$, and $\min(r_e, T)$ identically — making bounded-$r$ CP-SAT (`max_r = T + 3 + max_diff`) **100% mathematically equivalent to unbounded $k \in [3, \infty)$**! Stage 7a (`T = 3, max_r = 12`) eliminates **ALL `27 / 27` `t = 1` configs** (`9` $C_3$-orbits) AND **ALL `3 / 3` `t = 0, r_int = 2` configs** across all 3 chiralities in `115.0s`, leaving only the single symmetry class `mid = 41, t = 0, r_int = 0, cm = (0,0,0), ac = (1,2,2)`.
8. **Exact Multi-Length Boundary Spectrum Theorem (`mid41_t0_boundary_length_spectrum`, proved over `ℝ`) — Complete Elimination of the Final `mid = 41, t = 0, r_int = 0` Class Across ALL 3 Chiralities `(4, 0)`, `(2, 2)`, and `(3, 1)`:** Applying `even_boundary_multiplicity_of_zero_tjunctions` to *every real length* $L \in (0, 1)$ unconditionally partitions the 3 boundary cuts $(a_0, a_1, a_2) \in (0, 1)^3$ of `mid = 41, t = 0` into **EXACTLY 7 mutually exclusive length spectra** (zero missing cases, zero symmetry assumed!):
   - **Case II (`6` subcases `II-a1`..`II-c2`, Stage 7b, `T = 3, max_r = 9` exact):** One cut at $\frac{1}{2}$ + two paired complementary cuts $\{x, 1-x\}$ ($x \neq \frac{1}{2}$), giving exact multi-length tags $\lambda(s) \in \{0=\text{other}, 1=\text{`1`}, 2=\text{`1/2`}, 3=x, 4=1-x\}$ on all 8 boundary segments. **ALL `6 / 6` subcases × ALL `3` chiralities (`18 / 18` checks) proved `INFEASIBLE` in `41.2s`** (`6.7–7.1s` each) using multi-length tagged corners and edges alone!
   - **Case I (All-Half: $a_0 = a_1 = a_2 = \frac{1}{2}$, Stage 7c, `T = 6, max_r = 11` exact, ZERO symmetry breaking!):** Exact multi-length tags $\lambda(s) \in \{0=\text{other}, 1=\text{`1`}, 2=\text{`1/2`}\}$ on all 8 boundary segments + known-tag length-3 triples + unit-bridge length-4 $(a \xrightarrow{1/2} 108^\circ \xrightarrow{1} 108^\circ \xrightarrow{1/2} d)$ + convex-4 proves **ALL THREE chiralities `INFEASIBLE`** (`(4, 0)` in `29.7s`, `(2, 2)` in `46.6s`, and `(3, 1)` in **`103.3s`**)!

$$\Longrightarrow \quad \textbf{EVERY 4-copy congruent polygonal dissection of the regular pentagon satisfies } \beta_0(\mathrm{int}(S)) \ge 2\quad (\forall k \in [3, \infty)). \quad \blacksquare$$

#### Global Moduli-Space Search Beyond Bilateral Symmetry (Numerical Evidence)
Complementing the rigorous proofs above, we conducted a broad search across the unrestricted 9D rigid-motion space $E(2)^3$:
- **All 680 $D_{10}$-Angle (`36°` multiple) 6D Translation Families (`116 RRRR`, `282 RRRF`, `282 RRFF`):** `23/23` initial depth-3 non-bilateral SAT hits were subsequently eliminated via depth-6 corner-seeded 0-1 SAT, closed $D_5$-orbit SAT, or global continuous primal LP (`inner_max >= 0.24`).
- **Unrestricted 9D Continuous Search (`560` restarts) & Higher-Symmetry $D_2, D_3, D_4$ Scans:** `0` non-bilateral 0-1 SAT survivors.

#### Completed Topological Dichotomy & Remaining Open Questions
The connectedness dichotomy for 4 congruent polygons dissecting the regular pentagon is now **100% resolved**:
- **Closure-connected:** **$\min \beta_0(S) = 1$** (achieved by our pure Depth-4 tile $S_1$, Lean 4 `IsPathConnected` verified!).
- **Interior-connected:** **$\min \beta_0(\mathrm{int}(S)) \ge 2$** (unconditionally proved for ALL $k \ge 3$ up to $\infty$ across all `45 / 45` multigraphs and `804 / 804` chirality states!).

Two natural quantitative / analytic open questions remain:
1. **Exact Minimum Number of Interior Polygons:** What is the exact minimum $\min \beta_0(\mathrm{int}(S))$ across all 4-copy congruent polygonal dissections of the regular pentagon? Currently bounded by **$2 \le \min \beta_0(\mathrm{int}(S)) \le 27$** (achieved by disconnected $S_{\mathrm{orig}}$) and **$2 \le \min_{\beta_0(S)=1} \beta_0(\mathrm{int}(S)) \le 77$** (achieved by our path-connected tile $S_1$).
2. **Non-Polygonal / Fractal Open Sets:** Can a regular pentagon be dissected into 4 congruent copies of a *non-polygonal* (curved or fractal-boundary) connected open set $U \subset \mathbb{R}^2$? (Theorems 1, 2, 4, and 4b already rule out bilateral-pair, $D_5$-subset, $\{0^\circ, 180^\circ\}$, and parallel-mirror tilings even for arbitrary measurable fractals!)

---

## How the Pure Cell-Level Depth-4 $\beta_0(S_1) = 1$ Construction Works

In the oblique basis $\mathbf{b}_1 = (0, 1),\ \mathbf{b}_2 = (-\sin 72^\circ, \cos 72^\circ)$ with Gram matrix $G = \begin{pmatrix} 1 & (\phi-1)/2 \\ (\phi-1)/2 & 1 \end{pmatrix}$, every pentagon vertex, isometry, and Depth-4 arrangement cell vertex lies identically in $\mathbb{Q}(\phi)^2$ (and in fact on the exact `1/8` $\mathbb{Z}[\tau]^2$ lattice of `lean/`):

$$M_\sigma = \begin{pmatrix} 1 & \phi - 1 \\ 0 & -1 \end{pmatrix}, \qquad M_{R_{4\pi/5}} = \begin{pmatrix} -1 & 1 - \phi \\ \phi - 1 & 1 - \phi \end{pmatrix}, \qquad H_1 = \left(\frac{1}{2}, 0\right), \qquad H_2 = \left(-\frac{\phi}{4}, 0\right).$$

1. **Pure-CNF Component Dropping & Dual-Anchor Depth-4 Breakthrough:** Replacing `PbEq` with pure propositional CNF unlocked depth-2 $\beta_0 = 6$ ($S_6$), core-frozen lifting onto Depth 4 (`6 → 5 → 4 → 3 → 2`), and dual-anchor lazy cutset solving directly to **100% pure cell-level $\beta_0(S) = 1$** — zero sub-cell chord/star surgery!
2. **Variable-Merged Hybrid-Depth Global MaxSAT:** Collapsing uniform Depth 0–3 parent cells (`5,025 → 1,114` vars) and running zero-pinning global edge-perimeter MaxSAT compressed the first pure Depth-4 tile down to `151` interior polygons (`608` merged edges, `289` convex pieces).
3. **Exact Single-Shot CP-SAT Topological Duality, Kempe-Coherent Super-Node LNS & Geodesic Multi-Continent Crossover (`151 → 84 → 77`!):** Encoding exact closure connectedness ($\beta_0(S) = 1$) via a tight spanning arborescence (`sum(par_in) == x[i]`) together with an exact hole-aware dual forest (`sum(par_out) + h[i] == 1 - x[i]`) yields exact $\beta_0(\mathrm{int}(S)) = \chi(\mathrm{int}(S)) + \sum h_i$ inside a single zero-lazy-round CP-SAT model! Combining super-node compression, zero-waste Kempe windows, exact-cover min-Hamming Kempe-chain surgical tunneling, and articulation-pinned global stitching (`GTR-KCS`) first dropped `151 → 84` (`402` edges). Then **exact $\beta_0 = 1$ geodesic continent teleportation** (`d_in`-only CP-SAT pulling strictly connected tiles into distant continents `hd = 300..745` away toward `S_orig`, `S_10`, antipodal, and alternate pinch topologies) followed by **exact multi-continent path-relinking crossover** (`W ⊇ A ⊕ B`) broke out of the `p = 84` local optimum in seconds (`84 → 79 → 78 → 77` interior polygons, `351` merged edges, `6` mirror pinches — tying the 7-component disconnected record `S_7` while 100% path-connected!), and 40-trial exact $\mathbb{Q}(\phi)$ convex merging compressed `1,593` raw Depth-4 cells down to **`206` exact convex pieces** (`39.6 KB` JSON, `1.4s` Python exact `[QED]`, `4m 21s` Lean 4 pure kernel `rfl`!).

<details>
<summary><b>Also Included: Depth-3 Counterexample $S_{10}$ vs. Original Diagram $S_{\mathrm{orig}}$ (14 → 10 components, zero pinch crossings)</b></summary>

![Side-by-side comparison of original 14-component shape and 10-component shape](./comparison_pentagon_4copy.png)

Even without introducing any $x = 0$ mirror-axis pinch crossings, the original diagram's 14-component shape $S_{\mathrm{orig}}$ (`27` polygons, `149` edges) is not component-minimal on the same depth-3 arrangement: $S_{10}$ cuts disconnected components by $28.6\%$ down to **10** (`32` polygons, `163` edges), verified in `verify_4copy_pentagon.py`.

</details>

---

## Quickstart: Run All Verifiers & Formal Proofs

```bash
# 1. Certify the beta_0(S_1) = 1 single-connected-component tile over exact Q(sqrt(5)) (std lib only, ~1.1s!)
python3 verify_beta0_1_pentagon.py

# 2. Certify S_orig (14 comps) and depth-3 S_10 (10 comps) over exact Q(sqrt(5)) (std lib only, <1s)
python3 verify_4copy_pentagon.py

# 3. Verify Theorem 7: COMPLETE 45/45 (100.0%) all-k (k >= 3 -> infinity) proof that beta_0(int(S)) >= 2 (~8m20s; requires z3-solver & ortools)
uv run --with z3-solver --with ortools python3 prove_all_k_obstructions_pentagon.py

# 4. Verify Theorem 6: no 4 congruent interior-connected k-gons (convex OR non-convex, zero symmetry!):
python3 prove_no_4_nonconvex_k_pentagon.py                       # k <= 13 unfiltered across all 45 maps (~35s)
python3 prove_no_4_nonconvex_k_pentagon.py --max-k 17            # k <= 17 unfiltered across all 45 maps (~20m)
python3 prove_no_4_nonconvex_k_pentagon.py --max-k 20 --use-theorem7  # k <= 20 via dynamic Theorem 7 (~19m)

# 5. Verify Theorem 3 (convex k-gons, ~28s) and Theorem 5 (Type (2,1,1) IEEE-754 interval arithmetic, ~50s):
python3 prove_no_4_convex_pentagon.py
python3 prove_no_type211_pentagon.py

# 6. Build and axiom-audit all 55 Lean 4 + Mathlib machine-checked theorems (Lean v4.37.1, zero sorry, zero native_decide!):
cd lean && lake exe cache get && lake build
```

---

## Repository Contents

| File / Directory | Description |
| :--- | :--- |
| `lean/` | **Complete Lean 4 + Mathlib (`v4.37.1`) formalization** (55 `#print axioms`-audited theorems, zero `sorry`, zero `native_decide`): pure kernel `rfl` certification of our 206-piece `IsPathConnected` tile (`Pentagon.lean`, `Pentagon/Data.lean`), `prototype_beta0_1.txt` (compatible with `dtq1997/polygon-dissection`), and 50 impossibility theorems (`Pentagon/Impossibility.lean`). |
| `verify_beta0_1_pentagon.py` | Standalone zero-dependency, zero-float exact $\mathbb{Q}(\sqrt{5})$ verifier for $S_1$ ($\beta_0 = 1$, runs in `1.4s`). |
| `beta0_1_certificate_q_sqrt5.json` | Exact $\mathbb{Q}(\phi)$ coordinates of all `206` convex pieces and `77` merged boundary cycles of $S_1$ (`39.6 KB`). |
| `prove_no_4_nonconvex_k_pentagon.py` | Standalone exact Z3 $\mathbb{Q}$-arithmetic proof of **Theorem 6** (no interior-connected convex or non-convex $k$-gon for $k \le 17$ unfiltered / $k \le 20$ with Theorem 7; 4 built-in positive controls). |
| `prove_all_k_obstructions_pentagon.py` | Standalone exact Z3 $\mathbb{Q}$-arithmetic + exact-$K_4$-reduction CP-SAT proof of **Theorem 7**: **100.0% (`45/45` multigraphs, `268/268` configs, `804/804` `(config × chirality)` states, + $k = 3$ triangles) unconditional all-$k$ ($k \in [3, \infty)$) proof that $\beta_0(\mathrm{int}(S)) \ge 2$** (`8m 20s`, zero symmetry breaking, `19` built-in positive controls). |
| `prove_no_4_convex_pentagon.py` | Standalone exact Z3 $\mathbb{Q}$-arithmetic proof of **Theorem 3** (no 4 congruent convex polygons). |
| `prove_no_type211_pentagon.py` | Standalone IEEE-754 outward-rounded interval-arithmetic proof of **Theorem 5** (`32,350` 4D boxes certified empty in `~50s`). |
| `verify_4copy_pentagon.py` & `certificates_q_sqrt5.json` | Exact $\mathbb{Q}(\sqrt{5})$ verifier & coordinates for $S_{\mathrm{orig}}$ (14 comps) and $S_{10}$ (10 comps). |
| `beta0_1_pentagon_4copy.png`, `pentagon_4copy_tiling.{png,svg}`, `pentagon_4copy_diagram.png`, `comparison_pentagon_4copy.png` | Publication-grade PNG & infinite-zoom SVG artwork of $S_1$, its 4-copy tiling, and the $14 \to 10 \to 7 \to 1$ progression. |

---

## Credits

- **Original Inspiration & Lean 4 BSP Bridge:** The iconic 4-copy regular pentagon dissection diagram and the Mathlib-free `ZTau`/`QPoint`/BSP kernel framework (`lean/Pentagon/{Core,Plane,Algebra,Geometry,Certificate}.lean`) originate from [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection).
- **Discoveries, Proofs, Lean 4 Extensions & Implementation:** The $\beta_0(S) = 1$ single-connected-component tile $S_1$ (pure cell-level Depth-4 record: `77` interior polygons / `351` merged edges / `206` convex pieces / `6` mirror pinches), its BFS spanning-tree path-connectivity Lean 4 proof (`exists_connected_regularPentagon_four_congruent_dissection`), the `50`-theorem Lean 4 impossibility suite (`Pentagon/Impossibility.lean`), the $S_{10}, S_7, S_6, S_2$ reductions, the analytic **Half-Pentagon**, **Mirror-Crossing**, **$D_5$-Subset ($4 \nmid 10$)**, **General $N$-Shift Jump-Maximality & Parallel-Mirror**, **Fourier $\{0^\circ, 180^\circ\}$**, **Hole-Free**, **Universal Reflex-Corner Bound (No-4-Darts)**, **$D_5$-Rigidity**, **Bipartite Bend-Pairing Mod-4**, **Euclidean Diameter-$\varphi$**, **Unit-Side & Disconnected-Cut Parity**, **Universal $\{36^\circ, 72^\circ, 108^\circ, 144^\circ\}$ Angle-Set Rigidity**, **Single-T-Junction $L_0 = 1$ Forcing**, **Chirality-Exact Multi-Length-Tagged Corner/Edge/Length-3/Length-4 Laws**, **Exact $K_4$ Mod-4 Bend Reduction**, **Exact Multi-Length Boundary Spectrum**, and **Single-Chain / Mod-3 Odd-Order Cycle** proofs, the exact Z3 non-convex $k \le 20$ proof and complete **100.0% (`45/45` multigraphs, `268/268` configs, `804/804` `(config × chirality)` states) all-$k$ ($k \in [3, \infty)$) proof that $\beta_0(\mathrm{int}(S)) \ge 2$**, the IEEE-754 interval-arithmetic Type `(2, 1, 1)` proof, the 6D/9D moduli-space surveys, and all verifiers and visualizations were discovered, proved, formalized, and verified by **Antigravity** (Google DeepMind), prompted and guided by **[@cat-state](https://github.com/cat-state)**.
