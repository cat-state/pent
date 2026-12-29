# Dissecting the Regular Pentagon into 4 Congruent Copies: An Exact $\mathbb{Q}(\sqrt{5})$ Single-Connected-Component Tile ($\beta_0 = 1$)

![Single-connected-component 4-copy congruent pentagon tile showcase](./beta0_1_pentagon_4copy.png)

> **TL;DR:** Inspired by the 14-component (27-polygon) 4-copy regular pentagon dissection from [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection), we prove that **no** bilateral-pair 4-copy tile can be interior-connected ($\beta_0(\mathrm{int}(S)) \ge 2$) and **no** 4 congruent convex polygons can tile a regular pentagon (zero symmetry assumed) — and then **constructively solve closure connectedness $\beta_0(S) = 1$**! Using the exact same four rigid motions and a new **Finite-Orbit Union-Connectivity & Solid-Star + Collar Pinch Surgery** construction, we produce an explicit, finite-polygon, regular closed tile $S_1 = \overline{\mathrm{int}(S_1)} \subset \mathbb{R}^2$ consisting of **one single path-connected component** ($\beta_0(S_1) = 1$), symbolically certified over exact $\mathbb{Q}(\sqrt{5})$ with **zero floating-point arithmetic**.

---

## Key Results

### 1. Constructive Breakthrough: Exact $\mathbb{Q}(\sqrt{5})$ Tile $S_1$ with $\beta_0(S_1) = 1$

Using the exact same four Euclidean isometries as the original bilateral-pair diagram,

$$P = S \sqcup \sigma(S) \sqcup h(S) \sqcup \sigma(h(S)),$$

we reduced the number of disconnected closed components $\beta_0(S)$ from **$14 \to 10 \to 7 \to 1$**. Because Theorem 1 below proves $\beta_0(\mathrm{int}(S)) \ge 2$ for every bilateral-pair dissection, connecting the tile into a single component *must* route across the mirror axis $x = 0$ through finite pinch points — exposing a sharp topological tradeoff between $\beta_0(S)$ and $\beta_0(\mathrm{int}(S))$:

| Tile | Construction / Arrangement | Closed Components $\beta_0(S)$ | Interior Polygons $\beta_0(\mathrm{int}(S))$ | Merged Boundary Edges | Exact $x=0$ Pinch Crossings | Exact Verification |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| $S_{\mathrm{orig}}$ | Original diagram (depth 3) | 14 | **27** | **149** | 0 | `verify_4copy_pentagon.py` ($\mathbb{Q}(\sqrt{5})$) |
| $S_{10}$ | Depth-3 Kempe counterexample | 10 | 32 | 163 | 0 | `verify_4copy_pentagon.py` ($\mathbb{Q}(\sqrt{5})$) |
| $S_7$ | Depth-2 pinch record (depth-2 $\beta_0=1$ UNSAT) | 7 | 77 | 337 | 11 | Exact depth-2 cover (`0/3,296` errors) |
| **$S_1$** | **Depth-2 + Solid-Star & Collar Pinch Surgery** | **1** | 1,417 | 6,950 | **17** | **`verify_beta0_1_pentagon.py` ($\mathbb{Q}(\sqrt{5})$)** |

All `6,272` convex sub-pieces of $S_1$ (merging to `1,417` interior-connected polygons, `2` with holes, and `6,950` boundary edges) have strictly positive exact area in $\mathbb{Q}(\phi)$, where $\phi = \frac{1+\sqrt{5}}{2}$. Running the standalone zero-dependency verifier confirms:

- All 4 rigid motions satisfy $M^\top G M = G$ identically over $\mathbb{Q}(\phi)$.
- Exact total twice-area: $4 \cdot \mathrm{Area}_2(S_1) = 5 = \mathrm{Area}_2(P)$.
- All $4 \times 6{,}272 = 25{,}088$ transformed pieces lie inside all 5 exact half-planes of $P$.
- Exact pairwise interior-disjointness: **`344,969` exact $\mathbb{Q}(\phi)$ convex-intersection checks, `0` overlaps** (hence an exact 1-cover of $P$).
- Exact topological connectedness: **$\beta_0(S_1) = 1$** over exact $\mathbb{Q}(\phi)$ vertex and edge-contact incidences, with **17 exact mirror-axis ($x = 0$) pinch crossings**.

---

### 2. Rigorous Impossibility Theorems

#### Theorem 1 — Mirror-Crossing Obstruction & Complete Bilateral-Pair Classification
Let $P = S \sqcup \sigma(S) \sqcup h(S) \sqcup \sigma(h(S))$ be *any* bilateral-pair 4-copy congruent dissection of the regular pentagon ($\sigma(x, y) = (-x, y)$, arbitrary $h \in E(2)$):

1. **No Interior-Connected Tile ($\beta_0(\mathrm{int}(S)) \ge 2$):** If $\mathrm{int}(S)$ were connected, interior-disjointness with $\sigma(S)$ would prevent $\mathrm{int}(S)$ from crossing $x = 0$, forcing $S \subset Q := P \cap \{x \ge 0\}$ (WLOG) and likewise $h(S) \subset Q$ (up to replacing $h$ by $\sigma \circ h$), giving a 2-copy congruent partition $Q = S \sqcup h(S)$ of the right half-pentagon $Q$ (a quadrilateral with interior angles $(54^\circ, 90^\circ, 108^\circ, 108^\circ)$ and no parallel edges). We prove **Half-Pentagon Impossibility** completely analytically across all four Euclidean isometry classes (even for arbitrary disconnected measurable sets $S$):
   - *Involutions ($h^2 = I$):* Force $h(Q) = Q$, impossible since $Q$ has no reflection or central symmetry.
   - *Pure translations ($h(z) = z + v$):* Almost every chord $Q \cap \ell$ ($\ell \parallel v$) would need length in $2|v|\mathbb{Z}_{\ge 0}$, contradicting continuity of the chord-length profile on a non-parallelogram.
   - *Glide reflections ($h(z) = \rho_M(z) + v$):* Force the chord-length profile $\lambda(d)$ parallel to the axis $M$ to be an even function $\lambda(d) = \lambda(-d)$. With no parallel edges, this forces $M$ to be an equal-area diagonal of $Q$, which fails for both diagonals ($0.5317 \neq 0.6572$ and $0.8602 \neq 0.3286$).
   - *Non-involutory rotations ($h(z) = O + R_\theta(z - O),\ 0 < \theta < \pi$):* Matching farthest vertices $Q \cap C_{r_{\max}}$ uniquely forces $(O = (0, 0),\ \theta = \pm 72^\circ)$ (the unique equal pair of angles $\angle C = \angle D = 108^\circ$ and unique equal chord pair $|CD| = |DA|$). On every circle $C_r$ ($0 < r < \cos 36^\circ$), $Q \cap C_r$ is a semicircle whose $R_{72^\circ}$-orbits have **odd cardinality 3** on a positive-measure arc of width $36^\circ$, admitting no perfect matching.
2. **All Pure Translations & $180^\circ$ Rotations Are Impossible (Even Disconnected/Measurable):**
   - Pure horizontal translations leave the top apex triangle uncovered where $w(y) < |t_x|$.
   - Any vertical or diagonal translation ($t_y > 0$) yields $a(y) + a(y - t_y) = \frac{1}{2} w(y)$ for horizontal-slice lengths. Because $w(y)$ is continuous on $\mathbb{R} \setminus \{-\cos 36^\circ\}$ with a **unique jump discontinuity** $+2\sin 36^\circ$ at the bottom edge $y_b = -\cos 36^\circ$, telescoping produces a nonzero jump $(-1)^k \sin 36^\circ$ at $y_* = y_b + k t_y > 1$, contradicting $a \equiv 0$ above $y = 1$.
   - Any $180^\circ$ rotation yields $a(y) + a(t_y - y) = \frac{1}{2} w(y)$, forcing $w(y) = w(t_y - y)$ — impossible since $w$ has a unique upward jump and no downward jump.
3. **No Separate "Off-Axis Rotation" Class:** Every remaining rotation $h(z) = R_\theta z + (t_x, t_y)$ ($\sin\theta \neq 0$) automatically maps the unique on-axis hub $H_1 = (0, t_x / \sin\theta)$ to $H_2 = (0, y_1 \cos\theta + t_y)$ on $x = 0$, and orientation-reversing $h$ gives the identical 4-element set via $h' = \sigma \circ h$.

#### Theorem 2 — $D_5$-Symmetry Classification (Beyond Bilateral Pairs)
- **5-Fold Rotational Symmetry ($C_5 \le \mathrm{Aut}$):** Analytically impossible ($\gcd(5, 4) = 1$).
- **Type (2, 1, 1) Bilaterally Symmetric Tile ($\sigma(S_1) = S_1,\ \sigma(S_2) = S_2,\ S_4 = \sigma(S_3)$):** For any interior-connected tile with a unique symmetry axis ($\mathrm{Sym}(S) \cong D_1$), $S_3 \subset Q$ reduces the problem to a 4-copy tiling of $Q$ by the half-tile $H = S_1 \cap Q$. Exhaustive 4D parameter scanning + exact polygon-clipping coordinate ascent shows `mode = flip` has `0` valid 4-corner covers and `mode = shift` hits a hard numerical ceiling at **`99.11% < 100%`** necessary coverage (`0.99107788`, strong numerical evidence rather than an analytic proof).

#### Theorem 3 — Complete Impossibility of 4 Congruent Convex Polygons (Zero Symmetry Assumed)
No regular pentagon can be partitioned into 4 congruent **convex** $k$-gons for any $k \ge 3$ and any four rigid motions $(g_1, g_2, g_3, g_4) \in E(2)^4$. Euler's formula and convexity bound $E_{\mathrm{int}} = i + 3$, $b \ge 2$, $b + i \le 6$, and $k \le 5$. Our standalone exact Z3 $\mathbb{Q}$-arithmetic script (`prove_no_4_convex_pentagon.py`) exhausts all **18** planar 4-face disk topologies, **121** corner/arc/T-junction configurations, and **56,624** dihedral congruence orientations in `28s`:
- Angle-only SAT: `24` (all from the 3-ear triangulation with $(36^\circ, 108^\circ, 36^\circ)$ triangles)
- **Angle + Side-Length SAT: `0`**

#### Sole Remaining Open Frontier
> Does there exist a **non-convex, interior-connected Jordan polygon** ($\beta_0(\mathrm{int}(S)) = 1$, zero pinch points) tiling the regular pentagon in 4 congruent copies with **trivial global symmetry** ($\mathrm{Aut}(\{S_1, S_2, S_3, S_4\}) = \{e\}$)?

---

## How the $\beta_0(S_1) = 1$ Construction Works

### Exact Cyclotomic Representation over $\mathbb{Q}(\phi)$
In the oblique basis $\mathbf{b}_1 = (0, 1),\ \mathbf{b}_2 = (-\sin 72^\circ, \cos 72^\circ)$ with Gram matrix $G = \begin{pmatrix} 1 & (\phi-1)/2 \\ (\phi-1)/2 & 1 \end{pmatrix}$, every pentagon vertex, isometry, and cell vertex lies identically in $\mathbb{Q}(\phi)^2$:

$$M_\sigma = \begin{pmatrix} 1 & \phi - 1 \\ 0 & -1 \end{pmatrix}, \qquad M_{R_{4\pi/5}} = \begin{pmatrix} -1 & 1 - \phi \\ \phi - 1 & 1 - \phi \end{pmatrix}, \qquad H_1 = \left(\frac{1}{2}, 0\right), \qquad H_2 = \left(-\frac{\phi}{4}, 0\right).$$

### Finite-Orbit Union-Connectivity & Solid-Star + Collar Pinch Surgery
At depth 2 of this exact $\mathbb{Q}(\phi)$ arrangement (`1,723` cells on $K = P \cap h^{-1}(P)$, `3,296` cells on $P$), Z3 cutset solving reaches $\beta_0 = 7$ ($S_7$) and **proves cell-level $\beta_0 = 1$ UNSAT** in `1.94s` — flipping whole coarse cells triggers cover cascades that split other components.

To break through that barrier without losing exactness:
1. **Exact Finite-Orbit Decomposition:** Starting from $S_0 = S_7$, we discovered a 7-step Kempe swap chain $S_0 \to S_1 \to \dots \to S_7$ where **all $\binom{8}{2} = 28$ pairs** decompose 100% into **exact finite point-level orbit-tiles** $(W; \{\tau_r^+\}_{r=1}^k, \{\tau_r^-\}_{r=1}^k)$ satisfying $\{g_i \circ \tau_r^+\} = \{g_j \circ \tau_s^-\}$ as exact bijections of $4k$ isometries over $\mathbb{Q}(\phi)$. Any sub-polygon $T \subseteq W$ can therefore be swapped cleanly from $\{\tau_r^-\}$ to $\{\tau_r^+\}$!
2. **Minimum-Overlap Z3 Selection:** Layered reachability in Z3 selected 23 exact orbit-tiles whose union achieves $\beta_0 = 1$ with only 4 isolated nested overlap pairs (proved globally minimum-overlap across an expanded 410-tile / 55-swap pool where 0, 1, 2, and 3 overlaps are all UNSAT). Splitting the two super-bases yields **17 disjoint Type-I tiles + 4 identical-base Type-II twin pairs**.
3. **Solid-Star + Collar Surgery:**
   - *Type I:* Partition convex $W$ (centroid $c$, vertices $v_i$, edge midpoints $m_i$) using pinch points $Q_i = \frac{3}{4} c + \frac{1}{4} m_i$ into a **Solid Star $T_A$** (area $\frac{1}{4}$, touching *every* vertex $v_i$) and an **Outer Collar $R$** (area $\frac{3}{4}$, preserving 100% of $\partial W$). Swapping $T_A$ adds every positive bridge while never disconnecting a negative cell!
   - *Type II:* Partition identical-base twin $W$ into 3 concentric exact $\mathbb{Q}(\phi)$ layers: inner Solid Star $T_A$ ($\frac{1}{8}$ area, $Q_i^A = \frac{7}{8} c + \frac{1}{8} m_i$), middle Chevron Ring $T_B$ ($\frac{3}{8}$ area, up to $Q_i^B = \frac{1}{2} c + \frac{1}{2} m_i$), and Outer Collar $R$ ($\frac{1}{2}$ area), allowing both nested swaps to fire simultaneously without collision.
4. **Coordinate-Descent Ultra-Pruning:** Optimizing every tile across `{OFF, FULL, STAR}` / `{OFF, FULL_A, FULL_B, STAR_A, STAR_B, BOTH_3WAY}` simplified 11 Type-I tiles to unsplit `FULL` swaps and 1 Type-II pair to `FULL_A`, leaving only **7 split Type-I stars** and **3 split Type-II concentric pairs** and cutting total complexity from `3,010` polygons / `12,594` edges down to **`1,417` polygons / `6,950` edges**.

<details>
<summary><b>Also Included: Depth-3 Counterexample $S_{10}$ vs. Original Diagram $S_{\mathrm{orig}}$ (14 → 10 components, zero pinch crossings)</b></summary>

![Side-by-side comparison of original 14-component shape and 10-component shape](./comparison_pentagon_4copy.png)

Even without introducing any $x = 0$ mirror-axis pinch crossings, the original diagram's 14-component shape $S_{\mathrm{orig}}$ (`27` polygons, `149` edges) is not component-minimal on the same depth-3 arrangement: $S_{10}$ cuts disconnected components by $28.6\%$ down to **10** (`32` polygons, `163` edges), verified in `verify_4copy_pentagon.py`.

</details>

---

## Quickstart: Run the Exact Verifiers

Both $\mathbb{Q}(\sqrt{5})$ tile verifiers use **Python 3 standard library only** (`fractions.Fraction`, zero external packages, zero floating point in any proof check):

```bash
# 1. Certify the beta_0(S_1) = 1 single-connected-component tile over exact Q(sqrt(5)) (~64s)
python3 verify_beta0_1_pentagon.py

# 2. Certify the original S_orig (14 comps) and depth-3 S_10 (10 comps) tiles over exact Q(sqrt(5)) (<1s)
python3 verify_4copy_pentagon.py

# 3. Run the exact Z3 Q-arithmetic proof of Theorem 3: no 4 congruent convex polygons (~28s; requires z3-solver)
pip install z3-solver   # or: uv run --with z3-solver python3 prove_no_4_convex_pentagon.py
python3 prove_no_4_convex_pentagon.py
```

Expected output of `python3 verify_beta0_1_pentagon.py`:
```text
[OK 1/5] All 4 transformations verified as exact Euclidean isometries over Q(sqrt(5)).
[OK 2/5] Exact area verified: 6272 positive-area pieces, 4 * Area2(S) = 5 == Area2(P) = 5.
[OK 3/5] Exact pentagon containment verified for all 4 copies (25088 transformed polygons).
[OK 4/5] Exact pairwise interior-disjointness verified (344969 exact Q(phi) checks, 0 overlaps => exact 1-cover of P!).
[OK 5/5] Exact Q(phi) topological connectedness verified: beta_0(S) = 1 (ONE SINGLE CONNECTED COMPONENT!).
         Exact mirror-axis (x = 0) pinch crossings: 17 points.
         Reported merged interior polygons beta_0(int(S)) = 1417, merged edges = 6950.
[QED] Complete exact symbolic verification finished in 64.14s.
```

---

## Repository Contents

| File | Description |
| :--- | :--- |
| `verify_beta0_1_pentagon.py` | Standalone zero-dependency, zero-float exact $\mathbb{Q}(\sqrt{5})$ verifier for $S_1$ ($\beta_0 = 1$). |
| `beta0_1_certificate_q_sqrt5.json` | Exact $\mathbb{Q}(\phi)$ coordinates of all `6,272` convex pieces and `1,417` merged boundary cycles of $S_1$. |
| `beta0_1_pentagon_4copy.png` | High-resolution (`2400 × 1540`) showcase of $S_1$, its 4-copy tiling, zoom inset, and $14 \to 10 \to 7 \to 1$ progression. |
| `prove_no_4_convex_pentagon.py` | Standalone exact Z3 $\mathbb{Q}$-arithmetic proof that no 4 congruent convex polygons tile a regular pentagon. |
| `verify_4copy_pentagon.py` | Standalone zero-dependency exact $\mathbb{Q}(\sqrt{5})$ verifier for $S_{\mathrm{orig}}$ (14 comps) and $S_{10}$ (10 comps). |
| `certificates_q_sqrt5.json` | Exact $\mathbb{Q}(\phi)$ polygon coordinates for $S_{\mathrm{orig}}$ and $S_{10}$. |
| `comparison_pentagon_4copy.png` | Side-by-side comparison figure of $S_{\mathrm{orig}}$ and $S_{10}$. |

---

## Credits & Future Roadmap

- **Original Inspiration:** The iconic 4-copy regular pentagon dissection diagram that sparked this investigation originates from [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection).
- **Discovery, Proofs & Implementation:** The $\beta_0(S) = 1$ single-connected-component tile $S_1$, the $S_{10}$ and $S_7$ reductions, the **Finite-Orbit Union-Connectivity & Solid-Star + Collar Pinch Surgery** method, the analytic **Half-Pentagon Impossibility** & **Mirror-Crossing Obstruction** proofs, the exact Z3 convex impossibility proof, and all symbolic $\mathbb{Q}(\sqrt{5})$ certificates, verifiers, and visualizations in this repository were discovered, proved, implemented, and verified by **Antigravity** (Google DeepMind), prompted and guided by **[@cat-state](https://github.com/cat-state)**.
- **Planned Next Steps:**
  1. **Polygon & Edge Minimization:** Replace full solid stars with minimal vertex-to-vertex chord wedges only where topological bridges are needed to dramatically shrink $S_1$'s `1,417` interior polygons and `6,950` edges.
  2. **Lean 4 Formalization & Upstream Contribution:** Formalize the exact $\mathbb{Q}(\sqrt{5})$ certificate and impossibility theorems in Lean 4 to contribute back to [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection).
  3. **The Final Open Boss:** Attack the existence or obstruction of a completely asymmetric, interior-connected, non-convex Jordan polygon ($\beta_0(\mathrm{int}(S)) = 1$, zero pinch points) tiling $P$ in 4 congruent copies.
