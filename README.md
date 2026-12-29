# Dissecting the Regular Pentagon into 4 Congruent Copies: An Exact $\mathbb{Q}(\sqrt{5})$ Single-Connected-Component Tile ($\beta_0 = 1$)

![Single-connected-component 4-copy congruent pentagon tile showcase](./beta0_1_pentagon_4copy.png)

> **TL;DR:** Inspired by the 14-component (27-polygon) 4-copy regular pentagon dissection from [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection), we prove a battery of exact impossibility theorems — **no** bilateral-pair tile can be interior-connected ($\beta_0(\mathrm{int}(S)) \ge 2$), **no** 4 congruent convex polygons can tile a regular pentagon (zero symmetry assumed), **no** combination of translations and $180^\circ$ half-turns can tile it (even for arbitrary disconnected measurable sets!), **no** 4-element $D_5$-symmetry subset can tile it ($4 \nmid 10$), and **no** interior-connected Type `(2, 1, 1)` bilaterally symmetric tile exists (100% certified by IEEE-754 outward-rounded interval arithmetic) — and then **constructively solve closure connectedness $\beta_0(S) = 1$**! Using the exact same four rigid motions on **pure Depth-4 $D_5$-arrangement cells** (**zero sub-cell surgery, zero chords, zero pinwheels, zero stars!**), we produce an explicit, finite-polygon, regular closed tile $S_1 = \overline{\mathrm{int}(S_1)} \subset \mathbb{R}^2$ consisting of **one single path-connected component** ($\beta_0(S_1) = 1$) with just **151 interior-connected polygons**, **608 merged edges**, and **289 convex $\mathbb{Q}(\phi)$ pieces** (a **9.4×** reduction in polygons and **21.7×** reduction in convex pieces from our original 1,417-polygon Solid-Star breakthrough!), symbolically certified over exact $\mathbb{Q}(\sqrt{5})$ with **zero floating-point arithmetic** in **`1.48s`**.

---

## Key Results

### 1. Constructive Breakthrough: Pure Cell-Level Depth-4 Exact $\mathbb{Q}(\sqrt{5})$ Tile $S_1$ with $\beta_0(S_1) = 1$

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
| **$S_1$ (current)** | **Pure Depth-4 $D_5$-Arrangement Cell-Level (Zero Surgery!)** | **1** | **151** | **608** | **289** | **7** | **`verify_beta0_1_pentagon.py` (`1.48s`)** |

All `289` compressed convex pieces of $S_1$ (assembled from `1,594` raw Depth-4 cells, merging to `151` interior-connected polygons and `608` boundary edges in a **`56.7 KB`** JSON certificate) have strictly positive exact area in $\mathbb{Q}(\phi)$, where $\phi = \frac{1+\sqrt{5}}{2}$. Running the standalone zero-dependency verifier confirms:

- All 4 rigid motions satisfy $M^\top G M = G$ identically over $\mathbb{Q}(\phi)$.
- Exact total twice-area: $4 \cdot \mathrm{Area}_2(S_1) = 5 = \mathrm{Area}_2(P)$.
- All $4 \times 289 = 1{,}156$ transformed pieces lie inside all 5 exact half-planes of $P$.
- Exact pairwise interior-disjointness: **`6,562` exact $\mathbb{Q}(\phi)$ convex-intersection checks, `0` overlaps** (hence an exact 1-cover of $P$).
- Exact topological connectedness: **$\beta_0(S_1) = 1$** over exact $\mathbb{Q}(\phi)$ vertex and edge-contact incidences, crossing the mirror axis $x = 0$ at just **7 exact pinch points**.

<details>
<summary><b>High-Resolution Artwork: 4-Corner Symmetry Diagram & Full-Bleed Tiling (PNG + Infinite-Zoom SVG)</b></summary>

![4-corner symmetry diagram of the single-connected-component pentagon tiling](./pentagon_4copy_diagram.png)

- Full-bleed `3200 × 3200` gallery PNG: [`pentagon_4copy_tiling.png`](./pentagon_4copy_tiling.png)
- Infinite-zoom `40 KB` vector SVG (zero internal triangulation seams): [`pentagon_4copy_tiling.svg`](./pentagon_4copy_tiling.svg)
- 4-corner symmetry diagram (`2400 × 2400`): [`pentagon_4copy_diagram.png`](./pentagon_4copy_diagram.png)

</details>

---

### 2. Rigorous Impossibility Theorems & Structural Obstructions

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

#### Theorem 2 — Complete Algebraic Impossibility of All $D_5$-Subset 4-Copy Tilings (1-Line Proof)
No regular pentagon can be partitioned into 4 congruent copies $P = \bigsqcup_{i=1}^4 g_i(S)$ (for *any* measurable set $S \subset \mathbb{R}^2$, even arbitrary disconnected fractals) using **any** 4-element subset $\{g_1, g_2, g_3, g_4\} \subset D_5 = \mathrm{Sym}(P)$ (all $\binom{10}{4} = 210$ combinations of rotations and/or reflections of $P$: `RRRR`, `RRRF`, `RRFF`, `RFFF`, `FFFF`):
- *Proof:* Summing $\sum_{i=1}^4 \chi_S(g_i^{-1} h(p)) = 1$ over all 10 elements $h \in D_5$ gives $4 \sum_{h \in D_5} \chi_S(h(p)) = |D_5| = 10$ for a.e. $p \in P$, impossible since $4 \nmid 10$. (In particular, $C_5$ rotational symmetry is impossible since $\gcd(5, 4) = 1$.) $\blacksquare$

#### Theorem 3 — Complete Impossibility of 4 Congruent Convex Polygons (Zero Symmetry Assumed)
No regular pentagon can be partitioned into 4 congruent **convex** $k$-gons for any $k \ge 3$ and any four rigid motions $(g_1, g_2, g_3, g_4) \in E(2)^4$. Euler's formula and convexity bound $E_{\mathrm{int}} = i + 3$, $b \ge 2$, $b + i \le 6$, and $k \le 5$. Our standalone exact Z3 $\mathbb{Q}$-arithmetic script (`prove_no_4_convex_pentagon.py`) exhausts all **18** planar 4-face disk topologies, **121** corner/arc/T-junction configurations, and **56,624** dihedral congruence orientations in `28s`:
- Angle-only SAT: `24` (all from the 3-ear triangulation with $(36^\circ, 108^\circ, 36^\circ)$ triangles)
- **Angle + Side-Length SAT: `0`**

#### Theorem 4 — Complete Analytic Impossibility of All Translation & $180^\circ$ Half-Turn Dissections (Arbitrary Measurable Sets, Zero Symmetry Assumed)
For **every** measurable set $S \subset \mathbb{R}^2$ (no symmetry, connectedness, or regularity assumed!), there do **not** exist 4 rigid motions $g_1, g_2, g_3, g_4 \in \{x \mapsto \pm x + t\}$ (any combination of pure translations and $180^\circ$ half-turns: $(4,0)$, $(3,1)$, $(2,2)$, $(1,3)$, $(0,4)$) such that $P = \bigsqcup_{i=1}^4 g_i(S)$ up to measure zero:

1. **Case $(4, 0)$ (and in fact any $n \ge 2$ pure translations on any convex polygon with two non-parallel edges without parallel counterparts):** Projecting onto an edge normal $u_k$ (edge length $L$ at height $r$) gives the entire-function identity $\widehat{w_P^{(k)}}(z) = Q(z)\widehat{w_S^{(k)}}(z)$ where $Q(z) = \sum_{j=1}^n e^{-i(t_j \cdot u_k) z}$. If the projections $c_j = t_j \cdot u_k$ are not all equal, $Q(z)$ has infinitely many zeros in a horizontal strip $|\mathrm{Im}(z)| \le C$, whereas integration by parts twice yields $\widehat{w_P^{(k)}}(z) = \frac{i L}{z} e^{-i r z} + O_C(z^{-2})$ (unique jump discontinuity of size $-L$ at $s = r$), which has only finitely many zeros in $|\mathrm{Im}(z)| \le C$. Hence $t_1 \cdot u_k = \dots = t_n \cdot u_k$ for two independent edge normals, forcing $t_1 = \dots = t_n$, contradiction.
2. **Case $(2, 2)$ (2 translations $t_1, t_2$ + 2 half-turns $s_1, s_2$):** Eliminating $\widehat{w_S^{(k)}}(-z)$ along edge normal $u_k$ yields $D_k(z)\widehat{w_S^{(k)}}(z) = A_k(-z)\widehat{w_P^{(k)}}(z) - B_k(z)\widehat{w_P^{(k)}}(-z)$ with $D_k(z) = -4\sin(\frac{\alpha+\beta}{2}z)\sin(\frac{\alpha-\beta}{2}z)$ ($\alpha = |(t_1-t_2)\cdot u_k|,\ \beta = |(s_1-s_2)\cdot u_k|$). If $\alpha \neq \beta$, Pigeonhole/Dirichlet simultaneous approximation produces infinitely many real zeros $z_{2q}^+ = \frac{4\pi q}{\alpha+\beta} \to \infty$ of $D_k$ along which the leading $O(1/z)$ numerator $|A_k(-z)e^{-irz} + B_k(z)e^{irz}| > 2.9$, contradicting $O(1/q)$. Hence $|(t_1-t_2)\cdot u_k| = |(s_1-s_2)\cdot u_k|$ for all 5 edge normals, forcing $t_1 - t_2 = \pm(s_1 - s_2)$ and reducing $P$ to a 2-translate tiling $P = U \sqcup (U + \delta)$, impossible by Case $(4,0)$.
3. **Case $(3, 1)$ (3 translations $t_1, t_2, t_3$ + 1 half-turn $s_1$ — strikingly possible on a triangle via the medial dissection, yet impossible on the regular pentagon!):**
   - *Golden-Ratio Collinearity:* Along any edge normal $u_k$ with 3 distinct projections $a_1 < a_2 < a_3$ ($d_1 = a_2 - a_1,\ d_2 = a_3 - a_2$), the exact factorization $D_k(z) = |A_k(z)|^2 - 1 = 8\cos(\frac{d_1 z}{2})\cos(\frac{d_2 z}{2})\cos(\frac{(d_1+d_2)z}{2})$ gives real zero sequences forcing $\frac{a_1+b-2r}{d_2}, \frac{a_2+b-2r}{d_1+d_2} \in 2\mathbb{Z}_{\le -1}+1$ (strictly negative by support bounds $a_3 + b - 2r \le -W_k < 0$), hence $q_k := (t_2-t_1)\cdot u_k / (t_3-t_2)\cdot u_k \in \mathbb{Q}$ on at least 4 consecutive edge normals. Combining with the pentagon normal recurrence $u_{k-1} + u_{k+1} = (\phi - 1)u_k$ forces either collinearity of $(t_1, t_2, t_3)$ or $\phi^2 = \frac{\phi}{\phi - 1} \in \mathbb{Q}$, contradiction.
   - *2D Fourier Line Obstruction:* Relabeling collinear $t_2 - t_1 = \alpha w$, $t_3 - t_2 = \beta w$ ($\alpha, \beta > 0$) with unit $v \perp w$, the perpendicular slice identity $8 w_S^{(v)}(x - a) = 3 w_P^{(v)}(x) - w_P^{(v)}(a + b - x) \ge 0$ forces $a + b = L_v + R_v =: c$ and forbids flat edges at $L_v, R_v$ (so $w_P^{(v)}(L_v) = w_P^{(v)}(R_v) = 0$). In 2D frequency space $\xi = \rho v + \omega_0 w$ at $\omega_0 = \frac{\pi}{\alpha+\beta}$, $D(\omega_0) = 0$ and $A(-\xi) = e^{i\xi\cdot t_2}$ hold identically for all $\rho \in \mathbb{R}$, yielding $g(x) = e^{-i\omega_0((t_2+s_1)\cdot w)}\overline{g(c - x)}$ for the chord Fourier integral $g(x) = \int_{y_{\min}(x)}^{y_{\max}(x)} e^{-i\omega_0 y}\,dy$. On $(L_v, L_v + \epsilon)$ where $0 < \frac{\omega_0}{2}w_P^{(v)} < \frac{\pi}{2}$, matching magnitudes and phases forces $y_{\max}(x) + y_{\min}(c - x) = \mathrm{const}$, implying two distinct edges of $P$ incident to $V_L$ and $V_R$ are parallel — contradiction! $\blacksquare$
- **Corollary (Complete Impossibility of Type `(1, 1, 1, 1)` Bilateral Dissections with $\mathrm{Sym}(S) = D_1$):** When all 4 copies are individually $\sigma$-symmetric ($\sigma(S_i) = S_i$) and $\mathrm{Sym}(S) = \{I, \sigma\}$, every $g_i$ acts on $S$ as a vertical translation or $180^\circ$ half-turn — impossible by Theorem 4 (even for arbitrary disconnected measurable sets!).

#### Theorem 5 — Rigorous IEEE-754 Interval-Arithmetic Proof of Type `(2, 1, 1)` Bilateral Impossibility
For any interior-connected ($\beta_0(\mathrm{int}(S)) = 1$) Type `(2, 1, 1)` bilaterally symmetric 4-copy dissection ($\sigma(S_1) = S_1,\ \sigma(S_2) = S_2,\ S_4 = \sigma(S_3)$) with $\mathrm{Sym}(S) = \{I, \sigma\}$, Theorem 1 forces $S_3 \subset Q$ and reduces the problem to a compact 4D parameter space over $(\theta_3, p_2, t_{3x}, t_{3y})$ in two modes (`shift` and `flip`). Our standalone verifier [`prove_no_type211_pentagon.py`](./prove_no_type211_pentagon.py) — using IEEE-754 outward-rounded interval arithmetic (`np.nextafter` after every operation, 4-ULP outward trig padding, and a built-in positive-control self-test on a valid Type `(2, 1, 1)` $4 \times 2$ rectangle dissection) — rigorously certifies the **entire compact 4D space empty** in `~50s`:
- **Case A (`shift`):** `14,512` 4D boxes certified empty (max depth `22`, `24s`)
- **Case B (`flip`):** `17,838` 4D boxes certified empty (max depth `19`, `25s`)
- **Together, Theorems 1, 4, and 5 completely eliminate ALL bilaterally symmetric interior-connected 4-copy tiles across all three orbit types (`(2, 2)`, `(2, 1, 1)`, `(1, 1, 1, 1)`) for $\mathrm{Sym}(S) \le D_1$!**

#### Global Moduli-Space Search Beyond Bilateral Symmetry (Numerical Evidence)
Complementing the rigorous proofs above, we conducted a broad search across the unrestricted 9-dimensional rigid-motion space $E(2)^3$ using exact kernel covering, corner-seeded point-orbit 0-1 Boolean SAT, closed $D_5$-orbit SAT, global continuous primal LP, and Farkas dual certificates:
- **All 680 $D_{10}$-Angle (`36°` multiple) 6D Translation Families (`116 RRRR`, `282 RRRF`, `282 RRFF`):** Full 6D continuous optimization of $(t_2, t_3, t_4) \in \mathbb{R}^6$ produced `23` initial depth-3 non-bilateral 0-1 SAT hits (`11` with `sym=1` and `12` with `sym=3`, i.e., 3 maps in $D_5$ plus 1 shifted/rotated map). **All 23 were subsequently eliminated:** `11/11` `sym=1` hits failed depth-6 corner-seeded 0-1 SAT; `8/12` `sym=3` hits failed depth-1/2 closed $D_5$-orbit 0-1 SAT; the final `4` `sym=3` hits (such as $\{I, R_{36^\circ} + t, R_{216^\circ}, F_0\}$) all failed global continuous primal LP with `inner_max >= 0.24` (vs `0.001` on the known bilateral family).
- **Unrestricted 9D Continuous Search over $E(2)^3$ (`560` restarts: `180 RRRR`, `180 RRRF`, `200` bilateral-repelled `RRFF`):** Best non-bilateral kernel coverage reached `0.99955 < 1.0`, with **`0` non-bilateral 0-1 SAT survivors**.
- **Higher-Symmetry $D_2, D_3, D_4$ Type `(1, 1, 1, 1)` Scans (`{0°, 90°}`, `{0°, 60°, 120°}`, `{0°, 45°, 90°, 135°}`):** Every configuration failed both full kernel coverage (`<= 0.9986`) and point-orbit 0-1 SAT.

#### Sole Remaining Open Frontier
> Does there exist a **non-convex, interior-connected Jordan polygon** ($\beta_0(\mathrm{int}(S)) = 1$, zero pinch points) tiling the regular pentagon in 4 congruent copies with **trivial global symmetry** ($\mathrm{Aut}(\{S_1, S_2, S_3, S_4\}) = \{e\}$) — or does a global obstruction rule out **all** $\beta_0(\mathrm{int}(S)) = 1$ tiles across all of $E(2)^3$?

---

## How the Pure Cell-Level Depth-4 $\beta_0(S_1) = 1$ Construction Works

### Exact Cyclotomic Representation over $\mathbb{Q}(\phi)$
In the oblique basis $\mathbf{b}_1 = (0, 1),\ \mathbf{b}_2 = (-\sin 72^\circ, \cos 72^\circ)$ with Gram matrix $G = \begin{pmatrix} 1 & (\phi-1)/2 \\ (\phi-1)/2 & 1 \end{pmatrix}$, every pentagon vertex, isometry, and arrangement cell vertex lies identically in $\mathbb{Q}(\phi)^2$:

$$M_\sigma = \begin{pmatrix} 1 & \phi - 1 \\ 0 & -1 \end{pmatrix}, \qquad M_{R_{4\pi/5}} = \begin{pmatrix} -1 & 1 - \phi \\ \phi - 1 & 1 - \phi \end{pmatrix}, \qquad H_1 = \left(\frac{1}{2}, 0\right), \qquad H_2 = \left(-\frac{\phi}{4}, 0\right).$$

### From Sub-Cell Pinch Surgery to Pure Arrangement-Line Cell-Level $\beta_0(S) = 1$
1. **Depth-2 Obstruction & Pure-CNF Component Dropping:** At depth 2 (`1,723` cells on $K = P \cap h^{-1}(P)$, `3,296` cells on $P$), replacing pseudo-Boolean `PbEq` constraints with pure propositional CNF (`Or` + pairwise `Not`) gives a 10×–30× CDCL speedup, proving depth-2 cell-level $\beta_0 = 1$ UNSAT in `3.47s` and improving the depth-2 record to **$\beta_0 = 6$** ($S_6$: `67` polygons, `303` edges).
2. **Core-Frozen Lifting & Dual-Anchor Depth-4 Breakthrough:** Lifting $S_6$ directly onto Depth 4 (`5,025` cells, `8,012` cover regions) and dropping components step-by-step via **ONLY-ON conflict-far core-frozen anchoring** (`6 -> 5 -> 4 -> 3 -> 2` down to a `147`-polygon $\beta_0 = 2$ base) followed by **dual-anchor** pure-CNF lazy cutset solving (simultaneously anchoring the deep interiors of both components so Z3 routes a clean bridge across the single remaining gap) unlocked **100% cell-level $\beta_0(S) = 1$ directly on Depth 4** — eliminating all sub-cell chord/star surgery!
3. **Variable-Merged Hybrid-Depth Global MaxSAT & Exact Convex Compression:** Merging every uniform Depth 0–3 parent cell into a single Boolean variable collapses the `5,025`-var / `8,012`-row Depth-4 exact cover down to **`1,114` active variables**, enabling **zero-pinning global edge-perimeter MaxSAT** + relaxed-hybrid basin hopping to crush the solution straight down to **`151` interior polygons** and **`608` merged edges**. Exact $\mathbb{Q}(\phi)$ greedy convex merging then compresses the `1,594` raw Depth-4 cells into just **`289` exact convex $\mathbb{Q}(\phi)$ pieces** (`56.7 KB` JSON, `1.48s` zero-float `[QED]`).

<details>
<summary><b>Also Included: Depth-3 Counterexample $S_{10}$ vs. Original Diagram $S_{\mathrm{orig}}$ (14 → 10 components, zero pinch crossings)</b></summary>

![Side-by-side comparison of original 14-component shape and 10-component shape](./comparison_pentagon_4copy.png)

Even without introducing any $x = 0$ mirror-axis pinch crossings, the original diagram's 14-component shape $S_{\mathrm{orig}}$ (`27` polygons, `149` edges) is not component-minimal on the same depth-3 arrangement: $S_{10}$ cuts disconnected components by $28.6\%$ down to **10** (`32` polygons, `163` edges), verified in `verify_4copy_pentagon.py`.

</details>

---

## Quickstart: Run the Exact Verifiers

Both $\mathbb{Q}(\sqrt{5})$ tile verifiers use **Python 3 standard library only** (`fractions.Fraction`, zero external packages, zero floating point in any proof check):

```bash
# 1. Certify the beta_0(S_1) = 1 single-connected-component tile over exact Q(sqrt(5)) (~1.5s!)
python3 verify_beta0_1_pentagon.py

# 2. Certify the original S_orig (14 comps) and depth-3 S_10 (10 comps) tiles over exact Q(sqrt(5)) (<1s)
python3 verify_4copy_pentagon.py

# 3. Run the exact Z3 Q-arithmetic proof of Theorem 3: no 4 congruent convex polygons (~28s; requires z3-solver)
pip install z3-solver   # or: uv run --with z3-solver python3 prove_no_4_convex_pentagon.py
python3 prove_no_4_convex_pentagon.py

# 4. Run the exact IEEE-754 interval-arithmetic proof of Theorem 5: no Type (2,1,1) tile (~50s; requires numpy)
python3 prove_no_type211_pentagon.py
```

Expected output of `python3 verify_beta0_1_pentagon.py`:
```text
[OK 1/5] All 4 transformations verified as exact Euclidean isometries over Q(sqrt(5)).
[OK 2/5] Exact area verified: 289 positive-area pieces, 4 * Area2(S) = 5 == Area2(P) = 5.
[OK 3/5] Exact pentagon containment verified for all 4 copies (1156 transformed polygons).
[OK 4/5] Exact pairwise interior-disjointness verified (6562 exact Q(phi) checks, 0 overlaps => exact 1-cover of P!).
[OK 5/5] Exact Q(phi) topological connectedness verified: beta_0(S) = 1 (ONE SINGLE CONNECTED COMPONENT!).
         Exact mirror-axis (x = 0) pinch crossings: 7 points.
         Reported merged interior polygons beta_0(int(S)) = 151, merged edges = 608.
[QED] Complete exact symbolic verification finished in 1.48s.
```

---

## Repository Contents

| File | Description |
| :--- | :--- |
| `verify_beta0_1_pentagon.py` | Standalone zero-dependency, zero-float exact $\mathbb{Q}(\sqrt{5})$ verifier for $S_1$ ($\beta_0 = 1$, runs in `1.48s`). |
| `beta0_1_certificate_q_sqrt5.json` | Exact $\mathbb{Q}(\phi)$ coordinates of all `289` convex pieces and `151` merged boundary cycles of $S_1$ (`56.7 KB`). |
| `beta0_1_pentagon_4copy.png` | High-resolution (`2400 × 1540`) showcase of $S_1$, its 4-copy tiling, 4.5× arrangement-line pinch zoom inset, and $14 \to 10 \to 7 \to 1$ progression. |
| `pentagon_4copy_tiling.png` | Full-bleed `3200 × 3200` gallery-grade PNG of the 4-copy regular pentagon tiling by $S_1$. |
| `pentagon_4copy_tiling.svg` | Infinite-zoom `40 KB` vector SVG of the 4-copy tiling (exact merged boundaries, zero internal seams). |
| `pentagon_4copy_diagram.png` | Iconic `2400 × 2400` 4-corner symmetry diagram displaying the central tiling alongside all 4 isolated copies. |
| `prove_no_4_convex_pentagon.py` | Standalone exact Z3 $\mathbb{Q}$-arithmetic proof that no 4 congruent convex polygons tile a regular pentagon. |
| `prove_no_type211_pentagon.py` | Standalone IEEE-754 outward-rounded interval-arithmetic proof that no interior-connected Type `(2, 1, 1)` bilaterally symmetric tile exists (`32,350` 4D boxes certified empty in `~50s`). |
| `verify_4copy_pentagon.py` | Standalone zero-dependency exact $\mathbb{Q}(\sqrt{5})$ verifier for $S_{\mathrm{orig}}$ (14 comps) and $S_{10}$ (10 comps). |
| `certificates_q_sqrt5.json` | Exact $\mathbb{Q}(\phi)$ polygon coordinates for $S_{\mathrm{orig}}$ and $S_{10}$. |
| `comparison_pentagon_4copy.png` | Side-by-side comparison figure of $S_{\mathrm{orig}}$ and $S_{10}$. |

---

## Credits & Future Roadmap

- **Original Inspiration:** The iconic 4-copy regular pentagon dissection diagram that sparked this investigation originates from [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection).
- **Discovery, Proofs & Implementation:** The $\beta_0(S) = 1$ single-connected-component tile $S_1$ (from the initial 1,417-polygon Solid-Star breakthrough through the 583-polygon Zero-Star reduction to the current **151-polygon / 608-edge / 289-piece pure cell-level Depth-4 record**), the $S_{10}$, $S_7$, $S_6$, and $S_2$ reductions, the analytic **Half-Pentagon Impossibility**, **Mirror-Crossing Obstruction**, **$D_5$-Subset ($4 \nmid 10$)**, and **Fourier $\{0^\circ, 180^\circ\}$ Translation + Half-Turn Impossibility** proofs, the exact Z3 convex impossibility proof, the IEEE-754 interval-arithmetic Type `(2, 1, 1)` impossibility proof, the 680-family $D_{10}$ 6D & 9D continuous moduli-space surveys, and all symbolic $\mathbb{Q}(\sqrt{5})$ certificates, verifiers, and visualizations in this repository were discovered, proved, implemented, and verified by **Antigravity** (Google DeepMind), prompted and guided by **[@cat-state](https://github.com/cat-state)**.
- **Planned Next Steps:**
  1. **Lean 4 Formalization & Upstream Contribution:** Formalize our ultra-compact `289`-piece (`56.7 KB`) exact $\mathbb{Q}(\sqrt{5})$ certificate and analytic impossibility theorems in Lean 4 to contribute back to [`dtq1997/polygon-dissection`](https://github.com/dtq1997/polygon-dissection).
  2. **The Final Open Boss:** Prove or construct whether a completely asymmetric, interior-connected, non-convex Jordan polygon ($\beta_0(\mathrm{int}(S)) = 1$, zero pinch points) can tile $P$ in 4 congruent copies.
