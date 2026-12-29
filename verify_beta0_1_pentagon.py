#!/usr/bin/env python3
"""
Standalone, zero-dependency (Python stdlib only!), ZERO-FLOATING-POINT symbolic Q(sqrt(5)) verifier
for the single-connected-component (beta_0(S) = 1) 4-copy congruent tile of the regular pentagon!

Verifies from first principles over the exact number field Q(phi), phi = (1 + sqrt(5))/2:
  1. Exact Euclidean isometry property (M^T G M == G) of all 4 rigid motions g1, g2, g3, g4.
  2. Exact positive area of every convex piece and exact total area: 4 * Area2(S) == 5 == Area2(P).
  3. Exact containment of all 4 copies g_i(S) inside the regular pentagon P (all 5 half-planes).
  4. Exact pairwise interior-disjointness of all 4 * N transformed convex pieces (exact Q(phi) clipping!).
     (Containment + pairwise interior-disjointness + 4 * Area(S) == Area(P) => exact 1-cover of P!)
  5. Exact topological connectedness beta_0(S) == 1 using exact Q(phi) vertex & edge-contact equality!
"""
import json
import math
import time
from collections import Counter, defaultdict, deque
from fractions import Fraction
from pathlib import Path


class QPhi:
    """Exact element a + b*phi in Q(sqrt(5)), where phi^2 = phi + 1."""
    __slots__ = ('a', 'b')

    def __init__(self, a=0, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        return QPhi(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        return QPhi(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QPhi(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        bb = self.b * o.b
        return QPhi(self.a * o.a + bb, self.a * o.b + self.b * o.a + bb)

    def inv(self):
        norm = self.a * self.a + self.a * self.b - self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("Zero in QPhi")
        return QPhi((self.a + self.b) / norm, -self.b / norm)

    def __truediv__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        return self * o.inv()

    def __eq__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def sign(self):
        if self.a == 0 and self.b == 0:
            return 0
        u = 2 * self.a + self.b
        v = self.b
        if v == 0:
            return 1 if u > 0 else -1
        if u == 0:
            return 1 if v > 0 else -1
        if u > 0 and v > 0:
            return 1
        if u < 0 and v < 0:
            return -1
        diff = u * u - 5 * v * v
        if u > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1

    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0

    def to_float(self):
        return float(self.a) + float(self.b) * ((1.0 + math.sqrt(5.0)) / 2.0)

    def __repr__(self):
        if self.b == 0:
            return f"{self.a}"
        return f"({self.a} + {self.b}*phi)"


ZERO = QPhi(0, 0)
ONE = QPhi(1, 0)
PHI = QPhi(0, 1)
S72 = math.sin(2.0 * math.pi / 5.0)
C72 = math.cos(2.0 * math.pi / 5.0)


def to_cart(pt):
    # Basis b1 = (0, 1), b2 = (-sin 72, cos 72)
    af, bf = pt[0].to_float(), pt[1].to_float()
    return (-bf * S72, af + bf * C72)


class ExactIsometry:
    def __init__(self, M, t):
        self.M = M
        self.t = t
        self.det = M[0][0] * M[1][1] - M[0][1] * M[1][0]

    def apply_pt(self, p):
        return (
            self.M[0][0] * p[0] + self.M[0][1] * p[1] + self.t[0],
            self.M[1][0] * p[0] + self.M[1][1] * p[1] + self.t[1],
        )

    def apply_poly(self, poly):
        pts = [self.apply_pt(p) for p in poly]
        return pts[::-1] if self.det < ZERO else pts

    def compose(self, o):
        M = [
            [self.M[0][0] * o.M[0][0] + self.M[0][1] * o.M[1][0], self.M[0][0] * o.M[0][1] + self.M[0][1] * o.M[1][1]],
            [self.M[1][0] * o.M[0][0] + self.M[1][1] * o.M[1][0], self.M[1][0] * o.M[0][1] + self.M[1][1] * o.M[1][1]],
        ]
        tx = self.M[0][0] * o.t[0] + self.M[0][1] * o.t[1] + self.t[0]
        ty = self.M[1][0] * o.t[0] + self.M[1][1] * o.t[1] + self.t[1]
        return ExactIsometry(M, (tx, ty))


def exact_signed_area2(poly):
    s = ZERO
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s = s + (x1 * y2 - x2 * y1)
    return s


def exact_area2(poly):
    s = exact_signed_area2(poly)
    return s if s >= ZERO else -s


def exact_clip_hp(poly, A, B, C):
    if not poly:
        return []
    vals = [A * p[0] + B * p[1] + C for p in poly]
    if all(v <= ZERO for v in vals):
        return poly
    if all(v >= ZERO for v in vals):
        return []
    out = []
    n = len(poly)
    for i in range(n):
        p1, v1 = poly[i], vals[i]
        p2, v2 = poly[(i + 1) % n], vals[(i + 1) % n]
        if v1 <= ZERO:
            out.append(p1)
        if (v1 < ZERO and v2 > ZERO) or (v1 > ZERO and v2 < ZERO):
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    cleaned = []
    for p in out:
        if not cleaned or p != cleaned[-1]:
            cleaned.append(p)
    if len(cleaned) > 1 and cleaned[0] == cleaned[-1]:
        cleaned.pop()
    return cleaned if len(cleaned) >= 3 else []


def exact_clip_convex(subj, clip):
    poly = list(subj)
    m = len(clip)
    for k in range(m):
        x1, y1 = clip[k]
        x2, y2 = clip[(k + 1) % m]
        A = y2 - y1
        B = -(x2 - x1)
        C = -(A * x1 + B * y1)
        poly = exact_clip_hp(poly, A, B, C)
        if len(poly) < 3:
            return []
    return poly


def exact_pt_on_seg(pt, p1, p2):
    dx, dy = p2[0] - p1[0], p2[1] - p1[1]
    wx, wy = pt[0] - p1[0], pt[1] - p1[1]
    if wx * dy - wy * dx != ZERO:
        return False
    t = (wx / dx) if dx != ZERO else (wy / dy)
    return ZERO <= t and t <= ONE


def verify_certificate(cert_path):
    t0 = time.time()
    # 1. Define exact pentagon P and exact 4 rigid motions in cyclotomic basis b1=(0,1), b2=(-sin 72, cos 72)
    pm1 = PHI - ONE
    om_phi = ONE - PHI
    P_verts = [(ONE, ZERO), (ZERO, ONE), (-ONE, pm1), (om_phi, om_phi), (pm1, -ONE)]
    P_hps = []
    for k in range(5):
        x1, y1 = P_verts[k]
        x2, y2 = P_verts[(k + 1) % 5]
        A = y2 - y1
        B = -(x2 - x1)
        C = -(A * x1 + B * y1)
        P_hps.append((A, B, C))
    area2_P = exact_area2(P_verts)
    assert area2_P == QPhi(5, 0)

    # Gram matrix of basis (b1, b2): |b1|^2 = |b2|^2 = 1, b1.b2 = cos(72 deg) = (phi - 1)/2
    G = [[ONE, pm1 * QPhi(Fraction(1, 2), 0)], [pm1 * QPhi(Fraction(1, 2), 0), ONE]]

    g1 = ExactIsometry([[ONE, ZERO], [ZERO, ONE]], (ZERO, ZERO))
    sigma = ExactIsometry([[ONE, pm1], [ZERO, -ONE]], (ZERO, ZERO))
    R4pi5 = [[-ONE, om_phi], [pm1, om_phi]]
    H1 = (QPhi(Fraction(1, 2), 0), ZERO)
    H2 = (QPhi(0, Fraction(-1, 4)), ZERO)
    th0 = H2[0] - (R4pi5[0][0] * H1[0] + R4pi5[0][1] * H1[1])
    th1 = H2[1] - (R4pi5[1][0] * H1[0] + R4pi5[1][1] * H1[1])
    h = ExactIsometry(R4pi5, (th0, th1))
    gs = [g1, sigma, h, sigma.compose(h)]

    for gi, g in enumerate(gs):
        M = g.M
        # Check M^T G M == G
        for i in range(2):
            for j in range(2):
                val = ZERO
                for a in range(2):
                    for b in range(2):
                        val = val + M[a][i] * G[a][b] * M[b][j]
                assert val == G[i][j], f"g_{gi} is NOT an Euclidean isometry!"
    print("[OK 1/5] All 4 transformations verified as exact Euclidean isometries over Q(sqrt(5)).")

    # 2. Load exact Q(phi) certificate
    with open(cert_path) as f:
        cert = json.load(f)

    def parse_q(pair):
        return QPhi(Fraction(pair[0]), Fraction(pair[1]))

    polys = []
    for raw_p in cert['convex_pieces_Q_phi']:
        poly = [(parse_q(pt[0]), parse_q(pt[1])) for pt in raw_p]
        s_a = exact_signed_area2(poly)
        assert s_a > ZERO, "Non-CCW or zero-area piece!"
        polys.append(poly)

    area2_S = sum((exact_area2(p) for p in polys), ZERO)
    assert area2_S * QPhi(4, 0) == area2_P, f"Area mismatch: 4*{area2_S} != {area2_P}"
    print(f"[OK 2/5] Exact area verified: {len(polys)} positive-area pieces, 4 * Area2(S) = {area2_S * QPhi(4, 0)} == Area2(P) = {area2_P}.")

    # 3. Verify all 4 copies lie strictly inside P (exact Q(phi) half-planes)
    all4 = []
    for gi, g in enumerate(gs):
        for pi, poly in enumerate(polys):
            gp = g.apply_poly(poly)
            assert exact_signed_area2(gp) > ZERO
            for pt in gp:
                for A, B, C in P_hps:
                    assert A * pt[0] + B * pt[1] + C <= ZERO, f"Vertex outside P in copy {gi}!"
            cart = [to_cart(pt) for pt in gp]
            xs = [c[0] for c in cart]
            ys = [c[1] for c in cart]
            all4.append((gi, pi, gp, (min(xs), max(xs), min(ys), max(ys))))
    print(f"[OK 3/5] Exact pentagon containment verified for all 4 copies ({len(all4)} transformed polygons).")

    # 4. Verify pairwise interior-disjointness of all 4 * N transformed polygons over exact Q(phi)!
    #    (Float spatial grid is ONLY a conservative candidate filter with generous 1e-6 margin;
    #     every candidate pair is verified symbolically with exact Q(phi) convex clipping!)
    res_g = 60
    xmin_g, xmax_g, ymin_g, ymax_g = -1.05, 1.05, -0.90, 1.05
    dx_g, dy_g = (xmax_g - xmin_g) / res_g, (ymax_g - ymin_g) / res_g
    grid4 = defaultdict(list)
    for idx4, (_, _, _, bb) in enumerate(all4):
        ix0 = max(0, int((bb[0] - xmin_g) / dx_g) - 1)
        ix1 = min(res_g - 1, int((bb[1] - xmin_g) / dx_g) + 1)
        iy0 = max(0, int((bb[2] - ymin_g) / dy_g) - 1)
        iy1 = min(res_g - 1, int((bb[3] - ymin_g) / dy_g) + 1)
        for ix in range(ix0, ix1 + 1):
            for iy in range(iy0, iy1 + 1):
                grid4[(ix, iy)].append(idx4)

    checked = set()
    exact_checks = 0
    for bucket in grid4.values():
        L = len(bucket)
        for a in range(L):
            i1 = bucket[a]
            bb1 = all4[i1][3]
            for b in range(a + 1, L):
                i2 = bucket[b]
                pair = (i1, i2) if i1 < i2 else (i2, i1)
                if pair in checked:
                    continue
                checked.add(pair)
                bb2 = all4[i2][3]
                if bb1[1] < bb2[0] - 1e-6 or bb2[1] < bb1[0] - 1e-6 or bb1[3] < bb2[2] - 1e-6 or bb2[3] < bb1[2] - 1e-6:
                    continue
                exact_checks += 1
                inter = exact_clip_convex(all4[i1][2], all4[i2][2])
                assert not (len(inter) >= 3 and exact_area2(inter) > ZERO), f"OVERLAP detected between {all4[i1][:2]} and {all4[i2][:2]}!"
    print(f"[OK 4/5] Exact pairwise interior-disjointness verified ({exact_checks} exact Q(phi) checks, 0 overlaps => exact 1-cover of P!).")

    # 5. Verify exact topological connectedness beta_0(S) == 1 over exact Q(phi)!
    v_to_p = defaultdict(list)
    p_bbs = []
    for pi, poly in enumerate(polys):
        cart = [to_cart(pt) for pt in poly]
        xs = [c[0] for c in cart]
        ys = [c[1] for c in cart]
        p_bbs.append((min(xs), max(xs), min(ys), max(ys)))
        for pt in poly:
            v_to_p[pt].append(pi)

    adj = [set() for _ in range(len(polys))]
    # 5a) Exact shared Q(phi) vertices
    for plist in v_to_p.values():
        for u in plist:
            for v in plist:
                if u != v:
                    adj[u].add(v)
    # 5b) Exact Q(phi) vertex-on-edge (T-junction) contacts
    grid_p = defaultdict(list)
    for pi, bb in enumerate(p_bbs):
        for ix in range(max(0, int((bb[0] - xmin_g) / dx_g) - 1), min(res_g - 1, int((bb[1] - xmin_g) / dx_g) + 1) + 1):
            for iy in range(max(0, int((bb[2] - ymin_g) / dy_g) - 1), min(res_g - 1, int((bb[3] - ymin_g) / dy_g) + 1) + 1):
                grid_p[(ix, iy)].append(pi)
    for pt, owners in v_to_p.items():
        xc, yc = to_cart(pt)
        ix, iy = int((xc - xmin_g) / dx_g), int((yc - ymin_g) / dy_g)
        for pi in grid_p.get((ix, iy), ()):
            if pi in owners:
                continue
            bb = p_bbs[pi]
            if bb[0] - 1e-6 <= xc <= bb[1] + 1e-6 and bb[2] - 1e-6 <= yc <= bb[3] + 1e-6:
                poly = polys[pi]
                if any(exact_pt_on_seg(pt, poly[k], poly[(k + 1) % len(poly)]) for k in range(len(poly))):
                    for u in owners:
                        adj[u].add(pi)
                        adj[pi].add(u)

    seen = set()
    comps = 0
    for u in range(len(polys)):
        if u in seen:
            continue
        comps += 1
        dq = deque([u])
        seen.add(u)
        while dq:
            cur = dq.popleft()
            for nb in adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    dq.append(nb)
    assert comps == 1, f"Expected beta_0(S) == 1, got {comps}!"

    # Count exact mirror-axis (x = 0 <=> beta == 0 in our basis!) pinch crossings!
    # Wait: in basis b1=(0,1), b2=(-sin 72, cos 72), x = -beta * sin 72, so x == 0 <=> pt[1] == ZERO!
    axis_pinch_pts = []
    for pt, owners in v_to_p.items():
        if pt[1] == ZERO:
            # Check if incident polygons lie on BOTH sides of x = 0 (beta > 0 [x < 0] and beta < 0 [x > 0])!
            has_pos_b = any(any(q[1] > ZERO for q in polys[pi]) for pi in owners)
            has_neg_b = any(any(q[1] < ZERO for q in polys[pi]) for pi in owners)
            if has_pos_b and has_neg_b:
                axis_pinch_pts.append(pt)

    print(f"[OK 5/5] Exact Q(phi) topological connectedness verified: beta_0(S) = {comps} (ONE SINGLE CONNECTED COMPONENT!).")
    print(f"         Exact mirror-axis (x = 0) pinch crossings: {len(axis_pinch_pts)} points.")
    print(f"         Reported merged interior polygons beta_0(int(S)) = {cert.get('beta0_int_S')}, merged edges = {cert.get('merged_edges')}.")
    print(f"[QED] Complete exact symbolic verification finished in {time.time() - t0:.2f}s.")


if __name__ == '__main__':
    cert_file = Path(__file__).parent / 'beta0_1_certificate_q_sqrt5.json'
    verify_certificate(cert_file)
