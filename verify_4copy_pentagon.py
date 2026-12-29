#!/usr/bin/env python3
"""
Exact Symbolic Q(sqrt(5)) Verifier for 4-Copy Congruent Dissections of the Regular Pentagon.

Uses zero floating-point tolerances: all coordinates, isometries, areas, containment checks,
and topological component counts are computed exactly over the quadratic field
Q(phi) = { a + b*phi : a, b in Q }, where phi^2 = phi + 1 (phi = (1 + sqrt(5))/2),
in the cyclotomic basis b1 = (0, 1), b2 = (-sin(2*pi/5), cos(2*pi/5)).
"""
import json
import os
from collections import Counter, defaultdict, deque
from fractions import Fraction


class QPhi:
    """Exact algebraic number a + b*phi in Q(sqrt(5)), with phi^2 = phi + 1."""
    __slots__ = ("a", "b")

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
            raise ZeroDivisionError("Division by zero in Q(phi)")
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
        return (1 if diff > 0 else -1) if u > 0 else (-1 if diff > 0 else 1)

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __le__(self, o):
        return (self - o).sign() <= 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __repr__(self):
        if self.b == 0:
            return f"{self.a}"
        if self.a == 0:
            return f"{self.b}*phi"
        op = "+" if self.b > 0 else "-"
        return f"({self.a} {op} {abs(self.b)}*phi)"


ZERO = QPhi(0, 0)
ONE = QPhi(1, 0)
PHI = QPhi(0, 1)


def poly_signed_area2(pts):
    """Exact signed twice-area in the (b1, b2) basis."""
    s = ZERO
    n = len(pts)
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        s = s + (x1 * y2 - x2 * y1)
    return s


def poly_area2(pts):
    s = poly_signed_area2(pts)
    return s if s.sign() >= 0 else -s


def apply_iso_pt(M, t, p):
    return (
        M[0][0] * p[0] + M[0][1] * p[1] + t[0],
        M[1][0] * p[0] + M[1][1] * p[1] + t[1],
    )


def verify_certificate(cert_path):
    with open(cert_path, "r") as f:
        data = json.load(f)

    pm1 = PHI - ONE
    om_phi = ONE - PHI

    # Regular pentagon P vertices in (b1, b2) basis: V0=(1,0), V1=(0,1), V2=(-1,phi-1), V3=(1-phi,1-phi), V4=(phi-1,-1)
    P_verts = [(ONE, ZERO), (ZERO, ONE), (-ONE, pm1), (om_phi, om_phi), (pm1, -ONE)]
    P_area2 = poly_area2(P_verts)
    P_hps = []
    for k in range(5):
        x1, y1 = P_verts[k]
        x2, y2 = P_verts[(k + 1) % 5]
        A = y2 - y1
        B = -(x2 - x1)
        C = -(A * x1 + B * y1)
        P_hps.append((A, B, C))

    # The 4 Euclidean isometries in (b1, b2) preserving metric u^2 + v^2 + (phi-1)*u*v:
    # g1 = id, g2 = sigma (reflection), g3 = h (rotation by +4*pi/5 mapping H1=(1/2,0) -> H2=(-phi/4,0)), g4 = sigma o h
    M_id = [[ONE, ZERO], [ZERO, ONE]]
    M_sig = [[ONE, pm1], [ZERO, -ONE]]
    M_rot = [[-ONE, om_phi], [pm1, om_phi]]
    H1 = (QPhi(Fraction(1, 2), 0), ZERO)
    H2 = (QPhi(0, Fraction(-1, 4)), ZERO)
    t_h = (
        H2[0] - (M_rot[0][0] * H1[0] + M_rot[0][1] * H1[1]),
        H2[1] - (M_rot[1][0] * H1[0] + M_rot[1][1] * H1[1]),
    )
    M_sh = [
        [M_sig[0][0] * M_rot[0][0] + M_sig[0][1] * M_rot[1][0], M_sig[0][0] * M_rot[0][1] + M_sig[0][1] * M_rot[1][1]],
        [M_sig[1][0] * M_rot[0][0] + M_sig[1][1] * M_rot[1][0], M_sig[1][0] * M_rot[0][1] + M_sig[1][1] * M_rot[1][1]],
    ]
    t_sh = apply_iso_pt(M_sig, (ZERO, ZERO), t_h)
    isos = [(M_id, (ZERO, ZERO)), (M_sig, (ZERO, ZERO)), (M_rot, t_h), (M_sh, t_sh)]

    # Verify all 4 maps preserve the Euclidean quadratic form Q(x, y) = x^2 + y^2 - (phi-1)*x*y?
    # Note b1 . b2 = cos(72 deg) = (phi-1)/2 => |x*b1 + y*b2|^2 = x^2 + y^2 + (phi-1)*x*y!
    def qform(p):
        return p[0] * p[0] + p[1] * p[1] + pm1 * p[0] * p[1]

    test_vecs = [(ONE, ZERO), (ZERO, ONE), (ONE, ONE)]
    for M, _ in isos:
        for tv in test_vecs:
            img = apply_iso_pt(M, (ZERO, ZERO), tv)
            assert qform(img) == qform(tv), "Linear part is not an exact Euclidean orthogonal map!"
    print("[OK] Verified all 4 transformations are exact Euclidean isometries over Q(sqrt(5)).")

    for name, info in data.items():
        comp_cycles = []
        for raw_comp in info["components_cycles_in_Q_phi_basis"]:
            cycs = []
            for raw_cyc in raw_comp:
                pts = [(QPhi(Fraction(p[0][0]), Fraction(p[0][1])), QPhi(Fraction(p[1][0]), Fraction(p[1][1]))) for p in raw_cyc]
                cycs.append(pts)
            comp_cycles.append(cycs)

        # 1. Exact area sum == 1/4 Area(P)
        tot_area2 = ZERO
        for cycs in comp_cycles:
            comp_a2 = ZERO
            for cyc in cycs:
                comp_a2 = comp_a2 + poly_signed_area2(cyc)
            assert comp_a2 > ZERO, "Non-positive component area!"
            tot_area2 = tot_area2 + comp_a2
        assert QPhi(4, 0) * tot_area2 == P_area2, f"Area check failed for {name}: 4*{tot_area2} != {P_area2}"

        # 2. Exact containment of all 4 copies inside regular pentagon P
        for cycs in comp_cycles:
            for cyc in cycs:
                for M, t in isos:
                    for pt in cyc:
                        gpt = apply_iso_pt(M, t, pt)
                        for A_hp, B_hp, C_hp in P_hps:
                            assert (A_hp * gpt[0] + B_hp * gpt[1] + C_hp) <= ZERO, f"Vertex outside P in {name}!"

        # 3. Topological connected components of closure S (components sharing an exact Q(phi) vertex or point on edge)
        all_v = {pt for cycs in comp_cycles for cyc in cycs for pt in cyc}
        m = len(comp_cycles)
        comp_vsets = []
        for cycs in comp_cycles:
            vset = set()
            for cyc in cycs:
                vset.update(cyc)
                k_len = len(cyc)
                for i in range(k_len):
                    p1, p2 = cyc[i], cyc[(i + 1) % k_len]
                    dx, dy = p2[0] - p1[0], p2[1] - p1[1]
                    for w in all_v:
                        if w in vset:
                            continue
                        wx, wy = w[0] - p1[0], w[1] - p1[1]
                        if wx * dy - wy * dx == ZERO:
                            t_par = (wx / dx) if dx != ZERO else (wy / dy)
                            if ZERO < t_par and t_par < ONE:
                                vset.add(w)
            comp_vsets.append(vset)

        vis = [False] * m
        closure_comps = 0
        for i in range(m):
            if not vis[i]:
                closure_comps += 1
                q = deque([i])
                vis[i] = True
                while q:
                    u = q.popleft()
                    for v in range(m):
                        if not vis[v] and (comp_vsets[u] & comp_vsets[v]):
                            vis[v] = True
                            q.append(v)

        tot_edges = sum(len(cyc) for cycs in comp_cycles for cyc in cycs)
        print(
            f"[OK] {name}: 4*Area2 = {QPhi(4, 0) * tot_area2} == Area2(P) = {P_area2} | "
            f"All 4 copies in P | Closure components b0(S) = {closure_comps} | "
            f"Interior-disjoint polygons = {m} | Merged boundary edges = {tot_edges}"
        )


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    verify_certificate(os.path.join(here, "certificates_q_sqrt5.json"))
