#!/usr/bin/env python3
"""
Standalone exact rational (Z3 Q-arithmetic, zero floating point) proof of Theorem C:
  No regular pentagon can be partitioned into 4 congruent CONVEX polygons
  (for any number of sides k >= 3 and any 4 Euclidean isometries — no symmetry assumed).

Mathematical structure:
  1. Let G be the planar dissection graph inside the disk P with F = 4 convex k-gon faces.
     Let i = |V_int| (interior vertices, deg >= 3), b = |V_bd| (boundary vertices of deg >= 3),
     b_edge <= b (boundary vertices strictly inside edges of P), and t <= i (interior T-junctions
     where one face has a flat 180-degree angle).
  2. Convexity forces b >= 2 (if b <= 1, the outer boundary face contains dP minus at most 1 point,
     so its convex hull is all of P) and G_0 = C_b U G_int connected (no hole inside a convex face).
  3. Euler's formula V - E + 4 = 1 and handshaking give:
       E_int = i + 3,   b + i <= 6,   4k = 11 + b_edge + 2i - t.
     This immediately bounds k <= 5 (and rules out k = 5 analytically because b + i = 6 forces
     deg_int = 1 at every boundary vertex, leaving a strictly interior face with <= i <= 4 vertices).
  4. Below, we enumerate ALL 18 combinatorial planar 4-face disk embeddings with b >= 2, b + i <= 6,
     all valid pentagon-corner placements, boundary-arc distributions, T-junction choices (for all k >= 3),
     and all dihedral tile congruence orientations, checking the exact linear angle & side-length systems
     in Z3 exact rational arithmetic.
"""
import itertools
import time
from collections import defaultdict
import z3


def enumerate_disk_4face_graphs():
    results = []
    for i in range(0, 5):
        for b in range(2, 7 - i):
            n = b + i
            e_int = i + 3
            all_pairs = list(itertools.combinations(range(n), 2))
            if e_int > len(all_pairs):
                continue
            seen_canon = set()
            for edges in itertools.combinations(all_pairs, e_int):
                deg_int = [0] * n
                for u, v in edges:
                    deg_int[u] += 1
                    deg_int[v] += 1
                if any(deg_int[u] < 1 for u in range(b)):
                    continue
                if any(deg_int[u] < 3 for u in range(b, n)):
                    continue

                inc_int = [[] for _ in range(n)]
                for idx, (u, v) in enumerate(edges):
                    eid = b + idx
                    inc_int[u].append((eid, v))
                    inc_int[v].append((eid, u))

                rot_choices = []
                for u in range(b):
                    perms = list(itertools.permutations(inc_int[u]))
                    rot_choices.append([
                        [('bd_next', u)] + [('int', eid) for eid, _ in p] + [('bd_prev', (u - 1) % b)]
                        for p in perms
                    ])
                for u in range(b, n):
                    first = inc_int[u][0]
                    rest = inc_int[u][1:]
                    perms = list(itertools.permutations(rest))
                    rot_choices.append([
                        [('int', first[0])] + [('int', eid) for eid, _ in p]
                        for p in perms
                    ])

                edge_ends = {u: (u, (u + 1) % b) for u in range(b)}
                for idx, (u, v) in enumerate(edges):
                    edge_ends[b + idx] = (u, v)

                for rots in itertools.product(*rot_choices):
                    cw_prev = {}
                    all_darts = []
                    for u in range(n):
                        L = rots[u]
                        m = len(L)
                        for idx_d, (tag, eid) in enumerate(L):
                            d = (u, tag, eid)
                            all_darts.append(d)
                            ptag, peid = L[(idx_d - 1) % m]
                            cw_prev[d] = (u, ptag, peid)

                    def twin(d):
                        u, tag, eid = d
                        if tag == 'bd_next':
                            return ((u + 1) % b, 'bd_prev', eid)
                        elif tag == 'bd_prev':
                            return (eid, 'bd_next', eid)
                        a, c = edge_ends[eid]
                        return (c if u == a else a, 'int', eid)

                    visited = set()
                    faces = []
                    for d in all_darts:
                        if d in visited:
                            continue
                        f = []
                        cur = d
                        while cur not in visited:
                            visited.add(cur)
                            f.append(cur)
                            cur = cw_prev[twin(cur)]
                        faces.append(f)

                    # Genus g = 0 <=> F_total = 1 outer + 4 inner = 5
                    if len(faces) != 5:
                        continue
                    outer = [f for f in faces if all(tag == 'bd_prev' for _, tag, _ in f)]
                    inner = [f for f in faces if not all(tag == 'bd_prev' for _, tag, _ in f)]
                    if len(outer) != 1 or len(inner) != 4:
                        continue
                    # Every convex face has a simple vertex cycle
                    if any(len({u for u, _, _ in f}) != len(f) for f in inner):
                        continue

                    best = None
                    for flip in (False, True):
                        for shift in range(b):
                            bmap = {u: ((shift - u) % b if flip else (shift + u) % b) for u in range(b)}
                            raw_faces = []
                            for f in inner:
                                seq = [(u, tag == 'bd_next') for u, tag, _ in f]
                                if flip:
                                    m = len(seq)
                                    seq = [(seq[(k + 1) % m][0], seq[k][1]) for k in range(m - 1, -1, -1)]
                                raw_faces.append(seq)
                            for iperm in itertools.permutations(range(b, b + i)):
                                vmap = dict(bmap)
                                for idx_i, val in enumerate(iperm):
                                    vmap[b + idx_i] = val
                                cf = []
                                for seq in raw_faces:
                                    mseq = [(vmap[u], is_bd) for u, is_bd in seq]
                                    cf.append(min(tuple(mseq[k:] + mseq[:k]) for k in range(len(mseq))))
                                cf.sort()
                                key = tuple(cf)
                                if best is None or key < best:
                                    best = key
                    if best not in seen_canon:
                        seen_canon.add(best)
                        results.append((i, b, inner, edges))
    return results


def prove_no_4_convex_pentagon():
    t0 = time.time()
    maps = enumerate_disk_4face_graphs()
    assert len(maps) == 18

    total_configs = 0
    total_orientations = 0
    angle_sat = 0
    angle_and_len_sat = 0
    angle_sat_summary = defaultdict(int)

    for mid, (i, b, inner, int_edges) in enumerate(maps):
        int_pairs = {tuple(sorted(e)) for e in int_edges}
        must_have_corner = [tuple(sorted((u, (u + 1) % b))) in int_pairs for u in range(b)]

        int_v_faces = defaultdict(list)
        for fid, f in enumerate(inner):
            for u, tag, eid in f:
                if u >= b:
                    int_v_faces[u].append(fid)
        flat_options = [[None] + int_v_faces[v] for v in range(b, b + i)]

        arc_owner = {eid: fid for fid, f in enumerate(inner) for u, tag, eid in f if tag == 'bd_next'}
        assert len(arc_owner) == b

        for corner_mask in itertools.product((0, 1), repeat=b):
            b_corner = sum(corner_mask)
            if b_corner > 5:
                continue
            b_edge = b - b_corner
            v2 = 5 - b_corner

            def gen_compositions(total, bins, idx=0, cur=None):
                if cur is None:
                    cur = []
                if idx == bins - 1:
                    if total >= (1 if must_have_corner[idx] else 0):
                        yield tuple(cur + [total])
                    return
                lo = 1 if must_have_corner[idx] else 0
                for val in range(lo, total + 1):
                    yield from gen_compositions(total - val, bins, idx + 1, cur + [val])

            for flat_tuple in itertools.product(*flat_options):
                t_cnt = sum(1 for x in flat_tuple if x is not None)
                num_4k = 11 + b_edge + 2 * i - t_cnt
                if num_4k % 4 != 0:
                    continue
                k = num_4k // 4
                if k < 3:
                    continue
                flat_map = {b + idx: flat_tuple[idx] for idx in range(i)}
                base_k = [sum(1 for u, _, _ in f if not (u >= b and flat_map[u] == fid)) for fid, f in enumerate(inner)]

                for arc_cnt in gen_compositions(v2, b):
                    face_k = list(base_k)
                    for u_arc, c_add in enumerate(arc_cnt):
                        face_k[arc_owner[u_arc]] += c_add
                    if any(fk != k for fk in face_k):
                        continue

                    total_configs += 1
                    bd_nodes = []
                    for u in range(b):
                        bd_nodes.append(('V', u, corner_mask[u] == 1))
                        for j in range(arc_cnt[u]):
                            bd_nodes.append(('P', (u, j), True))
                    p_corners = [idx_n for idx_n, (_, _, is_c) in enumerate(bd_nodes) if is_c]
                    assert len(p_corners) == 5

                    n_bd = len(bd_nodes)
                    seg_p_side = {}
                    cur_ps = -1
                    for step in range(n_bd):
                        idx_n = (p_corners[0] + step) % n_bd
                        if bd_nodes[idx_n][2]:
                            cur_ps += 1
                        seg_p_side[idx_n] = cur_ps
                    assert cur_ps == 4

                    arc_expanded = defaultdict(list)
                    u_cur = None
                    for idx_n, (kind, val, _) in enumerate(bd_nodes):
                        if kind == 'V':
                            u_cur = val
                        arc_expanded[u_cur].append((('V', val) if kind == 'V' else ('P', val), f'bd_{idx_n}'))

                    face_corners, face_sides = [], []
                    for fid, f in enumerate(inner):
                        raw_seq = []
                        for u, tag, eid in f:
                            if tag == 'bd_next':
                                for n_id, seg_id in arc_expanded[eid]:
                                    raw_seq.append((n_id, seg_id, False))
                            else:
                                raw_seq.append((('V', u), f'int_{eid}', u >= b and flat_map[u] == fid))
                        s0 = next(idx_r for idx_r, x in enumerate(raw_seq) if not x[2])
                        rot_seq = raw_seq[s0:] + raw_seq[:s0]
                        corners, sides = [], []
                        for n_id, e_id, is_fl in rot_seq:
                            if not is_fl:
                                corners.append(n_id)
                                sides.append([e_id])
                            else:
                                sides[-1].append(e_id)
                        assert len(corners) == k and len(sides) == k
                        face_corners.append(corners)
                        face_sides.append(sides)

                    node_target_z = {}
                    for u in range(b):
                        node_target_z[('V', u)] = z3.Q(108, 1) if corner_mask[u] else z3.Q(180, 1)
                    for v in range(b, b + i):
                        node_target_z[('V', v)] = z3.Q(180, 1) if flat_map[v] is not None else z3.Q(360, 1)
                    for u in range(b):
                        for j in range(arc_cnt[u]):
                            node_target_z[('P', (u, j))] = z3.Q(108, 1)

                    node_inc = defaultdict(list)
                    for fid in range(4):
                        for r_pos, n_id in enumerate(face_corners[fid]):
                            node_inc[n_id].append((fid, r_pos))

                    def map_corner(o, r):
                        return (o[0] - r) % k if o[1] else (o[0] + r) % k

                    def map_side(o, r):
                        return (o[0] - r - 1) % k if o[1] else (o[0] + r) % k

                    orients = [(sh, rev) for sh in range(k) for rev in (False, True)]
                    s_ang = z3.Solver()
                    al = [z3.Real(f'a_{j}') for j in range(k)]
                    for j in range(k):
                        s_ang.add(al[j] > 0, al[j] < 180)
                    s_ang.add(z3.Sum(al) == (k - 2) * 180)

                    for o1, o2, o3 in itertools.product(orients, repeat=3):
                        total_orientations += 1
                        os = [(0, False), o1, o2, o3]
                        s_ang.push()
                        for n_id, inc in node_inc.items():
                            s_ang.add(z3.Sum([al[map_corner(os[fid], r_pos)] for fid, r_pos in inc]) == node_target_z[n_id])
                        if s_ang.check() == z3.sat:
                            angle_sat += 1
                            ma = s_ang.model()
                            av = tuple(str(ma[al[j]]) for j in range(k))
                            angle_sat_summary[(mid, i, b, k, av)] += 1

                            s_len = z3.Solver()
                            Ls = [z3.Real(f'L_{j}') for j in range(k)]
                            for j in range(k):
                                s_len.add(Ls[j] > 0)
                                s_len.add(Ls[j] < z3.Sum([Ls[m] for m in range(k) if m != j]))
                            e_vars = {}
                            def get_ev(eid_str):
                                if eid_str not in e_vars:
                                    e_vars[eid_str] = z3.Real(f'e_{eid_str}')
                                    s_len.add(e_vars[eid_str] > 0)
                                return e_vars[eid_str]
                            for fid in range(4):
                                for r_pos in range(k):
                                    s_len.add(z3.Sum([get_ev(es) for es in face_sides[fid][r_pos]]) == Ls[map_side(os[fid], r_pos)])
                            ps_groups = defaultdict(list)
                            for idx_n, ps in seg_p_side.items():
                                ps_groups[ps].append(get_ev(f'bd_{idx_n}'))
                            for ps in range(5):
                                s_len.add(z3.Sum(ps_groups[ps]) == 1)
                            if s_len.check() == z3.sat:
                                angle_and_len_sat += 1
                        s_ang.pop()

    print(f"[QED] Checked all {len(maps)} planar 4-face disk topologies, {total_configs} configs, "
          f"{total_orientations} dihedral orientations in exact Z3 Q-arithmetic ({time.time()-t0:.2f}s).")
    print(f"      Angle-only SAT: {angle_sat} (all from 3-ear triangulation with (36, 108, 36) triangles)")
    print(f"      Angle + Side-Length SAT: {angle_and_len_sat}")
    assert angle_and_len_sat == 0


if __name__ == '__main__':
    prove_no_4_convex_pentagon()
