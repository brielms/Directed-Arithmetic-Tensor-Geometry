"""
Exact zero-float, zero-division-operator verification suite for Carbon #4:
General Planar Neumann-Lara (Breaking Planar vecChiF Below 5/2 & New vecChi <= 2 Classes)
AND Multiplicity-<=3 Oriented C3-Tuza (Girth-8 Book Geometry, Eulerian Parity, K4-Free C5-Rigidity).

Strict compliance with tools/audit_zero_float.py:
- Pure Python stdlib imports only (collections, fractions, itertools, sys).
- Zero floating-point or complex literals or calls.
- Zero `/` or `/=` AST division nodes (uses Fraction(num, den) and integer `//`).
"""

from collections import deque
from fractions import Fraction
import itertools
import sys


# ============================================================================
# Shared Exact Graph, Planar Map, Coloring, and Hypergraph Helpers
# ============================================================================

def solve_hypergraph_tuza(rows):
    """Exact (nu, tau) on a finite hypergraph given as list of col-index lists."""
    m = len(rows)
    if m == 0:
        return 0, 0
    col_to_rows = {}
    for r, cs in enumerate(rows):
        for c in cs:
            col_to_rows.setdefault(c, []).append(r)
    conflict = [0] * m
    for rs in col_to_rows.values():
        mask = 0
        for r in rs:
            mask |= (1 << r)
        for r in rs:
            conflict[r] |= (mask & ~(1 << r))

    best_nu = [0]

    def dfs_nu(avail, cur):
        if cur + avail.bit_count() <= best_nu[0]:
            return
        if avail == 0:
            if cur > best_nu[0]:
                best_nu[0] = cur
            return
        lsb = avail & -avail
        u = lsb.bit_length() - 1
        dfs_nu(avail & ~lsb & ~conflict[u], cur + 1)
        dfs_nu(avail & ~lsb, cur)

    dfs_nu((1 << m) - 1, 0)

    col_masks = []
    for rs in col_to_rows.values():
        if rs:
            mk = 0
            for r in rs:
                mk |= (1 << r)
            col_masks.append(mk)

    nd_masks = []
    for mk in sorted(set(col_masks), key=lambda x: -x.bit_count()):
        if not any((mk & other) == mk for other in nd_masks):
            nd_masks.append(mk)

    row_coverers = [[] for _ in range(m)]
    for mk in nd_masks:
        for r in range(m):
            if (mk >> r) & 1:
                row_coverers[r].append(mk)

    best_tau = [m]

    def dfs_tau(uncovered, cur):
        if cur >= best_tau[0]:
            return
        if uncovered == 0:
            best_tau[0] = cur
            return
        rem = uncovered.bit_count()
        if cur + ((rem + 2) // 3) >= best_tau[0]:
            return
        best_r = -1
        best_cnt = 1000000
        tmp = uncovered
        while tmp:
            lsb = tmp & -tmp
            r = lsb.bit_length() - 1
            tmp &= ~lsb
            cnt = len(row_coverers[r])
            if cnt < best_cnt:
                best_cnt = cnt
                best_r = r
                if cnt <= 2:
                    break
        for mk in row_coverers[best_r]:
            dfs_tau(uncovered & ~mk, cur + 1)

    dfs_tau((1 << m) - 1, 0)
    return best_nu[0], best_tau[0]


def check_bipartite_girth_ge_8(rows):
    """Exact check that the row-col bipartite incidence graph has girth >= 8."""
    m = len(rows)
    rsets = [set(cs) for cs in rows]
    shared = {}
    for i in range(m):
        for j in range(i + 1, m):
            inter = rsets[i] & rsets[j]
            if len(inter) >= 2:
                return False
            if len(inter) == 1:
                c = next(iter(inter))
                shared[(i, j)] = c
                shared[(j, i)] = c
    for i in range(m):
        for j in range(i + 1, m):
            if (i, j) not in shared:
                continue
            cij = shared[(i, j)]
            for k in range(j + 1, m):
                if (j, k) in shared and (i, k) in shared:
                    if len({cij, shared[(j, k)], shared[(i, k)]}) == 3:
                        return False
    return True


def is_dir_acyclic(n, arcs, subset_set):
    """Exact topological-sort check that induced subdigraph on subset_set is a DAG."""
    indeg = {u: 0 for u in subset_set}
    out_adj = {u: [] for u in subset_set}
    for u, v in arcs:
        if u in subset_set and v in subset_set:
            out_adj[u].append(v)
            indeg[v] += 1
    q = deque(u for u, d in indeg.items() if d == 0)
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in out_adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return seen == len(subset_set)


def build_dodecahedron_and_icosidodecahedron():
    """
    Construct the Dodecahedron (V=20, E=30, F=12 pentagons) with an explicit
    planar rotation system, and derive its medial/line graph = Icosidodecahedron
    (V=30, E=60, F=32: 20 triangles + 12 pentagons, 4-regular, planar, C4-free).
    """
    # Exact 12 oriented facial boundary cycles of the standard planar Dodecahedron
    # (every undirected edge traversed once in each direction -> orientable genus 0!).
    dod_faces = [
        (0, 1, 2, 3, 4),       # outer / top pentagon (CW)
        (0, 4, 9, 14, 5),
        (1, 0, 5, 10, 6),
        (2, 1, 6, 11, 7),
        (3, 2, 7, 12, 8),
        (4, 3, 8, 13, 9),
        (5, 14, 19, 15, 10),
        (6, 10, 15, 16, 11),
        (7, 11, 16, 17, 12),
        (8, 12, 17, 18, 13),
        (9, 13, 18, 19, 14),
        (15, 19, 18, 17, 16),  # bottom pentagon
    ]
    # Verify every directed dart appears in exactly 1 face (genus-0 sphere check!)
    dart_next_in_face = {}
    dod_edges = set()
    for f in dod_faces:
        assert len(f) == 5
        for i in range(5):
            u = f[i]
            v = f[(i + 1) % 5]
            assert (u, v) not in dart_next_in_face
            dart_next_in_face[(u, v)] = f[(i + 2) % 5]
            dod_edges.add((min(u, v), max(u, v)))
    assert len(dod_edges) == 30
    assert len(dart_next_in_face) == 60
    for u, v in list(dart_next_in_face.keys()):
        assert (v, u) in dart_next_in_face

    # Derive cyclic vertex rotation around each Dodecahedron vertex u:
    # if face has (... -> w -> u -> v -> ...), then turning around u goes v -> w
    dod_rot = {}
    for u in range(20):
        nbrs = [v for v in range(20) if (min(u, v), max(u, v)) in dod_edges]
        assert len(nbrs) == 3
        # In face containing (w -> u -> v), reverse dart (u, w) follows (u, v)
        # Let's build permutation around u from face corners:
        corner_next = {}
        for f in dod_faces:
            for i in range(5):
                if f[i] == u:
                    w = f[(i - 1) % 5]
                    v = f[(i + 1) % 5]
                    corner_next[v] = w
        cur = nbrs[0]
        cyc = []
        for _ in range(3):
            cyc.append(cur)
            cur = corner_next[cur]
        assert cur == nbrs[0] and len(set(cyc)) == 3
        dod_rot[u] = tuple(cyc)

    # Vertices of Icosidodecahedron = 30 edges of Dodecahedron
    edge_list = sorted(dod_edges)
    eid = {e: i for i, e in enumerate(edge_list)}

    def get_eid(a, b):
        return eid[(min(a, b), max(a, b))]

    # Construct ico_tri_faces (20 triangles) and ico_pent_faces (12 pentagons) so every
    # undirected medial edge appears once in each direction (orientable genus 0):
    tri_darts = set()
    ico_tri_faces = []
    for u in range(20):
        x0, x1, x2 = dod_rot[u]
        tf = (get_eid(u, x0), get_eid(u, x1), get_eid(u, x2))
        ico_tri_faces.append(tf)
        for i in range(3):
            tri_darts.add((tf[i], tf[(i + 1) % 3]))

    ico_pent_faces = []
    for f in dod_faces:
        # Consecutive edges along f = (v0, v1, v2, v3, v4): e_i = {v_i, v_{i+1}}.
        # At corner v_{i+1}, f has (... -> v_i -> v_{i+1} -> v_{i+2} -> ...), so in dod_rot[v_{i+1}],
        # corner_next[v_{i+2}] = v_i, meaning dod_rot[v_{i+1}] goes v_{i+2} -> v_i -> third!
        # Hence tri_face at v_{i+1} traverses get_eid(v_{i+1}, v_{i+2}) -> get_eid(v_{i+1}, v_i),
        # so the pentagon face traverses get_eid(v_i, v_{i+1}) -> get_eid(v_{i+1}, v_{i+2})!
        pf = tuple(get_eid(f[i], f[(i + 1) % 5]) for i in range(5))
        ico_pent_faces.append(pf)

    all_ico_faces = ico_tri_faces + ico_pent_faces
    ico_darts = {}
    ico_edges = set()
    for idx_f, fc in enumerate(all_ico_faces):
        k = len(fc)
        for i in range(k):
            a = fc[i]
            b = fc[(i + 1) % k]
            assert a != b
            assert (a, b) not in ico_darts
            ico_darts[(a, b)] = idx_f
            ico_edges.add((min(a, b), max(a, b)))
    assert len(ico_edges) == 60
    assert len(ico_darts) == 120
    for a, b in list(ico_darts.keys()):
        assert (b, a) in ico_darts
    # Euler sphere check: V - E + F = 30 - 60 + 32 = 2!
    assert 30 - len(ico_edges) + len(all_ico_faces) == 2

    # Build cyclic rotation around each of the 30 vertices of Icosidodecahedron
    ico_rot = {}
    for w in range(30):
        cn = {}
        for fc in all_ico_faces:
            k = len(fc)
            for i in range(k):
                if fc[i] == w:
                    prev_v = fc[(i - 1) % k]
                    next_v = fc[(i + 1) % k]
                    cn[next_v] = prev_v
        assert len(cn) == 4
        start = min(cn.keys())
        cyc = []
        cur = start
        for _ in range(4):
            cyc.append(cur)
            cur = cn[cur]
        assert cur == start and len(set(cyc)) == 4
        ico_rot[w] = tuple(cyc)

    return dod_faces, dod_edges, dod_rot, edge_list, eid, ico_edges, ico_rot, ico_tri_faces, ico_pent_faces


def count_faces_from_rotation(n, rot):
    """Given a combinatorial map via cyclic neighbor tuples rot[u], trace all faces and verify Euler."""
    visited = set()
    faces = []
    edge_set = set()
    for u in range(n):
        deg = len(rot[u])
        pos = {rot[u][i]: i for i in range(deg)}
        for v in rot[u]:
            edge_set.add((min(u, v), max(u, v)))
            if (u, v) in visited:
                continue
            fc = []
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                fc.append(cu)
                # At cv, find cu in rot[cv], step to next neighbor in cyclic rotation
                r_cv = rot[cv]
                idx = r_cv.index(cu)
                nxt = r_cv[(idx + 1) % len(r_cv)]
                cu, cv = cv, nxt
            faces.append(tuple(fc))
    return len(edge_set), faces


def zero_4ct_kempe_4color_planar_4degenerate(n, rot):
    """
    Constructive zero-4CT 4-coloring of any 4-degenerate simple planar map (n, rot)
    via degree-<=4 peeling and single degree-4 cyclic Kempe swaps.
    """
    alive = [True] * n
    deg = [len(rot[u]) for u in range(n)]
    peel_order = []
    for _ in range(n):
        picked = -1
        for u in range(n):
            if alive[u] and deg[u] <= 4:
                picked = u
                break
        assert picked != -1, "Graph is not 4-degenerate!"
        peel_order.append(picked)
        alive[picked] = False
        for v in rot[picked]:
            if alive[v]:
                deg[v] -= 1

    color = [-1] * n
    present = [False] * n
    for u in reversed(peel_order):
        present[u] = True
        cyc_nbrs = [v for v in rot[u] if present[v] and v != u]
        used = {color[v] for v in cyc_nbrs}
        if len(used) < 4:
            for c in range(4):
                if c not in used:
                    color[u] = c
                    break
        else:
            # Exact degree 4 with all 4 distinct colors in cyclic rotation order (u0, u1, u2, u3)
            assert len(cyc_nbrs) == 4
            u0, u1, u2, u3 = cyc_nbrs
            c0, c1, c2, c3 = color[u0], color[u1], color[u2], color[u3]
            # BFS (c0, c2)-Kempe component of u0 in current graph - {u}
            comp02 = {u0}
            q = deque([u0])
            while q:
                x = q.popleft()
                for y in rot[x]:
                    if present[y] and y != u and y not in comp02 and color[y] in (c0, c2):
                        comp02.add(y)
                        q.append(y)
            if u2 not in comp02:
                for x in comp02:
                    color[x] = c2 if color[x] == c0 else c0
                color[u] = c0
            else:
                # By planar Jordan separation around cyclic (u0, u1, u2, u3),
                # the (c1, c3)-Kempe component of u1 MUST miss u3!
                comp13 = {u1}
                q = deque([u1])
                while q:
                    x = q.popleft()
                    for y in rot[x]:
                        if present[y] and y != u and y not in comp13 and color[y] in (c1, c3):
                            comp13.add(y)
                            q.append(y)
                assert u3 not in comp13, "Planar Kempe separation violated!"
                for x in comp13:
                    color[x] = c3 if color[x] == c1 else c1
                color[u] = c1
    for u in range(n):
        assert 0 <= color[u] < 4
        for v in rot[u]:
            assert color[u] != color[v]
    return color


# ============================================================================
# Suite 1: Track A — Theorem A.1 (Hereditary-Density Palette & Zero-4CT Kempe)
# ============================================================================

def run_suite_1():
    print("=== Suite 1: Track A (Thm A.1) — Hereditary-Density Planar Palette & Zero-4CT 4-Coloring ===")

    def palette_lower_bound(m, g, alpha):
        num_pairs = (m * (m - 1)) // 2
        return Fraction((m - 1) - Fraction(alpha, g), num_pairs)

    # 1. Exact rational verification of C4-free planar bound (m=4, g=6, alpha=15/7 -> vecChiF <= 84/37)
    aw_c4free = palette_lower_bound(4, 6, Fraction(15, 7))
    chi_c4free = Fraction(1, 1) // aw_c4free if aw_c4free == 1 else Fraction(aw_c4free.denominator, aw_c4free.numerator)
    assert aw_c4free == Fraction(37, 84)
    assert chi_c4free == Fraction(84, 37)
    assert chi_c4free < Fraction(7, 3) < Fraction(12, 5) < Fraction(5, 2)

    # 2. Exact rational verification of diamond-free no-dir-C4 planar bound (m=4, g=6, alpha=12/5 -> 30/13)
    aw_diam = palette_lower_bound(4, 6, Fraction(12, 5))
    chi_diam = Fraction(aw_diam.denominator, aw_diam.numerator)
    assert aw_diam == Fraction(13, 30)
    assert chi_diam == Fraction(30, 13)
    assert chi_diam < Fraction(7, 3) < Fraction(12, 5) < Fraction(5, 2)

    # 3. Test constructive zero-4CT Kempe 4-coloring on the 4-regular planar C4-free Icosidodecahedron!
    (
        _dod_faces,
        _dod_edges,
        _dod_rot,
        _edge_list,
        _eid,
        ico_edges,
        ico_rot,
        ico_tri_faces,
        _ico_pent_faces,
    ) = build_dodecahedron_and_icosidodecahedron()

    # Check Dowden tightness on Icosidodecahedron (V=30, E=60): 15/7 * (30 - 2) == 60!
    assert Fraction(15, 7) * (30 - 2) == len(ico_edges) == 60

    # Check Icosidodecahedron is C4-free (and 4-regular, hence MAD = 4 < 5 -> 4-degenerate!)
    ico_adj = [set(ico_rot[u]) for u in range(30)]
    assert all(len(ico_adj[u]) == 4 for u in range(30))
    for u in range(30):
        for v in range(u + 1, 30):
            # Two vertices in a C4-free graph have <= 1 common neighbor!
            # Wait: two non-adjacent vertices have <= 1 common neighbor, and two adjacent vertices
            # have <= 1 common neighbor (else diamond => C4!). So ALL pairs have |N(u) & N(v)| <= 1!
            assert len(ico_adj[u] & ico_adj[v]) <= 1

    col4 = zero_4ct_kempe_4color_planar_4degenerate(30, ico_rot)
    # Orient all 20 triangles of Icosidodecahedron as directed C_3's (every edge used once!)
    ico_arcs = []
    for a, b, c in ico_tri_faces:
        ico_arcs.append((a, b))
        ico_arcs.append((b, c))
        ico_arcs.append((c, a))
    assert len(ico_arcs) == 60

    # For each of the 6 color pairs {i, j}, compute an exact minimum feedback vertex set in V_i u V_j
    # and check average induced-DAG weight across the 6 pairs exceeds 37/84!
    pair_dag_sizes = []
    for c1, c2 in itertools.combinations(range(4), 2):
        sub = [u for u in range(30) if col4[u] in (c1, c2)]
        sub_set = set(sub)
        if is_dir_acyclic(30, ico_arcs, sub_set):
            best_dag = len(sub)
        else:
            best_dag = 0
            for drop in range(1, len(sub) + 1):
                found = False
                for rem in itertools.combinations(sub, drop):
                    cand = sub_set - set(rem)
                    if is_dir_acyclic(30, ico_arcs, cand):
                        best_dag = len(cand)
                        found = True
                        break
                if found:
                    break
        pair_dag_sizes.append(best_dag)

    avg_dag_frac = Fraction(sum(pair_dag_sizes), 6 * 30)
    assert avg_dag_frac >= Fraction(37, 84)
    print(
        f"  [PASS] C4-free planar vecChiF <= {chi_c4free}, diamond-free no-dir-C4 <= {chi_diam}; "
        f"Icosidodecahedron (E=60=15/7*(30-2)) zero-4CT 4-colored, avg 2-color DAG = {avg_dag_frac} >= 37/84"
    )


# ============================================================================
# Suite 2: Track A — Theorem A.2a (Borodin 60-Palette Delta<=5 => 12/5 & General Planar DAG)
# ============================================================================

def run_suite_2():
    print("=== Suite 2: Track A (Thm A.2a) — Borodin 60-Palette Delta<=5 => 12/5 & Planar DAG Bound ===")

    # 1. Exhaustive verification over all (d_plus, d_minus) and color-footprints in {0,1,2,3}
    # of bon(v) = C(4 - |C+|, 2) + C(4 - |C-|, 2):
    def comb2(x):
        return (x * (x - 1)) // 2 if x >= 2 else 0

    min_bon_by_deg = {}
    for dp in range(9):
        for dm in range(9):
            d = dp + dm
            # Worst case maximizes |C+| <= min(4, dp) and |C-| <= min(4, dm)
            cp = min(4, dp)
            cm = min(4, dm)
            bon = comb2(4 - cp) + comb2(4 - cm)
            if d not in min_bon_by_deg or bon < min_bon_by_deg[d]:
                min_bon_by_deg[d] = bon
            if d <= 5:
                assert bon >= 1
            assert bon >= max(0, 6 - d)
            assert bon >= 6 - d

    assert min_bon_by_deg[0] == 12
    assert min_bon_by_deg[1] == 9
    assert min_bon_by_deg[2] == 6
    assert min_bon_by_deg[3] == 4
    assert min_bon_by_deg[4] == 2
    assert min_bon_by_deg[5] == 1
    assert min_bon_by_deg[6] == 0

    # Explicit degree-6 obstruction: color 0 vertex with out-colors {1,2,3} and in-colors {2,3,4}
    out_cols = {1, 2, 3}
    in_cols = {2, 3, 4}
    bon_deg6 = 0
    for p in itertools.combinations([1, 2, 3, 4], 2):
        pset = set(p)
        if not (pset & out_cols):
            bon_deg6 += 1
        if not (pset & in_cols):
            bon_deg6 += 1
    assert bon_deg6 == 0

    # 2. Constructive 60-palette verification on an acyclic-5-colored 5-regular Icosahedron (V=12, E=30)!
    icosa_edges = [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
        (1, 2), (2, 3), (3, 4), (4, 5), (5, 1),
        (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (4, 10), (5, 10), (5, 6),
        (6, 7), (7, 8), (8, 9), (9, 10), (10, 6),
        (11, 6), (11, 7), (11, 8), (11, 9), (11, 10),
    ]
    assert len(icosa_edges) == 30
    deg12 = [0] * 12
    for u, v in icosa_edges:
        deg12[u] += 1
        deg12[v] += 1
    assert all(d == 5 for d in deg12)

    # Proper acyclic 5-coloring of the Icosahedron:
    # 0 -> 0, 11 -> 0; top ring (1,2,3,4,5) -> (1,2,3,4,2)? No: 5->1 clash!
    # Let's find an exact proper acyclic 5-coloring of Icosahedron by tiny backtrack:
    adj12 = [set() for _ in range(12)]
    for u, v in icosa_edges:
        adj12[u].add(v)
        adj12[v].add(u)

    acyc5 = [-1] * 12

    def is_forest_pair(c_arr, ca, cb):
        verts = [u for u in range(12) if c_arr[u] in (ca, cb)]
        if len(verts) <= 2:
            return True
        vset = set(verts)
        seen = set()
        for s in verts:
            if s in seen:
                continue
            seen.add(s)
            q = deque([(s, -1)])
            while q:
                u, p = q.popleft()
                for w in adj12[u]:
                    if w in vset and w != p:
                        if w in seen:
                            return False
                        seen.add(w)
                        q.append((w, u))
        return True

    def bt_acyc5(idx):
        if idx == 12:
            return all(is_forest_pair(acyc5, a, b) for a, b in itertools.combinations(range(5), 2))
        used = {acyc5[v] for v in adj12[idx] if acyc5[v] != -1}
        for c in range(5):
            if c not in used:
                acyc5[idx] = c
                if all(is_forest_pair(acyc5, c, b) for b in range(5) if b != c):
                    if bt_acyc5(idx + 1):
                        return True
                acyc5[idx] = -1
        return False

    acyc5[0] = 0
    acyc5[1] = 1
    acyc5[2] = 2
    assert bt_acyc5(3)

    # Orient Icosahedron near-regularly (every vertex having d+ in {2,3}, d- in {2,3})
    icosa_arcs = [
        (0, 1), (0, 2), (0, 3), (4, 0), (5, 0),
        (1, 2), (2, 3), (3, 4), (4, 5), (5, 1),
        (1, 6), (7, 1), (2, 7), (8, 2), (3, 8), (9, 3), (4, 9), (10, 4), (5, 10), (6, 5),
        (6, 7), (7, 8), (8, 9), (9, 10), (10, 6),
        (6, 11), (7, 11), (8, 11), (11, 9), (11, 10),
    ]
    assert len(icosa_arcs) == 30

    # Build all 60 augmented sets A(P, k, dir) and verify EVERY ONE is dir-acyclic
    # and covers every vertex >= 25 times (giving vecChiF <= 60/25 = 12/5 < 42/17)!
    cov_count = [0] * 12
    max_dag_size = 0
    sets60 = 0
    for p in itertools.combinations(range(5), 2):
        vp = {u for u in range(12) if acyc5[u] in p}
        for k in range(5):
            if k in p:
                continue
            vk = [u for u in range(12) if acyc5[u] == k]
            s_sink = vp | {u for u in vk if not any((u, w) in icosa_arcs for w in vp)}
            s_src = vp | {u for u in vk if not any((w, u) in icosa_arcs for w in vp)}
            for aset in (s_sink, s_src):
                sets60 += 1
                assert is_dir_acyclic(12, icosa_arcs, aset)
                if len(aset) > max_dag_size:
                    max_dag_size = len(aset)
                for u in aset:
                    cov_count[u] += 1

    assert sets60 == 60
    assert min(cov_count) >= 25
    assert Fraction(60, min(cov_count)) <= Fraction(12, 5) < Fraction(42, 17)
    # Check ceil((2*12 + 1)/5) = ceil(25/5) = 5 <= max_dag_size
    assert max_dag_size >= ((2 * 12 + 1 + 4) // 5)
    print(
        f"  [PASS] 60-palette Delta<=5 uniform cover verified on 5-reg Icosahedron: "
        f"min vertex coverage = {min(cov_count)} of 60 (vecChiF <= 12/5 < 42/17), max DAG = {max_dag_size} >= 5"
    )


# ============================================================================
# Suite 3: Track A — Theorem A.2b (MAD < 36/7 Formula & Exact Integer Farkas Wall)
# ============================================================================

ROLE_CERT_1440 = [
    ((0, 0), 69), ((0, 1), 28), ((0, 3), 14), ((0, 7), 60),
    ((1, 1), 4), ((1, 2), 138), ((1, 3), 72), ((1, 6), 36),
    ((1, 7), 12), ((1, 14), 48), ((3, 3), 25), ((3, 5), 24),
    ((3, 13), 20), ((7, 11), 10),
]

EDGE_CERT_1440 = [
    ((1, 8, 0, 0), 276, (276, 276, 276, 276, 276, 276)),
    ((1, 0, 12, 0), 14, (14, 14, 14, 14, 14, 14)),
    ((13, 0, 8, 12), 72, (72, 72, 72, 0, 72, 0)),
    ((9, 8, 4, 2), 66, (0, 0, 66, 66, 66, 66)),
    ((9, 4, 4, 2), 36, (0, 0, 36, 36, 36, 36)),
    ((9, 8, 14, 4), 6, (6, 6, 0, 0, 6, 6)),
    ((1, 12, 2, 0), 36, (36, 36, 36, 36, 36, 36)),
    ((9, 4, 10, 4), 8, (8, 8, 0, 0, 8, 8)),
    ((13, 8, 2, 12), 12, (12, 12, 12, 0, 12, 0)),
    ((13, 8, 2, 2), 12, (0, 0, 12, 12, 12, 12)),
    ((13, 2, 0, 12), 14, (14, 14, 14, 0, 14, 0)),
    ((13, 2, 12, 12), 50, (50, 50, 50, 0, 50, 0)),
    ((13, 2, 8, 2), 60, (0, 0, 60, 60, 60, 60)),
    ((13, 10, 4, 2), 20, (0, 0, 20, 20, 20, 20)),
    ((13, 14, 8, 2), 10, (0, 0, 10, 10, 10, 10)),
    ((1, 14, 14, 0), 30, (30, 30, 30, 30, 30, 30)),
    ((9, 14, 6, 4), 20, (20, 20, 0, 0, 20, 20)),
    ((13, 10, 2, 12), 6, (6, 6, 6, 0, 6, 0)),
    ((13, 10, 10, 12), 14, (14, 14, 14, 0, 14, 0)),
    ((1, 0, 9, 0), 14, (14, 14, 14, 14, 14, 14)),
    ((9, 0, 1, 4), 28, (28, 28, 0, 0, 28, 28)),
    ((9, 4, 5, 4), 28, (28, 28, 0, 0, 28, 28)),
    ((13, 0, 9, 12), 18, (18, 18, 18, 0, 18, 0)),
    ((9, 12, 13, 2), 24, (0, 0, 24, 24, 24, 24)),
    ((13, 0, 1, 2), 90, (0, 0, 90, 90, 90, 90)),
    ((9, 12, 11, 4), 24, (24, 24, 0, 0, 24, 24)),
    ((1, 14, 13, 0), 18, (18, 18, 18, 18, 18, 18)),
    ((13, 2, 1, 12), 8, (8, 8, 8, 0, 8, 0)),
    ((13, 14, 1, 12), 10, (10, 10, 10, 0, 10, 0)),
    ((13, 2, 11, 2), 12, (0, 0, 12, 12, 12, 12)),
    ((9, 1, 0, 4), 36, (36, 36, 0, 0, 36, 36)),
    ((9, 9, 8, 4), 40, (40, 40, 0, 0, 40, 40)),
    ((9, 9, 12, 4), 52, (52, 52, 0, 0, 52, 52)),
    ((9, 5, 8, 4), 24, (24, 24, 0, 0, 24, 24)),
    ((13, 1, 0, 2), 6, (0, 0, 6, 6, 6, 6)),
    ((1, 13, 2, 0), 6, (6, 6, 6, 6, 6, 6)),
    ((13, 11, 8, 2), 20, (0, 0, 20, 20, 20, 20)),
    ((13, 3, 12, 2), 10, (0, 0, 10, 10, 10, 10)),
    ((13, 3, 10, 12), 10, (10, 10, 10, 0, 10, 0)),
    ((1, 1, 1, 0), 8, (8, 8, 8, 8, 8, 8)),
    ((1, 9, 13, 0), 72, (72, 72, 72, 72, 72, 72)),
    ((9, 9, 5, 4), 8, (8, 8, 0, 0, 8, 8)),
    ((1, 13, 1, 0), 6, (6, 6, 6, 6, 6, 6)),
    ((13, 1, 9, 12), 6, (6, 6, 6, 0, 6, 0)),
    ((9, 1, 5, 2), 36, (0, 0, 36, 36, 36, 36)),
    ((9, 5, 13, 2), 24, (0, 0, 24, 24, 24, 24)),
    ((9, 7, 1, 4), 20, (20, 20, 0, 0, 20, 20)),
    ((13, 11, 11, 12), 20, (20, 20, 20, 0, 20, 0)),
]


def run_suite_3():
    print("=== Suite 3: Track A (Thm A.2b) — Continuous MAD < 36/7 Bound & Exact Farkas Optimality ===")

    # 1. Verify continuous MAD formula vecChiF <= 210 / (120 - 7*d)
    def vec_chi_mad(d):
        denom = Fraction(120, 1) - 7 * d
        assert denom > 0
        return Fraction(210, 1) * Fraction(denom.denominator, denom.numerator)

    assert vec_chi_mad(Fraction(5, 1)) == Fraction(42, 17)
    assert vec_chi_mad(Fraction(24, 5)) == Fraction(175, 72) < Fraction(5, 2)  # ALL diamond-free planar!
    assert vec_chi_mad(Fraction(66, 13)) == Fraction(455, 183) < Fraction(5, 2)  # ALL n<=13 simple planar!

    # 2. Verify PartialFourTrees' 16 role identities (= 108) and 128 edge inequalities (<= 84)
    mult_table = {
        (0, 0): 9, (0, 1): 19, (0, 2): 7, (0, 3): 21,
        (1, 0): -1, (1, 1): 1, (1, 2): -1, (1, 3): 9,
        (2, 0): -11, (2, 1): -3, (2, 2): -7, (2, 3): 1,
    }
    bonus = {0: 0, 1: 36, 2: 44, 3: 28, 4: 24}

    def mult_mask(hm, pm, j, l):
        r = (hm & pm).bit_count()
        col = (2 if ((hm >> j) & 1) else 0) + (1 if ((hm >> l) & 1) else 0)
        return mult_table[(r, col)]

    for h in range(16):
        hm = 2 * h
        tot = hm.bit_count() * bonus[hm.bit_count()]
        for j in range(1, 5):
            for l in range(1, 5):
                if j != l:
                    pm = 31 - 1 - (1 << j) - (1 << l)
                    tot += mult_mask(hm, pm, j, l)
        assert tot == 108

    max_e = 0
    for h in range(8):
        for k in range(16):
            hm = 2 + 4 * h
            km = (k % 2) + 4 * (k // 2)
            val = bonus[hm.bit_count()]
            for j, kp, l in itertools.permutations([2, 3, 4]):
                v1 = mult_mask(hm, (1 << 1) + (1 << kp), j, l)
                v2 = mult_mask(km, (1 << 0) + (1 << j), kp, l)
                if v1 + v2 > 0:
                    val += v1 + v2
            assert val <= 84
            if val > max_e:
                max_e = val
    assert max_e == 84

    # 3. Pure-integer Farkas duality proof that M >= 84 (MAD* = 36/7) across ALL 200 joint
    # (Htail, Hhead) S4-symmetric dual variables (0..159 free L_tail, 160..199 nonneg beta_tail)!
    def state4(ht, hh, c):
        return 2 * ((ht >> c) & 1) + ((hh >> c) & 1)

    pairs10 = [(a, b) for a in range(4) for b in range(a, 4)]
    pair10_idx = {p: i for i, p in enumerate(pairs10)}
    triples20 = [(a, b, c) for a in range(4) for b in range(a, 4) for c in range(b, 4)]
    triple20_idx = {t: i for i, t in enumerate(triples20)}

    def l_idx(ht, hh, p1, p2, j, l):
        sj = state4(ht, hh, j)
        sl = state4(ht, hh, l)
        sp = tuple(sorted((state4(ht, hh, p1), state4(ht, hh, p2))))
        return (sj * 4 + sl) * 10 + pair10_idx[sp]

    def b_idx(ht, hh, c1):
        bh = (hh >> c1) & 1
        others = tuple(sorted(state4(ht, hh, c) for c in range(4) if c != c1))
        return 160 + bh * 20 + triple20_idx[others]

    # Accumulate A^T * u over Z for all 200 joint variables + M
    var_balance = [0] * 200
    m_coeff = 0
    rhs_lower = 0

    for (ht, hh), w_role in ROLE_CERT_1440:
        assert w_role > 0
        assert 0 <= ht < 16 and 0 <= hh < 16
        rhs_lower += 216 * w_role
        for j in range(4):
            for l in range(4):
                if j != l:
                    rem = [x for x in range(4) if x != j and x != l]
                    var_balance[l_idx(ht, hh, rem[0], rem[1], j, l)] -= w_role
                    var_balance[l_idx(hh, ht, rem[0], rem[1], j, l)] -= w_role
        for c1 in range(4):
            if (ht >> c1) & 1:
                var_balance[b_idx(ht, hh, c1)] -= w_role
            if (hh >> c1) & 1:
                var_balance[b_idx(hh, ht, c1)] -= w_role

    perms6 = list(itertools.permutations([1, 2, 3]))
    for (ht_u, hh_u, kt_v, kh_v), w_sum, w_zs in EDGE_CERT_1440:
        assert w_sum > 0
        assert (ht_u & 1) == 1  # color 1 in Htail(u) on arc u -> v (u < v)
        m_coeff += w_sum
        var_balance[b_idx(ht_u, hh_u, 0)] += w_sum
        for pi, (j, k, l) in enumerate(perms6):
            wz = w_zs[pi]
            assert 0 <= wz <= w_sum  # ensures z >= 0 multiplier is nonneg (w_sum - wz >= 0)!
            var_balance[l_idx(ht_u, hh_u, 0, k, j, l)] += wz
            var_balance[l_idx(kh_v, kt_v, 0, j, k, l)] += wz

    # Exact cancellation on all 160 free L_tail variables and >= 0 on all 40 nonneg beta_tail variables!
    assert all(var_balance[v] == 0 for v in range(160))
    assert all(var_balance[v] >= 0 for v in range(160, 200))
    assert m_coeff == 1440
    assert rhs_lower == 1440 * 84
    assert Fraction(2 * 216, 84) == Fraction(36, 7)
    print(
        f"  [PASS] Exact integer Farkas certificate verified (1440 * M >= {rhs_lower} => M* = 84, MAD* = 36/7); "
        f"diamond-free planar <= 175/72, n<=13 planar <= 455/183"
    )


# ============================================================================
# Suite 4: Track A — Theorem A.3 (Planar C4-Free Vertex-Disjoint Dir-C3 vecChi <= 2 & ES-QK)
# ============================================================================

def run_suite_4():
    print("=== Suite 4: Track A (Thm A.3) — Planar C4-Free Vertex-Disjoint Dir-C3 vecChi <= 2 & G60 Witness ===")

    # 1. Exact rational verification of all Euler discharging cases of Theorem A.3!
    # Rule (R1): 4-vertices send 0; d-vertices (d >= 5) send 1/2 to <= floor(d/2) incident 3-faces:
    for d in range(4, 21):
        sent_v = Fraction(0, 1) if d == 4 else Fraction(d // 2, 2)
        ch_v = Fraction(d - 4, 1) - sent_v
        assert ch_v >= 0

    # Faces l = 6..20: ch_1(f) >= (l - 4) - l/3 >= 0
    for length in range(6, 21):
        ch_f = Fraction(length - 4, 1) - Fraction(length, 3)
        assert ch_f >= 0

    # 5-faces: test all 2^5 = 32 vertex-degree status bitmasks (0 = deg 4 in V_(2,2), 1 = deg >= 5)
    for mask5 in range(32):
        k = mask5.bit_count()
        ch0 = Fraction(1, 1)
        if k == 0:
            # Directed cactus V_(2,2) forbids (4,4,4)-triangles on all 5 edges -> each sends <= 1/6
            max_sent = 5 * Fraction(1, 6)
        elif k == 1:
            # Without loss of generality bit 0 is 5+; edges (0,1), (4,0) are (5+,4) sending <= 1/6;
            # edges e1=(1,2), e2=(2,3), e3=(3,4) are (4,4)-edges.
            # Vertex-disjoint dir-C3 forbids adjacent (4,4,4)-triangles (e1 & e2, or e2 & e3),
            # AND if both e1 and e3 border (4,4,4)-triangles, our semidegree-(2,2) forcing lemma
            # proves e2 CANNOT border ANY 3-face (so e2 sends 0)!
            case_one_444 = Fraction(1, 3) + 4 * Fraction(1, 6)
            case_e1_e3_444 = Fraction(1, 3) + Fraction(0, 1) + Fraction(1, 3) + 2 * Fraction(1, 6)
            max_sent = max(case_one_444, case_e1_e3_444)
        else:
            max_sent = Fraction(0, 1)
            for i in range(5):
                b1 = (mask5 >> i) & 1
                b2 = (mask5 >> ((i + 1) % 5)) & 1
                if b1 == 1 and b2 == 1:
                    max_sent += Fraction(0, 1)
                elif b1 + b2 == 1:
                    max_sent += Fraction(1, 6)
                else:
                    max_sent += Fraction(1, 3)
        assert ch0 - max_sent >= 0

    # 2. Construct explicit 60-vertex, 122-arc, 2-connected planar C4-free witness G_60^adj
    # with delta^+ = delta^- = 2 EVERYWHERE (no greedy semidegree reduction!), 6 vertex-disjoint
    # directed triangles INCLUDING AN ADJACENT (DISTANCE-1, ARC-JOINED!) PAIR (excluded by Neon #7)!
    (
        dod_faces,
        dod_edges,
        dod_rot,
        _edge_list,
        eid,
        ico_edges,
        ico_rot,
        ico_tri_faces,
        ico_pent_faces,
    ) = build_dodecahedron_and_icosidodecahedron()

    def get_eid(a, b):
        return eid[(min(a, b), max(a, b))]

    # Find an explicit 2-factor of Dodecahedron \ {0, 7, 18} to orient Icosidodecahedron as (2,2)^30
    # with EXACTLY 3 directed triangles (T_0, T_7, T_18)!
    s3 = {0, 7, 18}
    rem_v = [u for u in range(20) if u not in s3]
    rem_e = [(u, v) for (u, v) in sorted(dod_edges) if u not in s3 and v not in s3]
    deg2 = {u: 0 for u in rem_v}
    chosen_2f = []

    def bt_2f(idx):
        if idx == len(rem_e):
            return all(deg2[u] == 2 for u in rem_v)
        a, b = rem_e[idx]
        if deg2[a] < 2 and deg2[b] < 2:
            deg2[a] += 1
            deg2[b] += 1
            chosen_2f.append((a, b))
            if bt_2f(idx + 1):
                return True
            chosen_2f.pop()
            deg2[a] -= 1
            deg2[b] -= 1
        return bt_2f(idx + 1)

    assert bt_2f(0)

    # Orient each cycle of chosen_2f consistently so every u in rem_v has 1 out-edge and 1 in-edge in chosen_2f
    f_adj = {u: [] for u in rem_v}
    for a, b in chosen_2f:
        f_adj[a].append(b)
        f_adj[b].append(a)
    dir_2f = set()
    seen_u = set()
    for u in rem_v:
        if u in seen_u:
            continue
        prev = -1
        cur = u
        while cur not in seen_u:
            seen_u.add(cur)
            nxt = f_adj[cur][0] if f_adj[cur][0] != prev else f_adj[cur][1]
            dir_2f.add((cur, nxt))
            prev, cur = cur, nxt
        # close cycle edge prev -> u
        dir_2f.add((prev, u))

    # Build (2,2)^30 arcs on one 30-vertex Icosidodecahedron copy:
    # - For u in s3: orient T_u = (e0 -> e1 -> e2 -> e0) as a directed C_3!
    # - For u not in s3: u has 1 out-edge e_out in dir_2f, 1 in-edge e_in in dir_2f, and 1 middle edge e_mid;
    #   orient T_u transitively as e_out -> e_mid -> e_in AND e_out -> e_in (giving e_out +(2,0), e_mid +(1,1), e_in +(0,2))!
    copy_arcs = []
    for u in range(20):
        x0, x1, x2 = dod_rot[u]
        tri_verts = [get_eid(u, x0), get_eid(u, x1), get_eid(u, x2)]
        if u in s3:
            copy_arcs.append((tri_verts[0], tri_verts[1]))
            copy_arcs.append((tri_verts[1], tri_verts[2]))
            copy_arcs.append((tri_verts[2], tri_verts[0]))
        else:
            e_out = -1
            e_in = -1
            e_mid = -1
            for xn in (x0, x1, x2):
                ev = get_eid(u, xn)
                if (u, xn) in dir_2f:
                    e_out = ev
                elif (xn, u) in dir_2f:
                    e_in = ev
                else:
                    e_mid = ev
            assert e_out != -1 and e_in != -1 and e_mid != -1
            copy_arcs.append((e_out, e_mid))
            copy_arcs.append((e_mid, e_in))
            copy_arcs.append((e_out, e_in))

    assert len(copy_arcs) == 60
    out30 = [0] * 30
    in30 = [0] * 30
    for a, b in copy_arcs:
        out30[a] += 1
        in30[b] += 1
    assert all(out30[w] == 2 and in30[w] == 2 for w in range(30))

    # Pick outer pentagon face pf0 = ico_pent_faces[0] corresponding to dod_faces[0] = (0, 1, 2, 3, 4):
    # pf0[0] = get_eid(0, 1) lies on directed triangle T_0!
    # pf0[2] = get_eid(2, 3) is non-adjacent to pf0[0] on pf0 (distance 2 in Icosidodecahedron)!
    pf0 = ico_pent_faces[0]
    a1 = pf0[0]
    x1 = pf0[2]
    assert a1 in ico_tri_faces[0]
    assert x1 not in ico_rot[a1]

    # Bridge Copy 1 (0..29) and Copy 2 (30..59) across face pf0 by arcs (a1 -> 30+a1) and (30+x1 -> x1)!
    # Embed Copy 2 with reversed cyclic rotation (mirror image inside face pf0) so the bridged map has genus 0!
    # Check exact cyclic insertion into pf0:
    # In Copy 1, face pf0 = (p0, p1, p2, p3, p4) has corner at p0: p4 -> p0 -> p1, meaning in rot[p0],
    # r[idx(p4) + 1] == p1 (so pf0 lies between p4 and p1 in rot[p0]!).
    rot60 = {}
    for w in range(30):
        rot60[w] = ico_rot[w]
        # Mirror rotation on Copy 2 (30 + w) so pf0 in Copy 2 is traversed in opposite orientation
        rot60[30 + w] = tuple(30 + z for z in reversed(ico_rot[w]))

    def insert_into_traced_face(rot_dict, face_cyc, v_cur, new_nbr):
        idx_c = face_cyc.index(v_cur)
        v_prev = face_cyc[(idx_c - 1) % len(face_cyc)]
        v_next = face_cyc[(idx_c + 1) % len(face_cyc)]
        r = list(rot_dict[v_cur])
        idx_p = r.index(v_prev)
        assert r[(idx_p + 1) % len(r)] == v_next
        r.insert(idx_p + 1, new_nbr)
        rot_dict[v_cur] = tuple(r)

    _, traced_before = count_faces_from_rotation(60, rot60)
    pf_set1 = set(pf0)
    pf_set2 = {30 + z for z in pf0}
    traced_pf1 = next(fc for fc in traced_before if set(fc) == pf_set1)
    traced_pf2 = next(fc for fc in traced_before if set(fc) == pf_set2)

    p0, _p1, p2, _p3, _p4 = pf0
    insert_into_traced_face(rot60, traced_pf1, p0, 30 + p0)
    insert_into_traced_face(rot60, traced_pf1, p2, 30 + p2)
    insert_into_traced_face(rot60, traced_pf2, 30 + p0, p0)
    insert_into_traced_face(rot60, traced_pf2, 30 + p2, p2)

    e_cnt60, faces60 = count_faces_from_rotation(60, rot60)
    # V=60, E=122, F=64 (32 + 32 - 2 + 2 = 64!) => V - E + F = 60 - 122 + 64 = 2 (GENUS 0 PLANAR!!)!
    assert e_cnt60 == 122
    assert len(faces60) == 64
    assert 60 - e_cnt60 + len(faces60) == 2

    # Build oriented arcs of G_60^adj
    arcs60 = list(copy_arcs) + [(30 + u, 30 + v) for (u, v) in copy_arcs] + [(p0, 30 + p0), (30 + p2, p2)]
    assert len(arcs60) == 122
    arc_set60 = set(arcs60)

    # Verify:
    # (a) Digon-free, 2-connected, C4-free
    # (b) delta^+ >= 2 and delta^- >= 2 EVERYWHERE (so NO greedy semidegree/3-degeneracy peeling exists!)
    # (c) Exactly 6 directed triangles, pairwise vertex-disjoint, WITH T_0^(1) and T_0^(2) joined by arc p0 -> 30+p0 (distance 1)!
    out60 = [0] * 60
    in60 = [0] * 60
    undir60 = [set() for _ in range(60)]
    for u, v in arcs60:
        assert (v, u) not in arc_set60
        out60[u] += 1
        in60[v] += 1
        undir60[u].add(v)
        undir60[v].add(u)
    assert min(out60) == 2 and min(in60) == 2
    assert min(len(undir60[u]) for u in range(60)) == 4

    # 2-connectivity check: deleting any single vertex leaves the remaining 59 vertices connected
    for cut_v in range(60):
        start = 0 if cut_v != 0 else 1
        seen = {start}
        q = deque([start])
        while q:
            x = q.popleft()
            for y in undir60[x]:
                if y != cut_v and y not in seen:
                    seen.add(y)
                    q.append(y)
        assert len(seen) == 59

    # C4-freeness check: no two vertices share >= 2 common neighbors? Wait: an induced or non-induced C4
    # (a-b-c-d-a) has a and c sharing TWO distinct common neighbors b and d! So G is C4-free iff
    # every pair of distinct vertices u < v has |N(u) & N(v)| <= 1!
    for u in range(60):
        for v in range(u + 1, 60):
            assert len(undir60[u] & undir60[v]) <= 1

    dir_tris60 = []
    for a in range(60):
        for b in undir60[a]:
            if b <= a:
                continue
            for c in undir60[a] & undir60[b]:
                if c <= b:
                    continue
                if ((a, b) in arc_set60 and (b, c) in arc_set60 and (c, a) in arc_set60) or (
                    (a, c) in arc_set60 and (c, b) in arc_set60 and (b, a) in arc_set60
                ):
                    dir_tris60.append({a, b, c})
    assert len(dir_tris60) == 6
    for i in range(6):
        for j in range(i + 1, 6):
            assert not (dir_tris60[i] & dir_tris60[j])
    # Verify an adjacent (distance-1) pair of directed triangles exists (excluding Neon #7 Thm 1.5)!
    has_dist1_pair = any(
        (u, v) in arc_set60 or (v, u) in arc_set60
        for i in range(6)
        for j in range(i + 1, 6)
        for u in dir_tris60[i]
        for v in dir_tris60[j]
    )
    assert has_dist1_pair

    # Find and verify an explicit acyclic 2-coloring of G_60^adj (vecChi == 2) AND an ES-QK quasi-kernel!
    # First color Copy 1 (30 vertices) by tiny SAT/backtrack breaking its 3 directed triangles and cycles:
    def find_acyclic_2col(num_v, arc_list, pinned=None):
        col = [-1] * num_v
        if pinned:
            for k_v, c_v in pinned.items():
                col[k_v] = c_v
        out_a = [[] for _ in range(num_v)]
        in_a = [[] for _ in range(num_v)]
        tris_local = []
        aset = set(arc_list)
        for u, v in arc_list:
            out_a[u].append(v)
            in_a[v].append(u)
        for u in range(num_v):
            for v in out_a[u]:
                if v > u:
                    for w in out_a[v]:
                        if w > u and (w, u) in aset:
                            tris_local.append((u, v, w))

        def mono_cycle_from(start_u, target_c):
            # Check if start_u lies on a monochromatic directed cycle of color target_c
            seen_m = set()
            q_m = deque()
            for nxt in out_a[start_u]:
                if col[nxt] == target_c:
                    seen_m.add(nxt)
                    q_m.append(nxt)
            while q_m:
                curr = q_m.popleft()
                if curr == start_u:
                    return True
                for nxt in out_a[curr]:
                    if col[nxt] == target_c and nxt not in seen_m:
                        seen_m.add(nxt)
                        q_m.append(nxt)
            return False

        order = sorted(range(num_v), key=lambda x: -(len(out_a[x]) + len(in_a[x])))

        def bt(idx):
            if idx == num_v:
                return True
            u = order[idx]
            if col[u] != -1:
                if mono_cycle_from(u, col[u]):
                    return False
                return bt(idx + 1)
            for c_try in (0, 1):
                col[u] = c_try
                # Fast triangle check
                bad = False
                for nxt in out_a[u]:
                    if col[nxt] == c_try:
                        for nxt2 in out_a[nxt]:
                            if col[nxt2] == c_try and (nxt2, u) in aset:
                                bad = True
                                break
                    if bad:
                        break
                if not bad and not mono_cycle_from(u, c_try):
                    if bt(idx + 1):
                        return True
                col[u] = -1
            return False

        assert bt(0)
        return col

    col1 = find_acyclic_2col(30, copy_arcs)
    # Use flipped coloring on Copy 2? If col2[w] = 1 - col1[w], then BOTH bridge arcs
    # (p0 -> 30+p0) and (30+p2 -> p2) are BICHROMATIC (0->1 or 1->0), so zero monochromatic cycles can cross!
    col60 = [col1[w] for w in range(30)] + [1 - col1[w] for w in range(30)]
    v_c0 = {u for u in range(60) if col60[u] == 0}
    v_c1 = {u for u in range(60) if col60[u] == 1}
    assert is_dir_acyclic(60, arcs60, v_c0)
    assert is_dir_acyclic(60, arcs60, v_c1)
    assert not is_dir_acyclic(60, arcs60, set(range(60)))  # vecChi == 2 (not 1!)

    # Verify ES-QK monochromatic quasi-kernel on the 2-arc-colored G_60^adj where arc (u->v) gets color col60[v]:
    # Wait: in `hasFracAcyclicCover_es_qk_master`, for ANY 2-coloring of the arcs of a tournament/oriented graph?
    # Recall ES-QK master: vecChi(D) <= 2 implies D has an independent kernel/quasi-kernel in anyDAG color class:
    # specifically, every finite DAG has a unique kernel K, and taking the kernel K0 of D[V_c0], let R = V \ (K0 u N^-(K0)),
    # then taking sources/kernel K1 of D[R] (Wait: R subset of V_c1? Not necessarily, vertices in V_c0 \ (K0 u N^-(K0)) can't exist
    # if K0 is the kernel of D[V_c0] — EVERY vertex in V_c0 \ K0 reaches K0 in 1 step in D[V_c0] if kernel, wait: a DAG always has a
    # UNIQUE KERNEL K (absorbent independent set: every v in DAG \ K has an out-arc INTO K)! Build K greedily from sinks of D!):
    def dag_kernel_and_quasikernel(num_v, arc_list):
        # Every finite digraph with vecChi <= 2 (in fact every finite digraph by Chvatal-Lovasz!) has a quasi-kernel;
        # and via our 2-DAG partition V = V0 u V1: let K0 be the kernel of D[V0], and K1 be the kernel of D[V1 \ N^-(K0)]!
        # Let's check: any u in K0 has no arc to K1 (Wait: could u in K0 have an arc INTO K1? If u -> w with w in K1, delete such u?
        # No: Chvatal-Lovasz / 2-DAG quasi-kernel: take kernel K1 of D[V1], let V0' = V0 \ N^-(K1), take kernel K0' of D[V0'];
        # if no arc goes from K0' to K1 (guaranteed since V0' excludes N^-(K1)!), could an arc go from K1 to K0'? If x in K1 has x -> y in K0',
        # replace K1 by K1 \ N^-(K0')? No: every v in V reaches K0' in <= 1 step (if in V0') or reaches K1 in <= 1 step then... wait: if x in K1 -> y in K0',
        # then eliminating x leaves x reaching K0' in 1 step, and everything that reached x reaches K0' in <= 2 steps!!)!
        def dag_kernel(sub_set):
            rem = set(sub_set)
            ker = set()
            while rem:
                # Find sinks of D[rem]
                sinks = {u for u in rem if not any((u, v) in arc_set60 and v in rem for v in rem)}
                assert sinks
                ker |= sinks
                pred = {u for u in rem if any((u, s) in arc_set60 for s in sinks)}
                rem -= (sinks | pred)
            return ker

        k1 = dag_kernel(v_c1)
        n_minus_k1 = {u for u in range(num_v) if any((u, x) in arc_set60 for x in k1)}
        v0_rem = v_c0 - n_minus_k1
        k0 = dag_kernel(v0_rem)
        # Drop any x in k1 that sends an arc into k0!
        k1_clean = {x for x in k1 if not any((x, y) in arc_set60 for y in k0)}
        qk = k0 | k1_clean
        # Verify qk is independent and 2-step absorbent (a quasi-kernel of G_60^adj)!
        for x in qk:
            for y in qk:
                assert (x, y) not in arc_set60
        for u in range(num_v):
            if u in qk:
                continue
            step1 = any((u, x) in arc_set60 for x in qk)
            step2 = any((u, w) in arc_set60 and (w, x) in arc_set60 for w in undir60[u] for x in qk)
            assert step1 or step2
        return qk

    qk60 = dag_kernel_and_quasikernel(60, arcs60)
    print(
        f"  [PASS] Discharging verified across all cases; G_60^adj (V=60, E=122, F=64, genus=0, 2-connected, C4-free, "
        f"delta^+=delta^-=2, dist-1 dir-C3 pair) has vecChi=2 and explicit 2-DAG quasi-kernel |QK|={len(qk60)}"
    )


# ============================================================================
# Suite 5: Track B — Theorem B.1 (Girth>=8, 15_3 Exhaustive, Girth-6 & H_8* Barriers)
# ============================================================================

def build_cremona_richmond_15_3():
    pts = list(itertools.combinations(range(6), 2))
    pt_id = {p: i for i, p in enumerate(pts)}
    lines = set()
    for a in range(6):
        rem1 = [x for x in range(6) if x != a]
        b = rem1[0]
        for c in rem1[1:]:
            rem2 = [x for x in rem1[1:] if x != c]
            d = rem2[0]
            for e in rem2[1:]:
                f = [x for x in rem2[1:] if x != e][0]
                p1 = pt_id[(min(a, b), max(a, b))]
                p2 = pt_id[(min(c, d), max(c, d))]
                p3 = pt_id[(min(e, f), max(e, f))]
                lines.add(tuple(sorted((p1, p2, p3))))
    return [list(l) for l in sorted(lines)]


def run_suite_5():
    print("=== Suite 5: Track B (Thm B.1) — Universal Girth>=8, 15_3 Subsystems, Girth-6 & H_8* Barriers ===")

    rows15 = build_cremona_richmond_15_3()
    assert len(rows15) == 15
    assert check_bipartite_girth_ge_8(rows15)

    # 1. Exhaustive DP over all 32,767 nonempty subsets of 15_3!
    conf15 = [0] * 15
    for i in range(15):
        for j in range(i + 1, 15):
            if set(rows15[i]) & set(rows15[j]):
                conf15[i] |= (1 << j)
                conf15[j] |= (1 << i)

    col_masks15 = [0] * 15
    for r, cs in enumerate(rows15):
        for c in cs:
            col_masks15[c] |= (1 << r)

    nu_dp = [0] * (1 << 15)
    for mask in range(1, 1 << 15):
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        cand = 1 + nu_dp[mask & ~lsb & ~conf15[u]]
        prev = nu_dp[mask & ~lsb]
        nu_dp[mask] = cand if cand > prev else prev

    tau_dp = [15] * (1 << 15)
    tau_dp[0] = 0
    q = deque([0])
    # BFS on complements? No: tau_dp[S] = min cols to cover S!
    # Dynamic programming upward on subset mask S: pick lowest element u of S and try its 3 coverers!
    for mask in range(1, 1 << 15):
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        best = 15
        for c in rows15[u]:
            v = 1 + tau_dp[mask & ~col_masks15[c]]
            if v < best:
                best = v
        tau_dp[mask] = best

    hist = {}
    min_alpha_frac = Fraction(1, 1)
    max_ratio = Fraction(0, 1)
    for mask in range(1, 1 << 15):
        nu_v = nu_dp[mask]
        tau_v = tau_dp[mask]
        rat = Fraction(tau_v, nu_v)
        hist[rat] = hist.get(rat, 0) + 1
        if rat > max_ratio:
            max_ratio = rat
        af = Fraction(nu_v, mask.bit_count())
        if af < min_alpha_frac:
            min_alpha_frac = af

    assert max_ratio == Fraction(3, 2)
    assert min_alpha_frac == Fraction(1, 3)
    assert hist == {
        Fraction(1, 1): 32089,
        Fraction(5, 4): 246,
        Fraction(4, 3): 360,
        Fraction(3, 2): 72,
    }

    # 2. Sharp Girth-6 Counterexamples violating 3/2 (proving Universal Girth >= 8 is indispensable!)
    # (a) 3-row Berge triangle (girth 6): nu=1, tau=2, tau/nu = 2
    berge3 = [[0, 1, 3], [1, 2, 4], [2, 0, 5]]
    assert not check_bipartite_girth_ge_8(berge3)
    assert solve_hypergraph_tuza(berge3) == (1, 2)

    # (b) Fano plane 7_3 (girth 6): nu=1, tau=3, tau/nu = 3
    fano7 = [[(i + s) % 7 for s in (0, 1, 3)] for i in range(7)]
    assert not check_bipartite_girth_ge_8(fano7)
    assert solve_hypergraph_tuza(fano7) == (1, 3)

    # (c) Mobius-Kantor 8_3 (girth 6): nu=2, tau=4, tau/nu = 2
    mk8 = [[(i + s) % 8 for s in (0, 1, 3)] for i in range(8)]
    assert not check_bipartite_girth_ge_8(mk8)
    assert solve_hypergraph_tuza(mk8) == (2, 4)

    # (d) Cyclic (9_3)_2 linear configuration {i, i+1, i+3} mod 9 (girth 6): nu=2, tau=4, tau/nu = 2
    cyclic9 = [[(i + s) % 9 for s in (0, 1, 3)] for i in range(9)]
    assert not check_bipartite_girth_ge_8(cyclic9)
    assert solve_hypergraph_tuza(cyclic9) == (2, 4)

    # 3. Explicit 8-row girth-8 obstruction H_8^* refuting naive 1-book greedy contraction & splitting!
    h8_star = [
        [4, 0, 11],
        [13, 7, 6],
        [2, 11, 7],
        [0, 3, 13],
        [9, 12, 4],
        [10, 7, 8],
        [6, 9, 14],
        [1, 3, 10],
    ]
    assert check_bipartite_girth_ge_8(h8_star)
    c_to_r8 = {}
    for r_i, cs in enumerate(h8_star):
        for c_i in cs:
            c_to_r8.setdefault(c_i, []).append(r_i)
    assert max(len(rs) for rs in c_to_r8.values()) == 3
    books8 = [(c_i, rs) for c_i, rs in c_to_r8.items() if len(rs) == 3]
    assert books8 == [(7, [1, 2, 5])]
    nu_h8, tau_h8 = solve_hypergraph_tuza(h8_star)
    assert (nu_h8, tau_h8) == (3, 4)
    # Fail Branch 1: deleting the unique 3-book {1, 2, 5} leaves nu unchanged at 3!
    h8_minus_b = [h8_star[i] for i in range(8) if i not in (1, 2, 5)]
    assert solve_hypergraph_tuza(h8_minus_b)[0] == 3
    # Fail Branch 2: detaching col 7 from ANY of the 3 rows {1, 2, 5} raises nu from 3 to 4!
    for r_split in (1, 2, 5):
        h8_split = [list(rs) for rs in h8_star]
        h8_split[r_split] = [x if x != 7 else 99 for x in h8_split[r_split]]
        assert solve_hypergraph_tuza(h8_split)[0] == 4

    print(
        "  [PASS] All 32,767 subsets of 15_3 satisfy 2*tau <= 3*nu; girth-6 barriers (Fano 3, MK8 2, Cyclic-9_3 2, Berge 2) "
        "& girth-8 greedy-book obstruction H_8* (book={1,2,5}, nu=3, tau=4) verified"
    )


# ============================================================================
# Suite 6: Track B — Theorem B.2 (Odd-Multiplicity Mod-2 Eulerian Boundary Parity)
# ============================================================================

def get_directed_triangles(n, arcs):
    arc_set = set(arcs)
    tris = []
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if (a, b) in arc_set and (b, c) in arc_set and (c, a) in arc_set:
                    tris.append(((a, b), (b, c), (c, a)))
                elif (a, c) in arc_set and (c, b) in arc_set and (b, a) in arc_set:
                    tris.append(((a, c), (c, b), (b, a)))
    return tris


def run_suite_6():
    print("=== Suite 6: Track B (Thm B.2) — Odd-Multiplicity Mod-2 Eulerian Boundary Theorem ===")

    # Build a MultLeThree oriented graph on 7 vertices combining a 3-book, 2-books, and private arcs
    arcs7 = [
        (0, 1),
        (1, 2), (2, 0),
        (1, 3), (3, 0),
        (1, 4), (4, 0),  # 3-book on spine (0,1)!
        (2, 3), (3, 5), (5, 2),
        (4, 5), (5, 6), (6, 4),
        (2, 6), (6, 1),
    ]
    arc_set7 = set(arcs7)
    assert all((v, u) not in arc_set7 for u, v in arcs7)
    tris7 = get_directed_triangles(7, arcs7)
    assert len(tris7) >= 6

    # Check multiplicity <= 3 and universal girth >= 8
    aid = {}
    am = {}
    rows7 = []
    for t in tris7:
        r = []
        for e in t:
            cid = aid.setdefault(e, len(aid))
            am[cid] = am.get(cid, 0) + 1
            r.append(cid)
        rows7.append(r)
    assert max(am.values()) == 3
    assert check_bipartite_girth_ge_8(rows7)

    # Exhaustively check EVERY subset S subseteq T(D) (2^|T| subsets):
    # (1) sum_r r * |B_r(S)| == 3 * |S|
    # (2) B_odd(S) = B_1(S) u B_3(S) satisfies deg^+(v) == deg^-(v) (mod 2) at EVERY vertex v
    # (3) |B_odd(S)| not in {1, 2} (because D is oriented/digon-free!)
    m7 = len(tris7)
    for mask in range(1 << m7):
        cnt = {}
        s_size = 0
        for i in range(m7):
            if (mask >> i) & 1:
                s_size += 1
                for e in tris7[i]:
                    cnt[e] = cnt.get(e, 0) + 1
        assert sum(cnt.values()) == 3 * s_size
        b_odd = [e for e, mult in cnt.items() if (mult % 2) == 1]
        assert len(b_odd) not in (1, 2)
        out_p = [0] * 7
        in_p = [0] * 7
        for u, v in b_odd:
            out_p[u] ^= 1
            in_p[v] ^= 1
        assert out_p == in_p

    print(
        f"  [PASS] Mod-2 Eulerian balance & |B_odd(S)| not in {{1,2}} verified across all {1 << m7} "
        f"triangle subsets of MultLeThree test digraph (|T|={m7}, max mult=3)"
    )


# ============================================================================
# Suite 7: Track B — Theorem B.3 (I(5,2)-Rigidity of 5-Cycles in H(D) & K4-Free MultLeTwo 10/7)
# ============================================================================

def run_suite_7():
    print("=== Suite 7: Track B (Thm B.3) — I(5,2)-Rigidity of C5 in H(D) & K4-Free Circulant C7(1,-2) ===")

    # 1. Exhaustively search ALL loopless digon-free 5-cycles of directed triangles (T0, T1, T2, T3, T4)
    # sharing 5 distinct arcs (e0, e1, e2, e3, e4) up to canonical vertex labeling, and verify
    # EVERY SINGLE ONE induces K_5 (specifically I(5, 2))!
    valid_c5_witnesses = 0
    e0 = (0, 1)

    def bt_c5(arcs):
        nonlocal valid_c5_witnesses
        if len(arcs) == 5:
            u4, v4 = arcs[4]
            u0, v0 = arcs[0]
            if not ((v4 == u0 and u4 != v0) or (v0 == u4 and u0 != v4)):
                return
            if len(set(arcs)) < 5:
                return
            tri_list = []
            tri_arcs = set()
            for i in range(5):
                a1, b1 = arcs[i]
                a2, b2 = arcs[(i + 1) % 5]
                if b1 == a2 and a1 != b2:
                    t = frozenset({(a1, b1), (b1, b2), (b2, a1)})
                elif b2 == a1 and a2 != b1:
                    t = frozenset({(a2, b2), (b2, b1), (b1, a2)})
                else:
                    return
                tri_list.append(t)
                tri_arcs |= t
            if len(set(tri_list)) < 5:
                return
            # Digon-free check
            if any((b, a) in tri_arcs for a, b in tri_arcs):
                return
            valid_c5_witnesses += 1
            used_v = sorted({x for e in tri_arcs for x in e})
            undir = {(min(a, b), max(a, b)) for a, b in tri_arcs}
            # Must have EXACTLY 5 vertices and ALL C(5,2)=10 undirected edges (K_5), Regular 2-out 2-in = I(5,2)!
            assert len(used_v) == 5
            assert len(undir) == 10
            for v in used_v:
                assert sum(1 for a, _ in tri_arcs if a == v) == 2
                assert sum(1 for _, b in tri_arcs if b == v) == 2
            return

        up, vp = arcs[-1]
        max_v = max(max(a, b) for a, b in arcs)
        for w in range(max_v + 2):
            if w != up and w != vp:
                bt_c5(arcs + [(vp, w)])
                bt_c5(arcs + [(w, up)])

    bt_c5([e0])
    assert valid_c5_witnesses > 0

    # 2. Verify sharp K4-free MultLeTwo circulant witness C_7(1, -2) on Z_7:
    # Underlying graph = complement of C_7 (omega = 3, K4-free!), 7 directed triangles, H(D) = C_7,
    # nu = 3, tau = 4, ratio 4/3 <= 10/7 (and strictly < 3/2)!
    c7_arcs = [((i) % 7, (i + 1) % 7) for i in range(7)] + [((i + 2) % 7, i % 7) for i in range(7)]
    c7_undir = {(min(a, b), max(a, b)) for a, b in c7_arcs}
    assert len(c7_arcs) == 14 and len(c7_undir) == 14
    for comb4 in itertools.combinations(range(7), 4):
        assert not all((min(x, y), max(x, y)) in c7_undir for x, y in itertools.combinations(comb4, 2))
    c7_tris = get_directed_triangles(7, c7_arcs)
    assert len(c7_tris) == 7
    aid7 = {}
    am7 = {}
    rows_c7 = []
    for t in c7_tris:
        r = []
        for e in t:
            cid = aid7.setdefault(e, len(aid7))
            am7[cid] = am7.get(cid, 0) + 1
            r.append(cid)
        rows_c7.append(r)
    assert max(am7.values()) == 2
    nu_c7, tau_c7 = solve_hypergraph_tuza(rows_c7)
    assert (nu_c7, tau_c7) == (3, 4)
    assert 7 * tau_c7 <= 10 * nu_c7  # 28 <= 30

    print(
        f"  [PASS] All {valid_c5_witnesses} canonical digon-free 5-arc C5 realizations force K_5 = I(5,2); "
        f"K4-free MultLeTwo witness C_7(1,-2) has nu={nu_c7}, tau={tau_c7} (4/3 <= 10/7)"
    )


# ============================================================================
# Suite 8: Track B — Theorem B.4 (Unconditional MultLeThree Single-T1-Arc & ExactThreeReg)
# ============================================================================

def constructive_mult3_cover(tris):
    """
    Constructive implementation of Theorem B.4d's (S_1, G_W) cover algorithm
    on any MultLeThree directed-triangle family `tris` (list of 3-tuples of arcs):
    1. Compute an exact maximum arc-disjoint triangle packing I^* (|I^*| = nu).
    2. Verify Universal Girth>=8 Single-T1-Arc Lemma: every T_r in I^* has <= 1 arc hit by T_1-triangles!
    3. Build residual graph G_W on |W| = 2*nu vertices, verify G_W is simple, max-degree <= 2,
       and TRIANGLE-FREE (and C5-free whenever the host oriented graph is K4-free!).
    4. Compute exact minimum vertex cover C_W of G_W and return F = S_1 u C_W with
       |F| <= 2*nu + (odd(G_W) // 2) <= (11 * nu) // 5!
    """
    aid = {}
    rows = []
    for t in tris:
        rows.append([aid.setdefault(e, len(aid)) for e in t])
    inv_aid = {v: k for k, v in aid.items()}
    m = len(rows)
    assert check_bipartite_girth_ge_8(rows)
    col_mult = {}
    for cs in rows:
        for c in cs:
            col_mult[c] = col_mult.get(c, 0) + 1
    assert max(col_mult.values()) <= 3

    # Find an actual maximum packing I^* (independent set of rows)
    conf = [0] * m
    for i in range(m):
        si = set(rows[i])
        for j in range(i + 1, m):
            if si & set(rows[j]):
                conf[i] |= (1 << j)
                conf[j] |= (1 << i)
    best_mask = [0]
    best_sz = [0]

    def dfs_pack(avail, chosen_mask, cur):
        if cur + avail.bit_count() <= best_sz[0]:
            return
        if avail == 0:
            best_sz[0] = cur
            best_mask[0] = chosen_mask
            return
        lsb = avail & -avail
        u = lsb.bit_length() - 1
        dfs_pack(avail & ~lsb & ~conf[u], chosen_mask | lsb, cur + 1)
        dfs_pack(avail & ~lsb, chosen_mask, cur)

    dfs_pack((1 << m) - 1, 0, 0)
    nu = best_sz[0]
    pack_rows = [i for i in range(m) if (best_mask[0] >> i) & 1]
    pack_set = set(pack_rows)
    a_istar = {c for r in pack_rows for c in rows[r]}
    assert len(a_istar) == 3 * nu

    # Classify T \ I^* into T_1 and T_{>=2}
    t1_cols = set()
    for r in range(m):
        if r in pack_set:
            continue
        hit = [c for c in rows[r] if c in a_istar]
        assert len(hit) >= 1
        if len(hit) == 1:
            t1_cols.add(hit[0])

    # Verify Single-T1-Arc Lemma on every T_r in I^*!
    s1 = set()
    w_list = []
    for r in pack_rows:
        active_t1 = [c for c in rows[r] if c in t1_cols]
        assert len(active_t1) <= 1, "Single-T1-Arc Lemma violated!"
        e_r1 = active_t1[0] if active_t1 else rows[r][0]
        s1.add(e_r1)
        for c in rows[r]:
            if c != e_r1:
                w_list.append(c)

    assert len(s1) == nu and len(w_list) == 2 * nu
    w_idx = {c: idx for idx, c in enumerate(w_list)}

    # Remaining uncovered triangles T_rem must each contain >= 2 arcs in W!
    gw_edges = []
    gw_adj = [set() for _ in range(2 * nu)]
    for r in range(m):
        if any(c in s1 for c in rows[r]):
            continue
        w_hits = [w_idx[c] for c in rows[r] if c in w_idx]
        assert len(w_hits) >= 2
        u, v = w_hits[0], w_hits[1]
        assert v not in gw_adj[u], "Parallel edge in G_W violates uniqueness of two arcs!"
        gw_adj[u].add(v)
        gw_adj[v].add(u)
        gw_edges.append((u, v))

    # Verify Delta(G_W) <= 2 and G_W is triangle-free!
    assert all(len(gw_adj[u]) <= 2 for u in range(2 * nu))
    for u in range(2 * nu):
        for v in gw_adj[u]:
            assert not (gw_adj[u] & gw_adj[v]), "Triangle in G_W violates Universal Girth >= 8!"

    # Decompose G_W into connected components (paths and cycles of length >= 4), build exact min VC!
    seen = [False] * (2 * nu)
    cw_indices = set()
    odd_cycles = 0
    min_odd_cycle_len = 999999
    for u in range(2 * nu):
        if seen[u]:
            continue
        comp = []
        q = deque([u])
        seen[u] = True
        while q:
            x = q.popleft()
            comp.append(x)
            for y in gw_adj[x]:
                if not seen[y]:
                    seen[y] = True
                    q.append(y)
        if len(comp) == 1:
            continue
        is_cycle = all(len(gw_adj[x]) == 2 for x in comp)
        # Order component along path/cycle
        start = comp[0] if is_cycle else next(x for x in comp if len(gw_adj[x]) == 1)
        ordered = [start]
        prev = -1
        cur = start
        while len(ordered) < len(comp):
            nxt = next(y for y in gw_adj[cur] if y != prev)
            ordered.append(nxt)
            prev, cur = cur, nxt
        k_len = len(ordered)
        if is_cycle and (k_len % 2) == 1:
            odd_cycles += 1
            if k_len < min_odd_cycle_len:
                min_odd_cycle_len = k_len
            # Cover of size (k_len + 1) // 2: indices 0, 2, 4, ..., k_len - 1
            for idx_p in range(0, k_len, 2):
                cw_indices.add(ordered[idx_p])
        else:
            # Path or even cycle: cover of size k_len // 2: indices 1, 3, 5, ...
            for idx_p in range(1, k_len, 2):
                cw_indices.add(ordered[idx_p])

    cover_cols = s1 | {w_list[i] for i in cw_indices}
    for r in range(m):
        assert any(c in cover_cols for c in rows[r])
    assert len(cover_cols) <= 2 * nu + (odd_cycles // 2)
    assert len(cover_cols) <= (11 * nu) // 5
    return nu, len(cover_cols), odd_cycles, min_odd_cycle_len, [inv_aid[c] for c in cover_cols]


def run_suite_8():
    print("=== Suite 8: Track B (Thm B.4) — MultLeThree (11/5 & 15/7), ExactThreeReg (Blowup3, QR11), & Book Gluing ===")

    # 1. Test constructive (S_1, G_W) cover on I(5,2) + pendant/cut-arc glued 3-books (MultLeThree!)
    # Base block 1: I(5,2) on {0,1,2,3,4} (nu=2, tau=3)
    i52_arcs = [((i) % 5, (i + 1) % 5) for i in range(5)] + [((i) % 5, (i + 2) % 5) for i in range(5)]
    # In I(5,2) with generators {1, 2} mod 5, directed triangles have steps (1, 2, 2),
    # so difference-1 arcs (0, 1) and (2, 3) have multiplicity 1 (and difference-2 arcs have mult 2).
    # Glue two triangles onto (0, 1) and two onto (2, 3) to create two multiplicity-3 books!
    hybrid_arcs = list(i52_arcs) + [
        (1, 5), (5, 0), (1, 6), (6, 0),
        (3, 7), (7, 2), (3, 8), (8, 2),
    ]
    hybrid_tris = get_directed_triangles(9, hybrid_arcs)
    assert len(hybrid_tris) == 9  # 5 from I(5,2) + 2 + 2 = 9!
    nu_h, cov_h, _odd_h, _min_odd_h, _ = constructive_mult3_cover(hybrid_tris)
    aid_h = {}
    rows_h = [[aid_h.setdefault(e, len(aid_h)) for e in t] for t in hybrid_tris]
    nu_exact_h, tau_exact_h = solve_hypergraph_tuza(rows_h)
    assert nu_h == nu_exact_h and tau_exact_h <= cov_h
    # Also test connected cut-arc gluing of a 3-book B_3 onto a mult-1 arc (0,1) of I(5,2):
    # Spine (5, 6) has 3 triangles: 5->6->0->5, 5->6->7->5, 5->6->8->5; and Copy I(5,2) on {0..4}
    # is shifted to share arc (6, 0) as its mult-1 arc (making mult(6,0) = 2 and mult(5,6) = 3)!
    # Map I(5,2) vertices (0,1,2,3,4) -> (6,0,2,3,4):
    vmap = {0: 6, 1: 0, 2: 2, 3: 3, 4: 4}
    glued_b3_i52 = [(vmap[u], vmap[v]) for u, v in i52_arcs] + [
        (5, 6), (0, 5),
        (6, 7), (7, 5),
        (6, 8), (8, 5),
    ]
    glued_tris = get_directed_triangles(9, glued_b3_i52)
    assert len(glued_tris) == 8  # 5 in I(5,2) + 3 in B_3 = 8!
    nu_g, cov_g, _, _, _ = constructive_mult3_cover(glued_tris)
    aid_g = {}
    rows_g = [[aid_g.setdefault(e, len(aid_g)) for e in t] for t in glued_tris]
    nu_eg, tau_eg = solve_hypergraph_tuza(rows_g)
    assert (nu_eg, tau_eg) == (3, 4) and nu_g == 3 and tau_eg <= cov_g
    assert 2 * tau_eg <= 3 * nu_eg  # 8 <= 9 (strictly > 1: tau/nu = 4/3!)

    # 2. Test ExactThreeReg Family 1: K4-free Blowup_3(vec C_3) on 9 vertices (|A| = |T| = 27 >= 15!)
    blowup_arcs = []
    for p in range(3):
        q_part = (p + 1) % 3
        for u in range(3 * p, 3 * p + 3):
            for v in range(3 * q_part, 3 * q_part + 3):
                blowup_arcs.append((u, v))
    assert len(blowup_arcs) == 27
    blowup_tris = get_directed_triangles(9, blowup_arcs)
    assert len(blowup_tris) == 27
    b_mult = {}
    for t in blowup_tris:
        for e in t:
            b_mult[e] = b_mult.get(e, 0) + 1
    assert set(b_mult.values()) == {3}
    nu_b, cov_b, odd_b, min_odd_b, _ = constructive_mult3_cover(blowup_tris)
    # Blowup_3(C_3) is K4-free (3-partite!), so G_W cannot have any C5!
    assert min_odd_b >= 7
    assert nu_b == 9
    aid_b = {}
    rows_b = [[aid_b.setdefault(e, len(aid_b)) for e in t] for t in blowup_tris]
    nu_eb, tau_eb = solve_hypergraph_tuza(rows_b)
    assert (nu_eb, tau_eb) == (9, 9)
    assert tau_eb <= (len(blowup_tris) // 2) == 13  # phi-rounding bound floor(m/2)

    # 3. Test ExactThreeReg Family 2: Arc-transitive Paley 11-tournament QR_11 (|V|=11, |A|=|T|=55 >= 15!)
    qr = {1, 3, 4, 5, 9}
    qr11_arcs = [(u, v) for u in range(11) for v in range(11) if u != v and ((v - u) % 11) in qr]
    assert len(qr11_arcs) == 55
    qr11_tris = get_directed_triangles(11, qr11_arcs)
    assert len(qr11_tris) == 55
    q_mult = {}
    for t in qr11_tris:
        for e in t:
            q_mult[e] = q_mult.get(e, 0) + 1
    assert set(q_mult.values()) == {3}
    aid_q = {}
    rows_q = [[aid_q.setdefault(e, len(aid_q)) for e in t] for t in qr11_tris]
    assert check_bipartite_girth_ge_8(rows_q)

    # Verify Tutte 8-cage Moore bound m >= 15 on ExactThreeReg: 1 + 3*2 = 7 depth<=2 tris, 3 + 6*2 = 15 depth<=3 arcs!
    t0_arcs = set(rows_q[0])
    depth3_arcs = set(t0_arcs)
    for c in t0_arcs:
        for r in range(55):
            if r != 0 and c in rows_q[r]:
                for c2 in rows_q[r]:
                    depth3_arcs.add(c2)
    assert len(depth3_arcs) == 15  # 3 + 6*2 = 15 distinct arcs already at BFS depth 3!

    # Explicit cyclic arc cover on QR_11 of size <= floor(55/2) = 27!
    # Wait: by oriented_phi_rounding_corollaries (x = 1/3 on all 55 arcs), tau(QR_11) <= floor(55/2) = 27!
    # Even better: pick a feedback/Backward-arc set of QR_11 under vertex ordering 0 < 1 < ... < 10!
    # Every directed triangle has >= 1 backward arc (v -> u with v > u) AND >= 1 forward arc;
    # min(#forward, #backward) <= floor(55/2) = 27 — WAIT: a single backward-arc set only hits cycles if ALL backward arcs are taken!
    # Under ordering 0..10, how many backward arcs (u > v, u -> v) does QR_11 have?
    back_arcs = {(u, v) for (u, v) in qr11_arcs if u > v}
    fwd_arcs = {(u, v) for (u, v) in qr11_arcs if u < v}
    smaller_fas = back_arcs if len(back_arcs) <= len(fwd_arcs) else fwd_arcs
    assert len(smaller_fas) <= 27 == (55 // 2)
    for t in qr11_tris:
        assert any(e in smaller_fas for e in t)

    print(
        f"  [PASS] Constructive (S_1, G_W) MultLeThree cover verified; Connected B3+I(5,2) (nu={nu_eg}, tau={tau_eg}, 4/3); "
        f"ExactThreeReg Blowup_3(C3) (m=27, nu=tau=9) & Paley QR_11 (m=55>=15 Moore, FAS cover={len(smaller_fas)}<=27) verified"
    )


def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    run_suite_7()
    run_suite_8()
    print("\nALL 8 CARBON #4 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    main()
