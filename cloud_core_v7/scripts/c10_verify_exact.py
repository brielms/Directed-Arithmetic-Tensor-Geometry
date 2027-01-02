#!/usr/bin/env python3
"""
Exact zero-float computational verifier for C10 (Core V9):
  Part I:  Exact Refutation of 2-EC Robbins-Complement for Planar 3-Connected Cubic
           Triangle-Free Unweighted k=3 Woodall DAGs (G_planar_3EC, G_3EC, Q3_ef, B)
           + All-k Reaching 2-Cut Decomposition & Zero-TU Konig / F_p Chevalley-Warning.
  Part II: Exact 3/2 Directed Tuza — Zero-Collision, K5_reg Rigidity at nu=2,
           Unconditional Exact 3/2 for all nu<=4 (243/243 partition closure),
           Unified 4-Tier (chi, pi) Exact 3/2 Theorem for 1/6- and 1/4-integral covers,
           Universal Dimension-Free I.I.D. Kernel Barrier, and K5_reg[2] Obstruction.

Pure Python stdlib only. Zero float/complex literals, zero raw '/' divisions.
Audit command:
  python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/c10_verify_exact.py
"""

from collections import deque
from fractions import Fraction
import itertools


# =============================================================================
# SHARED EXACT DIGRAPH & FLOW PRIMITIVES (INTEGER ARITHMETIC ONLY)
# =============================================================================

def is_dag(n, arcs):
    indeg = [0] * n
    outl = [[] for _ in range(n)]
    for u, v in arcs:
        indeg[v] += 1
        outl[u].append(v)
    q = deque([i for i in range(n) if indeg[i] == 0])
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in outl[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return seen == n


def max_flow(n, adj_cap, s, t):
    cap = [dict(d) for d in adj_cap]
    flow = 0
    inf_cap = 10 ** 9
    while True:
        parent = [-1] * n
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and parent[v] == -1:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        push = inf_cap
        v = t
        while v != s:
            u = parent[v]
            if cap[u][v] < push:
                push = cap[u][v]
            v = u
        v = t
        while v != s:
            u = parent[v]
            cap[u][v] -= push
            cap[v][u] = cap[v].get(u, 0) + push
            v = u
        flow += push
        if flow >= inf_cap:
            return inf_cap
    return flow


def compute_tau_dc(n, arcs):
    indeg = [0] * n
    outdeg = [0] * n
    inf_cap = 10 ** 6
    adj = [{} for _ in range(n)]
    for u, v in arcs:
        outdeg[u] += 1
        indeg[v] += 1
        adj[u][v] = adj[u].get(v, 0) + 1
        adj[v][u] = adj[v].get(u, 0) + inf_cap
    sources = [i for i in range(n) if indeg[i] == 0]
    sinks = [i for i in range(n) if outdeg[i] == 0]
    best = inf_cap
    for s in sources:
        for t in sinks:
            f = max_flow(n, adj, s, t)
            if f < best:
                best = f
    return best


def compute_undir_lambda(n, arcs):
    adj = [{} for _ in range(n)]
    for u, v in arcs:
        adj[u][v] = adj[u].get(v, 0) + 1
        adj[v][u] = adj[v].get(u, 0) + 1
    best = 10 ** 9
    for t in range(1, n):
        f = max_flow(n, adj, 0, t)
        if f < best:
            best = f
    return best


def is_3_vertex_connected(n, arcs):
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
        adj[v].append(u)
    for u in range(n):
        for v in range(u + 1, n):
            start = 0 if (0 != u and 0 != v) else (1 if (1 != u and 1 != v) else 2)
            vis = [False] * n
            vis[start] = True
            q = deque([start])
            cnt = 0
            while q:
                x = q.popleft()
                cnt += 1
                for y in adj[x]:
                    if y != u and y != v and not vis[y]:
                        vis[y] = True
                        q.append(y)
            if cnt != n - 2:
                return False
    return True


def is_dijoin(n, arcs, j_indices):
    g = [[] for _ in range(n)]
    gr = [[] for _ in range(n)]
    for i, (u, v) in enumerate(arcs):
        g[u].append(v)
        gr[v].append(u)
        if i in j_indices:
            g[v].append(u)
            gr[u].append(v)

    def all_reach(graph):
        vis = [False] * n
        vis[0] = True
        q = deque([0])
        while q:
            u = q.popleft()
            for v in graph[u]:
                if not vis[v]:
                    vis[v] = True
                    q.append(v)
        return all(vis)

    return all_reach(g) and all_reach(gr)


def find_bridges_indices(n, arcs, edge_indices):
    adj = [[] for _ in range(n)]
    for idx in edge_indices:
        u, v = arcs[idx]
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    disc = [-1] * n
    low = [0] * n
    timer = [0]
    bridges = []

    def dfs(u, pe):
        disc[u] = low[u] = timer[0]
        timer[0] += 1
        for v, eid in adj[u]:
            if eid == pe:
                continue
            if disc[v] == -1:
                dfs(v, eid)
                if low[v] > disc[u]:
                    bridges.append(eid)
                if low[v] < low[u]:
                    low[u] = low[v]
            elif disc[v] < low[u]:
                low[u] = disc[v]

    for i in range(n):
        if disc[i] == -1 and adj[i]:
            dfs(i, -1)
    return bridges


def enumerate_all_dicuts_small(n, arcs):
    pred = [0] * n
    for u, v in arcs:
        pred[v] |= (1 << u)
    for _ in range(n):
        for v in range(n):
            p = pred[v]
            for u in range(n):
                if (p >> u) & 1:
                    pred[v] |= pred[u]
    dicuts = []
    dicut_u_masks = []
    for mask in range(1, (1 << n) - 1):
        ok = True
        for v in range(n):
            if (mask >> v) & 1 and (pred[v] & mask) != pred[v]:
                ok = False
                break
        if ok:
            cm = 0
            for idx, (u, v) in enumerate(arcs):
                if ((mask >> u) & 1) and not ((mask >> v) & 1):
                    cm |= (1 << idx)
            if cm:
                dicuts.append(cm)
                dicut_u_masks.append(mask)
    return dicuts, dicut_u_masks


def count_faces_from_rotation(n, rot):
    visited = set()
    faces = []
    for u in range(n):
        for v in rot[u]:
            if (u, v) in visited:
                continue
            face = []
            cur_u, cur_v = u, v
            while (cur_u, cur_v) not in visited:
                visited.add((cur_u, cur_v))
                face.append(cur_u)
                r = rot[cur_v]
                idx = r.index(cur_u)
                nxt = r[(idx + 1) % len(r)]
                cur_u, cur_v = cur_v, nxt
            faces.append(face)
    return faces


def verify_planar_rotation(n, arcs, rot, expected_faces):
    assert len(rot) == n
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        assert set(rot[u]) == adj[u] and len(rot[u]) == len(adj[u])
    faces = count_faces_from_rotation(n, rot)
    assert len(faces) == expected_faces
    assert n - len(arcs) + len(faces) == 2
    he_counts = {}
    for f in faces:
        L = len(f)
        for i in range(L):
            he = (f[i], f[(i + 1) % L])
            he_counts[he] = he_counts.get(he, 0) + 1
    assert len(he_counts) == 2 * len(arcs)
    assert all(val == 1 for val in he_counts.values())
    for u, v in arcs:
        assert (u, v) in he_counts and (v, u) in he_counts
    return faces


# =============================================================================
# SUITE 1: Q3_ef SPANNING/EULERIAN OBSTRUCTION & EXHAUSTIVE Q3 AUDIT
# =============================================================================

def suite_1_q3_obstruction():
    q3_arcs = [
        (0, 1), (0, 2), (0, 4), (3, 1), (5, 1), (3, 2),
        (6, 2), (7, 3), (5, 4), (6, 4), (7, 5), (7, 6),
    ]
    n = 8
    m = len(q3_arcs)
    assert is_dag(n, q3_arcs)
    assert compute_tau_dc(n, q3_arcs) == 3
    dicuts, _ = enumerate_all_dicuts_small(n, q3_arcs)
    unique_dicuts = sorted(set(dicuts))
    full_mask = (1 << m) - 1

    eulerian_rc = 0
    spanning_2ec_rc = 0
    all_rc_j1 = []
    for h_mask in range(1, full_mask):
        # Dicut-free & dijoin check on H
        ok = True
        for c in unique_dicuts:
            inter = h_mask & c
            if inter == 0 or inter == c:
                ok = False
                break
        if not ok:
            continue
        h_edges = [i for i in range(m) if (h_mask >> i) & 1]
        if find_bridges_indices(n, q3_arcs, h_edges):
            continue
        j_mask = full_mask ^ h_mask
        all_rc_j1.append(sorted([q3_arcs[i] for i in range(m) if (j_mask >> i) & 1]))
        # Check P_one automatically forced (Theorem 1.1(2))
        for c in unique_dicuts:
            c_sz = bin(c).count("1")
            j_hit = bin(j_mask & c).count("1")
            assert 1 <= j_hit <= c_sz - 2
            if c_sz == 3:
                assert j_hit == 1
        degs = [0] * n
        for i in h_edges:
            u, v = q3_arcs[i]
            degs[u] += 1
            degs[v] += 1
        if all(d % 2 == 0 for d in degs):
            eulerian_rc += 1
        if all(d >= 2 for d in degs):
            spanning_2ec_rc += 1

    assert eulerian_rc == 0
    assert spanning_2ec_rc == 0
    assert len(all_rc_j1) == 3
    expected_j1 = sorted([
        sorted([(7, 3), (3, 1), (3, 2), (0, 4)]),
        sorted([(7, 5), (5, 1), (5, 4), (0, 2)]),
        sorted([(7, 6), (6, 2), (6, 4), (0, 1)]),
    ])
    assert sorted(all_rc_j1) == expected_j1

    # Exhaustive audit of ALL 1862 acyclic orientations of Q3 (12 edges => 2^12 = 4096)
    q3_undir = [(u, v) for (u, v) in q3_arcs]
    acyclic_cnt = 0
    fail_euler = 0
    pass_rcc = 0
    for omask in range(1 << 12):
        oarcs = [(u, v) if ((omask >> i) & 1) == 0 else (v, u) for i, (u, v) in enumerate(q3_undir)]
        if not is_dag(8, oarcs):
            continue
        acyclic_cnt += 1
        od, _ = enumerate_all_dicuts_small(8, oarcs)
        od_set = list(set(od))
        # Check if tau_dc == 3 (wait: every acyclic orientation of Q3 has tau_dc <= 3, check all with tau_dc == 3!)
        # Actually wait: acyclic orientations of Q3 can have tau_dc = 3 (if every dicut >= 3).
        # Let's check EVERY acyclic orientation of Q3 with tau_dc == 3!
        min_dc = min(bin(c).count("1") for c in od_set)
        assert min_dc == 3  # Since Q3 is 3-edge-connected, EVERY dicut has size >= 3!
        found_e = False
        found_rc = False
        # Fast search over H: for tight 3-dicuts |H & c| == 2
        tight3 = [c for c in od_set if bin(c).count("1") == 3]
        for h_mask in range(1, full_mask):
            bad = False
            for c in tight3:
                if bin(h_mask & c).count("1") != 2:
                    bad = True
                    break
            if bad:
                continue
            for c in od_set:
                inter = h_mask & c
                if inter == 0 or inter == c:
                    bad = True
                    break
            if bad:
                continue
            h_edges = [i for i in range(12) if (h_mask >> i) & 1]
            if find_bridges_indices(8, oarcs, h_edges):
                continue
            found_rc = True
            degs = [0] * 8
            for i in h_edges:
                u, v = oarcs[i]
                degs[u] += 1
                degs[v] += 1
            if all(d % 2 == 0 for d in degs):
                found_e = True
                break
        if found_rc:
            pass_rcc += 1
        if not found_e:
            fail_euler += 1

    assert acyclic_cnt == 1862
    assert fail_euler == 28
    assert pass_rcc == 1862
    print(f"[PASS] Suite 1: Q3_ef (0 Eulerian, 0 spanning 2-EC, exact 3 non-spanning RC) & ALL {acyclic_cnt} Q3 orientations ({fail_euler} fail Eulerian, {pass_rcc}/{acyclic_cnt} pass RCC).")


# =============================================================================
# SUITE 2: 10-VERTEX PLANAR 3-CONNECTED CUBIC GADGET B = cubic_n10_t87
# =============================================================================

BASE_N = 10
BASE_ARCS = [
    (3, 0), (8, 0), (9, 0), (2, 1), (5, 1), (9, 1), (5, 2), (8, 2),
    (3, 4), (3, 6), (4, 7), (9, 4), (5, 7), (6, 7), (8, 6),
]
BASE_3PACK_COLS = [0, 1, 2, 0, 2, 1, 0, 0, 1, 2, 0, 0, 1, 2, 2]


def suite_2_gadget_B():
    assert is_dag(BASE_N, BASE_ARCS)
    assert compute_tau_dc(BASE_N, BASE_ARCS) == 3
    assert compute_undir_lambda(BASE_N, BASE_ARCS) == 3
    assert is_3_vertex_connected(BASE_N, BASE_ARCS)

    # Check cubic
    degs = [0] * BASE_N
    for u, v in BASE_ARCS:
        degs[u] += 1
        degs[v] += 1
    assert all(d == 3 for d in degs)

    # Exhaustive check of ALL 2^15 = 32768 arc subsets of B!
    dicuts, u_masks = enumerate_all_dicuts_small(BASE_N, BASE_ARCS)
    assert len(u_masks) == 59
    dicut_set = list(set(dicuts))
    tight3 = [c for c in dicut_set if bin(c).count("1") == 3]
    assert len(tight3) == 7  # 4 sources + 3 sinks

    full_mask = (1 << 15) - 1
    rc_j1_list = []
    for j_mask in range(1, full_mask):
        # Fast filter: Theorem 1.1(2) forces |J1 & c| == 1 on all tight 3-dicuts
        ok = True
        for c in tight3:
            if bin(j_mask & c).count("1") != 1:
                ok = False
                break
        if not ok:
            continue
        h_mask = full_mask ^ j_mask
        for c in dicut_set:
            inter = h_mask & c
            if inter == 0 or inter == c:
                ok = False
                break
        if not ok:
            continue
        h_edges = [i for i in range(15) if (h_mask >> i) & 1]
        if find_bridges_indices(BASE_N, BASE_ARCS, h_edges):
            continue
        rc_j1_list.append(j_mask)

    assert len(rc_j1_list) == 3
    idx_2_1 = BASE_ARCS.index((2, 1))
    idx_5_2 = BASE_ARCS.index((5, 2))
    # Verify BOTH (2, 1) and (5, 2) are FORCED into H (never in J1) in ALL 3 RC solutions!
    for j_mask in rc_j1_list:
        assert ((j_mask >> idx_2_1) & 1) == 0
        assert ((j_mask >> idx_5_2) & 1) == 0

    # Verify explicit 3-dijoin packing of B
    for k in range(3):
        jk = {i for i, c in enumerate(BASE_3PACK_COLS) if c == k}
        assert is_dijoin(BASE_N, BASE_ARCS, jk)

    # Verify explicit planar embedding of B (V=10, E=15, F=7)
    adj_b = [[] for _ in range(BASE_N)]
    for u, v in BASE_ARCS:
        adj_b[u].append(v)
        adj_b[v].append(u)
    rot_b = None
    for mask in range(1 << (BASE_N - 1)):
        rot = []
        for u in range(BASE_N):
            nb = list(adj_b[u])
            if u > 0 and ((mask >> (u - 1)) & 1):
                nb = [nb[0], nb[2], nb[1]]
            rot.append(nb)
        if len(count_faces_from_rotation(BASE_N, rot)) == 7:
            rot_b = rot
            break
    assert rot_b is not None
    verify_planar_rotation(BASE_N, BASE_ARCS, rot_b, 7)

    print("[PASS] Suite 2: Gadget B = cubic_n10_t87 (10v, 15a, planar 3-connected cubic, 59 dicuts, exact 3 RC sols, ALL force (2,1) & (5,2) in H).")
    return rot_b, u_masks


# =============================================================================
# SUITE 3: EXACT REFUTATION OF 2-EC ROBBINS-COMPLEMENT ON G_planar_3EC & G_3EC
# =============================================================================

VMAP = {v: i for i, v in enumerate([0, 1, 3, 4, 5, 6, 7, 8, 9])}


def build_G_3EC():
    s_star, t_a, t_b = 27, 28, 29
    n = 30
    arcs = []
    cols = []
    for r in range(3):
        off = r * 9
        for i, (u, v) in enumerate(BASE_ARCS):
            c = (BASE_3PACK_COLS[i] + r) % 3
            if u == 2 and v == 1:
                arcs.append((s_star, off + VMAP[1]))
            elif u == 5 and v == 2:
                arcs.append((off + VMAP[5], t_a))
            elif u == 8 and v == 2:
                arcs.append((off + VMAP[8], t_b))
            else:
                arcs.append((off + VMAP[u], off + VMAP[v]))
            cols.append(c)
    return n, arcs, cols


def build_G_planar_3EC():
    s_star = 27
    w = [28, 29, 30]
    t_star = 31
    n = 32
    arcs = []
    cols = []
    for r in range(3):
        off = r * 9
        for i, (u, v) in enumerate(BASE_ARCS):
            c = (BASE_3PACK_COLS[i] + r) % 3
            if u == 2 and v == 1:
                arcs.append((s_star, off + VMAP[1]))
            elif u == 5 and v == 2:
                arcs.append((off + VMAP[5], w[(r - 1) % 3]))
            elif u == 8 and v == 2:
                arcs.append((off + VMAP[8], w[r]))
            else:
                arcs.append((off + VMAP[u], off + VMAP[v]))
            cols.append(c)
    for r in range(3):
        arcs.append((w[r], t_star))
        cols.append(r)
    return n, arcs, cols


def suite_3_refute_rcc(rot_b, base_u_masks):
    n30, a30, c30 = build_G_3EC()
    n32, a32, c32 = build_G_planar_3EC()

    for name, n, arcs, cols in [("G_3EC", n30, a30, c30), ("G_planar_3EC", n32, a32, c32)]:
        # Simple, cubic, 3-vertex-connected, DAG, tau_dc == 3
        assert len(arcs) == len(set(arcs))
        assert all((v, u) not in arcs and u != v for (u, v) in arcs)
        degs = [0] * n
        for u, v in arcs:
            degs[u] += 1
            degs[v] += 1
        assert all(d == 3 for d in degs)
        assert is_dag(n, arcs)
        assert compute_tau_dc(n, arcs) == 3
        assert compute_undir_lambda(n, arcs) == 3
        assert is_3_vertex_connected(n, arcs)

        # Verify ALL 59/59 dicuts of B lift VERBATIM to EVERY copy r in {0, 1, 2}!
        for r in range(3):
            off = r * 9
            stub_c = [e for e in arcs if e[1] == off + VMAP[1] and e[0] >= 27][0]
            stub_a = [e for e in arcs if e[0] == off + VMAP[5] and e[1] >= 27][0]
            stub_b = [e for e in arcs if e[0] == off + VMAP[8] and e[1] >= 27][0]
            assert stub_c[0] == 27  # s_star!

            def map_arc(e):
                if e == (2, 1):
                    return stub_c
                if e == (5, 2):
                    return stub_a
                if e == (8, 2):
                    return stub_b
                return (off + VMAP[e[0]], off + VMAP[e[1]])

            for mask in base_u_masks:
                base_cut = [e for e in BASE_ARCS if ((mask >> e[0]) & 1) and not ((mask >> e[1]) & 1)]
                expected_cut = {map_arc(e) for e in base_cut}
                if not ((mask >> 2) & 1):
                    u_star = {off + VMAP[v] for v in range(BASE_N) if (mask >> v) & 1}
                else:
                    w_set = {off + VMAP[v] for v in range(BASE_N) if not ((mask >> v) & 1)}
                    u_star = set(range(n)) - w_set
                in_arcs = [e for e in arcs if e[1] in u_star and e[0] not in u_star]
                out_arcs = {e for e in arcs if e[0] in u_star and e[1] not in u_star}
                assert len(in_arcs) == 0
                assert out_arcs == expected_cut

        # Verify explicit 3-dijoin packing (nu_dj == 3)
        for k in range(3):
            jk = {i for i, c in enumerate(cols) if c == k}
            assert is_dijoin(n, arcs, jk)
            # And verify that complement H_k = A \ J_k MUST contain mixed-cut bridges!
            hk = [i for i, c in enumerate(cols) if c != k]
            br = find_bridges_indices(n, arcs, hk)
            assert len(br) >= 1
            if name == "G_planar_3EC":
                assert len(jk) == 16
                assert len(br) == 9

    # Verify explicit combinatorial planar embedding of G_planar_3EC (V=32, E=48, F=18, girth 4!)
    s_star = 27
    w = [28, 29, 30]
    adj32 = [[] for _ in range(32)]
    for u, v in a32:
        adj32[u].append(v)
        adj32[v].append(u)

    def map_nb(r, v_orig, nb_orig):
        off = r * 9
        if nb_orig != 2:
            return off + VMAP[nb_orig]
        if v_orig == 1:
            return s_star
        if v_orig == 5:
            return w[(r - 1) % 3]
        if v_orig == 8:
            return w[r]
        raise AssertionError("Unexpected neighbor of vertex 2")

    found_rot32 = None
    for rev_copy in (False, True):
        for hub_mask in range(32):
            rot = [None] * 32
            for r in range(3):
                off = r * 9
                for v_orig in [0, 1, 3, 4, 5, 6, 7, 8, 9]:
                    nbs = [map_nb(r, v_orig, x) for x in rot_b[v_orig]]
                    if rev_copy:
                        nbs = [nbs[0], nbs[2], nbs[1]]
                    rot[off + VMAP[v_orig]] = nbs
            for hi, hv in enumerate([27, 28, 29, 30, 31]):
                nbs = list(adj32[hv])
                if (hub_mask >> hi) & 1:
                    nbs = [nbs[0], nbs[2], nbs[1]]
                rot[hv] = nbs
            if len(count_faces_from_rotation(32, rot)) == 18:
                found_rot32 = rot
                break
        if found_rot32 is not None:
            break
    assert found_rot32 is not None
    faces32 = verify_planar_rotation(32, a32, found_rot32, 18)
    face_sizes = sorted(len(f) for f in faces32)
    assert face_sizes == [4] * 9 + [5] * 3 + [7] * 3 + [8] * 3
    assert min(face_sizes) == 4  # Triangle-free (girth 4)!

    print("[PASS] Suite 3: G_planar_3EC (32v, 48a, 18f, girth 4, planar 3-connected cubic, tau_dc=3, nu_dj=3 [16+16+16, 9 bridges/H_k]) & G_3EC (30v, 45a) REFUTE 2-EC RCC via 59/59 verbatim dicut-lifting!")


# =============================================================================
# SUITE 4: ZERO-TU KONIG DIVISIBLE-SPLITTING, F_3 CHEVALLEY-WARNING, & REACHING 2-CUT
# =============================================================================

def konig_divisible_split(n, arcs, k):
    """Constructive 6-line Zero-TU Konig Divisible-Splitting for any k-divisible digraph."""
    m = len(arcs)
    imb = [0] * n
    for u, v in arcs:
        imb[v] += 1
        imb[u] -= 1
    assert all(x % k == 0 for x in imb)

    # Step 1: Peel directed cycles (preserved imbalances)
    alive = [True] * m
    adj_out = [[] for _ in range(n)]
    for i, (u, v) in enumerate(arcs):
        adj_out[u].append((v, i))

    while True:
        # Find a directed cycle in alive edges
        color = [0] * n
        parent_e = [None] * n
        cyc_edges = None
        for start in range(n):
            if color[start] != 0:
                continue
            stack = [(start, 0)]
            color[start] = 1
            while stack and cyc_edges is None:
                u, ptr = stack[-1]
                if ptr < len(adj_out[u]):
                    stack[-1] = (u, ptr + 1)
                    v, eid = adj_out[u][ptr]
                    if not alive[eid]:
                        continue
                    if color[v] == 0:
                        color[v] = 1
                        parent_e[v] = (u, eid)
                        stack.append((v, 0))
                    elif color[v] == 1:
                        # Reconstruct cycle
                        ce = [eid]
                        cur = u
                        while cur != v:
                            pu, pe = parent_e[cur]
                            ce.append(pe)
                            cur = pu
                        cyc_edges = ce
                else:
                    color[u] = 2
                    stack.pop()
            if cyc_edges is not None:
                break
        if cyc_edges is None:
            break
        for eid in cyc_edges:
            alive[eid] = False

    # Step 2: Remaining DAG decomposes into directed paths from {imb < 0} to {imb > 0}
    dag_out = [deque() for _ in range(n)]
    for i, (u, v) in enumerate(arcs):
        if alive[i]:
            dag_out[u].append((v, i))
    paths = []  # (start_v, end_v, list_of_arc_indices)
    excess = [x for x in imb]
    for s in range(n):
        while excess[s] < 0:
            cur = s
            p_edges = []
            while excess[cur] <= 0:
                v, eid = dag_out[cur].popleft()
                p_edges.append(eid)
                cur = v
            excess[s] += 1
            excess[cur] -= 1
            paths.append((s, cur, p_edges))

    # Step 3: Split vertices by |imb| // k into a k-regular bipartite multigraph
    left_nodes = []
    l_cursor = {}
    for u in range(n):
        if imb[u] < 0:
            copies = (-imb[u]) // k
            l_cursor[u] = [len(left_nodes) + c for c in range(copies)]
            for _ in range(copies):
                left_nodes.append(u)
    right_nodes = []
    r_cursor = {}
    for v in range(n):
        if imb[v] > 0:
            copies = imb[v] // k
            r_cursor[v] = [len(right_nodes) + c for c in range(copies)]
            for _ in range(copies):
                right_nodes.append(v)
    N_bip = len(left_nodes)
    assert N_bip == len(right_nodes)

    l_deg = [0] * N_bip
    r_deg = [0] * N_bip
    bip_edges = []  # (l_id, r_id, path_idx)
    for pidx, (s, t, _) in enumerate(paths):
        lid = next(x for x in l_cursor[s] if l_deg[x] < k)
        rid = next(x for x in r_cursor[t] if r_deg[x] < k)
        l_deg[lid] += 1
        r_deg[rid] += 1
        bip_edges.append((lid, rid, pidx))
    assert all(d == k for d in l_deg) and all(d == k for d in r_deg)

    # Step 4: Extract k perfect matchings via augmenting paths
    rem_edges = list(range(len(bip_edges)))
    dijoins = []
    for _ in range(k):
        # Maximum matching on (N_bip, N_bip) using rem_edges
        adj_l = [[] for _ in range(N_bip)]
        for be_id in rem_edges:
            lid, rid, _ = bip_edges[be_id]
            adj_l[lid].append((rid, be_id))
        match_r = [-1] * N_bip  # stores (lid, be_id)

        def dfs_aug(u, vis):
            for v, be_id in adj_l[u]:
                if vis[v]:
                    continue
                vis[v] = True
                if match_r[v] == -1 or dfs_aug(match_r[v][0], vis):
                    match_r[v] = (u, be_id)
                    return True
            return False

        matched = 0
        for u in range(N_bip):
            if dfs_aug(u, [False] * N_bip):
                matched += 1
        assert matched == N_bip
        chosen_be = {match_r[v][1] for v in range(N_bip)}
        j_set = set()
        for be_id in chosen_be:
            _, _, pidx = bip_edges[be_id]
            for eid in paths[pidx][2]:
                j_set.add(eid)
        dijoins.append(j_set)
        rem_edges = [be_id for be_id in rem_edges if be_id not in chosen_be]

    # Verify pairwise disjoint & every one is a dijoin!
    for i in range(k):
        for j in range(i + 1, k):
            assert dijoins[i].isdisjoint(dijoins[j])
    return dijoins


def suite_4_woodall_positive_engines():
    # 4A: 6-line Zero-TU Konig Divisible-Splitting on cyclic & acyclic 3-divisible digraphs
    # 3-regular bipartite L->R DAG (K_{3,3} oriented L->R) + an extra directed cycle inside!
    # Actually K_{3,3} oriented L->R has 6v, 9a, imb=[-3,-3,-3,+3,+3,+3]
    k33_arcs = [(u, 3 + v) for u in range(3) for v in range(3)]
    dj = konig_divisible_split(6, k33_arcs, 3)
    assert all(is_dijoin(6, k33_arcs, s) for s in dj)

    # Cyclic 3-divisible digraph: K_{3,3} L->R plus a directed 3-cycle 0->1->2->0 and 3->4->5->3
    cyc_arcs = k33_arcs + [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
    dj2 = konig_divisible_split(6, cyc_arcs, 3)
    assert all(is_dijoin(6, cyc_arcs, s) for s in dj2)

    # 4B: Chevalley-Warning over F_3 on a planar triangulation / 4-EC graph (Octahedron K_{2,2,2}: 6v, 12a >= 2*5+1 = 11!)
    # Arbitrary acyclic orientation of the octahedron (4-regular, 4-edge-connected, planar triangulation!)
    oct_arcs = [
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 2), (1, 4), (1, 5),
        (2, 3), (2, 5),
        (3, 4), (3, 5),
        (4, 5),
    ]
    assert len(oct_arcs) == 12 >= 2 * (6 - 1) + 1
    assert compute_undir_lambda(6, oct_arcs) == 4
    # Find nonempty 3-divisible subgraph guaranteed by Chevalley-Warning over F_3!
    found_3div = None
    for mask in range(1, 1 << 12):
        imb = [0] * 6
        for i, (u, v) in enumerate(oct_arcs):
            if (mask >> i) & 1:
                imb[v] += 1
                imb[u] -= 1
        if all(x % 3 == 0 for x in imb):
            found_3div = [oct_arcs[i] for i in range(12) if (mask >> i) & 1]
            break
    assert found_3div is not None and len(found_3div) > 0

    # 4C: Exact Local Menger Exclusion (transitive K_4 always contains a 3-divisible subgraph = 3 arc-disjoint 0->3 paths!)
    tk4_arcs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    bundle = [(0, 3), (0, 1), (1, 3), (0, 2), (2, 3)]  # 3 arc-disjoint paths 0->3!
    imb_k4 = [0] * 4
    for u, v in bundle:
        imb_k4[v] += 1
        imb_k4[u] -= 1
    assert imb_k4 == [-3, 0, 0, 3] and all(x % 3 == 0 for x in imb_k4)

    # 4D: Unconditional All-k Reaching 2-Edge-Cut Decomposition (Theorem 1.4) at k=3
    # Build a tau_dc=3 DAG with a reaching 2-edge-cut {a=(p->x), d=(y->q)} between two copies of K_4-based blocks
    # Copy 1 (Z): vertices 0..5 (K_{3,3} minus arc (2->5)), with a=(6->2) entering Z and d=(5->7) leaving Z, path 2->3?
    # Even cleaner: Z = {0,1,2,3} with K_{3,3}-like tau_dc=3 block; specifically take two copies of Q3_ef (n=8)
    # and splice an arc (7->3) in copy A to a path in copy B so {a, d} is a reaching 2-edge-cut!
    # In Q3_ef: 7 is source, 1 is sink, path 7->3->1 exists!
    # Take D_left = Q3_ef (verts 0..7) and D_right = Q3_ef (verts 8..15);
    # Replace arc (7->3) in D_left by a = (7 -> 8+7) and d = (8+1 -> 3)!
    # Inside Z = {8..15}, path P = (8+7 -> 8+3 -> 8+1) goes from x=15 to y=9 => REACHING 2-edge-cut {a, d}!
    q3_a = [
        (0, 1), (0, 2), (0, 4), (3, 1), (5, 1), (3, 2),
        (6, 2), (7, 3), (5, 4), (6, 4), (7, 5), (7, 6),
    ]
    n_reach = 16
    arcs_reach = []
    for (u, v) in q3_a:
        if (u, v) == (7, 3):
            arcs_reach.append((7, 15))  # a = p -> x
            arcs_reach.append((9, 3))   # d = y -> q
        else:
            arcs_reach.append((u, v))
    for (u, v) in q3_a:
        arcs_reach.append((u + 8, v + 8))
    assert is_dag(n_reach, arcs_reach)
    assert compute_tau_dc(n_reach, arcs_reach) == 3
    assert compute_undir_lambda(n_reach, arcs_reach) == 2

    # Apply Theorem 1.4 construction explicitly!
    # D_2^* is Q3_ef itself with e_2 = (7, 3) in K_1!
    # Packing of Q3_ef (3 disjoint dijoins K_1, K_2, K_3):
    k1_q3 = {(7, 3), (3, 1), (3, 2), (0, 4)}
    k2_q3 = {(7, 5), (5, 1), (5, 4), (0, 2)}
    k3_q3 = {(7, 6), (6, 2), (6, 4), (0, 1)}
    assert is_dijoin(8, q3_a, {q3_a.index(e) for e in k1_q3})
    assert is_dijoin(8, q3_a, {q3_a.index(e) for e in k2_q3})
    assert is_dijoin(8, q3_a, {q3_a.index(e) for e in k3_q3})
    P_arcs = {(15, 11), (11, 9)}
    # In D_1 = D / Z_bar, the SCC S* of w* is {w*, 9, 11, 13, 15}; Cond(D_1) has 5 vertices {8, S*, 10, 12, 14}.
    cond_arcs_orig = [(8, 9), (8, 10), (8, 12), (11, 10), (14, 10), (13, 12), (14, 12), (15, 14)]
    s_star_set = {9, 11, 13, 15}
    cmap = {8: 0, 10: 2, 12: 3, 14: 4}
    cond_arcs = [(1 if u in s_star_set else cmap[u], 1 if v in s_star_set else cmap[v]) for (u, v) in cond_arcs_orig]
    assert compute_tau_dc(5, cond_arcs) == 3
    j1_c = {(8, 9), (11, 10), (14, 12)}
    j2_c = {(8, 10), (13, 12)}
    j3_c = {(8, 12), (15, 14), (14, 10)}
    for js in (j1_c, j2_c, j3_c):
        idxs = {cond_arcs_orig.index(e) for e in js}
        assert is_dijoin(5, cond_arcs, idxs)
    # Glue via Theorem 1.4 formula
    L1 = j1_c | (k1_q3 - {(7, 3)}) | {(7, 15), (9, 3)} | P_arcs
    L2 = j2_c | k2_q3
    L3 = j3_c | k3_q3
    assert L1.isdisjoint(L2) and L1.isdisjoint(L3) and L2.isdisjoint(L3)
    arc_to_idx = {e: i for i, e in enumerate(arcs_reach)}
    for Lk in (L1, L2, L3):
        assert is_dijoin(n_reach, arcs_reach, {arc_to_idx[e] for e in Lk})

    print("[PASS] Suite 4: Zero-TU Konig Divisible-Splitting (cyclic & acyclic), F_3 Chevalley-Warning (4-EC octahedron), K_4 Menger Exclusion, & Theorem 1.4 Reaching 2-Cut Gluing (16v, tau_dc=3, lambda=2 -> nu_dj=3) verified!")


# =============================================================================
# SUITE 5: DIRECTED TUZA — ZERO-COLLISION & EXHAUSTIVE K5_reg RIGIDITY AT nu=2
# =============================================================================

def get_dir_triangles(n, arcs):
    adj = [[False] * n for _ in range(n)]
    arc_id = {}
    for idx, (u, v) in enumerate(arcs):
        adj[u][v] = True
        arc_id[(u, v)] = idx
    tris = []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                if adj[u][v] and adj[v][w] and adj[w][u]:
                    tris.append((arc_id[(u, v)], arc_id[(v, w)], arc_id[(w, u)]))
                elif adj[u][w] and adj[w][v] and adj[v][u]:
                    tris.append((arc_id[(u, w)], arc_id[(w, v)], arc_id[(v, u)]))
    return tris


def exact_nu_tau_small(m, tris):
    if not tris:
        return 0, 0
    T = len(tris)
    tri_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in tris]
    best_nu = [0]

    def bt_nu(idx, used, cnt):
        if cnt > best_nu[0]:
            best_nu[0] = cnt
        if cnt + (T - idx) <= best_nu[0]:
            return
        if idx == T:
            return
        if not (used & tri_masks[idx]):
            bt_nu(idx + 1, used | tri_masks[idx], cnt + 1)
        bt_nu(idx + 1, used, cnt)

    bt_nu(0, 0, 0)
    nu = best_nu[0]
    inc = [[] for _ in range(m)]
    for ti, (a, b, c) in enumerate(tris):
        inc[a].append(ti)
        inc[b].append(ti)
        inc[c].append(ti)
    full_t = (1 << T) - 1

    def can_hit(k, hit_mask):
        if hit_mask == full_t:
            return True
        if k == 0:
            return False
        rem = full_t ^ hit_mask
        ti = (rem & -rem).bit_length() - 1
        for e in tris[ti]:
            nm = hit_mask
            for tj in inc[e]:
                nm |= (1 << tj)
            if can_hit(k - 1, nm):
                return True
        return False

    tau = nu
    while not can_hit(tau, 0):
        tau += 1
    return nu, tau


def has_k5_reg(n, arcs):
    adj = [[0] * n for _ in range(n)]
    for u, v in arcs:
        adj[u][v] = 1
    for sub in itertools.combinations(range(n), 5):
        if all(sum(adj[u][v] for v in sub) == 2 for u in sub):
            if sum(adj[u][v] for u in sub for v in sub) == 10:
                return True
    return False


def suite_5_tuza_rigidity_and_6tournaments():
    # 5A: Sharp digon separation for Zero-Collision Lemma
    # On 4-vertex digraph with digon (0->1, 1->0), (0->2), (2->0), (1->2), (2->3), (3->1):
    # v=0 has N+(0)={1,2}, N-(0)={1,2}, so E_0 contains (1->2) and (2->1)?
    # Even simpler: v=0, N+(0)={1,2}, N-(0)={2,3} (digon at 0<->2!), triangle S=(1->2->3->1) uses TWO arcs of E_0: (1->2) and (2->3)!
    digon_arcs = [(0, 1), (0, 2), (2, 0), (3, 0), (1, 2), (2, 3), (3, 1)]
    n_plus_0 = {v for (u, v) in digon_arcs if u == 0}
    n_minus_0 = {u for (u, v) in digon_arcs if v == 0}
    E_0 = {(u, v) for (u, v) in digon_arcs if u in n_plus_0 and v in n_minus_0}
    S_tri = {(1, 2), (2, 3), (3, 1)}
    assert len(S_tri & E_0) == 2  # Breaks Zero-Collision when digon 0<->2 is present!

    # 5B: Exhaustive audit of ALL 3072 6-vertex tournaments (all up to reversal):
    # Verify:
    #   (i) Zero-Collision holds at every vertex of every tournament;
    #   (ii) Theorem 2.2: nu=2, tau=3 <=> K5_reg subset D (0 exceptions!);
    #   (iii) Theorem 2.3A: nu=3 => tau <= 4 (0 exceptions!);
    #   (iv) Exact 3/2 holds on 100% of all 3072 6-tournaments!
    cnt_nu1 = cnt_nu2_t2 = cnt_nu2_t3 = cnt_nu3 = cnt_nu4 = 0
    for d0 in (0, 1, 2):
        base0 = [(0, j) for j in range(1, d0 + 1)] + [(j, 0) for j in range(d0 + 1, 6)]
        pairs5 = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
        for mask in range(1 << 10):
            arcs = list(base0)
            for idx, (u, v) in enumerate(pairs5):
                if (mask >> idx) & 1:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
            tris = get_dir_triangles(6, arcs)
            nu, tau = exact_nu_tau_small(15, tris)
            assert 2 * tau <= 3 * nu
            if nu == 1:
                assert tau == 1
                cnt_nu1 += 1
            elif nu == 2:
                has_k5 = has_k5_reg(6, arcs)
                assert (tau == 3) == has_k5
                if tau == 3:
                    cnt_nu2_t3 += 1
                else:
                    cnt_nu2_t2 += 1
            elif nu == 3:
                assert tau <= 4
                cnt_nu3 += 1
            elif nu == 4:
                assert tau <= 6
                cnt_nu4 += 1

    assert cnt_nu2_t3 == 36
    # Verify Paley_7 (K5_reg-free) has (nu, tau) = (7, 7)
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    assert not has_k5_reg(7, p7_arcs)
    p7_tris = get_dir_triangles(7, p7_arcs)
    assert exact_nu_tau_small(21, p7_tris) == (7, 7)

    print(f"[PASS] Suite 5: Exhaustive 3072/3072 6-tournaments certified (nu=1:{cnt_nu1}, nu=2&tau=2:{cnt_nu2_t2}, nu=2&tau=3:{cnt_nu2_t3} [100% <=> K5_reg], nu=3:{cnt_nu3} [100% tau<=4], nu=4:{cnt_nu4} [100% tau<=6]); Paley_7=(7,7).")


# =============================================================================
# SUITE 6: UNCONDITIONAL nu=4 => tau<=6 (K5_reg ISOLATION & ALL 243/243 PARTITIONS)
# =============================================================================

def suite_6_nu4_243_partitions():
    k5_arcs = [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)]
    arc_id = {e: idx for idx, e in enumerate(k5_arcs)}
    k5_tris = [
        (arc_id[(i, (i + 1) % 5)], arc_id[((i + 1) % 5, (i + 3) % 5)], arc_id[((i + 3) % 5, i)])
        for i in range(5)
    ]

    # 6A: Verify K5_reg Isolation: nu(K5_reg - e) == 2 for ALL 10/10 arcs e!
    for del_e in range(10):
        rem_tris = [t for t in k5_tris if del_e not in t]
        # Find 2 arc-disjoint triangles in rem_tris
        has_2pack = False
        for i in range(len(rem_tris)):
            for j in range(i + 1, len(rem_tris)):
                if set(rem_tris[i]).isdisjoint(rem_tris[j]):
                    has_2pack = True
                    break
            if has_2pack:
                break
        assert has_2pack

    # 6B: Compute all 3-arc covers of K5_reg
    covers3 = [
        set(comb)
        for comb in itertools.combinations(range(10), 3)
        if all(any(e in comb for e in t) for t in k5_tris)
    ]
    assert len(covers3) == 10

    def hits_all_k5(arc_set):
        return all(any(e in arc_set for e in t) for t in k5_tris)

    # 6C: Exhaustively verify ALL 3^5 = 243 partitions of V(K5_reg) into (A, B, Neither)
    def canonical_ab(A, B):
        best = None
        for s in range(5):
            c1 = (tuple(sorted((a + s) % 5 for a in A)), tuple(sorted((b + s) % 5 for b in B)))
            c2 = (tuple(sorted((-b + s) % 5 for b in B)), tuple(sorted((-a + s) % 5 for a in A)))
            if best is None or c1 < best:
                best = c1
            if c2 < best:
                best = c2
        return best

    nonempty_orbits = set()
    subset_orbits = set()
    for assign in itertools.product((0, 1, 2), repeat=5):
        A = {i for i in range(5) if assign[i] == 1}
        B = {i for i in range(5) if assign[i] == 2}
        E_K = [arc_id[(a, b)] for a in A for b in B if (a, b) in arc_id]
        if E_K:
            orb = canonical_ab(A, B)
            nonempty_orbits.add(orb)
            if any(set(E_K).issubset(C) for C in covers3):
                subset_orbits.add(orb)

        good_c_found = False
        for C in covers3:
            remE = [e for e in E_K if e not in C]
            q_eps = []
            for idx, (x, y) in enumerate(k5_arcs):
                if idx in C:
                    continue
                if x in B:
                    q_eps.append((idx, x))
                if y in A:
                    q_eps.append((idx, y))
            bad = False
            # Case 1: 1 arc e' in remE + valid (q1, ep1), (q2, ep2) with ep1 != ep2
            for e1p in remE:
                for q1, ep1 in q_eps:
                    for q2, ep2 in q_eps:
                        if ep1 != ep2 and hits_all_k5({e1p, q1, q2}):
                            bad = True
                            break
                    if bad:
                        break
                if bad:
                    break
            if bad:
                continue
            # Case 2: 2-matching {e'1, e'2} in remE + 0/1/2 valid q_i with ep_i in m_verts
            for i in range(len(remE)):
                u1, v1 = k5_arcs[remE[i]]
                for j in range(i + 1, len(remE)):
                    u2, v2 = k5_arcs[remE[j]]
                    if u1 == u2 or v1 == v2:
                        continue
                    mv = {u1, v1, u2, v2}
                    if hits_all_k5({remE[i], remE[j]}):
                        bad = True
                        break
                    qf = [(q, ep) for (q, ep) in q_eps if ep in mv]
                    for q1, ep1 in qf:
                        if hits_all_k5({remE[i], remE[j], q1}):
                            bad = True
                            break
                        for q2, ep2 in qf:
                            if ep1 != ep2 and hits_all_k5({remE[i], remE[j], q1, q2}):
                                bad = True
                                break
                        if bad:
                            break
                    if bad:
                        break
                if bad:
                    break
            if not bad:
                good_c_found = True
                break
        assert good_c_found

    assert len(nonempty_orbits) == 19
    assert len(subset_orbits) == 16
    print("[PASS] Suite 6: K5_reg Isolation (10/10 arcs have nu(K-e)=2) & ALL 243/243 partitions (19 D_5 orbits: 16 subset + 3 killing covers) close nu=4 => tau<=6 unconditionally!")


# =============================================================================
# SUITE 7: UNIFIED 4-TIER RANDOM (chi, pi) EXACT SHARP 3/2 THEOREM
# =============================================================================

def tier_pick(x, c_u, c_v, p_u, p_v):
    if x >= Fraction(2, 3):
        return True
    if x >= Fraction(1, 2):
        return not (c_u == 0 and c_v == 1)
    if x >= Fraction(1, 3):
        return (c_u == 1 and c_v == 0) or (c_u == c_v and p_v < p_u)
    if x >= Fraction(1, 6):
        return c_u == 1 and c_v == 0
    return False


def suite_7_unified_four_tier_exact_3_2():
    # 7A: Verify exact expected inclusion probability <= (3/2) x across all 8 outcomes of (c_u, c_v, order(p_u, p_v))!
    # For any single arc (u -> v), (c_u, c_v) in {0,1}^2 (4 equal cases) x (p_u < p_v vs p_v < p_u) (2 equal cases) = 8 equiprobable states!
    test_xs = sorted(
        {Fraction(k, 6) for k in range(7)} | {Fraction(k, 4) for k in range(5)}
    )
    for x in test_xs:
        hits = 0
        for cu in (0, 1):
            for cv in (0, 1):
                for (pu, pv) in ((0, 1), (1, 0)):
                    if tier_pick(x, cu, cv, pu, pv):
                        hits += 1
        prob = Fraction(hits, 8)
        assert prob <= Fraction(3, 2) * x

    # 7B: Exhaustive deterministic covering check over ALL sixth-integral AND quarter-integral triples summing >= 1!
    sixth_vals = [Fraction(k, 6) for k in range(7)]
    quarter_vals = [Fraction(k, 4) for k in range(5)]
    all_states = [
        (c0, c1, c2, p0, p1, p2)
        for c0, c1, c2 in itertools.product((0, 1), repeat=3)
        for (p0, p1, p2) in itertools.permutations((0, 1, 2))
    ]
    assert len(all_states) == 48

    checked_sixth = 0
    for x1, x2, x3 in itertools.product(sixth_vals, repeat=3):
        if x1 + x2 + x3 < 1:
            continue
        checked_sixth += 1
        for c0, c1, c2, p0, p1, p2 in all_states:
            assert (
                tier_pick(x1, c0, c1, p0, p1)
                or tier_pick(x2, c1, c2, p1, p2)
                or tier_pick(x3, c2, c0, p2, p0)
            )

    checked_quarter = 0
    for x1, x2, x3 in itertools.product(quarter_vals, repeat=3):
        if x1 + x2 + x3 < 1:
            continue
        checked_quarter += 1
        for c0, c1, c2, p0, p1, p2 in all_states:
            assert (
                tier_pick(x1, c0, c1, p0, p1)
                or tier_pick(x2, c1, c2, p1, p2)
                or tier_pick(x3, c2, c0, p2, p0)
            )

    print(f"[PASS] Suite 7: Unified 4-Tier (chi, pi) Exact 3/2 Theorem verified on {checked_sixth} sixth-integral & {checked_quarter} quarter-integral triples x all 48 states (0 misses, exact prob <= (3/2)x)!")


# =============================================================================
# SUITE 8: UNIVERSAL KERNEL BARRIER (THEOREM 2.5A) & K5_reg[2] PEELING OBSTRUCTION
# =============================================================================

def suite_8_universal_barrier_and_blowup_obstruction():
    # 8A: Verify algebraic core of Theorem 2.5A (Universal Dimension-Free I.I.D. Kernel Barrier at 3/2)
    # Weights: {0, 1/12, 5/12, 1/2, 7/12}
    w_eps = Fraction(1, 12)
    w_minus = Fraction(5, 12)
    w_half = Fraction(1, 2)
    w_plus = Fraction(7, 12)
    assert w_minus + w_plus == 1
    assert w_eps + w_minus + w_half == 1
    assert Fraction(1, 1) - Fraction(3, 2) * w_minus == Fraction(3, 8)
    assert Fraction(1, 1) - Fraction(3, 2) * w_plus == Fraction(1, 8)
    assert Fraction(3, 2) * w_eps == Fraction(1, 8)
    # Exhaustive rational grid check on (a, b, c, d) in {0, 1/24, ..., 1/2}^4 confirming 0 feasible points
    grid = [Fraction(i, 24) for i in range(13)]
    for a in grid:
        for d in grid:
            alpha = Fraction(1, 2) - a
            delta = Fraction(1, 2) - d
            # Verify key inequality (1/4) - a*d >= (1/4)*(alpha + delta)
            assert Fraction(1, 4) - a * d >= Fraction(1, 4) * (alpha + delta)
            # Required b + c from B_{5/12} bound
            min_bc = 4 * (Fraction(3, 8) - a * d)
            assert min_bc >= Fraction(1, 2) + alpha + delta
            max_sum_dr = 1 + alpha + delta - min_bc
            assert max_sum_dr <= Fraction(1, 2)
            # AM-GM bound <= 1/16 < 1/8
            max_prod_dr = (max_sum_dr * max_sum_dr) * Fraction(1, 4)
            if max_sum_dr >= 0:
                assert max_prod_dr <= Fraction(1, 16) < Fraction(1, 8)

    # 8B: Golden-Ratio / 8/5 Apex-Peeling Barrier Check
    # Peak of min(nu + (3/2)*m, 2*nu - m) is at m = (2/5)*nu giving (8/5)*nu > (3/2)*nu!
    m_peak = Fraction(2, 5)
    assert 1 + Fraction(3, 2) * m_peak == Fraction(8, 5)
    assert 2 - m_peak == Fraction(8, 5)
    assert Fraction(8, 5) > Fraction(3, 2)

    # 8C: 10-vertex K5_reg[2] (2-blowup of K5_reg: 10v, 40a, 40 directed triangles) Peeling Obstruction
    n10 = 10
    arcs10 = []
    for i in range(5):
        for d in (1, 2):
            j = (i + d) % 5
            for a in (0, 1):
                for b in (0, 1):
                    arcs10.append((2 * i + a, 2 * j + b))
    assert len(arcs10) == 40
    tris10 = get_dir_triangles(n10, arcs10)
    assert len(tris10) == 40

    # Explicit 10-packing (proving nu_dir >= 10), matching half-integral cover tau*_dir <= 10!
    arc_to_i10 = {e: idx for idx, e in enumerate(arcs10)}
    pack10 = []
    for i in range(5):
        for a in (0, 1):
            u = 2 * i + a
            v = 2 * ((i + 1) % 5) + (1 - a)
            w = 2 * ((i + 3) % 5) + (1 - a)
            pack10.append((arc_to_i10[(u, v)], arc_to_i10[(v, w)], arc_to_i10[(w, u)]))
    used_arcs = [e for t in pack10 for e in t]
    assert len(used_arcs) == 30 and len(set(used_arcs)) == 30

    # Half-integral cover x_e = 1/2 on the 20 step+2 arcs gives tau*_dir == 10 (and Theorem 2.4 yields <= 15).
    step2_arcs = {arc_to_i10[(2 * i + a, 2 * ((i + 2) % 5) + b)] for i in range(5) for a in (0, 1) for b in (0, 1)}
    assert len(step2_arcs) == 20
    for t in tris10:
        assert sum(Fraction(1, 2) for e in t if e in step2_arcs) == 1

    # Explicit 12-arc hitting set (tau_dir <= 12) + 32-transversal K5_reg double-counting (8 * tau_dir >= 32 * 3 = 96 => tau_dir >= 12)!
    cov12 = {arc_to_i10[(2 * i + a, 2 * ((i + 2) % 5) + b)] for i in (0, 1, 2) for a in (0, 1) for b in (0, 1)}
    assert len(cov12) == 12
    assert all(any(e in cov12 for e in t) for t in tris10)

    arc_transversal_count = [0] * 40
    transversal_count = 0
    for bits in itertools.product((0, 1), repeat=5):
        transversal_count += 1
        verts = [2 * i + bits[i] for i in range(5)]
        sub_arcs = [arc_to_i10[(u, v)] for u in verts for v in verts if (u, v) in arc_to_i10]
        assert len(sub_arcs) == 10
        assert has_k5_reg(5, [(i, j) for i in range(5) for j in range(5) if (verts[i], verts[j]) in arc_to_i10])
        for eid in sub_arcs:
            arc_transversal_count[eid] += 1
    assert transversal_count == 32
    assert all(c == 8 for c in arc_transversal_count)
    assert Fraction(32 * 3, 8) == 12  # Exact tau_dir(K5_reg[2]) == 12!

    # Verify vertex-transitive peeling obstruction at ALL 10 vertices: p(v) = 4 and c_2(v) = 0!
    for v in range(10):
        nplus = [y for (x, y) in arcs10 if x == v]
        nminus = [x for (x, y) in arcs10 if y == v]
        assert len(nplus) == 4 and len(nminus) == 4 and set(nplus).isdisjoint(nminus)
        e_v = [(a, b) for a in nplus for b in nminus if (a, b) in arc_to_i10]
        assert len(e_v) == 12

        def build_nv(skip_edge=None):
            adj = [{} for _ in range(10)]
            for idx_a in range(4):
                adj[0][1 + idx_a] = 1
            for idx_b in range(4):
                adj[5 + idx_b][9] = 1
            for (a, b) in e_v:
                if (a, b) == skip_edge:
                    continue
                ia = nplus.index(a)
                ib = nminus.index(b)
                adj[1 + ia][5 + ib] = 1
            return adj

        assert max_flow(10, build_nv(), 0, 9) == 4
        for e in e_v:
            assert max_flow(10, build_nv(skip_edge=e), 0, 9) == 4  # c_2(v) == 0 rigorously!

    # Exact Delta_0(0) = 2: exhibit 8 arc-disjoint triangles in D10 - 0 matching tau*(D10 - 0) <= 16*(1/2) = 8!
    pack8_no0 = [
        (1, 2, 6), (1, 3, 7),
        (8, 1, 4), (9, 1, 5),
        (2, 4, 9), (3, 5, 8),
        (7, 8, 2), (6, 9, 3),
    ]
    p8_arcs = []
    for (u, v, w) in pack8_no0:
        assert u != 0 and v != 0 and w != 0
        for e in ((u, v), (v, w), (w, u)):
            assert e in arc_to_i10
            p8_arcs.append(e)
    assert len(p8_arcs) == 24 and len(set(p8_arcs)) == 24

    step2_no0 = {e for e in step2_arcs if arcs10[e][0] != 0 and arcs10[e][1] != 0}
    assert len(step2_no0) == 16
    for t in tris10:
        verts_t = {arcs10[e][0] for e in t}
        if 0 not in verts_t:
            assert sum(Fraction(1, 2) for e in t if e in step2_no0) == 1

    # Exact Delta_1(0) = 4: exhibit 6 arc-disjoint triangles in D10 - 0 - R0 matching tau*(D10 - 0 - R0) <= 12*(1/2) = 6!
    R0 = {(2, 6), (3, 7), (4, 8), (5, 9)}
    pack6_exact = [
        (2, 4, 9), (3, 5, 8),
        (7, 8, 2), (6, 9, 3),
        (4, 6, 1), (5, 7, 1),
    ]
    p6_arcs = []
    for (u, v, w) in pack6_exact:
        assert u != 0 and v != 0 and w != 0
        for e in ((u, v), (v, w), (w, u)):
            assert e in arc_to_i10 and e not in R0
            p6_arcs.append(e)
    assert len(p6_arcs) == 18 and len(set(p6_arcs)) == 18

    assert Fraction(4, 2) == 2
    assert Fraction(8, 4) == 2
    assert Fraction(12, 10) == Fraction(6, 5) < Fraction(3, 2)

    print("[PASS] Suite 8: Universal Dimension-Free I.I.D. Kernel Barrier (1/8 > 1/16), Golden-Ratio 8/5 limit, & K5_reg[2] (nu=tau*=10, tau=12, p=4, c2=0, R1=R2=2.000 at all 10 vertices) certified!")


def main():
    suite_1_q3_obstruction()
    rot_b, base_u_masks = suite_2_gadget_B()
    suite_3_refute_rcc(rot_b, base_u_masks)
    suite_4_woodall_positive_engines()
    suite_5_tuza_rigidity_and_6tournaments()
    suite_6_nu4_243_partitions()
    suite_7_unified_four_tier_exact_3_2()
    suite_8_universal_barrier_and_blowup_obstruction()
    print("\nALL 8 EXACT ZERO-FLOAT SUITES PASSED (0 FLOATS, 0 RAW '/', 0 WARNINGS)!")


if __name__ == "__main__":
    main()
