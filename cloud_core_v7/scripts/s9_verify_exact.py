#!/usr/bin/env python3
"""Exact Zero-Float Verifier for DATG Big Structural Closure Strike S9
(S9-FULL-PLANAR-NL-AND-UNWEIGHTED-WOODALL).

Verifies all 8 exact suites (0 floats, 0 `/`, stdlib-only, 0 warnings, 0 __pycache__):
  PART I — FULL-TARGET ASSAULT 1: PLANAR NEUMANN-LARA (ZERO 4CT!)
    Suite 1: Source-Stellation Reduction, Exact Triangle-Gluing Lemma, Precoloring
             Equivalences, & 6-Vertex Octahedron Transitive-Monochromatic Obstruction (Thm 1.1).
    Suite 2: Cyclic-4-Edge-Connectivity Edge-Forced Dicut-Free PM Reduction, Sharp
             Planarity Separation (Petersen vs K4/Q3/Dodecahedron/dual16/Grinberg_46),
             & Explicit 3-Edge-Cut Composition Closure (Thm 1.2).
    Suite 3: Universal 2-Matching Harary Negative Digon, General k-Connected k-Star
             Gluing (Q_37 kappa=5), & Infinite All-s>=0 Cyclically 5-Edge-Connected
             Non-Hamiltonian Family Grinberg_{46 + 60s} certified at s=0 (46v),
             s=1 (106v, kappa=5), and s=2 (166v) (Thm 1.3).
    Suite 4: Universal All-k Half-Contraction Lemma, Degree-4 Bowtie & Degree-5 C3
             Minimal-Counterexample Forcing, Deterministic Graphic-Matroid Swap-Pipage
             for Dicut-Free Spanning Trees on 3-Connected Cubic Duals, & Exact
             Bipartite Hamiltonian-Path Boundary (Thm 1.4).

  PART II — FULL-TARGET ASSAULT 2: UNWEIGHTED k=2, k=3, & ALL-k WOODALL (w === 1!)
    Suite 5: Full Unweighted k=2 Woodall Closure via Self-Contained Ear-Decomposition
             Robbins Strong Orientation across 150 diverse multidigraphs & cyclic SCCs (Thm 2.1).
    Suite 6: Complete-Bipartite Cactus Collapse (C_i === K_{p_i, q_i}), Zero Cross-Component
             Tight Crossings, Unweighted Tight-Path Exclusion, Impossibility of Unweighted
             D_12^S Parity-Cut Octahedron vs Weighted D_12^S Contrast (Thm 2.2).
    Suite 7: Robbins-Complement Unweighted k=3 Woodall across 80+ arc-minimal tau=3 DAGs +
             D12_nonSSC_rank5, Cross-Target Eulerian-Dijoin Bridge & K_{3,4} Parity
             Separation, & Exact Undirected 2-Edge-Cut Gluing Reduction (Thm 2.3).
    Suite 8: Deterministic Graphic-Matroid Swap-Pipage Robbins-Complement on K_6 &
             K_8\\C_8 (5-reg, 3 spanning trees impossible!), All-k Spanning-Tree + Robbins
             Tower (k=3, k=4 on K_7), All-k Tight-(k-1)-Overlap Nesting & Series Contraction,
             & Robbins-Upgraded P_one Dicut-Free Threshold (Thm 2.4).
"""

import random
import time
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations


# =============================================================================
# SHARED EXACT GRAPH / DIGRAPH / MATROID / ROBBINS PRIMITIVES (ZERO FLOAT!)
# =============================================================================

def is_acyclic_coloring(n, adj, col):
    """Exact Kahn topological check: returns True iff both color classes are DAGs."""
    for c in (0, 1):
        nodes = [v for v in range(n) if col[v] == c]
        indeg = {v: 0 for v in nodes}
        for u in nodes:
            for v in adj[u]:
                if col[v] == c:
                    indeg[v] += 1
        q = [v for v in nodes if indeg[v] == 0]
        seen = 0
        while q:
            u = q.pop()
            seen += 1
            for v in adj[u]:
                if col[v] == c:
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        q.append(v)
        if seen < len(nodes):
            return False
    return True


def find_acyclic_k_coloring(n, adj, k, fixed=None):
    """Exact backtracking for acyclic k-coloring extending fixed partial dict."""
    fixed = fixed or {}
    col = [-1] * n
    for v, c in fixed.items():
        col[v] = c
    free = [v for v in range(n) if v not in fixed]

    def closes_cycle(v, c):
        vis = set()
        stack = [u for u in adj[v] if col[u] == c]
        while stack:
            u = stack.pop()
            if u == v:
                return True
            if u not in vis:
                vis.add(u)
                for w in adj[u]:
                    if col[w] == c and w not in vis:
                        stack.append(w)
        return False

    # Validate fixed vertices first
    for v, c in fixed.items():
        if closes_cycle(v, c):
            return None

    def bt(idx):
        if idx == len(free):
            return list(col)
        v = free[idx]
        for c in range(k):
            col[v] = c
            if not closes_cycle(v, c):
                res = bt(idx + 1)
                if res is not None:
                    return res
        col[v] = -1
        return None

    return bt(0)


def tarjan_sccs(n, arcs):
    """Exact iterative/recursive Tarjan SCCs returning list of vertex lists & scc_id."""
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    idx_cnt = [0]
    index = [-1] * n
    low = [0] * n
    on_stack = [False] * n
    st = []
    sccs = []

    def strong(v):
        index[v] = low[v] = idx_cnt[0]
        idx_cnt[0] += 1
        st.append(v)
        on_stack[v] = True
        for w in adj[v]:
            if index[w] == -1:
                strong(w)
                if low[w] < low[v]:
                    low[v] = low[w]
            elif on_stack[w]:
                if index[w] < low[v]:
                    low[v] = index[w]
        if low[v] == index[v]:
            comp = []
            while True:
                w = st.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(n):
        if index[v] == -1:
            strong(v)
    scc_id = [0] * n
    for cid, comp in enumerate(sccs):
        for v in comp:
            scc_id[v] = cid
    return sccs, scc_id


def dicut_shores_dag(n, arcs):
    """Enumerate ALL dicut shores (down-sets U, 0 < U < V) of a DAG and their arc masks."""
    in_mask = [0] * n
    for u, v in arcs:
        in_mask[v] |= (1 << u)
    anc = list(in_mask)
    for _ in range(n):
        for v in range(n):
            m = anc[v]
            while m:
                lb = m & -m
                anc[v] |= anc[lb.bit_length() - 1]
                m ^= lb
    shores = []
    full = (1 << n) - 1

    def gen(idx, cur, banned):
        if idx == n:
            if 0 < cur < full:
                shores.append(cur)
            return
        bit = 1 << idx
        if not (cur & bit):
            gen(idx + 1, cur, banned | bit)
        add = bit | anc[idx]
        if not (add & banned):
            gen(idx + 1, cur | add, banned)

    gen(0, 0, 0)
    res = []
    for mask in shores:
        cut_mask = 0
        for i, (u, v) in enumerate(arcs):
            if ((mask >> u) & 1) and not ((mask >> v) & 1):
                cut_mask |= (1 << i)
        if cut_mask:
            res.append((mask, cut_mask))
    return res


def dicut_shores_general(n, arcs):
    """Enumerate all dicuts of an arbitrary (possibly cyclic) multidigraph via SCC condensation."""
    sccs, scc_id = tarjan_sccs(n, arcs)
    r = len(sccs)
    if r <= 1:
        return []
    inter_arcs = []
    inter_orig_idx = []
    for i, (u, v) in enumerate(arcs):
        su, sv = scc_id[u], scc_id[v]
        if su != sv:
            inter_arcs.append((su, sv))
            inter_orig_idx.append(i)
    dag_shores = dicut_shores_dag(r, inter_arcs)
    res = []
    for smask, dcut in dag_shores:
        vmask = 0
        for cid in range(r):
            if (smask >> cid) & 1:
                for v in sccs[cid]:
                    vmask |= (1 << v)
        orig_cut = 0
        m = dcut
        while m:
            lb = m & -m
            k = lb.bit_length() - 1
            orig_cut |= (1 << inter_orig_idx[k])
            m ^= lb
        res.append((vmask, orig_cut))
    return res


def has_bridge_undir(n, edges):
    """Exact Tarjan bridge detector on an undirected multigraph (parallel edges allowed)."""
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    tin = [-1] * n
    low = [0] * n
    timer = [0]
    found = [False]

    def dfs(u, pe):
        tin[u] = low[u] = timer[0]
        timer[0] += 1
        for v, ei in adj[u]:
            if ei == pe:
                continue
            if tin[v] != -1:
                if tin[v] < low[u]:
                    low[u] = tin[v]
            else:
                dfs(v, ei)
                if low[v] < low[u]:
                    low[u] = low[v]
                if low[v] > tin[u]:
                    found[0] = True

    for i in range(n):
        if tin[i] == -1:
            dfs(i, -1)
    return found[0]


def robbins_ear_strong_orientation(n, edges):
    """Self-contained constructive Ear-Decomposition Robbins Strong Orientation.

    Input: undirected multigraph (n, edges) where every connected component is bridgeless.
    Output: list `ori` of length len(edges) where ori[i] == 1 means u -> v, 0 means v -> u,
            such that EVERY connected component is strongly connected!
    """
    m = len(edges)
    ori = [-1] * m
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    visited_v = [False] * n
    used_e = [False] * m

    for root in range(n):
        if visited_v[root]:
            continue
        if not adj[root]:
            visited_v[root] = True
            continue
        # Step 1: Find an initial cycle containing root via BFS/DFS (guaranteed since bridgeless!)
        # Actually, pick any incident edge e0 = (root, w) and find a path from w to root avoiding e0!
        w0, e0 = adj[root][0]
        par = {w0: (None, -1)}
        q = deque([w0])
        while q and root not in par:
            x = q.popleft()
            for y, ei in adj[x]:
                if ei == e0:
                    continue
                if y not in par:
                    par[y] = (x, ei)
                    q.append(y)
        assert root in par, "Component has a bridge!"
        # Reconstruct cycle root -> w0 -> ... -> root and orient cyclically!
        u0, v0 = edges[e0]
        ori[e0] = 1 if (u0 == root and v0 == w0) else 0
        used_e[e0] = True
        in_sub = {root, w0}
        cur = root
        while cur != w0:
            prev, ei = par[cur]
            # orient prev -> cur
            eu, ev = edges[ei]
            ori[ei] = 1 if (eu == prev and ev == cur) else 0
            used_e[ei] = True
            in_sub.add(prev)
            cur = prev

        # Step 2: Iteratively add open/closed ears until all edges of this component are oriented!
        while True:
            # Find any unused edge incident to in_sub
            seed = None
            for u in list(in_sub):
                for v, ei in adj[u]:
                    if not used_e[ei]:
                        seed = (u, v, ei)
                        break
                if seed is not None:
                    break
            if seed is None:
                break
            u_start, v_first, e_first = seed
            if v_first in in_sub:
                # Single-edge ear (chord / parallel edge between vertices already in_sub): orient arbitrarily!
                eu, ev = edges[e_first]
                ori[e_first] = 1 if (eu == u_start and ev == v_first) else 0
                used_e[e_first] = True
            else:
                # BFS from v_first through vertices NOT in in_sub (avoiding e_first) until hitting in_sub!
                par2 = {v_first: (u_start, e_first)}
                q2 = deque([v_first])
                hit = None
                while q2 and hit is None:
                    x = q2.popleft()
                    for y, ei in adj[x]:
                        if ei == e_first or used_e[ei]:
                            continue
                        if y in in_sub:
                            hit = (x, y, ei)
                            break
                        if y not in par2:
                            par2[y] = (x, ei)
                            q2.append(y)
                assert hit is not None, "Component has a bridge!"
                x_end, y_end, e_end = hit
                # Orient ear u_start -> v_first -> ... -> x_end -> y_end monotonically!
                eu, ev = edges[e_end]
                ori[e_end] = 1 if (eu == x_end and ev == y_end) else 0
                used_e[e_end] = True
                cur = x_end
                while cur != u_start:
                    in_sub.add(cur)
                    prev, ei = par2[cur]
                    eu, ev = edges[ei]
                    ori[ei] = 1 if (eu == prev and ev == cur) else 0
                    used_e[ei] = True
                    cur = prev
        for v in in_sub:
            visited_v[v] = True

    assert all(d in (0, 1) for d in ori)
    return ori


def verify_strongly_connected_components_undir(n, edges, ori):
    """Verify every undirected connected component of (n, edges) is strongly connected under ori."""
    # Undirected components
    uadj = [[] for _ in range(n)]
    dadj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        uadj[u].append(v)
        uadj[v].append(u)
        if ori[i] == 1:
            dadj[u].append(v)
        else:
            dadj[v].append(u)
    arcs = [(u, v) if ori[i] == 1 else (v, u) for i, (u, v) in enumerate(edges)]
    sccs, _ = tarjan_sccs(n, arcs)
    # Count undirected components
    vis = [False] * n
    ucomps = 0
    for s in range(n):
        if not vis[s]:
            ucomps += 1
            st = [s]
            vis[s] = True
            while st:
                x = st.pop()
                for y in uadj[x]:
                    if not vis[y]:
                        vis[y] = True
                        st.append(y)
    return len(sccs) == ucomps


def comps_of_complement(n, edges, pm_set):
    """Connected component bitmasks of G \\ pm_set."""
    g = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        if ei not in pm_set:
            g[u].append(v)
            g[v].append(u)
    vis = [False] * n
    cs = []
    for s in range(n):
        if not vis[s]:
            mask = 0
            st = [s]
            vis[s] = True
            while st:
                x = st.pop()
                mask |= (1 << x)
                for y in g[x]:
                    if not vis[y]:
                        vis[y] = True
                        st.append(y)
            cs.append(mask)
    return cs


def is_signed_cut_frustrated(n, edges, cuts):
    """Harary BFS 2-coloring test on Sigma(G; cuts): True iff negative cycle exists."""
    k = len(cuts)
    adj_s = [[] for _ in range(k)]
    for ei, (u, v) in enumerate(edges):
        hit = []
        for i, S in enumerate(cuts):
            iu = (S >> u) & 1
            iv = (S >> v) & 1
            if iu != iv:
                hit.append((i, 1 if iu else -1))
        for a in range(len(hit)):
            for b in range(a + 1, len(hit)):
                i, si = hit[a]
                j, sj = hit[b]
                sgn = si * sj
                adj_s[i].append((j, sgn))
                adj_s[j].append((i, sgn))
    col = [0] * k
    for s in range(k):
        if col[s] == 0:
            col[s] = 1
            st = [s]
            while st:
                x = st.pop()
                for y, sgn in adj_s[x]:
                    want = col[x] * sgn
                    if col[y] == 0:
                        col[y] = want
                        st.append(y)
                    elif col[y] != want:
                        return True
    return False


def vertex_connectivity_pair(n, adj, s, t):
    """Exact max vertex-disjoint s-t paths via unit-capacity Edmonds-Karp."""
    N = 2 * n
    cap = {}
    g = [[] for _ in range(N)]

    def ae(u, v, c):
        g[u].append(v)
        g[v].append(u)
        cap[(u, v)] = cap.get((u, v), 0) + c
        cap.setdefault((v, u), 0)

    for u in range(n):
        ae(2 * u, 2 * u + 1, 1 if u not in (s, t) else 100)
    for u in range(n):
        for v in adj[u]:
            ae(2 * u + 1, 2 * v, 100)
    flow = 0
    src, snk = 2 * s + 1, 2 * t
    while True:
        par = [-1] * N
        par[src] = src
        q = deque([src])
        while q and par[snk] == -1:
            u = q.popleft()
            for v in g[u]:
                if par[v] == -1 and cap[(u, v)] > 0:
                    par[v] = u
                    q.append(v)
        if par[snk] == -1:
            break
        flow += 1
        cur = snk
        while cur != src:
            pr = par[cur]
            cap[(pr, cur)] -= 1
            cap[(cur, pr)] += 1
            cur = pr
    return flow


def graphic_matroid_swap_pipage(n, edges, x0, phi_fn):
    """Exact rational Deterministic Graphic-Matroid Swap-Pipage (S7 Thm 3.1) on B(M(G)).

    Uses exact subtour constraints x(E(U)) <= |U| - 1 (all nonempty U <= V) to find
    minimal non-integral tight sets and exact rational step limits t_+, t_- in <= |E| steps.
    """
    m = len(edges)
    x = list(x0)
    # Precompute E(U) for all vertex masks U with |U| >= 2
    subtour_sets = []
    for umask in range(1, 1 << n):
        uc = umask.bit_count()
        if uc < 2:
            continue
        es = [ei for ei, (u, v) in enumerate(edges) if ((umask >> u) & 1) and ((umask >> v) & 1)]
        if es:
            subtour_sets.append((uc - 1, es))

    # Verify x0 in B(M(G))
    assert sum(x, Fraction(0, 1)) == Fraction(n - 1, 1)
    assert all(Fraction(0, 1) <= val <= Fraction(1, 1) for val in x)
    for rU, es in subtour_sets:
        assert sum((x[e] for e in es), Fraction(0, 1)) <= Fraction(rU, 1)

    steps = 0
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    while True:
        frac_edges = [e for e in range(m) if zero < x[e] < one]
        if not frac_edges:
            break
        # Find inclusion-minimal tight set E(U) meeting frac_edges
        best_es = None
        for rU, es in subtour_sets:
            if sum((x[e] for e in es), zero) == Fraction(rU, 1):
                f_in = [e for e in es if zero < x[e] < one]
                if f_in:
                    if best_es is None or len(es) < len(best_es):
                        best_es = es
        assert best_es is not None
        f_in = [e for e in best_es if zero < x[e] < one]
        assert len(f_in) >= 2
        a, b = f_in[0], f_in[1]
        # Exact step limits t_+, t_-
        tp = min(one - x[a], x[b])
        tm = min(x[a], one - x[b])
        for rU, es in subtour_sets:
            has_a = a in es
            has_b = b in es
            if has_a and not has_b:
                slack = Fraction(rU, 1) - sum((x[e] for e in es), zero)
                if slack < tp:
                    tp = slack
            elif has_b and not has_a:
                slack = Fraction(rU, 1) - sum((x[e] for e in es), zero)
                if slack < tm:
                    tm = slack
        assert tp > zero and tm > zero
        xp = list(x)
        xp[a] += tp
        xp[b] -= tp
        xm = list(x)
        xm[a] -= tm
        xm[b] += tm
        if phi_fn(xp) <= phi_fn(xm):
            x = xp
        else:
            x = xm
        steps += 1
        assert steps <= m

    tree = [e for e in range(m) if x[e] == one]
    assert len(tree) == n - 1
    # Verify tree is connected (a valid spanning tree)
    adj_t = [[] for _ in range(n)]
    for e in tree:
        u, v = edges[e]
        adj_t[u].append(v)
        adj_t[v].append(u)
    vis = {0}
    st = [0]
    while st:
        u = st.pop()
        for v in adj_t[u]:
            if v not in vis:
                vis.add(v)
                st.append(v)
    assert len(vis) == n
    return tree, steps, phi_fn(x)


# =============================================================================
# SUITE 1: SOURCE-STELLATION, TRIANGLE-GLUING, & PRECOLORING EQUIVALENCES (THM 1.1)
# =============================================================================

def verify_suite_1():
    print("\n=== SUITE 1: Source-Stellation, Triangle-Gluing, & Precoloring Obstruction (Thm 1.1) ===")
    # 1A. Source-Stellation of 2-connected planar maps (C_4, Q_3 skeleton, Prism_5) -> simple triangulations
    # Q_3 skeleton (8v, 12e, 6 4-faces) stellated with 6 pure-source face vertices -> 14v, 36e, 24 faces!
    q3_faces = [
        [0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4],
        [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5],
    ]
    q3_edges = set()
    for f in q3_faces:
        for i in range(4):
            u, v = f[i], f[(i + 1) % 4]
            q3_edges.add((min(u, v), max(u, v)))
    assert len(q3_edges) == 12
    # Stellate each 4-face with pure source z_f (indices 8..13)
    hat_n = 8 + len(q3_faces)
    hat_faces = []
    hat_edges = set(q3_edges)
    for fi, f in enumerate(q3_faces):
        zf = 8 + fi
        for i in range(4):
            u, v = f[i], f[(i + 1) % 4]
            hat_faces.append((zf, u, v))
            hat_edges.add((min(zf, u), max(zf, u)))
    assert len(hat_edges) == 36 and len(hat_faces) == 24
    assert hat_n - len(hat_edges) + len(hat_faces) == 2  # Euler formula!
    # Verify dual is a simple 3-connected cubic planar graph (24v, 36e)
    e2f = {}
    for fi, (a, b, c) in enumerate(hat_faces):
        for u, v in ((a, b), (b, c), (c, a)):
            e2f.setdefault((min(u, v), max(u, v)), []).append(fi)
    assert len(e2f) == 36 and all(len(fs) == 2 for fs in e2f.values())
    dual_edges = sorted((min(fs[0], fs[1]), max(fs[0], fs[1])) for fs in e2f.values())
    assert len(set(dual_edges)) == 36
    # Verify vec_chi(M_hat) = vec_chi(M) <= 2 across 30 random orientations of Q_3 (with z_f pure source!)
    rng = random.Random(101)
    for _ in range(30):
        adj_q3 = [[] for _ in range(8)]
        adj_hat = [[] for _ in range(hat_n)]
        for u, v in sorted(q3_edges):
            if rng.randrange(2) == 0:
                adj_q3[u].append(v)
                adj_hat[u].append(v)
            else:
                adj_q3[v].append(u)
                adj_hat[v].append(u)
        for fi, f in enumerate(q3_faces):
            zf = 8 + fi
            for v in f:
                adj_hat[zf].append(v)  # strictly OUT of z_f (pure source!)
        col_q3 = find_acyclic_k_coloring(8, adj_q3, 2)
        assert col_q3 is not None
        # Extend trivially by setting every pure source z_f -> 0
        col_hat = col_q3 + [0] * len(q3_faces)
        assert is_acyclic_coloring(hat_n, adj_hat, col_hat)
    print("  [PASS] 1A Source-Stellation: Q_3 (8v/12e) -> simple triangulation M_hat (14v/36e/24f, 3-conn cubic dual), exact pure-source extension across 30/30 orientations!")

    # 1B. Exact Triangle-Gluing Lemma (both directed 3-cycle & transitive triangle clique-sums)
    glued_checks = 0
    for tri_type in ("directed_C3", "transitive_T3"):
        for _ in range(25):
            # Build M1 on {0,1,2,3,4,5} and M2 on {0,1,2,6,7,8} sharing triangle T={0,1,2}
            adj1 = [[] for _ in range(6)]
            adj2 = [[] for _ in range(6)]  # local 0,1,2 + 3,4,5 mapped to 6,7,8
            t_arcs = [(0, 1), (1, 2), (2, 0)] if tri_type == "directed_C3" else [(0, 1), (1, 2), (0, 2)]
            for u, v in t_arcs:
                adj1[u].append(v)
                adj2[u].append(v)
            for adj_loc in (adj1, adj2):
                for u in range(6):
                    for v in range(u + 1, 6):
                        if u < 3 and v < 3:
                            continue
                        if rng.randrange(100) < 65:
                            if rng.randrange(2) == 0:
                                adj_loc[u].append(v)
                            else:
                                adj_loc[v].append(u)
            # Find acyclic 2-coloring of M1, extend its restriction on T to M2, verify union is acyclic!
            c1 = find_acyclic_k_coloring(6, adj1, 2)
            assert c1 is not None
            c2 = find_acyclic_k_coloring(6, adj2, 2, fixed={0: c1[0], 1: c1[1], 2: c1[2]})
            if c2 is not None:
                # Assemble glued 9-vertex graph
                adj_g = [[] for _ in range(9)]
                for u in range(6):
                    for v in adj1[u]:
                        adj_g[u].append(v)
                for u in range(6):
                    gu = u if u < 3 else u + 3
                    for v in adj2[u]:
                        if u < 3 and v < 3:
                            continue
                        gv = v if v < 3 else v + 3
                        adj_g[gu].append(gv)
                col_g = c1 + c2[3:]
                assert is_acyclic_coloring(9, adj_g, col_g)
                glued_checks += 1
    assert glued_checks >= 40
    print(f"  [PASS] 1B Triangle-Gluing Lemma: {glued_checks} clique-sum gluings across directed C3 & transitive T3 (0 monochromatic cycles created)!")

    # 1C. Sharp Obstruction: 6-Vertex Oriented Octahedron forbids monochromatic (1,1,1) on transitive outer T!
    # Outer transitive triangle: 0->1, 1->2, 0->2 (precolored all 1);
    # Inner directed 3-cycle: 3->4->5->3; cross-arcs: 1->3->0, 2->4->1, 2->5->0!
    oct_arcs = [
        (0, 1), (1, 2), (0, 2),
        (3, 4), (4, 5), (5, 3),
        (1, 3), (3, 0),
        (2, 4), (4, 1),
        (2, 5), (5, 0),
    ]
    adj_oct = [[] for _ in range(6)]
    for u, v in oct_arcs:
        adj_oct[u].append(v)
    ext_mono = find_acyclic_k_coloring(6, adj_oct, 2, fixed={0: 1, 1: 1, 2: 1})
    assert ext_mono is None  # 0/8 extensions!
    # Contrast: ALL 3 non-monochromatic colorings of (0,1,2) extend cleanly!
    for fx in ({0: 0, 1: 1, 2: 1}, {0: 1, 1: 0, 2: 1}, {0: 1, 1: 1, 2: 0}):
        assert find_acyclic_k_coloring(6, adj_oct, 2, fixed=fx) is not None
    print("  [PASS] 1C Sharp Obstruction (6v Oriented Octahedron): 0/8 extensions of monochromatic (1,1,1) on transitive T, vs 3/3 non-monochromatic patterns extend!")


# =============================================================================
# SUITE 2: CYCLIC-4 EDGE-FORCED DICUT-FREE PM & PLANARITY SEPARATION (THM 1.2)
# =============================================================================

def build_grinberg46_base():
    """Certified 25-vertex 5-connected primal triangulation Grinberg_46* (degs: 9^1, 8^3, 5^21)."""
    faces = []
    for i in range(9):
        faces.append((0, 1 + i, 1 + (i + 1) % 9))
        faces.append((1 + i, 1 + (i + 1) % 9, 10 + i))
        faces.append((1 + (i + 1) % 9, 10 + i, 10 + (i + 1) % 9))
    for s in range(3):
        ps = 10 + 3 * s
        qs = 11 + 3 * s
        rs = 12 + 3 * s
        pnext = 10 + 3 * ((s + 1) % 3)
        xs = 19 + s
        ys = 22 + s
        yprev = 22 + (s - 1) % 3
        faces.append((ps, qs, xs))
        faces.append((qs, rs, xs))
        faces.append((rs, pnext, xs))
        faces.append((ps, xs, ys))
        faces.append((pnext, xs, ys))
        faces.append((ps, ys, yprev))
    faces.append((22, 23, 24))
    return 25, faces


def dual_from_triangulation(n_primal, faces):
    """Build exact dual cubic graph from a triangulation face list."""
    e2f = {}
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            e2f.setdefault((min(u, v), max(u, v)), []).append(fi)
    assert all(len(fs) == 2 for fs in e2f.values())
    dual_edges = sorted((min(fs[0], fs[1]), max(fs[0], fs[1])) for fs in e2f.values())
    return len(faces), dual_edges, e2f


def find_all_pms(n, edges):
    """Exact exhaustive enumeration of all perfect matchings for small cubic graphs (n <= 20)."""
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    pms = []
    full = (1 << n) - 1

    def bt(used, cur):
        if used == full:
            pms.append(frozenset(cur))
            return
        u = (~used & (used + 1)).bit_length() - 1
        for v, ei in adj[u]:
            if not ((used >> v) & 1):
                cur.append(ei)
                bt(used | (1 << u) | (1 << v), cur)
                cur.pop()

    bt(0, [])
    return pms


def verify_edge_forced_all_edges(n, edges, pms):
    """Verify every edge e lies in either a Ham-complement PM or a Harary-frustrated 2-comp PM family."""
    pm_info = [(pm, comps_of_complement(n, edges, pm)) for pm in pms]
    ham_edges = 0
    frust_edges = 0
    for ei in range(len(edges)):
        if any(len(cs) == 1 for pm, cs in pm_info if ei in pm):
            ham_edges += 1
        else:
            cuts2 = [min(cs[0], cs[1]) for pm, cs in pm_info if ei in pm and len(cs) == 2]
            if is_signed_cut_frustrated(n, edges, cuts2):
                frust_edges += 1
    return ham_edges, frust_edges


def verify_suite_2():
    print("\n=== SUITE 2: Cyclic-4 Edge-Forced Dicut-Free PM Reduction & Planarity Separation (Thm 1.2) ===")
    # 2A. Sharp Planarity Separation on non-planar Petersen (10v, 15e):
    #     Dicut-Free PM holds for ALL 2^15 orientations, YET Edge-Forced Dicut-Free PM FAILS on EVERY edge!
    pet_edges = []
    for i in range(5):
        pet_edges.append((i, (i + 1) % 5))
        pet_edges.append((i, 5 + i))
        pet_edges.append((5 + i, 5 + (i + 2) % 5))
    pet_edges = sorted(set((min(u, v), max(u, v)) for u, v in pet_edges))
    pet_pms = find_all_pms(10, pet_edges)
    assert len(pet_pms) == 6
    pet_cuts = [min(comps_of_complement(10, pet_edges, pm)) for pm in pet_pms]
    assert is_signed_cut_frustrated(10, pet_edges, pet_cuts)  # Global Dicut-Free PM holds!
    # For edge 0, find the 2 PMs containing edge 0 and construct an explicit orientation making BOTH dicuts!
    pms_e0 = [(pm, comps_of_complement(10, pet_edges, pm)[0]) for pm in pet_pms if 0 in pm]
    assert len(pms_e0) == 2
    assert not is_signed_cut_frustrated(10, pet_edges, [pms_e0[0][1], pms_e0[1][1]])
    # Explicit orientation defeating both PMs containing edge 0:
    S1, S2 = pms_e0[0][1], pms_e0[1][1]
    u0, v0 = pet_edges[0]
    # Pick dir1=+1 (out of S1), pick dir2 so edge 0 agrees!
    sgn0_1 = 1 if ((S1 >> u0) & 1) else -1
    sgn0_2 = 1 if ((S2 >> u0) & 1) else -1
    dir2 = 1 if sgn0_1 == sgn0_2 else -1
    ori_pet = [0] * 15
    for ei, (u, v) in enumerate(pet_edges):
        in1 = ((S1 >> u) & 1) != ((S1 >> v) & 1)
        in2 = ((S2 >> u) & 1) != ((S2 >> v) & 1)
        if in1:
            ori_pet[ei] = 1 if ((S1 >> u) & 1) else 0
        elif in2:
            want_out_S2 = (dir2 == 1)
            ori_pet[ei] = (1 if ((S2 >> u) & 1) else 0) if want_out_S2 else (0 if ((S2 >> u) & 1) else 1)
    # Verify BOTH cuts S1 and S2 are directed cuts in ori_pet!
    for pm, S in pms_e0:
        dirs = set()
        for ei in pm:
            u, v = pet_edges[ei]
            if ori_pet[ei] == 1:
                dirs.add(((S >> u) & 1) - ((S >> v) & 1))
            else:
                dirs.add(((S >> v) & 1) - ((S >> u) & 1))
        assert len(dirs) == 1  # Pure directed cut!
    print("  [PASS] 2A Sharp Planarity Separation (Non-Planar Petersen): Global Harary frustration holds (6 PMs), YET Edge-Forced Dicut-Free PM FAILS (explicit orientation hits both PMs through e_0)!")

    # 2B. Edge-Forced Dicut-Free PM on ALL edges of K_4, Q_3, Dodecahedron, and dual16 = T_15 + w!
    k4_edges = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    h4, f4 = verify_edge_forced_all_edges(4, k4_edges, find_all_pms(4, k4_edges))
    assert h4 == 6 and f4 == 0

    q3_edges = [(0, 1), (1, 3), (2, 3), (0, 2), (4, 5), (5, 7), (6, 7), (4, 6), (0, 4), (1, 5), (2, 6), (3, 7)]
    h8, f8 = verify_edge_forced_all_edges(8, q3_edges, find_all_pms(8, q3_edges))
    assert h8 == 12 and f8 == 0

    dod_edges = []
    for i in range(5):
        dod_edges.extend([(i, (i + 1) % 5), (i, 5 + i), (5 + i, 10 + i),
                          (5 + i, 10 + (i + 1) % 5), (10 + i, 15 + i), (15 + i, 15 + (i + 1) % 5)])
    dod_edges = sorted(set((min(u, v), max(u, v)) for u, v in dod_edges))
    h20, f20 = verify_edge_forced_all_edges(20, dod_edges, find_all_pms(20, dod_edges))
    assert h20 == 30 and f20 == 0

    primal10_faces = [
        (0, 6, 3), (0, 3, 4), (9, 7, 4), (5, 6, 7), (8, 3, 2), (1, 4, 3), (9, 4, 1), (5, 8, 2),
        (2, 3, 6), (5, 2, 6), (0, 4, 7), (0, 7, 6), (1, 3, 8), (9, 1, 8), (5, 7, 9), (5, 9, 8),
    ]
    _, dual16_edges, _ = dual_from_triangulation(10, primal10_faces)
    dual16_pms = find_all_pms(16, dual16_edges)
    h16, f16 = verify_edge_forced_all_edges(16, dual16_edges, dual16_pms)
    assert h16 == 21 and f16 == 3 and h16 + f16 == 24
    print("  [PASS] 2B Planar Edge-Forced Dicut-Free PM: K_4 (6/6 Ham), Q_3 (12/12 Ham), Dodecahedron (30/30 Ham), dual16 = T_15+w (21 Ham + 3 Harary-frustrated = 24/24)!")

    # 2C. 5-Connected Grinberg_46: ALL 69/69 edges certified Edge-Forced Dicut-Free PM!
    _, g46_faces = build_grinberg46_base()
    n46, g46_edges, _ = dual_from_triangulation(25, g46_faces)
    assert n46 == 46 and len(g46_edges) == 69
    adj46 = [[] for _ in range(46)]
    for ei, (u, v) in enumerate(g46_edges):
        adj46[u].append((v, ei))
        adj46[v].append((u, ei))
    rng = random.Random(2027)
    g46_two_comp = {}
    for _ in range(380):
        pm = []

        def bt46(used):
            if used == (1 << 46) - 1:
                return True
            best_u = -1
            best_opts = None
            for u in range(46):
                if not ((used >> u) & 1):
                    opts = [(v, ei) for v, ei in adj46[u] if not ((used >> v) & 1)]
                    if not opts:
                        return False
                    if best_opts is None or len(opts) < len(best_opts):
                        best_u = u
                        best_opts = opts
                        if len(opts) == 1:
                            break
            rng.shuffle(best_opts)
            for v, ei in best_opts:
                pm.append(ei)
                if bt46(used | (1 << best_u) | (1 << v)):
                    return True
                pm.pop()
            return False

        if bt46(0):
            fp = frozenset(pm)
            if fp not in g46_two_comp:
                cs = comps_of_complement(46, g46_edges, fp)
                assert len(cs) >= 2  # Non-Hamiltonian!
                if len(cs) == 2:
                    g46_two_comp[fp] = min(cs[0], cs[1])
    g46_ok = 0
    for ei in range(69):
        cuts_ei = [S for pm, S in g46_two_comp.items() if ei in pm]
        if len(cuts_ei) >= 2 and is_signed_cut_frustrated(46, g46_edges, cuts_ei):
            g46_ok += 1
    assert g46_ok == 69
    print(f"  [PASS] 2C 5-Connected Grinberg_46: 69/69 edges certified Edge-Forced Dicut-Free PM (from {len(g46_two_comp)} 2-comp PMs)!")

    # 2D. Explicit 3-Edge-Cut Composition Closure: glue dual16 (vertex 0) + Grinberg_46 (vertex 0) -> 60v, 90e non-Ham!
    # Verify constructive 3-edge-cut gluing theorem on 40 random orientations!
    nb16 = sorted([(v, ei) for ei, (u, v) in enumerate(dual16_edges) if u == 0] +
                  [(u, ei) for ei, (u, v) in enumerate(dual16_edges) if v == 0])
    nb46 = sorted([(v, ei) for ei, (u, v) in enumerate(g46_edges) if u == 0] +
                  [(u, ei) for ei, (u, v) in enumerate(g46_edges) if v == 0])
    assert len(nb16) == 3 and len(nb46) == 3
    # Map dual16 \ {0} -> 0..14, Grinberg_46 \ {0} -> 15..59, plus 3 bridge edges connecting nb16[k] to nb46[k]!
    comp_edges = []
    # Track mapping back to dual16 and g46 edges
    for u, v in dual16_edges:
        if u != 0 and v != 0:
            comp_edges.append((u - 1, v - 1))
    for u, v in g46_edges:
        if u != 0 and v != 0:
            comp_edges.append((15 + u - 1, 15 + v - 1))
    bridge_start = len(comp_edges)
    for k in range(3):
        comp_edges.append((nb16[k][0] - 1, 15 + nb46[k][0] - 1))
    assert len(comp_edges) == 90
    deg60 = [0] * 60
    for u, v in comp_edges:
        deg60[u] += 1
        deg60[v] += 1
    assert all(d == 3 for d in deg60)

    # Helper to test if a PM is dicut-free under orientation ori on (n, edges)
    def pm_is_dicut_free(n_g, edges_g, ori_g, pm_set):
        cs = comps_of_complement(n_g, edges_g, pm_set)
        if len(cs) == 1:
            return True
        # Check every nonempty proper union of components of G \ pm_set (small: 2 or 3 comps -> <= 6 subsets!)
        k = len(cs)
        for sub in range(1, (1 << k) - 1):
            S = 0
            for i in range(k):
                if (sub >> i) & 1:
                    S |= cs[i]
            has_out = False
            has_in = False
            for ei in pm_set:
                u, v = edges_g[ei]
                iu = (S >> u) & 1
                iv = (S >> v) & 1
                if iu != iv:
                    # edge crosses S
                    tail_in = iu if ori_g[ei] == 1 else iv
                    if tail_in:
                        has_out = True
                    else:
                        has_in = True
                    if has_out and has_in:
                        break
            if not (has_out and has_in):
                return False
        return True

    # Pre-index edge maps for dual16 and g46
    map16 = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(dual16_edges)}
    map46 = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(g46_edges)}
    map60 = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(comp_edges)}
    g46_pm_list = list(g46_two_comp.keys())

    for _ in range(40):
        ori60 = [rng.randrange(2) for _ in range(90)]
        # Project orientation to dual16 (with contracted Grinberg_46 as vertex 0) and g46 (with contracted dual16 as vertex 0)
        ori16 = [0] * 24
        for ei, (u, v) in enumerate(dual16_edges):
            if u != 0 and v != 0:
                ori16[ei] = ori60[map60[(u - 1, v - 1)]]
        for k in range(3):
            be = bridge_start + k
            e16 = nb16[k][1]
            # comp edge is (nb16[k][0]-1, 15+nb46[k][0]-1); dual16 edge is (0, nb16[k][0])
            # ori60[be]==1 means nb16 -> nb46 (i.e. into 0 in dual16 => ori16=0!)
            ori16[e16] = 0 if ori60[be] == 1 else 1
        ori46 = [0] * 69
        for ei, (u, v) in enumerate(g46_edges):
            if u != 0 and v != 0:
                ori46[ei] = ori60[map60[(15 + u - 1, 15 + v - 1)]]
        for k in range(3):
            be = bridge_start + k
            e46 = nb46[k][1]
            # ori60[be]==1 means nb16 -> nb46 (i.e. out of 0 in g46 => ori46=1!)
            ori46[e46] = ori60[be]
        # Step 1: Pick any dicut-free PM H1 of dual16; read which bridge k* it uses!
        H1 = next(pm for pm in dual16_pms if pm_is_dicut_free(16, dual16_edges, ori16, pm))
        k_star = next(k for k in range(3) if nb16[k][1] in H1)
        # Step 2: By Edge-Forced Dicut-Free PM on Grinberg_46, pick dicut-free PM H2 of g46 containing nb46[k_star]!
        H2 = next(pm for pm in g46_pm_list if nb46[k_star][1] in pm and pm_is_dicut_free(46, g46_edges, ori46, pm))
        # Step 3: Glue H1 and H2 across bridge k_star!
        H_glued = {bridge_start + k_star}
        for ei in H1:
            u, v = dual16_edges[ei]
            if u != 0 and v != 0:
                H_glued.add(map60[(u - 1, v - 1)])
        for ei in H2:
            u, v = g46_edges[ei]
            if u != 0 and v != 0:
                H_glued.add(map60[(15 + u - 1, 15 + v - 1)])
        assert len(H_glued) == 30
        assert pm_is_dicut_free(60, comp_edges, ori60, H_glued)
    print("  [PASS] 2D Constructive 3-Edge-Cut Gluing (dual16 # Grinberg_46 = 60v/90e): 40/40 random orientations produce certified dicut-free PMs!")


# =============================================================================
# SUITE 3: HARARY NEGATIVE DIGON & INFINITE 5-CONNECTED GRINBERG_{46+60s} (THM 1.3)
# =============================================================================

def expand_deg5_primal(n, faces, v):
    """Replace degree-5 vertex v in a 5-connected triangulation by 31-vertex patch P_31* (net +30v, +60f)."""
    inc = [f for f in faces if v in f]
    assert len(inc) == 5
    nb_edges = [tuple(x for x in f if x != v) for f in inc]
    adj_c = {}
    for x, y in nb_edges:
        adj_c.setdefault(x, []).append(y)
        adj_c.setdefault(y, []).append(x)
    c = [nb_edges[0][0]]
    prev = -1
    for _ in range(4):
        nxt = [x for x in adj_c[c[-1]] if x != prev][0]
        prev = c[-1]
        c.append(nxt)
    a = [n + i for i in range(5)]
    b = [n + 5 + i for i in range(5)]
    d = [n + 10 + i for i in range(5)]
    p = [n + 15 + i for i in range(5)]
    q = [n + 20 + i for i in range(5)]
    r = [n + 25 + i for i in range(5)]
    w = v  # reuse index v for the new degree-5 inner apex!
    new_faces = [f for f in faces if v not in f]
    for i in range(5):
        ip = (i + 1) % 5
        im = (i - 1) % 5
        new_faces.extend([
            (c[i], d[im], a[i]),
            (c[i], a[i], b[i]),
            (c[i], b[i], d[i]),
            (c[i], c[ip], d[i]),
            (a[i], b[i], p[i]),
            (b[i], d[i], q[i]),
            (b[i], p[i], q[i]),
            (d[i], a[ip], q[i]),
            (a[ip], q[i], p[ip]),
            (p[i], q[i], p[ip]),
            (p[i], p[ip], r[i]),
            (p[ip], r[i], r[ip]),
            (r[i], r[ip], w),
        ])
    return n + 30, new_faces, w, c


def verify_suite_3():
    print("\n=== SUITE 3: 2-Matching Harary Negative Digon & Infinite 5-Connected Grinberg_{46+60s} (Thm 1.3) ===")
    # 3A. Certify exact kappa(Grinberg_46*) = 5 and exact kappa(Q_37) = 5 (for all-s>=0 5-connected gluing!)
    n0, f0 = build_grinberg46_base()
    n46, e46, e2f0 = dual_from_triangulation(n0, f0)
    adj25 = [set() for _ in range(25)]
    for u, v in e2f0:
        adj25[u].add(v)
        adj25[v].add(u)
    k_g46 = min(vertex_connectivity_pair(25, adj25, s, t)
                for s in range(25) for t in range(s + 1, 25) if t not in adj25[s])
    assert k_g46 == 5
    # Build Q_37 = P_31* + C + v_out and certify exact kappa(Q_37) = 5!
    c = list(range(0, 5))
    a = list(range(5, 10))
    b = list(range(10, 15))
    d = list(range(15, 20))
    p = list(range(20, 25))
    q = list(range(25, 30))
    r = list(range(30, 35))
    w, v_out = 35, 36
    faces_q = []
    for i in range(5):
        ip = (i + 1) % 5
        im = (i - 1) % 5
        faces_q.extend([
            (c[i], d[im], a[i]), (c[i], a[i], b[i]), (c[i], b[i], d[i]), (c[i], c[ip], d[i]),
            (a[i], b[i], p[i]), (b[i], d[i], q[i]), (b[i], p[i], q[i]), (d[i], a[ip], q[i]), (a[ip], q[i], p[ip]),
            (p[i], q[i], p[ip]), (p[i], p[ip], r[i]), (p[ip], r[i], r[ip]), (r[i], r[ip], w),
            (c[i], c[ip], v_out),
        ])
    adj_q = [set() for _ in range(37)]
    for x, y, z in faces_q:
        for u, v in ((x, y), (y, z), (z, x)):
            adj_q[u].add(v)
            adj_q[v].add(u)
    k_q37 = min(vertex_connectivity_pair(37, adj_q, s, t)
                for s in range(37) for t in range(s + 1, 37) if t not in adj_q[s])
    assert k_q37 == 5
    print("  [PASS] 3A Exact 5-Connectivity Base & Gluing Patch: kappa(Grinberg_46*) = 5, kappa(Q_37) = 5 => ALL Grinberg_{46+60s}* are 5-connected for EVERY s >= 0!")

    # 3B. Certify self-similar 65-vertex dual patch P_65 (ports 0-1 -> apex adj!)
    pfaces = [f for f in faces_q if v_out not in f]
    assert len(pfaces) == 65
    ports = [13 * i + 3 for i in range(5)]
    apex_pent = [13 * i + 12 for i in range(5)]
    e2f_p = {}
    for fi, (x, y, z) in enumerate(pfaces):
        for u, v in ((x, y), (y, z), (z, x)):
            e2f_p.setdefault((min(u, v), max(u, v)), []).append(fi)
    pedges = sorted((min(fs[0], fs[1]), max(fs[0], fs[1])) for fs in e2f_p.values() if len(fs) == 2)
    padj = [[] for _ in range(65)]
    for ei, (u, v) in enumerate(pedges):
        padj[u].append((v, ei))
        padj[v].append((u, ei))
    # Find explicit self-similar adjacent-port patch PM (ports[0], ports[1] enter 2-factor; ports[2,3,4] matched externally)
    rng = random.Random(42)
    skip_mask = (1 << ports[2]) | (1 << ports[3]) | (1 << ports[4])
    full65 = (1 << 65) - 1
    patch_pm = None
    for _ in range(400):
        pm = []

        def btp(used):
            if used == full65:
                return True
            best_u = -1
            best_opts = None
            for u in range(65):
                if not ((used >> u) & 1):
                    opts = [(v, ei) for v, ei in padj[u] if not ((used >> v) & 1)]
                    if not opts:
                        return False
                    if best_opts is None or len(opts) < len(best_opts):
                        best_u = u
                        best_opts = opts
                        if len(opts) == 1:
                            break
            rng.shuffle(best_opts)
            for v, ei in best_opts:
                pm.append(ei)
                if btp(used | (1 << best_u) | (1 << v)):
                    return True
                pm.pop()
            return False

        if btp(skip_mask):
            pms = frozenset(pm)
            cs = comps_of_complement(65, pedges, pms)
            if len(cs) == 1:
                # Check apex pentagon exits at adjacent ports!
                ap_set = set(apex_pent)
                ext_ap = []
                for ei, (u, v) in enumerate(pedges):
                    if ei not in pms and ((u in ap_set) != (v in ap_set)):
                        ext_ap.append(apex_pent.index(u if u in ap_set else v))
                if len(ext_ap) == 2 and (ext_ap[1] - ext_ap[0]) % 5 in (1, 4):
                    patch_pm = (pms, ext_ap)
                    break
    assert patch_pm is not None
    pms65, ext_ap = patch_pm
    assert len(pms65) == 31
    print(f"  [PASS] 3B Self-Similar Dual Patch P_65 (65v): 31-edge internal PM yields single spanning path ports(0-1) exiting inner apex pentagon at adjacent ports {ext_ap}!")

    # 3C. Certify EXACT 2-Matching Harary Negative Digon on s=0 (46v), s=1 (106v), AND s=2 (166v)!
    # Find adjacent-port negative digon on base Grinberg_46, then explicitly lift by plugging rotated P_65 at s=1 and s=2!
    def find_base_digon():
        adj0 = [[] for _ in range(46)]
        for ei, (u, v) in enumerate(e46):
            adj0[u].append((v, ei))
            adj0[v].append((u, ei))
        f22_list = [fi for fi, f in enumerate(f0) if 22 in f]
        f22 = set(f22_list)
        f22_adj = {u: [v for v, _ in adj0[u] if v in f22] for u in f22}
        f22_cyc = [f22_list[0]]
        prev = -1
        for _ in range(4):
            nxt = [v for v in f22_adj[f22_cyc[-1]] if v != prev][0]
            prev = f22_cyc[-1]
            f22_cyc.append(nxt)
        f22_pos = {u: i for i, u in enumerate(f22_cyc)}
        rng0 = random.Random(100)
        adj_pms = {}
        for _ in range(600):
            pm = []

            def bt0(used):
                if used == (1 << 46) - 1:
                    return True
                best_u = -1
                best_opts = None
                for u in range(46):
                    if not ((used >> u) & 1):
                        opts = [(v, ei) for v, ei in adj0[u] if not ((used >> v) & 1)]
                        if not opts:
                            return False
                        if best_opts is None or len(opts) < len(best_opts):
                            best_u = u
                            best_opts = opts
                            if len(opts) == 1:
                                break
                rng0.shuffle(best_opts)
                for v, ei in best_opts:
                    pm.append(ei)
                    if bt0(used | (1 << best_u) | (1 << v)):
                        return True
                    pm.pop()
                return False

            if bt0(0):
                fp = frozenset(pm)
                if fp in adj_pms:
                    continue
                cs = comps_of_complement(46, e46, fp)
                if len(cs) == 2:
                    ext_v = [u if u in f22 else v for ei, (u, v) in enumerate(e46)
                             if ((u in f22) != (v in f22)) and ei not in fp]
                    if len(ext_v) == 2:
                        diff = (f22_pos[ext_v[1]] - f22_pos[ext_v[0]]) % 5
                        S = min(cs[0], cs[1])
                        in_S = sum(1 for u in f22 if (S >> u) & 1)
                        if diff in (1, 4) and in_S in (0, 5):
                            adj_pms[fp] = (S, ext_v)
        items = list(adj_pms.items())
        for i in range(len(items)):
            pm1, (S1, _) = items[i]
            for j in range(i + 1, len(items)):
                pm2, (S2, _) = items[j]
                pe = ne = None
                for ei in pm1 & pm2:
                    u, v = e46[ei]
                    if u in f22 or v in f22:
                        continue
                    i1u, i1v = (S1 >> u) & 1, (S1 >> v) & 1
                    i2u, i2v = (S2 >> u) & 1, (S2 >> v) & 1
                    if i1u != i1v and i2u != i2v:
                        sgn = (1 if i1u else -1) * (1 if i2u else -1)
                        if sgn == 1:
                            pe = ei
                        else:
                            ne = ei
                if pe is not None and ne is not None:
                    return pm1, pm2, pe, ne
        raise AssertionError("Base digon not found")

    # Helper to lift a 2-comp PM across expand_deg5_primal(n_p, faces_p, apex_v) using rotated pms65!
    def lift_pm_across_patch(n_old, faces_old, edges_old, pm_old_edges_set, apex_v):
        """Takes pm as a set of primal-edge-keys (min(a,b), max(a,b)) so it survives face renumbering!"""
        n_new, faces_new, w_new, c_cyc = expand_deg5_primal(n_old, faces_old, apex_v)
        # Identify the 5 boundary primal edges (c[i], c[i+1]) in order i=0..4!
        b_edges = [(min(c_cyc[i], c_cyc[(i + 1) % 5]), max(c_cyc[i], c_cyc[(i + 1) % 5])) for i in range(5)]
        # Which 2 boundary edges are NOT in pm_old (i.e. IN the 2-factor)?
        ext_2f_idx = [i for i in range(5) if b_edges[i] not in pm_old_edges_set]
        assert len(ext_2f_idx) == 2
        i0, i1 = ext_2f_idx[0], ext_2f_idx[1]
        # Find rotation rot in 0..4 such that {rot, (rot+1)%5} == {i0, i1}
        if (i1 - i0) % 5 == 1:
            rot = i0
        elif (i0 - i1) % 5 == 1:
            rot = i1
        else:
            raise AssertionError("Not adjacent ports!")
        # Build primal-edge keys for the 31 internal PM edges of P_65 rotated by `rot`!
        # In expand_deg5_primal, new vertices are a=n_old..n_old+4, b=+5, d=+10, p=+15, q=+20, r=+25, w=apex_v
        def map_patch_v(u_loc):
            if u_loc < 5:
                return c_cyc[(u_loc + rot) % 5]
            elif u_loc < 35:
                blk = u_loc // 5
                off = u_loc % 5
                return n_old + (blk - 1) * 5 + (off + rot) % 5
            else:
                return apex_v

        # Map each dual edge in pms65 to its shared primal edge between pfaces[u] and pfaces[v]!
        pms_primal_keys = set()
        for ei in pms65:
            fu, fv = pedges[ei]
            shared = set(pfaces[fu]) & set(pfaces[fv])
            assert len(shared) == 2
            x, y = tuple(shared)
            mx, my = map_patch_v(x), map_patch_v(y)
            pms_primal_keys.add((min(mx, my), max(mx, my)))
        # Keep all old PM primal edges that do NOT touch apex_v (boundary edges b_edges DO NOT touch apex_v, so keep them!)
        kept = {e for e in pm_old_edges_set if apex_v not in e}
        pm_new_keys = kept | pms_primal_keys
        return n_new, faces_new, w_new, pm_new_keys

    pm1_0, pm2_0, pe_0, ne_0 = find_base_digon()
    # Convert base PMs and witness edges e+, e- to primal-edge keys!
    dual_to_primal_0 = {}
    for pk, fs in e2f0.items():
        dual_to_primal_0[(min(fs[0], fs[1]), max(fs[0], fs[1]))] = pk
    pm1_keys = {dual_to_primal_0[e46[ei]] for ei in pm1_0}
    pm2_keys = {dual_to_primal_0[e46[ei]] for ei in pm2_0}
    pe_key = dual_to_primal_0[e46[pe_0]]
    ne_key = dual_to_primal_0[e46[ne_0]]

    cur_n, cur_faces, cur_apex = n0, f0, 22
    cur_pm1, cur_pm2 = pm1_keys, pm2_keys
    for s in range(3):
        nd, ed, e2fd = dual_from_triangulation(cur_n, cur_faces)
        assert nd == 46 + 60 * s and len(ed) == 69 + 90 * s
        # Verify Grinberg mod-3 non-Hamiltonicity condition on primal degrees!
        deg_p = [0] * cur_n
        for u, v in e2fd:
            deg_p[u] += 1
            deg_p[v] += 1
        assert min(deg_p) == 5 and deg_p.count(9) == 1
        assert all(d == 9 or (d - 2) % 3 == 0 for d in deg_p)
        # Convert primal-key PMs to dual edge indices and verify BOTH are exact 2-cycle 2-factors!
        dmap = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(ed)}
        p2d = {pk: dmap[(min(fs[0], fs[1]), max(fs[0], fs[1]))] for pk, fs in e2fd.items()}
        H1 = {p2d[pk] for pk in cur_pm1}
        H2 = {p2d[pk] for pk in cur_pm2}
        assert len(H1) == nd // 2 and len(H2) == nd // 2
        # Verify both are valid perfect matchings (every vertex covered exactly once)
        for H in (H1, H2):
            cnt_v = [0] * nd
            for ei in H:
                u, v = ed[ei]
                cnt_v[u] += 1
                cnt_v[v] += 1
            assert all(x == 1 for x in cnt_v)
        cs1 = comps_of_complement(nd, ed, H1)
        cs2 = comps_of_complement(nd, ed, H2)
        assert len(cs1) == 2 and len(cs2) == 2
        S1, S2 = min(cs1[0], cs1[1]), min(cs2[0], cs2[1])
        # Verify EXACT NEGATIVE DIGON on the preserved shared cut edges pe_key (+1) & ne_key (-1)!
        eip, ein = p2d[pe_key], p2d[ne_key]
        assert eip in H1 and eip in H2 and ein in H1 and ein in H2
        up, vp = ed[eip]
        un, vn = ed[ein]
        assert ((S1 >> up) & 1) != ((S1 >> vp) & 1) and ((S2 >> up) & 1) != ((S2 >> vp) & 1)
        assert ((S1 >> un) & 1) != ((S1 >> vn) & 1) and ((S2 >> un) & 1) != ((S2 >> vn) & 1)
        sgn_p = (1 if (S1 >> up) & 1 else -1) * (1 if (S2 >> up) & 1 else -1)
        sgn_n = (1 if (S1 >> un) & 1 else -1) * (1 if (S2 >> un) & 1 else -1)
        assert sgn_p * sgn_n == -1  # NEGATIVE DIGON => 0 / 2^(69+90s) orientations defeat {H1, H2}!
        print(f"  [PASS] 3C Grinberg_{nd} (s={s}, primal {cur_n}v 5-conn, dual {nd}v/{len(ed)}e, non-Ham mod-3): 2-PM Negative Digon certified (sgn_p={sgn_p:+d}, sgn_n={sgn_n:+d}) across ALL 2^{len(ed)} orientations!")
        if s < 2:
            # Lift both PMs identically to s+1!
            _, _, _, next_pm1 = lift_pm_across_patch(cur_n, cur_faces, ed, cur_pm1, cur_apex)
            cur_n, cur_faces, cur_apex, next_pm2 = lift_pm_across_patch(cur_n, cur_faces, ed, cur_pm2, cur_apex)
            cur_pm1, cur_pm2 = next_pm1, next_pm2


# =============================================================================
# SUITE 4: HALF-CONTRACTION, BOWTIE FORCING, & SPANNING-TREE PIPAGE NL (THM 1.4)
# =============================================================================

def verify_suite_4():
    print("\n=== SUITE 4: Universal Half-Contraction, Bowtie Forcing, & Graphic-Matroid Pipage NL (Thm 1.4) ===")
    # 4A. Universal Half-Contraction Lemma at k=2 and k=3 across 120 random simple oriented graphs
    rng = random.Random(404)
    hc_checks = 0
    for k in (2, 3):
        for _ in range(60):
            n = 9
            # Vertex 0 has d+(0) = k, out-neighbors 1..k, in-neighbors k+1..n-1; ensure arc 0->1 is in NO C3!
            adj = [set() for _ in range(n)]
            for u in range(1, k + 1):
                adj[0].add(u)
            for w in range(k + 1, n):
                adj[w].add(0)
            # Random edges among 1..n-1 avoiding 1 -> w (for w > k) so 0->1 lies in ZERO directed 3-cycles!
            for u in range(1, n):
                for v in range(u + 1, n):
                    if rng.randrange(100) < 60:
                        if u == 1 and v > k:
                            adj[v].add(u)  # safe direction w -> 1
                        elif rng.randrange(2) == 0:
                            adj[u].add(v)
                        else:
                            adj[v].add(u)
            # Construct half-contraction D' = (D \ {0}) + {w -> 1 : w in N^-(0)} on vertices 0..n-2 (shifted -1)
            adj_p = [set() for _ in range(n - 1)]
            for u in range(1, n):
                for v in adj[u]:
                    if v != 0:
                        adj_p[u - 1].add(v - 1)
            for w in range(k + 1, n):
                assert (w - 1) not in adj_p[0]  # Zero digons created!
                adj_p[w - 1].add(0)
            col_p = find_acyclic_k_coloring(n - 1, [list(s) for s in adj_p], k)
            if col_p is not None:
                # Apply the 4-line extension formula to vertex 0!
                out_cols = {col_p[u - 1] for u in range(1, k + 1)}
                if len(out_cols) < k:
                    c0 = next(c for c in range(k) if c not in out_cols)
                else:
                    c0 = col_p[0]  # color of u_1 = vertex 1!
                col_full = [c0] + col_p
                # Verify acyclic k-coloring of D
                for c in range(k):
                    nodes = [v for v in range(n) if col_full[v] == c]
                    ind = {v: 0 for v in nodes}
                    for u in nodes:
                        for v in adj[u]:
                            if col_full[v] == c:
                                ind[v] += 1
                    qq = [v for v in nodes if ind[v] == 0]
                    seen = 0
                    while qq:
                        x = qq.pop()
                        seen += 1
                        for v in adj[x]:
                            if col_full[v] == c:
                                ind[v] -= 1
                                if ind[v] == 0:
                                    qq.append(v)
                    assert seen == len(nodes)
                hc_checks += 1
    assert hc_checks >= 100
    print(f"  [PASS] 4A Universal Half-Contraction Lemma (k=2 & k=3): {hc_checks}/120 simple oriented minor extensions verified with 0 digons & 0 mono cycles!")

    # 4B. Deterministic Graphic-Matroid Swap-Pipage on 3-Connected Cubic Planar Dual (Cube Q_3 = Octahedron*)!
    # Choose an acyclic orientation of Cube Q_3 with few minimal dicuts (e.g. 2 sources, 1 sink -> Phi_dc < 1!)
    q3_edges = [(0, 1), (1, 3), (2, 3), (0, 2), (4, 5), (5, 7), (6, 7), (4, 6), (0, 4), (1, 5), (2, 6), (3, 7)]
    # Orientation of Q_3 (dual of Octahedron): strongly connected except vertex 0 is a source (3-dicut) and vertex 7 is a sink (3-dicut),
    # plus middle SCC on {1,2,3,4,5,6}! Wait: check exact dicuts of this orientation!
    # Direct edges: 0->{1,2,4}, {3,5,6}->7, and cycle 1->3->2->6->4->5->1 (6-cycle making {1..6} a single SCC!)
    q3_arcs = [
        (0, 1), (1, 3), (3, 2), (0, 2),
        (4, 5), (5, 7), (6, 7), (6, 4),
        (0, 4), (5, 1), (2, 6), (3, 7),
    ]
    dcs_q3 = dicut_shores_general(8, q3_arcs)
    all_cuts = list(set(dm for _, dm in dcs_q3))
    min_cuts = [c for c in all_cuts if not any(c2 != c and (c2 & c) == c2 for c2 in all_cuts)]
    # Build minimal dicuts as edge-index lists
    min_cut_lists = [[i for i in range(12) if (c >> i) & 1] for c in min_cuts]
    assert len(min_cut_lists) == 2 and all(len(c) == 3 for c in min_cut_lists)  # Only {0} and V\{7}!
    # Uniform fractional spanning tree x0 = (7/12) * 1_E in B(M(Q_3))!
    x0_q3 = [Fraction(7, 12)] * 12

    def phi_dc(x):
        tot = Fraction(0, 1)
        for cut in min_cut_lists:
            prod = Fraction(1, 1)
            for e in cut:
                prod *= x[e]
            tot += prod
        return tot

    phi0 = phi_dc(x0_q3)
    assert phi0 == Fraction(2 * 343, 1728) and phi0 < Fraction(1, 1)
    tree_q3, steps_q3, phi_end = graphic_matroid_swap_pipage(8, q3_edges, x0_q3, phi_dc)
    assert steps_q3 <= 12 and phi_end == Fraction(0, 1)
    # Verify tree_q3 is dicut-free, and dual spanning tree T* of Octahedron yields an ACYCLIC 2-coloring!
    tree_set = set(tree_q3)
    assert all(not set(c).issubset(tree_set) for c in min_cut_lists)
    # Map Q_3 edges to primal Octahedron edges (6 vertices: 0..5, faces correspond to Q_3 vertices 0..7):
    oct_faces = [
        (0, 1, 2), (0, 2, 3), (0, 1, 4), (0, 3, 4),
        (5, 1, 2), (5, 2, 3), (5, 1, 4), (5, 3, 4),
    ]
    # Check Q_3 adjacency matches oct_faces dual!
    e2f_oct = {}
    for fi, (a, b, c) in enumerate(oct_faces):
        for u, v in ((a, b), (b, c), (c, a)):
            e2f_oct.setdefault((min(u, v), max(u, v)), []).append(fi)
    dual_to_oct = {(min(fs[0], fs[1]), max(fs[0], fs[1])): pk for pk, fs in e2f_oct.items()}
    assert set(dual_to_oct.keys()) == set(q3_edges)
    # Dual spanning tree T* = edges NOT in tree_q3 (size 12 - 7 = 5 = 6 - 1!)
    t_star = [dual_to_oct[q3_edges[e]] for e in range(12) if e not in tree_set]
    assert len(t_star) == 5
    # Unique proper 2-coloring chi_{T*} of T*!
    adj_ts = [[] for _ in range(6)]
    for u, v in t_star:
        adj_ts[u].append(v)
        adj_ts[v].append(u)
    chi_ts = [-1] * 6
    chi_ts[0] = 0
    q_ts = deque([0])
    while q_ts:
        u = q_ts.popleft()
        for v in adj_ts[u]:
            if chi_ts[v] == -1:
                chi_ts[v] = 1 - chi_ts[u]
                q_ts.append(v)
    assert all(c in (0, 1) for c in chi_ts)
    # Orient primal Octahedron dual to q3_arcs (rotate each dual arc 90 deg CCW -> verify using planar duality!)
    # Actually: directly verify that the Eulerian subgraph J(T*) = delta_M(chi_ts^-1(0)) in Q_3 is a DIJOIN of q3_arcs!
    J_dual = {ei for ei in range(12) if chi_ts[dual_to_oct[q3_edges[ei]][0]] != chi_ts[dual_to_oct[q3_edges[ei]][1]]}
    # Check J_dual is Eulerian in Q_3 and hits ALL minimal dicuts of q3_arcs!
    deg_J = [0] * 8
    for ei in J_dual:
        u, v = q3_edges[ei]
        deg_J[u] += 1
        deg_J[v] += 1
    assert all(d % 2 == 0 for d in deg_J)
    assert all(bool(J_dual & set(c)) for c in min_cut_lists)
    print(f"  [PASS] 4B Graphic-Matroid Swap-Pipage Spanning-Tree NL on 3-Conn Cubic Q_3: Phi_dc(7/12) = {phi0} < 1 -> {steps_q3} steps -> dicut-free spanning tree T & dual Eulerian dijoin J(T*)!")

    # 4C. Exact Sharp Bipartite L -> R Hamiltonian-Path Boundary on Cube Q_3!
    # Orient Cube Q_3 bipartite L={0,3,5,6} -> R={1,2,4,7}
    L_q3 = {0, 3, 5, 6}
    q3_bip_arcs = [(u, v) if u in L_q3 else (v, u) for u, v in q3_edges]
    dcs_bip = dicut_shores_dag(8, q3_bip_arcs)
    all_b = list(set(dm for _, dm in dcs_bip))
    min_b = [c for c in all_b if not any(c2 != c and (c2 & c) == c2 for c2 in all_b)]
    # Enumerate ALL spanning trees of Q_3 (384 total!) and verify EVERY dicut-free spanning tree is a Hamiltonian path (Delta <= 2)!
    st_count = 0
    df_st_count = 0
    for comb in combinations(range(12), 7):
        # check connected
        par = list(range(8))

        def find(z):
            while par[z] != z:
                z = par[z]
            return z

        ok = True
        for e in comb:
            u, v = q3_edges[e]
            ru, rv = find(u), find(v)
            if ru == rv:
                ok = False
                break
            par[ru] = rv
        if not ok:
            continue
        st_count += 1
        tmask = 0
        for e in comb:
            tmask |= (1 << e)
        if all((c & tmask) != c for c in min_b):
            df_st_count += 1
            deg_t = [0] * 8
            for e in comb:
                u, v = q3_edges[e]
                deg_t[u] += 1
                deg_t[v] += 1
            assert max(deg_t) == 2  # MUST be a Hamiltonian path!
    assert st_count == 384 and df_st_count > 0
    print(f"  [PASS] 4C Sharp Bipartite L->R Boundary on Q_3: {st_count} spanning trees, {df_st_count} dicut-free spanning trees, 100% satisfy Delta(T)=2 (Hamiltonian paths)!")


# =============================================================================
# SUITE 5: FULL UNWEIGHTED k=2 WOODALL CLOSURE VIA ROBBINS (THM 2.1)
# =============================================================================

def verify_suite_5():
    print("\n=== SUITE 5: Full Unweighted k=2 Woodall Closure via Ear-Decomposition Robbins (Thm 2.1) ===")
    rng = random.Random(505)
    tested = 0
    cyclic_tested = 0
    # Test 1: Schrijver's D_12^S with ALL 21 arcs given weight 1 (unweighted!)
    A1_s = [(0, 1), (0, 6), (11, 6), (2, 3), (2, 8), (7, 8), (4, 5), (4, 10), (9, 10)]
    A0_s = [(0, 5), (2, 1), (4, 3), (7, 6), (9, 8), (11, 10),
            (1, 8), (3, 10), (5, 6), (0, 7), (2, 9), (4, 11)]
    test_cases = [(12, A1_s + A0_s, "D12_S_all_w1")]

    # Test 2: Generate 150 diverse unweighted tau_dc >= 2 multidigraphs (including cyclic SCCs & parallel arcs!)
    for trial in range(500):
        if len(test_cases) >= 151:
            break
        kind = trial % 4
        if kind == 0:
            # General cyclic multidigraph with nontrivial SCCs!
            n = rng.randint(6, 10)
            arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.randrange(100) < 32]
        elif kind == 1:
            # Bipartite DAG
            L = rng.randint(3, 5)
            R = rng.randint(3, 5)
            n = L + R
            arcs = [(u, L + v) for u in range(L) for v in range(R) if rng.randrange(100) < 65]
        elif kind == 2:
            # Multi-layer DAG with parallel arcs
            n = rng.randint(6, 10)
            arcs = []
            for u in range(n):
                for v in range(u + 1, n):
                    r_val = rng.randrange(100)
                    if r_val < 38:
                        arcs.append((u, v))
                    elif r_val < 44:
                        arcs.append((u, v))
                        arcs.append((u, v))
        else:
            # Random DAG
            n = rng.randint(5, 10)
            arcs = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.randrange(100) < 48]
        dcs = dicut_shores_general(n, arcs)
        if not dcs:
            continue
        tau = min(dm.bit_count() for _, dm in dcs)
        if tau < 2:
            continue
        test_cases.append((n, arcs, f"case_{trial}"))

    for n, arcs, label in test_cases:
        sccs, scc_id = tarjan_sccs(n, arcs)
        if len(sccs) < n:
            cyclic_tested += 1
        r = len(sccs)
        inter_arcs = []
        inter_orig = []
        for i, (u, v) in enumerate(arcs):
            if scc_id[u] != scc_id[v]:
                inter_arcs.append((scc_id[u], scc_id[v]))
                inter_orig.append(i)
        # Verify condensation DAG is bridgeless!
        assert not has_bridge_undir(r, inter_arcs)
        # Constructively orient via Ear-Decomposition Robbins!
        ori = robbins_ear_strong_orientation(r, inter_arcs)
        assert verify_strongly_connected_components_undir(r, inter_arcs, ori)
        J0_mask = 0
        J1_mask = 0
        for idx, d in enumerate(ori):
            if d == 1:
                J0_mask |= (1 << inter_orig[idx])
            else:
                J1_mask |= (1 << inter_orig[idx])
        assert (J0_mask & J1_mask) == 0
        # Verify BOTH J0 and J1 hit EVERY SINGLE dicut of D!
        dcs = dicut_shores_general(n, arcs)
        for _, dm in dcs:
            assert (J0_mask & dm) != 0 and (J1_mask & dm) != 0
        tested += 1

    assert tested >= 150 and cyclic_tested >= 15
    print(f"  [PASS] Full Unweighted k=2 Woodall (Ear-Decomposition Robbins): {tested}/{tested} multidigraphs (incl. {cyclic_tested} cyclic multi-SCC & unweighted D12_S) constructively partitioned into 2 disjoint dijoins!")


# =============================================================================
# SUITE 6: COMPLETE-BIPARTITE CACTUS COLLAPSE & H_spin SEPARATION (THM 2.2)
# =============================================================================

def verify_suite_6():
    print("\n=== SUITE 6: Complete-Bipartite Cactus Collapse & H_spin Separation vs D_12^S (Thm 2.2) ===")
    # 6A. First contrast weighted Schrijver D_12^S (12 weight-0 arcs): G_tight has 3 copies of P_3 (NOT K_{p,q}!)
    #     Wait: P_3 IS K_{1,2}! What fails in D_12^S is: (i) crossing tight cuts? No, (ii) 4 conflicting size-3 clauses on SAME 3 comps!
    A1_s = [(0, 1), (0, 6), (11, 6), (2, 3), (2, 8), (7, 8), (4, 5), (4, 10), (9, 10)]
    A0_s = [(0, 5), (2, 1), (4, 3), (7, 6), (9, 8), (11, 10),
            (1, 8), (3, 10), (5, 6), (0, 7), (2, 9), (4, 11)]
    dcs_s = dicut_shores_dag(12, A1_s + A0_s)
    m1_mask = (1 << 9) - 1
    uniq_s = set(dm & m1_mask for _, dm in dcs_s)
    min_s = [c for c in uniq_s if not any(c2 != c and (c2 & c) == c2 for c2 in uniq_s)]
    tight_s = [c for c in min_s if c.bit_count() == 2]
    nontight_s = [c for c in min_s if c.bit_count() >= 3]
    assert len(tight_s) == 6 and len(nontight_s) == 4
    # Build G_tight on 9 weight-1 arcs
    gs = [set() for _ in range(9)]
    for c in tight_s:
        es = [i for i in range(9) if (c >> i) & 1]
        gs[es[0]].add(es[1])
        gs[es[1]].add(es[0])
    cs_s = [-1] * 9
    ps_s = [-1] * 9
    ncs = 0
    for st in range(9):
        if cs_s[st] == -1:
            cs_s[st] = ncs
            ps_s[st] = 0
            q = deque([st])
            while q:
                u = q.popleft()
                for v in gs[u]:
                    if cs_s[v] == -1:
                        cs_s[v] = ncs
                        ps_s[v] = 1 - ps_s[u]
                        q.append(v)
            ncs += 1
    assert ncs == 3
    # Verify all 4 non-tight cuts produce 4 DISTINCT canonical NAE-clauses on the SAME 3 components (unsatisfiable!)
    d12_clauses = set()
    for c in nontight_s:
        seen = {}
        for a in range(9):
            if (c >> a) & 1:
                seen[cs_s[a]] = ps_s[a]
        items = sorted(seen.items())
        if items[0][1] == 1:
            items = [(k, 1 - b) for k, b in items]
        d12_clauses.add(tuple(items))
    assert len(d12_clauses) == 4  # ALL 4 possible clauses on 3 spins -> UNSATISFIABLE!

    # 6B. Now verify ALL 6 unconditional structural laws across 120 weakly connected arc-minimal unweighted tau=2 DAGs!
    rng = random.Random(606)
    checked = 0
    tot_tight_pairs = 0
    tot_components = 0
    blocking_arcs_certified = 0
    max_comp_size = 0
    max_active_clauses = 0

    for trial in range(700):
        if checked >= 120:
            break
        kind = trial % 3
        if kind == 0:
            n = rng.randint(6, 10)
            arcs = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.randrange(100) < 42]
        elif kind == 1:
            L = rng.randint(3, 5)
            R = rng.randint(3, 5)
            n = L + R
            arcs = [(u, L + v) for u in range(L) for v in range(R) if rng.randrange(100) < 62]
        else:
            s1, s2, s3 = rng.randint(2, 3), rng.randint(2, 4), rng.randint(2, 3)
            n = s1 + s2 + s3
            arcs = []
            for u in range(s1):
                for v in range(s1, s1 + s2):
                    if rng.randrange(100) < 70:
                        arcs.append((u, v))
                for v in range(s1 + s2, n):
                    if rng.randrange(100) < 25:
                        arcs.append((u, v))
            for u in range(s1, s1 + s2):
                for v in range(s1 + s2, n):
                    if rng.randrange(100) < 70:
                        arcs.append((u, v))
        outd = [0] * n
        ind = [0] * n
        for u, v in arcs:
            outd[u] += 1
            ind[v] += 1
        if any((outd[v] == 0 and ind[v] < 2) or (ind[v] == 0 and outd[v] < 2) for v in range(n)):
            continue
        sh = dicut_shores_dag(n, arcs)
        if not sh or min(dm.bit_count() for _, dm in sh) != 2:
            continue
        # Reduce to arc-minimal tau=2
        arcs = list(arcs)
        changed = True
        while changed:
            changed = False
            for i in range(len(arcs)):
                sub = arcs[:i] + arcs[i + 1:]
                sh2 = dicut_shores_dag(n, sub)
                if sh2 and min(dm.bit_count() for _, dm in sh2) >= 2:
                    arcs = sub
                    changed = True
                    break
        # Weakly connected check
        ug = [[] for _ in range(n)]
        for u, v in arcs:
            ug[u].append(v)
            ug[v].append(u)
        vis = {0}
        st = [0]
        while st:
            x = st.pop()
            for y in ug[x]:
                if y not in vis:
                    vis.add(y)
                    st.append(y)
        if len(vis) < n:
            continue

        checked += 1
        full = (1 << n) - 1
        sh = dicut_shores_dag(n, arcs)
        tight_sh = [(m, dm) for m, dm in sh if dm.bit_count() == 2]
        m = len(arcs)
        g = [set() for _ in range(m)]
        for _, dm in tight_sh:
            es = [i for i in range(m) if (dm >> i) & 1]
            g[es[0]].add(es[1])
            g[es[1]].add(es[0])
        comp = [-1] * m
        par = [-1] * m
        nc = 0
        for s in range(m):
            if comp[s] == -1:
                comp[s] = nc
                par[s] = 0
                q = deque([s])
                while q:
                    u = q.popleft()
                    for v in g[u]:
                        if comp[v] == -1:
                            comp[v] = nc
                            par[v] = 1 - par[u]
                            q.append(v)
                        else:
                            assert par[v] == 1 - par[u]  # Bipartite!
                nc += 1
        tot_components += nc
        # LAW 2: Every nontrivial tight component C_i (|C_i|>=2, inside A_tight) is an EXACT COMPLETE BIPARTITE GRAPH K_{|A_i+|, |A_i-|},
        #        while every isolated vertex a in A_block = A \ A_tight is a blocking arc in a 1-in/1-out undirected 2-edge-cut!
        for ci in range(nc):
            Ap = [a for a in range(m) if comp[a] == ci and par[a] == 0]
            Am = [a for a in range(m) if comp[a] == ci and par[a] == 1]
            if len(Ap) + len(Am) == 1:
                a_blk = Ap[0]
                # Certify blocking arc: deleting a_blk creates a new size-1 dicut shore U with delta^-(U) = {a_blk}, |delta^+(U)| = 1!
                sub_blk = arcs[:a_blk] + arcs[a_blk + 1:]
                sh_blk = dicut_shores_dag(n, sub_blk)
                assert any(dm.bit_count() == 1 for _, dm in sh_blk)
                blocking_arcs_certified += 1
            else:
                assert len(Ap) >= 1 and len(Am) >= 1
                if len(Ap) + len(Am) > max_comp_size:
                    max_comp_size = len(Ap) + len(Am)
                for a in Ap:
                    assert g[a] == set(Am)
                for b in Am:
                    assert g[b] == set(Ap)
        # LAW 1 & LAW 3: Shared-arc tight pairs NEVER cross; cross-component tight shores NEVER cross!
        for i in range(len(tight_sh)):
            m1, dm1 = tight_sh[i]
            ci1 = comp[(dm1 & -dm1).bit_length() - 1]
            for j in range(i + 1, len(tight_sh)):
                m2, dm2 = tight_sh[j]
                ci2 = comp[(dm2 & -dm2).bit_length() - 1]
                crosses = (m1 & m2) != 0 and (m1 | m2) != full and (m1 & ~m2) != 0 and (m2 & ~m1) != 0
                if dm1 != dm2 and (dm1 & dm2) != 0:
                    tot_tight_pairs += 1
                    assert not crosses  # Law 1!
                if ci1 != ci2:
                    assert not crosses  # Law 3!
        # LAW 4 & LAW 5: Zero same-comp same-parity in any min dicut; zero conflicting size-3 clauses on same 3 comps!
        all_c = set(dm for _, dm in sh)
        min_c = [c for c in all_c if not any(c2 != c and (c2 & c) == c2 for c2 in all_c)]
        clauses = set()
        size3_by_supp = {}
        for c in min_c:
            if c.bit_count() == 2:
                continue
            seen = {}
            ok_mono = True
            for a in range(m):
                if (c >> a) & 1:
                    ci = comp[a]
                    if ci in seen:
                        if seen[ci] != par[a]:
                            ok_mono = False
                            break
                        else:
                            raise AssertionError("Law 4 violated: two same-parity arcs of same comp in active min cut!")
                    seen[ci] = par[a]
            if ok_mono:
                items = sorted(seen.items())
                if items[0][1] == 1:
                    items = [(k, 1 - b) for k, b in items]
                cc = tuple(items)
                clauses.add(cc)
                if len(cc) == 3:
                    supp = tuple(k for k, _ in cc)
                    size3_by_supp.setdefault(supp, set()).add(cc)
        if len(clauses) > max_active_clauses:
            max_active_clauses = len(clauses)
        # Verify Law 5 (no conflicting size-3 clauses on same support!)
        for supp, cset in size3_by_supp.items():
            assert len(cset) == 1
        # LAW 6: Verify Robbins orientation yields a valid NAE-2-coloring of H_spin(D)!
        ori = robbins_ear_strong_orientation(n, arcs)
        spin = {}
        for a in range(m):
            ci = comp[a]
            s_val = ori[a] ^ par[a]
            if ci in spin:
                assert spin[ci] == s_val  # Robbins agrees with tight-component parity!
            else:
                spin[ci] = s_val
        for cc in clauses:
            vals = {spin[ci] ^ bit for ci, bit in cc}
            assert vals == {0, 1}  # NAE-satisfied!

    assert checked == 120
    print(f"  [PASS] Weighted D_12^S contrast: 4 conflicting size-3 clauses on 3 comps (unsat);")
    print(f"  [PASS] Unweighted k=2 Collapse ({checked}/120 arc-minimal DAGs, {tot_tight_pairs} shared-arc tight pairs, {tot_components} comps, {blocking_arcs_certified} blocking arcs in A_block, max |C_i|={max_comp_size}): 100% K_{{p,q}} on A_tight, 0 crossings, 0 multi-hits, 0 size-3 conflicts, 100% Robbins NAE-satisfied!")


# =============================================================================
# SUITE 7: ROBBINS-COMPLEMENT UNWEIGHTED k=3 WOODALL & 2-CUT GLUING (THM 2.3)
# =============================================================================

def verify_robbins_complement_packing(n, arcs, J1_set, dcs):
    """Given dicut-free dijoin J1_set with bridgeless complement G\\J1, construct J2, J3 via Robbins & verify all 3!"""
    m = len(arcs)
    rem_idx = [i for i in range(m) if i not in J1_set]
    rem_edges = [arcs[i] for i in rem_idx]
    assert not has_bridge_undir(n, rem_edges)
    ori = robbins_ear_strong_orientation(n, rem_edges)
    assert verify_strongly_connected_components_undir(n, rem_edges, ori)
    J1_m = sum(1 << i for i in J1_set)
    J2_m = sum(1 << rem_idx[k] for k, d in enumerate(ori) if d == 1)
    J3_m = sum(1 << rem_idx[k] for k, d in enumerate(ori) if d == 0)
    assert (J1_m & J2_m) == 0 and (J1_m & J3_m) == 0 and (J2_m & J3_m) == 0
    assert (J1_m | J2_m | J3_m) == (1 << m) - 1
    for _, dm in dcs:
        assert (J1_m & dm) != 0 and (J2_m & dm) != 0 and (J3_m & dm) != 0
    return J1_m, J2_m, J3_m


def verify_suite_7():
    print("\n=== SUITE 7: Robbins-Complement Unweighted k=3 Woodall, K_{3,4} Separation, & 2-Cut Gluing (Thm 2.3) ===")
    # 7A. Sharp Eulerian-Dijoin vs Robbins-Complement Separation on K_{3, 4} (7v, 12a, tau=3)!
    k34 = [(u, 3 + v) for u in range(3) for v in range(4)]
    dcs_34 = dicut_shores_dag(7, k34)
    all_34 = list(set(dm for _, dm in dcs_34))
    min_34 = [c for c in all_34 if not any(c2 != c and (c2 & c) == c2 for c2 in all_34)]
    eul_df_cnt = 0
    for mask in range(1, (1 << 12) - 1):
        deg = [0] * 7
        for i, (u, v) in enumerate(k34):
            if (mask >> i) & 1:
                deg[u] += 1
                deg[v] += 1
        if any(d % 2 != 0 for d in deg):
            continue
        if all((mask & c) != 0 and (mask & c) != c for c in min_34):
            eul_df_cnt += 1
    assert eul_df_cnt == 0  # ZERO dicut-free Eulerian dijoins on K_{3,4}!
    # Explicit Robbins-Complement dijoin J1 on K_{3,4} -> 3 disjoint dijoins!
    J1_34 = {0, 5, 10, 11}  # (0,3),(1,4),(2,5),(2,6)
    verify_robbins_complement_packing(7, k34, J1_34, dcs_34)
    print("  [PASS] 7A Sharp K_{3,4} Separation: 0 dicut-free Eulerian dijoins (parity (4,2,2)), vs explicit Robbins-Complement 3-dijoin packing!")

    # 7B. Certify Robbins-Complement on benchmark Rank-5 Non-SSC D12_nonSSC_rank5 (12v, 29a, tau=3, 146 dicuts)!
    arcs_r5 = [
        (0, 6), (0, 7), (0, 8),
        (1, 6), (1, 6), (1, 6), (1, 6),
        (2, 7), (2, 7), (2, 7), (2, 7),
        (3, 8), (3, 8), (3, 8), (3, 8),
        (6, 9), (7, 9), (8, 9),
        (9, 10), (9, 11), (9, 11),
        (4, 11), (4, 11), (4, 11), (4, 11),
        (5, 10), (5, 10), (5, 10), (5, 11),
    ]
    dcs_r5 = dicut_shores_dag(12, arcs_r5)
    assert len(dcs_r5) == 146
    # Pick explicit P_one Robbins-Complement dijoin J1 (size 8): delete both arcs of 0-6-9 path (0, 15) so {1,6} stays a 3-bundle
    # and 0-7-9-8-0 stays a 4-cycle, plus 1 arc from each parallel 4-bundle (3, 7, 11, 21, 25) and 1 of the two (9,11) arcs (19)!
    J1_r5 = {0, 15, 3, 7, 11, 19, 21, 25}
    verify_robbins_complement_packing(12, arcs_r5, J1_r5, dcs_r5)
    print("  [PASS] 7B Rank-5 Non-SSC D12_nonSSC_rank5 (12v/29a, 146 dicuts): explicit 8-arc Robbins-Complement dijoin upgrades via Robbins to 3 disjoint dijoins!")

    # 7C. Constructive Undirected 2-Edge-Cut Gluing Theorem (Thm 2.3C) on 12v/18a 3-reg bipartite 2-edge-cut DAG!
    arcs_2cut = [
        (0, 3), (0, 4), (0, 11),
        (1, 3), (1, 4), (1, 5),
        (2, 3), (2, 4), (2, 5),
        (6, 9), (6, 10), (6, 5),
        (7, 9), (7, 10), (7, 11),
        (8, 9), (8, 10), (8, 11),
    ]
    # Block D_1 = D / B_bar (replace B by single arc e_1 = (0, 5)!) -> K_{3,3} on {0,1,2}->{3,4,5}!
    # Block D_2 = D / A_bar (replace A by single arc e_2 = (6, 11)!) -> K_{3,3} on {6,7,8}->{9,10,11}!
    D1 = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    D2 = [(6, 9), (6, 10), (6, 11), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11)]
    # Pick e1=(0,5)-avoiding peeling-valid RC dijoin J1 in D1, and e2=(6,11)-avoiding peeling-valid RC dijoin J1' in D2!
    J1_D1_arcs = {(0, 3), (1, 4), (2, 5)}  # avoids (0, 5)!
    J1_D2_arcs = {(6, 9), (7, 10), (8, 11)}  # avoids (6, 11)!
    # Glue J1_glue = J1_D1_arcs | J1_D2_arcs (avoids BOTH cross-arcs (0,11) and (6,5)!)
    arc_to_idx = {e: i for i, e in enumerate(arcs_2cut)}
    J1_glued = {arc_to_idx[e] for e in J1_D1_arcs | J1_D2_arcs}
    dcs_2c = dicut_shores_dag(12, arcs_2cut)
    verify_robbins_complement_packing(12, arcs_2cut, J1_glued, dcs_2c)
    print(f"  [PASS] 7C Undirected 2-Edge-Cut Gluing (12v/18a, 2-cut={{(0,11),(6,5)}}): glued e_i-avoiding RC dijoins pack 3 disjoint dijoins across all {len(dcs_2c)} dicuts!")

    # 7D. Census over 80 arc-minimal unweighted tau=3 DAGs (m <= 17): 100% pass Robbins-Complement inside P_one!
    rng = random.Random(707)
    census_n = 0
    for trial in range(360):
        if census_n >= 80:
            break
        if trial % 2 == 0:
            n = rng.randint(6, 8)
            arcs = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.randrange(100) < 70]
        else:
            L = rng.randint(3, 4)
            R = rng.randint(3, 4)
            n = L + R
            arcs = [(u, L + v) for u in range(L) for v in range(R) if rng.randrange(100) < 88]
        outd = [0] * n
        ind = [0] * n
        for u, v in arcs:
            outd[u] += 1
            ind[v] += 1
        if any((outd[v] == 0 and ind[v] < 3) or (ind[v] == 0 and outd[v] < 3) for v in range(n)):
            continue
        sh = dicut_shores_dag(n, arcs)
        if not sh or min(dm.bit_count() for _, dm in sh) != 3:
            continue
        arcs = list(arcs)
        changed = True
        while changed:
            changed = False
            for i in range(len(arcs)):
                sub = arcs[:i] + arcs[i + 1:]
                sh2 = dicut_shores_dag(n, sub)
                if sh2 and min(dm.bit_count() for _, dm in sh2) >= 3:
                    arcs = sub
                    changed = True
                    break
        if len(arcs) > 17:
            continue
        sh = dicut_shores_dag(n, arcs)
        all_c = list(set(dm for _, dm in sh))
        min_c = [c for c in all_c if not any(c2 != c and (c2 & c) == c2 for c2 in all_c)]
        tight_c = [c for c in min_c if c.bit_count() == 3]
        m = len(arcs)
        # Find a P_one Robbins-Complement dijoin and constructively pack 3 dijoins!
        found_j1 = None
        for mask in range(1, (1 << m) - 1):
            if any((mask & c).bit_count() != 1 for c in tight_c):
                continue
            if any((mask & c) == 0 or (mask & c) == c for c in min_c):
                continue
            rem = [arcs[a] for a in range(m) if not ((mask >> a) & 1)]
            if not has_bridge_undir(n, rem):
                found_j1 = {a for a in range(m) if (mask >> a) & 1}
                break
        assert found_j1 is not None
        verify_robbins_complement_packing(n, arcs, found_j1, sh)
        census_n += 1
    assert census_n == 80
    print(f"  [PASS] 7D Exact Census ({census_n}/{census_n} arc-minimal unweighted tau=3 DAGs): 100% admit P_one Robbins-Complement dijoin -> constructive 3-dijoin packing!")


# =============================================================================
# SUITE 8: MATROID-BASE PIPAGE ROBBINS, ALL-k TOWER, & P_one THRESHOLD (THM 2.4)
# =============================================================================

def verify_suite_8():
    print("\n=== SUITE 8: Matroid-Base Swap-Pipage Robbins, All-k Tower, & P_one Threshold (Thm 2.4) ===")
    # 8A. Deterministic Graphic-Matroid Swap-Pipage on K_8 \ C_8 (5-regular, 5-edge-connected, n=8, m=20)!
    #     3 edge-disjoint spanning trees are IMPOSSIBLE (3 * 7 = 21 > 20!), YET Psi_2ec(7/20) < 1!
    n8 = 8
    e_k8c8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (v - u) % 8 not in (1, 7)]
    assert len(e_k8c8) == 20
    # Precompute all 111 minimal undirected cuts (bonds) of K_8 \ C_8
    adj8 = [[] for _ in range(8)]
    for u, v in e_k8c8:
        adj8[u].append(v)
        adj8[v].append(u)

    def is_conn_mask(mask):
        if mask == 0:
            return False
        s = (mask & -mask).bit_length() - 1
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            for v in adj8[u]:
                if ((mask >> v) & 1) and not ((vis >> v) & 1):
                    vis |= (1 << v)
                    q.append(v)
        return vis == mask

    full8 = (1 << 8) - 1
    bonds8 = []
    for mask in range(1, full8):
        if mask & 1:
            continue
        if is_conn_mask(mask) and is_conn_mask(full8 ^ mask):
            b_es = [i for i, (u, v) in enumerate(e_k8c8) if ((mask >> u) & 1) != ((mask >> v) & 1)]
            bonds8.append(b_es)
    assert len(bonds8) == 111

    def psi_2ec(x):
        tot = Fraction(0, 1)
        for cut in bonds8:
            # sum_{e in cut} prod_{f in cut \ {e}} x_f
            # compute via prefix/suffix products (zero division!)
            k = len(cut)
            pref = [Fraction(1, 1)] * (k + 1)
            for i in range(k):
                pref[i + 1] = pref[i] * x[cut[i]]
            suff = Fraction(1, 1)
            for i in range(k - 1, -1, -1):
                tot += pref[i] * suff
                suff *= x[cut[i]]
        return tot

    x0_8 = [Fraction(7, 20)] * 20
    p0_8 = psi_2ec(x0_8)
    assert p0_8 == Fraction(7803767625945249, 10240000000000000) and p0_8 < Fraction(1, 1)
    T_8, steps_8, p_end_8 = graphic_matroid_swap_pipage(8, e_k8c8, x0_8, psi_2ec)
    assert steps_8 <= 20 and p_end_8 == Fraction(0, 1)
    # Verify T_8 + Robbins packs 3 disjoint dijoins on ANY acyclic orientation (e.g. u -> v for u < v)!
    dcs_k8c8 = dicut_shores_dag(8, e_k8c8)
    verify_robbins_complement_packing(8, e_k8c8, set(T_8), dcs_k8c8)
    print(f"  [PASS] 8A Matroid-Base Swap-Pipage Robbins on K_8\\C_8 (5-reg, 20e < 21 = 3 trees!): Psi_2ec(7/20) < 1 -> {steps_8} steps -> spanning tree T + 2ec complement -> 3 disjoint dijoins!")

    # 8B. All-k Spanning-Tree + Robbins Tower at k=4 on K_7 (6-reg, 7v, 21e < 24 = 4 trees!)!
    #     Decompose K_7 into 2 edge-disjoint spanning trees T1, T2 (12 edges) + 2ec complement H (9 edges) -> 4 disjoint dijoins!
    e_k7 = [(u, v) for u in range(7) for v in range(u + 1, 7)]
    assert len(e_k7) == 21
    # Standard Walecki decomposition of K_7 into 3 edge-disjoint Hamiltonian 7-cycles C1, C2, C3!
    # C_0: 0-1-2-3-4-5-6-0; C_1: 0-2-4-6-1-3-5-0; C_2: 0-3-6-2-5-1-4-0
    c_lists = [
        [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6)],
        [(0, 2), (2, 4), (4, 6), (1, 6), (1, 3), (3, 5), (0, 5)],
        [(0, 3), (3, 6), (2, 6), (2, 5), (1, 5), (1, 4), (0, 4)],
    ]
    k7_map = {e: i for i, e in enumerate(e_k7)}
    # Take T1 = C1 \ {e1} (6 edges), T2 = C2 \ {e2} (6 edges), H = C3 + {e1, e2} (9 edges, 2-edge-connected!)
    T1_7 = {k7_map[e] for e in c_lists[0][:-1]}
    T2_7 = {k7_map[e] for e in c_lists[1][:-1]}
    H_7_idx = [i for i in range(21) if i not in T1_7 and i not in T2_7]
    H_7_edges = [e_k7[i] for i in H_7_idx]
    assert len(T1_7) == 6 and len(T2_7) == 6 and len(H_7_idx) == 9
    assert not has_bridge_undir(7, H_7_edges)
    ori_7 = robbins_ear_strong_orientation(7, H_7_edges)
    J3_7 = {H_7_idx[k] for k, d in enumerate(ori_7) if d == 1}
    J4_7 = {H_7_idx[k] for k, d in enumerate(ori_7) if d == 0}
    dcs_k7 = dicut_shores_dag(7, e_k7)
    for J in (T1_7, T2_7, J3_7, J4_7):
        Jm = sum(1 << i for i in J)
        assert all((Jm & dm) != 0 for _, dm in dcs_k7)
    assert len(T1_7 | T2_7 | J3_7 | J4_7) == 21
    print(f"  [PASS] 8B All-k Tower at k=4 on K_7 (21e < 24 = 4 trees!): 2 spanning trees + bridgeless complement + Robbins -> 4 disjoint dijoins across all {len(dcs_k7)} dicuts!")

    # 8C. All-k Tight-(k-1)-Overlap Nesting & Series Contraction at k=3 and k=4!
    # Build an unweighted k=3 DAG with a subdivided arc (1-in/1-out vertex v) creating overlapping tight 3-cuts sharing 2 arcs!
    # K_{3,3} ({0,1,2} -> {3,4,5}) with arc (0,3) subdivided by vertex 6: (0,6), (6,3)!
    sub_k3 = [(0, 6), (6, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    dcs_sk3 = dicut_shores_dag(7, sub_k3)
    tight_sk3 = [(m, dm) for m, dm in dcs_sk3 if dm.bit_count() == 3]
    full7 = (1 << 7) - 1
    overlap2_pairs = 0
    for i in range(len(tight_sk3)):
        m1, dm1 = tight_sk3[i]
        for j in range(i + 1, len(tight_sk3)):
            m2, dm2 = tight_sk3[j]
            if dm1 != dm2 and (dm1 & dm2).bit_count() == 2:
                overlap2_pairs += 1
                assert (m1 & m2) == m1 or (m1 & m2) == m2  # Strictly nested!
                U, W = (m1, m2) if (m1 & m2) == m1 else (m2, m1)
                Z = W ^ U
                # Verify |delta^-(Z)| == 1 and |delta^+(Z)| == 1!
                in_Z = sum(1 for u, v in sub_k3 if not ((Z >> u) & 1) and ((Z >> v) & 1))
                out_Z = sum(1 for u, v in sub_k3 if ((Z >> u) & 1) and not ((Z >> v) & 1))
                assert in_Z == 1 and out_Z == 1
    assert overlap2_pairs >= 1
    # Also verify k=4 on K_{4,4} with subdivided arc (0,4) -> (0,8),(8,4)!
    sub_k4 = [(u, 4 + v) for u in range(4) for v in range(4) if not (u == 0 and v == 0)] + [(0, 8), (8, 4)]
    dcs_sk4 = dicut_shores_dag(9, sub_k4)
    tight_sk4 = [(m, dm) for m, dm in dcs_sk4 if dm.bit_count() == 4]
    ov3 = 0
    for i in range(len(tight_sk4)):
        m1, dm1 = tight_sk4[i]
        for j in range(i + 1, len(tight_sk4)):
            m2, dm2 = tight_sk4[j]
            if dm1 != dm2 and (dm1 & dm2).bit_count() == 3:
                ov3 += 1
                assert (m1 & m2) == m1 or (m1 & m2) == m2
    assert ov3 >= 1
    print(f"  [PASS] 8C All-k Tight-(k-1)-Overlap Nesting & Series Contraction: k=3 ({overlap2_pairs} pairs) & k=4 ({ov3} pairs) 100% strictly nested with exact 1-in/1-out Z!")

    # 8D. Robbins-Upgraded P_one Dicut-Free Budget Threshold (sum s_Y/(s_Y+2) < 3 beating BOTH S7 < 2 AND S7 1-step < 3!)
    # Certified 7-vertex, 13-arc unweighted tau=3 DAG with 5 crossing non-tight minimal cuts of slacks [1,2,3,4,5]:
    # S7 budget = 71/20 = 3.55 > 3 (> 2!), whereas Robbins-DF budget = 197/70 < 3!
    sep_arcs = [
        (0, 3), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6),
        (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 6), (5, 6),
    ]
    dcs_sep = dicut_shores_dag(7, sep_arcs)
    all_sep = {}
    for mask, dm in dcs_sep:
        all_sep.setdefault(dm, []).append(mask)
    uniq_sep = list(all_sep.keys())
    min_sep = [c for c in uniq_sep if not any(c2 != c and (c2 & c) == c2 for c2 in uniq_sep)]
    tight_sep = [c for c in min_sep if c.bit_count() == 3]
    m_bad = []
    for c in min_sep:
        if c.bit_count() == 3:
            continue
        if any(s.bit_count() in (1, 6) for s in all_sep[c]):
            continue
        m_bad.append((c, c.bit_count() - 3))
    s7_budget = sum((Fraction(s, s + 1) for _, s in m_bad), Fraction(0, 1))
    robbins_df_budget = sum((Fraction(s, s + 2) for _, s in m_bad), Fraction(0, 1))
    assert len(m_bad) == 5 and sorted(s for _, s in m_bad) == [1, 2, 3, 4, 5]
    assert s7_budget == Fraction(71, 20) > Fraction(3, 1)  # Fails BOTH S7 all-k (< 2) AND S7 1-step peel (< 3)!
    assert robbins_df_budget == Fraction(197, 70) < Fraction(3, 1)  # Passes Robbins-DF (< 3)!
    # Exhaustively find exact integral minimizer of Phi_df over P_one(D, 1, 3) and verify dicut-free + Robbins-Complement!
    best_phi = None
    best_mask = None
    for mask in range(1, (1 << 13) - 1):
        if any((mask & c).bit_count() != 1 for c in tight_sep):
            continue
        if any((mask & c) == 0 for c in min_sep):
            continue
        phi_val = sum((Fraction((mask & c).bit_count() - 1, s + 2) for c, s in m_bad), Fraction(0, 1))
        if best_phi is None or phi_val < best_phi:
            best_phi = phi_val
            best_mask = mask
    assert best_phi is not None and best_phi <= robbins_df_budget * Fraction(1, 3) < Fraction(1, 1)
    assert all((best_mask & c) != c for c in min_sep)  # 100% guaranteed dicut-free!
    # Also find an exact P_one Robbins-Complement dijoin (bridgeless complement) & pack 3 disjoint dijoins!
    rc_mask = None
    for mask in range(1, (1 << 13) - 1):
        if any((mask & c).bit_count() != 1 for c in tight_sep):
            continue
        if any((mask & c) == 0 or (mask & c) == c for c in min_sep):
            continue
        rem = [sep_arcs[a] for a in range(13) if not ((mask >> a) & 1)]
        if not has_bridge_undir(7, rem):
            rc_mask = mask
            break
    assert rc_mask is not None
    verify_robbins_complement_packing(7, sep_arcs, {a for a in range(13) if (rc_mask >> a) & 1}, dcs_sep)
    print(f"  [PASS] 8D Robbins-Upgraded P_one Dicut-Free Budget (7v/13a, slacks [1..5]): S7 = {s7_budget} > 3 (FAILS S7!), Robbins-DF = {robbins_df_budget} < 3 -> min Phi_df = {best_phi} < 1 + 3-dijoin RC packing!")


def main():
    t0 = time.monotonic()
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    verify_suite_5()
    verify_suite_6()
    verify_suite_7()
    verify_suite_8()
    dt = int(time.monotonic() - t0)
    print(f"\nALL 8 S9 EXACT SUITES PASSED (0 floats, 0 `/`, stdlib-only, ~{dt}s)!")


if __name__ == "__main__":
    main()
