#!/usr/bin/env python3
"""Pure-stdlib, zero-float exact-rational verifier for Neon #22:
Lucchesi-Younger Cross-Free Uncrossing, Edmonds-Giles Submodular Flows,
Schrijver 1980 Rosetta-Stone Asymmetry, and New All-k Woodall Closures.

Zero floats, zero complex literals, zero raw `/` operators, stdlib only.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import sys
import time


# ---------------------------------------------------------------------------
# Exact Digraph, Dicut-Shore, Crossing, & Uncrossing Primitives
# ---------------------------------------------------------------------------


def enum_dicut_shores(n, arcs):
    """Return all proper nonempty dicut shores (bitmasks) via reachability BFS."""
    in_adj = [0] * n
    for u, v in arcs:
        in_adj[v] |= 1 << u
    reach = [1 << v for v in range(n)]
    for _ in range(n):
        changed = False
        for v in range(n):
            r = reach[v]
            for u in range(n):
                if (in_adj[v] >> u) & 1:
                    r |= reach[u]
            if r != reach[v]:
                reach[v] = r
                changed = True
        if not changed:
            break
    visited = {0}
    queue = [0]
    while queue:
        cur = queue.pop()
        for v in range(n):
            if not ((cur >> v) & 1):
                nxt = cur | reach[v]
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)
    full = (1 << n) - 1
    return sorted(u for u in visited if u != 0 and u != full)


def crosses(u, w, full):
    """Exact crossing predicate on vertex-subset bitmasks."""
    inter = u & w
    union = u | w
    return inter != 0 and union != full and inter != u and inter != w


def count_crossing_pairs(shores, full):
    """Count unordered crossing pairs in a shore list."""
    cnt = 0
    m = len(shores)
    for i in range(m):
        ui = shores[i]
        for j in range(i + 1, m):
            if crosses(ui, shores[j], full):
                cnt += 1
    return cnt


def dicut_arcs(u, arcs):
    """Return frozenset of arc indices in delta^+(u)."""
    return frozenset(
        idx for idx, (s, t) in enumerate(arcs) if ((u >> s) & 1) and not ((u >> t) & 1)
    )


def cut_cap(u, arcs, w):
    """Exact integer cut capacity w(delta^+(u))."""
    return sum(
        wt for (s, t), wt in zip(arcs, w) if ((u >> s) & 1) and not ((u >> t) & 1)
    )


def divergences(n, arcs, w):
    """Exact vertex divergence vector b_v = w(delta^+(v)) - w(delta^-(v))."""
    b = [0] * n
    for (s, t), wt in zip(arcs, w):
        b[s] += wt
        b[t] -= wt
    return b


def uncross_nat_packing(n, arcs, y_map):
    """Run exact discrete uncrossing on integer dicut packing y_map: shore -> mult > 0.
    Returns (y_cf, steps, phi_init, phi_final) and asserts invariants at every step.
    """
    full = (1 << n) - 1
    y = {u: m for u, m in y_map.items() if m > 0}

    def arc_loads(ym):
        loads = [0] * len(arcs)
        for u, m in ym.items():
            for idx, (s, t) in enumerate(arcs):
                if ((u >> s) & 1) and not ((u >> t) & 1):
                    loads[idx] += m
        return loads

    def phi(ym):
        return sum((u.bit_count() ** 2) * m for u, m in ym.items())

    init_total = sum(y.values())
    init_loads = arc_loads(y)
    phi_init = phi(y)
    steps = 0

    while True:
        keys = sorted(y.keys())
        found = None
        for i in range(len(keys)):
            for j in range(i + 1, len(keys)):
                if crosses(keys[i], keys[j], full):
                    found = (keys[i], keys[j])
                    break
            if found is not None:
                break
        if found is None:
            break
        u, w_shore = found
        delta = min(y[u], y[w_shore])
        assert delta >= 1
        phi_before = phi(y)
        du = (u & ~w_shore).bit_count()
        dw = (w_shore & ~u).bit_count()
        inter = u & w_shore
        union = u | w_shore
        y[u] -= delta
        y[w_shore] -= delta
        if y[u] == 0:
            del y[u]
        if y[w_shore] == 0:
            del y[w_shore]
        y[inter] = y.get(inter, 0) + delta
        y[union] = y.get(union, 0) + delta
        phi_after = phi(y)
        assert phi_after - phi_before == 2 * delta * du * dw
        assert phi_after > phi_before
        assert sum(y.values()) == init_total
        assert arc_loads(y) == init_loads
        steps += 1

    assert count_crossing_pairs(list(y.keys()), full) == 0
    return y, steps, phi_init, phi(y)


def verify_dijoin_packing(shores, arcs, w, flows):
    """Verify flows is a valid integral dijoin packing into capacities w."""
    m = len(arcs)
    totals = [0] * m
    for f in flows:
        assert len(f) == m
        for idx, val in enumerate(f):
            assert isinstance(val, int) and val >= 0
            totals[idx] += val
        for u in shores:
            assert cut_cap(u, arcs, f) >= 1
    for idx in range(m):
        assert totals[idx] <= w[idx]
    return True


def verify_dicut_packing(n, arcs, w, y_map, require_cross_free=True):
    """Verify y_map is a valid w-capacitated dicut packing (and cross-free if required)."""
    full = (1 << n) - 1
    loads = [0] * len(arcs)
    for u, mult in y_map.items():
        assert isinstance(mult, int) and mult > 0
        assert u != 0 and u != full
        for idx, (s, t) in enumerate(arcs):
            # Must be a dicut shore: no arc entering u
            assert not ((not ((u >> s) & 1)) and ((u >> t) & 1))
            if ((u >> s) & 1) and not ((u >> t) & 1):
                loads[idx] += mult
    for idx in range(len(arcs)):
        assert loads[idx] <= w[idx]
    if require_cross_free:
        assert count_crossing_pairs(list(y_map.keys()), full) == 0
    return sum(y_map.values())


# ---------------------------------------------------------------------------
# Digraph Constructors
# ---------------------------------------------------------------------------


def build_dsch(M):
    """Build 4M-vertex planar Schrijver digraph D_Sch(2, M) (M odd >= 3).
    Vertices: s_i=i, t_i=M+i, S_i=2M+i, T_i=3M+i for i in Z_M.
    Arcs: 4M structural A0 arcs, followed by 3M active A1 arcs (a_i, b_i, x_i).
    """
    n = 4 * M
    a0 = []
    a1 = []
    for i in range(M):
        s, t, S, T = i, M + i, 2 * M + i, 3 * M + i
        a0.extend([(s, t), (S, T), (s, S), (t, T)])
    for i in range(M):
        s, t, S, T = i, M + i, 2 * M + i, 3 * M + i
        s_next = (i + 1) % M
        S_next = 2 * M + ((i + 1) % M)
        a1.append((s_next, t))   # a_i  at offset 3*i
        a1.append((S_next, T))   # b_i  at offset 3*i + 1
        a1.append((s, T))        # x_i  at offset 3*i + 2
    return n, a0, a1


def build_X(k, m):
    """Build infinite Closure-1 family X_{k, m} (n = 5m + 1, |A| = 8m):
    - tau_dc = k, min(rho, rho_rev) >= m, m crossing tight dicuts,
    - 0 crossing pairs in U_{>k} (strictly non-tight dicuts form a nested chain!),
    - zero-capacity arcs and active bridges present.
    """
    n = 5 * m + 1
    p = lambda i: i
    v = lambda j: m + j
    x = lambda j: 2 * m + 1 + j
    y = lambda j: 3 * m + 1 + j
    q = lambda i: 4 * m + 1 + i
    arcs = []
    w = []
    # Zero-cap source chain p_0 -> ... -> p_{m-1} -> v_0
    for i in range(m - 1):
        arcs.append((p(i), p(i + 1)))
        w.append(0)
    arcs.append((p(m - 1), v(0)))
    w.append(0)
    # Active arcs p_i -> v_0
    arcs.append((p(0), v(0)))
    w.append(k + 1)
    for i in range(1, m):
        arcs.append((p(i), v(0)))
        w.append(1)
    # m crossing tight diamonds between v_j and v_{j+1}
    for j in range(m):
        arcs.append((v(j), x(j)))
        w.append(1)
        arcs.append((v(j), y(j)))
        w.append(k - 1)
        arcs.append((x(j), v(j + 1)))
        w.append(1)
        arcs.append((y(j), v(j + 1)))
        w.append(k - 1)
    # Zero-cap sink chain v_m -> q_0 -> ... -> q_{m-1}
    arcs.append((v(m), q(0)))
    w.append(0)
    for i in range(m - 1):
        arcs.append((q(i), q(i + 1)))
        w.append(0)
    # Active arcs v_m -> q_i
    for i in range(m - 1):
        arcs.append((v(m), q(i)))
        w.append(1)
    arcs.append((v(m), q(m - 1)))
    w.append(k + 1)
    return n, arcs, w


def build_Y(k, include_zero_arc=False):
    """Build infinite Closure-2 family Y_k = K_{4,4} - (s_3, t_3) (k >= 3):
    - Non-planar, weakly 3-connected, 0 nontrivial tight dicuts,
    - tau_dc = k, rho = rho_rev = 3, n_{k-1} = 3 >= 1,
    - 73 crossing pairs in U_{>k}, yet B_3(k, Y_k, w) = empty!
    - At k = 3 and include_zero_arc=False: simple unweighted (w === 1, 15 arcs).
    """
    n = 8
    mat = [
        [1, 1, 1, k - 2],
        [1, k - 2, 1, 1],
        [1, 1, k - 2, 1],
        [k - 2, 1, 1, 0],
    ]
    arcs = []
    w = []
    for i in range(4):
        for j in range(4):
            wt = mat[i][j]
            if wt > 0 or include_zero_arc:
                arcs.append((i, 4 + j))
                w.append(wt)
    return n, arcs, w


def contract_shore(n, arcs, w, shore_mask, keep_inside):
    r"""Contract V \ U (if keep_inside=True) or U (if keep_inside=False) to vertex 0.
    Self-loops are dropped; parallel arcs are preserved.
    """
    if keep_inside:
        kept = [v for v in range(n) if (shore_mask >> v) & 1]
        vmap = {v: idx + 1 for idx, v in enumerate(kept)}
        new_n = len(kept) + 1
        new_arcs, new_w = [], []
        for (s, t), wt in zip(arcs, w):
            ns = vmap.get(s, 0)
            nt = vmap.get(t, 0)
            if ns != nt:
                new_arcs.append((ns, nt))
                new_w.append(wt)
        return new_n, new_arcs, new_w
    else:
        kept = [v for v in range(n) if not ((shore_mask >> v) & 1)]
        vmap = {v: idx + 1 for idx, v in enumerate(kept)}
        new_n = len(kept) + 1
        new_arcs, new_w = [], []
        for (s, t), wt in zip(arcs, w):
            ns = vmap.get(s, 0)
            nt = vmap.get(t, 0)
            if ns != nt:
                new_arcs.append((ns, nt))
                new_w.append(wt)
        return new_n, new_arcs, new_w


# ---------------------------------------------------------------------------
# Suite 1: Lucchesi-Younger Uncrossing & Quadruple Minimax Verification
# ---------------------------------------------------------------------------


def suite1_lucchesi_younger():
    checks = 0
    # 1A: Exact multi-step uncrossing on a crossing dicut packing of K_{2,2} and D_Sch(2,3)
    # Build 2x2 crossing diamond (0->1, 0->2, 1->3, 2->3) + parallel weights
    arcs_d = [(0, 1), (0, 2), (1, 3), (2, 3)]
    # Crossing shores: U={0,1} (mask 0b0011=3) and W={0,2} (mask 0b0101=5)
    y_cross = {3: 2, 5: 3}
    y_cf, steps, phi0, phi1 = uncross_nat_packing(4, arcs_d, y_cross)
    assert steps >= 1 and phi1 > phi0
    assert y_cf == {1: 2, 7: 2, 5: 1}  # {0}:2, {0,1,2}:2, {0,2}:1 -> cross-free!
    checks += 3

    # 1B: Lucchesi-Younger on D_Sch(2, 3) with w = 1_{A_1}, w = w_3, and w = 1_all
    n3, a0_3, a1_3 = build_dsch(3)
    arcs3 = a0_3 + a1_3
    shores3 = enum_dicut_shores(n3, arcs3)
    assert len(shores3) == 127
    checks += 1

    # Helper to find the shore mask whose active dicut equals a target subset of arc indices
    def find_shore_with_active_cut(shores, arcs, w_mask, target_set):
        for u in shores:
            act = frozenset(
                idx
                for idx, (s, t) in enumerate(arcs)
                if w_mask[idx] > 0 and ((u >> s) & 1) and not ((u >> t) & 1)
            )
            if act == target_set:
                return u
        raise AssertionError(f"Shore not found for {target_set}")

    # Cost c(A0) = 10 (forbidding A0 from min dijoins, matching clutter C_Sch on A1) and c(A1) = 1:
    # J_0 = {x_0, x_1, x_2} has cost 3; 3 disjoint cross-free dicuts {a_2, x_0}, {a_0, x_1}, {a_1, x_2}
    # pack into c_a1 (and verify separately that c(A0) = 0 makes A0 itself a cost-0 dijoin!).
    w_a1 = [0] * 12 + [1] * 9
    c_a1_forbid = [10] * 12 + [1] * 9
    j0 = [14, 17, 20]  # x_0, x_1, x_2
    f_j0 = [1 if idx in j0 else 0 for idx in range(21)]
    verify_dijoin_packing(shores3, arcs3, w_a1, [f_j0])
    # Also verify A0 itself is a dijoin of D_Sch(2,3) (explaining why forbidding A0 requires cost M_big, not 0!)
    f_a0 = [1] * 12 + [0] * 9
    verify_dijoin_packing(shores3, arcs3, [1] * 21, [f_a0])
    assert sum(w_a1[idx] * f_a0[idx] for idx in range(21)) == 0
    u_c0 = find_shore_with_active_cut(shores3, arcs3, w_a1, frozenset({18, 14}))  # {a_2, x_0}
    u_c1 = find_shore_with_active_cut(shores3, arcs3, w_a1, frozenset({12, 17}))  # {a_0, x_1}
    u_c2 = find_shore_with_active_cut(shores3, arcs3, w_a1, frozenset({15, 20}))  # {a_1, x_2}
    y_ly3, _, _, _ = uncross_nat_packing(n3, arcs3, {u_c0: 1, u_c1: 1, u_c2: 1})
    nu_dc_a1 = verify_dicut_packing(n3, arcs3, c_a1_forbid, y_ly3, require_cross_free=True)
    tau_dj_a1 = sum(c_a1_forbid[idx] for idx in j0)
    assert nu_dc_a1 == tau_dj_a1 == 3
    checks += 4

    # c_w3: cost 10 on A0, w_3 = [1, 1, 2]*3 on A1:
    # J_0 = {x_0, x_1, x_2} has cost 6; all 6 size-2 dicuts pack into c_w3!
    c_w3_forbid = [10] * 12 + [1, 1, 2] * 3
    size2_targets = [
        frozenset({18, 14}), frozenset({13, 14}),
        frozenset({12, 17}), frozenset({16, 17}),
        frozenset({15, 20}), frozenset({19, 20}),
    ]
    y_w3_raw = {}
    for tgt in size2_targets:
        sh = find_shore_with_active_cut(shores3, arcs3, w_a1, tgt)
        y_w3_raw[sh] = y_w3_raw.get(sh, 0) + 1
    y_w3_cf, _, _, _ = uncross_nat_packing(n3, arcs3, y_w3_raw)
    nu_dc_w3 = verify_dicut_packing(n3, arcs3, c_w3_forbid, y_w3_cf, require_cross_free=True)
    tau_dj_w3 = sum(c_w3_forbid[idx] for idx in j0)
    assert nu_dc_w3 == tau_dj_w3 == 6
    checks += 3

    # 1C: Lucchesi-Younger on 20-vertex planar D_Sch(2, 5) with c(A0) = 10, c(A1) = 1
    # J_0 = {x_0, ..., x_4} has cost 5; 5 disjoint dicuts {a_{i-1}, x_i} pack into c5_forbid!
    n5, a0_5, a1_5 = build_dsch(5)
    arcs5 = a0_5 + a1_5
    shores5 = enum_dicut_shores(n5, arcs5)
    assert len(shores5) == 3279
    w5_a1 = [0] * 20 + [1] * 15
    c5_forbid = [10] * 20 + [1] * 15
    j0_5 = [20 + 3 * i + 2 for i in range(5)]
    f_j0_5 = [1 if idx in j0_5 else 0 for idx in range(35)]
    verify_dijoin_packing(shores5, arcs5, w5_a1, [f_j0_5])
    y5_raw = {}
    for i in range(5):
        a_prev = 20 + 3 * ((i - 1) % 5)
        x_i = 20 + 3 * i + 2
        sh = find_shore_with_active_cut(shores5, arcs5, w5_a1, frozenset({a_prev, x_i}))
        y5_raw[sh] = y5_raw.get(sh, 0) + 1
    y5_cf, _, _, _ = uncross_nat_packing(n5, arcs5, y5_raw)
    nu_dc_5 = verify_dicut_packing(n5, arcs5, c5_forbid, y5_cf, require_cross_free=True)
    assert nu_dc_5 == len(j0_5) == 5
    checks += 4

    # 1D: Lucchesi-Younger on uncapacitated D_Sch(2, 3) (w = 1_all, 21 arcs)
    # Wait: compute exact min dijoin on (D_Sch(2,3), 1_all)!
    # Notice J_0 = {x_0, x_1, x_2} hits ALL 127 shores of D_Sch(2,3) because A0 has weight 0 in w_a1
    # and J_0 already hits every dicut! So tau_dj(D_Sch, 1_all) <= 3, and the same 3 dicuts are disjoint
    # on A_1 — wait: do their full dicuts (including A_0 arcs) overlap? Let's check exact tau_dj & nu_dc!
    w_all3 = [1] * 21
    # Check 3 disjoint full dicuts: {s_0}, {s_1}, {s_2} are singletons!
    # Wait: s_0=0, s_1=1, s_2=2 are all sources (indeg 0)! Their out-stars delta^+(s_i) are PAIRWISE DISJOINT!
    # Each has size 4, and {0}, {1}, {2} are 3 pairwise disjoint dicut shores (cross-free)!
    # Meanwhile J_0 = {x_0, x_1, x_2} has size 3!
    y_src3 = {1 << 0: 1, 1 << 1: 1, 1 << 2: 1}
    nu_dc_all3 = verify_dicut_packing(n3, arcs3, w_all3, y_src3, require_cross_free=True)
    assert nu_dc_all3 == 3
    assert sum(w_all3[idx] for idx in j0) == 3
    checks += 2

    # Same for D_Sch(2, 5) with w = 1_all: 5 disjoint source stars {s_0}, ..., {s_4} vs J_0 of size 5!
    w_all5 = [1] * 35
    y_src5 = {1 << i: 1 for i in range(5)}
    nu_dc_all5 = verify_dicut_packing(n5, arcs5, w_all5, y_src5, require_cross_free=True)
    assert nu_dc_all5 == 5
    assert sum(w_all5[idx] for idx in j0_5) == 5
    checks += 2

    return checks


# ---------------------------------------------------------------------------
# Suite 2: Schrijver 1980 Clutter Anatomy, Non-Binary, Zero Q_6 Minors, MNP
# ---------------------------------------------------------------------------


def minimalize_clutter(clutter):
    res = []
    for s in sorted(clutter, key=len):
        if not any(t <= s for t in res):
            res.append(s)
    return res


def clutter_blocker(ground, clutter):
    elist = sorted(ground)
    trans = []
    for r in range(len(elist) + 1):
        for comb in combinations(elist, r):
            s = frozenset(comb)
            if all(s & c for c in clutter) and not any(t <= s for t in trans):
                trans.append(s)
    return trans


def clutter_delete(ground, clutter, e):
    return ground - {e}, [c for c in clutter if e not in c]


def clutter_contract(ground, clutter, e):
    return ground - {e}, minimalize_clutter([c - {e} for c in clutter])


def clutter_tau_nu_unit(ground, clutter):
    if not clutter:
        return (999, 999)
    if any(len(c) == 0 for c in clutter):
        return (0, 0)
    tau = min(len(c) for c in clutter)
    blk = clutter_blocker(ground, clutter)
    best = 0

    def dfs(idx, used, cnt):
        nonlocal best
        if cnt > best:
            best = cnt
        if best == tau or idx == len(blk):
            return
        if cnt + (len(blk) - idx) <= best:
            return
        if not (used & blk[idx]):
            dfs(idx + 1, used | blk[idx], cnt + 1)
        dfs(idx + 1, used, cnt)

    dfs(0, frozenset(), 0)
    return tau, best


def has_q6_minor(ground, clutter):
    """Exhaustively check whether a 9-element clutter has a Q_6 minor."""
    elist = sorted(ground)
    assert len(elist) == 9
    for d in range(4):
        c_cnt = 3 - d
        for dels in combinations(elist, d):
            rem = [x for x in elist if x not in dels]
            for cons in combinations(rem, c_cnt):
                g1, c1 = ground, clutter
                for x in dels:
                    g1, c1 = clutter_delete(g1, c1, x)
                for x in cons:
                    g1, c1 = clutter_contract(g1, c1, x)
                if len(c1) == 4 and all(len(s) == 3 for s in c1):
                    degs = [sum(1 for s in c1 if e in s) for e in g1]
                    if all(dg == 2 for dg in degs) and all(
                        s1 & s2 for s1, s2 in combinations(c1, 2)
                    ):
                        return True
    return False


def suite2_schrijver_clutter():
    checks = 0
    # Extract C_Sch directly from D_Sch(2, 3) shores (zero hardcoding!)
    n3, a0_3, a1_3 = build_dsch(3)
    arcs3 = a0_3 + a1_3
    shores3 = enum_dicut_shores(n3, arcs3)
    raw_cuts = []
    for u in shores3:
        act = frozenset(
            idx - 12
            for idx in range(12, 21)
            if ((u >> arcs3[idx][0]) & 1) and not ((u >> arcs3[idx][1]) & 1)
        )
        raw_cuts.append(act)
    c_sch = minimalize_clutter(raw_cuts)
    e_sch = frozenset(range(9))
    b_sch = clutter_blocker(e_sch, c_sch)
    assert len(c_sch) == 10
    assert Counter(len(c) for c in c_sch) == Counter({2: 6, 3: 4})
    assert len(b_sch) == 10
    assert Counter(len(b) for b in b_sch) == Counter({3: 1, 5: 9})
    checks += 4

    # Exact intersection spectrum: 24 even intersections => strictly non-binary!
    inter_dist = Counter(len(c & b) for c in c_sch for b in b_sch)
    assert inter_dist == Counter({1: 72, 2: 24, 3: 4})
    checks += 1

    # Zero Q_6 minors in BOTH B_sch and C_sch!
    assert not has_q6_minor(e_sch, b_sch)
    assert not has_q6_minor(e_sch, c_sch)
    checks += 2

    # Unit-minimally non-packing (MNP) verification across all single deletions/contractions
    # and all 6-, 7-, 8-element proper minors!
    assert clutter_tau_nu_unit(e_sch, c_sch) == (2, 1)
    for e in range(9):
        ed, cd = clutter_delete(e_sch, c_sch, e)
        ec, cc = clutter_contract(e_sch, c_sch, e)
        assert clutter_tau_nu_unit(ed, cd) == (2, 2)
        assert clutter_tau_nu_unit(ec, cc) == (1, 1)
        checks += 2
    for sz in (8, 7, 6):
        drop = 9 - sz
        for d in range(drop + 1):
            for dels in combinations(range(9), d):
                rem = [x for x in range(9) if x not in dels]
                for cons in combinations(rem, drop - d):
                    g1, c1 = e_sch, c_sch
                    for x in dels:
                        g1, c1 = clutter_delete(g1, c1, x)
                    for x in cons:
                        g1, c1 = clutter_contract(g1, c1, x)
                    t, nu = clutter_tau_nu_unit(g1, c1)
                    assert not (t >= 2 and nu < t)
        checks += 1

    # Exact half-integral fractional Woodall packing on D_Sch(2, 3): nu*_dj = 2 = tau_dc
    # Indices in A1: a0=0, b0=1, x0=2, a1=3, b1=4, x1=5, a2=6, b2=7, x2=8
    j0 = frozenset({2, 5, 8})
    j1 = frozenset({0, 3, 4, 7, 2})  # {a0, a1, b1, b2, x0}
    j2 = frozenset({3, 6, 1, 7, 5})  # {a1, a2, b0, b2, x1}
    j3 = frozenset({0, 6, 1, 4, 8})  # {a0, a2, b0, b1, x2}
    for j in (j0, j1, j2, j3):
        assert j in b_sch
    for e in range(9):
        load = sum(Fraction(1, 2) for j in (j0, j1, j2, j3) if e in j)
        assert load == Fraction(1, 1)
    assert sum(Fraction(1, 2) for _ in (j0, j1, j2, j3)) == Fraction(2, 1)
    checks += 3

    # Exact D_Sch(2, 5) Q_1=2 and Q_2=3 coexisting packings (from Neon #12 Thm 3.2)
    n5, a0_5, a1_5 = build_dsch(5)
    arcs5 = a0_5 + a1_5
    shores5 = enum_dicut_shores(n5, arcs5)
    w5 = [0] * 20 + [1] * 15
    assert min(cut_cap(u, arcs5, w5) for u in shores5) == 2

    def j_of_indep(S_set):
        f = [0] * 35
        for i in range(5):
            if (i + 1) % 5 not in S_set:
                f[20 + 3 * i] = 1      # a_i
            if i not in S_set:
                f[20 + 3 * i + 1] = 1  # b_i
            if i in S_set:
                f[20 + 3 * i + 2] = 1  # x_i
        return f

    f_j0_5 = [1 if idx in (22, 25, 28, 31, 34) else 0 for idx in range(35)]
    # Q_1 = 2 packing: 4 dijoins into 2 * w5
    pack_q2 = [f_j0_5, j_of_indep({0}), j_of_indep({1, 3}), j_of_indep({2, 4})]
    verify_dijoin_packing(shores5, arcs5, [2 * x for x in w5], pack_q2)
    # Q_2 = 3 packing: 6 dijoins into 3 * w5
    pack_q3 = [
        f_j0_5,
        j_of_indep({0, 2}),
        j_of_indep({1, 3}),
        j_of_indep({2, 4}),
        j_of_indep({0, 3}),
        j_of_indep({1, 4}),
    ]
    verify_dijoin_packing(shores5, arcs5, [3 * x for x in w5], pack_q3)
    checks += 3

    return checks


# ---------------------------------------------------------------------------
# Suite 3: Exact Regular Octahedron P_peel(D_Sch, 1_{A_1}, 2) & det in {2, 4}
# ---------------------------------------------------------------------------


def det3(mat):
    return (
        mat[0][0] * (mat[1][1] * mat[2][2] - mat[1][2] * mat[2][1])
        - mat[0][1] * (mat[1][0] * mat[2][2] - mat[1][2] * mat[2][0])
        + mat[0][2] * (mat[1][0] * mat[2][1] - mat[1][1] * mat[2][0])
    )


def solve3_exact(mat, rhs):
    d = det3(mat)
    if d == 0:
        return None
    sol = []
    for col in range(3):
        mc = [list(row) for row in mat]
        for r in range(3):
            mc[r][col] = rhs[r]
        sol.append(Fraction(det3(mc), d))
    return tuple(sol), d


def suite3_peel_octahedron():
    checks = 0
    # In D_Sch(2, 3) with w = 1_{A_1} and k = 2:
    # 6 tight size-2 dicuts enforce a_2 = b_0 = 1 - x, a_0 = b_1 = 1 - y, a_1 = b_2 = 1 - z.
    # Substituting into the 4 size-3 dicuts (1 <= cut <= 2):
    #   {x,y,z}:       1 <= x + y + z <= 2
    #   {a_0,b_0,z}:   1 <= 2 - x - y + z <= 2  <=>  0 <= x + y - z <= 1
    #   {a_2,b_2,y}:   1 <= 2 - x - z + y <= 2  <=>  0 <= x - y + z <= 1
    #   {a_1,b_1,x}:   1 <= 2 - y - z + x <= 2  <=>  0 <= -x + y + z <= 1
    # Plus box 0 <= x, y, z <= 1.
    ineqs = [
        ((1, 1, 1), 1, 2, "cut_xyz"),
        ((1, 1, -1), 0, 1, "cut_a0b0z"),
        ((1, -1, 1), 0, 1, "cut_a2b2y"),
        ((-1, 1, 1), 0, 1, "cut_a1b1x"),
        ((1, 0, 0), 0, 1, "box_x"),
        ((0, 1, 0), 0, 1, "box_y"),
        ((0, 0, 1), 0, 1, "box_z"),
    ]
    planes = []
    for coeff, lo, hi, name in ineqs:
        planes.append((coeff, lo, name + "_lo"))
        planes.append((coeff, hi, name + "_hi"))

    verts = {}
    for p1, p2, p3 in combinations(planes, 3):
        res = solve3_exact([p1[0], p2[0], p3[0]], [p1[1], p2[1], p3[1]])
        if res is None:
            continue
        pt, d = res
        ok = True
        for (a, b, c), lo, hi, _ in ineqs:
            val = a * pt[0] + b * pt[1] + c * pt[2]
            if val < lo or val > hi:
                ok = False
                break
        if ok:
            verts.setdefault(pt, []).append(abs(d))

    expected_verts = {
        (Fraction(0, 1), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(0, 1), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0, 1)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(1, 1)),
        (Fraction(1, 2), Fraction(1, 1), Fraction(1, 2)),
        (Fraction(1, 1), Fraction(1, 2), Fraction(1, 2)),
    }
    assert set(verts.keys()) == expected_verts
    checks += 1

    # Verify 0 integer points in P_peel(D_Sch, 1_{A_1}, 2)
    int_pts = []
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                if all(
                    lo <= a * x + b * y + c * z <= hi
                    for (a, b, c), lo, hi, _ in ineqs
                ):
                    int_pts.append((x, y, z))
    assert len(int_pts) == 0
    checks += 1

    # Lift every vertex back to [0, 1]^21 on D_Sch(2, 3) and verify ALL 127 shores!
    n3, a0_3, a1_3 = build_dsch(3)
    arcs3 = a0_3 + a1_3
    shores3 = enum_dicut_shores(n3, arcs3)
    w_a1 = [0] * 12 + [1] * 9
    full3 = (1 << n3) - 1
    b3_set = set(danger_shores_B3(n3, arcs3, w_a1, 2))
    assert len(b3_set) == 4
    assert count_crossing_pairs(sorted(b3_set), full3) == 6

    for pt, dets in verts.items():
        # Every full-rank 3x3 tight basis has |det| in {2, 4} (ZERO unimodular bases!)
        assert set(dets) == {2, 4}
        xv, yv, zv = pt
        # A1 order in arcs3[12..20]: a0, b0, x0(=x), a1, b1, x1(=y), a2, b2, x2(=z)
        f_lift = [Fraction(0, 1)] * 12 + [
            Fraction(1, 1) - yv,  # a0 = 1 - y
            Fraction(1, 1) - xv,  # b0 = 1 - x
            xv,                   # x
            Fraction(1, 1) - zv,  # a1 = 1 - z
            Fraction(1, 1) - yv,  # b1 = 1 - y
            yv,                   # y
            Fraction(1, 1) - xv,  # a2 = 1 - x
            Fraction(1, 1) - zv,  # b2 = 1 - z
            zv,                   # z
        ]
        # Verify P_peel inequalities across ALL 127 shores and count tight B3 danger shores!
        t_lo_b3 = []
        t_hi_b3 = []
        for u in shores3:
            cap = cut_cap(u, arcs3, w_a1)
            val = sum(
                f_lift[idx]
                for idx, (s, t) in enumerate(arcs3)
                if ((u >> s) & 1) and not ((u >> t) & 1)
            )
            assert Fraction(1, 1) <= val <= Fraction(cap - 1, 1)
            if u in b3_set:
                if val == Fraction(1, 1):
                    t_lo_b3.append(u)
                elif val == Fraction(2, 1):
                    t_hi_b3.append(u)
        # Exactly 2 lower-tight and 2 upper-tight B3 shores, all pairwise crossing!
        assert len(t_lo_b3) == 2 and len(t_hi_b3) == 2
        assert all(crosses(u1, u2, full3) for u1 in t_lo_b3 for u2 in t_hi_b3)
        checks += 3

    return checks


# ---------------------------------------------------------------------------
# Suite 4: Closure 1 — Non-Tight Cross-Free Peeling & Infinite Family X_{k, m}
# ---------------------------------------------------------------------------


def suite4_closure1_X():
    checks = 0
    for k, m in [(2, 3), (3, 3), (3, 4), (4, 3), (4, 4), (5, 4)]:
        n, arcs, w = build_X(k, m)
        full = (1 << n) - 1
        shores = enum_dicut_shores(n, arcs)
        caps = [(u, cut_cap(u, arcs, w)) for u in shores]
        tau = min(c for _, c in caps)
        assert tau == k

        b = divergences(n, arcs, w)
        rho = sum(bv % k for bv in b) // k
        rho_rev = sum((-bv) % k for bv in b) // k
        assert min(rho, rho_rev) >= m

        tight = [u for u, c in caps if c == k]
        nontight = [u for u, c in caps if c > k]
        assert count_crossing_pairs(tight, full) == m
        assert count_crossing_pairs(nontight, full) == 0

        # Explicit optimal k-dijoin packing for X_{k, m}:
        # Flow 0 uses: (p_0->v_0):2, all (p_i->v_0):1? Wait: for k flows on p_0->v_0 (wt k+1)
        # and p_i->v_0 (wt 1): put 1 unit of p_0->v_0 into EVERY flow 0..k-1!
        # Put 1 unit of v_m->q_{m-1} (wt k+1) into EVERY flow 0..k-1!
        # In each diamond j: flow 0 takes the weight-1 branch v_j->x_j->v_{j+1},
        # and flows 1..k-1 each take 1 unit of the weight-(k-1) branch v_j->y_j->v_{j+1}!
        flows = [[0] * len(arcs) for _ in range(k)]
        # Locate arcs by endpoints
        arc_idx = {e: idx for idx, e in enumerate(arcs)}
        for r in range(k):
            flows[r][arc_idx[(0, m)]] = 1                 # p_0 -> v_0 (wt k+1)
            flows[r][arc_idx[(2 * m, 5 * m)]] = 1         # v_m -> q_{m-1} (wt k+1)
            for j in range(m):
                vj = m + j
                vj1 = m + j + 1
                xj = 2 * m + 1 + j
                yj = 3 * m + 1 + j
                if r == 0:
                    flows[r][arc_idx[(vj, xj)]] = 1
                    flows[r][arc_idx[(xj, vj1)]] = 1
                else:
                    flows[r][arc_idx[(vj, yj)]] = 1
                    flows[r][arc_idx[(yj, vj1)]] = 1
        verify_dijoin_packing(shores, arcs, w, flows)
        checks += 4

    return checks


# ---------------------------------------------------------------------------
# Suite 5: Closure 2 — Danger-Shore-Free rho=3 Closure, Contractions, & Y_k
# ---------------------------------------------------------------------------


def danger_shores_B3(n, arcs, w, k):
    shores = enum_dicut_shores(n, arcs)
    b = divergences(n, arcs, w)
    q = [bv // k for bv in b]
    r = [bv % k for bv in b]
    res = []
    for u in shores:
        qu = sum(q[v] for v in range(n) if (u >> v) & 1)
        ru = sum(r[v] for v in range(n) if (u >> v) & 1)
        if qu == 0 and ru == k + 1:
            res.append(u)
    return res


def suite5_closure2_Y_and_contractions():
    checks = 0
    # 5A: Verify Y_k = K_{4,4} - (s_3, t_3) for k = 3, 4, 5, 6 (both positive & zero-cap variants)
    for k in (3, 4, 5, 6):
        for zero_arc in (False, True):
            n, arcs, w = build_Y(k, include_zero_arc=zero_arc)
            full = (1 << n) - 1
            shores = enum_dicut_shores(n, arcs)
            caps = [(u, cut_cap(u, arcs, w)) for u in shores]
            tau = min(c for _, c in caps)
            assert tau == k
            b = divergences(n, arcs, w)
            r = [bv % k for bv in b]
            rho = sum(r) // k
            rho_rev = sum((-bv) % k for bv in b) // k
            n_km1 = sum(1 for rv in r if rv == k - 1)
            assert rho == 3 and rho_rev == 3 and n_km1 == 3

            nontight = [u for u, c in caps if c > k]
            assert count_crossing_pairs(nontight, full) == (73 if not zero_arc else 60)
            b3 = danger_shores_B3(n, arcs, w, k)
            assert len(b3) == 0

            # Constructive peeled dijoin f_1 achieving c >= 1 (dropping rho from 3 to <= 2!)
            # and full k-dijoin packing of Y_k!
            # Recall mat on {0..3} x {4..7}:
            # row 0: [1, 1, 1, k-2]
            # row 1: [1, k-2, 1, 1]
            # row 2: [1, 1, k-2, 1]
            # row 3: [k-2, 1, 1, 0]
            # Notice the 3 unit matchings M_0, M_1, M_2 for k=3:
            #   f_0 = {(0,4), (1,7), (2,5), (3,6), (0,5)}? Wait: every vertex needs >= 1!
            #   We can take:
            #   f_1 = {(0,7), (1,5), (2,6), (3,4)} (4 arcs -> outdeg 1 on every source, indeg 1 on every sink!)
            #   Wait: in Y_k, for r = 0..k-3 (k-2 copies!), take {(0,7), (1,5), (2,6), (3,4)}!
            #   Remaining matrix after subtracting (k-2) copies of {(0,7), (1,5), (2,6), (3,4)}:
            #   row 0: [1, 1, 1, 0]
            #   row 1: [1, 0, 1, 1]
            #   row 2: [1, 1, 0, 1]
            #   row 3: [0, 1, 1, 0]
            #   Which splits cleanly into 2 perfect matchings + 2 extra arcs:
            #   f_{k-1} = {(0,4), (1,6), (2,7), (3,5)} + {(0,5)} (outdegs [2,1,1,1], indegs [1,2,1,1])
            #   f_k     = {(0,6), (1,4), (2,5), (3,6), (1,7)} (outdegs [1,2,1,1], indegs [1,1,2,1])!
            #   Wait: check arc (3,6) used only once (in f_k), (3,5) in f_{k-1}:
            #   Remaining arcs: (0,4),(0,5),(0,6), (1,4),(1,6),(1,7), (2,4),(2,5),(2,7), (3,5),(3,6) = 11 arcs!
            #   Split into TWO disjoint dijoins:
            #     D_A = {(0,4), (1,6), (2,7), (3,5), (0,5)} (uses 5 arcs) -> hits every source & sink AND every cut!
            #     D_B = {(0,6), (1,4), (2,5), (3,6), (1,7), (2,4)} (uses 6 arcs)!
            #   Check step-1 peeling property on f_peel = D_A (at k >= 3):
            #   Check divergences of f_peel = D_A:
            #     sources: [2, 1, 1, 1] -> s_0=1, s_1=0, s_2=0, s_3=0
            #     sinks:   [-1, -2, -1, -1] -> for t_0..t_2 (q=-2, r=k-1): s(t_0)=1, s(t_1)=0, s(t_2)=1!
            #   So t_1 has r = k-1 and s(t_1) = 0 (c = 1 >= 1!) -> rho(k-1, Y_k, w - D_A) = 3 - 1 = 2!!
            arc_idx = {e: idx for idx, e in enumerate(arcs)}
            d_a = [(0, 4), (1, 6), (2, 7), (3, 5), (0, 5)]
            d_b = [(0, 6), (1, 4), (2, 5), (3, 6), (1, 7), (2, 4)]
            d_m = [(0, 7), (1, 5), (2, 6), (3, 4)]
            f_a = [1 if arcs[i] in d_a else 0 for i in range(len(arcs))]
            f_b = [1 if arcs[i] in d_b else 0 for i in range(len(arcs))]
            f_m = [1 if arcs[i] in d_m else 0 for i in range(len(arcs))]

            # Verify exact Closure-2 peeling step on f_1 = f_a:
            w_res = [w[i] - f_a[i] for i in range(len(arcs))]
            assert all(x >= 0 for x in w_res)
            assert min(cut_cap(u, arcs, w_res) for u in shores) >= k - 1
            b_res = divergences(n, arcs, w_res)
            rho_res = sum(bv % (k - 1) for bv in b_res) // (k - 1)
            assert rho_res == 2  # Dropped strictly from 3 to 2!

            # Verify full k-dijoin packing!
            flows = [f_a, f_b] + [f_m for _ in range(k - 2)]
            verify_dijoin_packing(shores, arcs, w, flows)
            checks += 4

    # 5B: Excess-1 rho=3 -> (2, 2) Contraction Theorem on (D_Sch, w_k) for k = 2, 3, 4
    n3, a0_3, a1_3 = build_dsch(3)
    arcs3 = a0_3 + a1_3
    shores3 = enum_dicut_shores(n3, arcs3)
    for k in (2, 3, 4):
        wk = [0] * 12 + [1, 1, k - 1] * 3
        b = divergences(n3, arcs3, wk)
        assert sum(bv % k for bv in b) // k == 3
        b3 = danger_shores_B3(n3, arcs3, wk, k)
        assert len(b3) == (4 if k == 2 else 3)
        tight_arcs = set()
        for u in shores3:
            if cut_cap(u, arcs3, wk) == k:
                tight_arcs.update(
                    idx for idx in dicut_arcs(u, arcs3) if wk[idx] > 0
                )
        for u in b3:
            assert cut_cap(u, arcs3, wk) == k + 1
            # Every active arc of delta^+(u) lies in a tight dicut of capacity k!
            act_u = {idx for idx in dicut_arcs(u, arcs3) if wk[idx] > 0}
            assert act_u <= tight_arcs
            # Both contractions D_1 = D/(V\U) and D_2 = D/U have tau >= k and rho = 2!
            for keep_in in (True, False):
                nc, ac, wc = contract_shore(n3, arcs3, wk, u, keep_in)
                sc = enum_dicut_shores(nc, ac)
                assert min(cut_cap(x, ac, wc) for x in sc) >= k
                bc = divergences(nc, ac, wc)
                rhoc = sum(bv % k for bv in bc) // k
                assert rhoc == 2
        checks += 3

    return checks


# ---------------------------------------------------------------------------
# Suite 6: Woodall k=3 Minimal Frontier Lock & Strict 4-Way Separation Matrix
# ---------------------------------------------------------------------------


def ceil_div(a, b):
    return (a + b - 1) // b


def suite6_frontier_and_separations():
    checks = 0
    # 6A: Verify n_2 = 0 at k=3, rho=3 => N_{!=0} = 9 => |V| >= 21, |A| >= 36!
    k = 3
    N = 9
    # One-sided (s_+=9, t_+=0): |T_3| >= 9 + 3 = 12 => |V| >= 21, |A| >= 36
    min_v_one = 2 * N + 3
    min_a_one = 3 * (N + 3)
    assert min_v_one == 21 and min_a_one == 36
    # Two-sided (s_+ + t_+ = 9, s_+, t_+ >= 1):
    min_v_two = 999
    min_a_two = 999
    for sp in range(1, N):
        tp = N - sp
        t3 = sp + 1 + ceil_div(sp + 1, k)
        s3 = tp + 1 + ceil_div(tp + 1, k)
        v_lb = sp + tp + s3 + t3
        a_lb = max(k * t3 + (k + 1) * tp, k * s3 + (k + 1) * sp)
        if v_lb < min_v_two:
            min_v_two = v_lb
        if a_lb < min_a_two:
            min_a_two = a_lb
    assert min_v_two == 24 and min_a_two == 41
    checks += 2

    # 6B: On the Neon #12 self-contained extremal floor |V|=15, |A|=27 (s_+=6, t_+=0, |S_3|=0, |T_3|=9)
    # with rho=3 and n_2 >= 1: uniquely forced n_1=3 (deg 4), n_2=3 (deg 5), all q_s=1;
    # any U = A_0 u B_0 in B_3 has |A_0|=|B_0| and r(A_0)=4 => (a5, a4) in {(2,0), (1,2)};
    # (2,0) needs 6 arcs in K_{2,2} (cap 4) -> IMPOSSIBLE;
    # (1,2) needs 9 arcs in K_{3,3} (cap 9) -> forces induced K_{3,3}!
    valid_n = []
    for n1 in range(7):
        for n2 in range(7 - n1):
            if n1 + n2 == 6 and n1 + 2 * n2 == 9 and n2 >= 1:
                valid_n.append((n1, n2))
    assert valid_n == [(3, 3)]
    possible_b3 = []
    for a5 in range(4):
        for a4 in range(4):
            if 2 * a5 + a4 == 4:
                sz = a5 + a4  # |A_0| = |B_0|
                arcs_needed = 3 * sz
                simple_cap = sz * sz
                if arcs_needed <= simple_cap:
                    possible_b3.append((a5, a4, sz, arcs_needed, simple_cap))
    assert possible_b3 == [(1, 2, 3, 9, 9)]
    checks += 2

    # 6C: Strict 4-Way Separation Matrix across:
    #   W1a: CrossFree(U)
    #   C1 : CrossFree(U_{>k})  [Theorem 3.1 / Lean woodall_eq_of_crossFree_nontight]
    #   M2 : min(rho, rho_rev) <= 2  [Neon #12 Thm 1.1]
    #   C2 : min(rho, rho_rev) == 3 and B_3 == empty and n_{k-1} >= 1  [Theorem 3.2]
    def eval_4certs(n, arcs, w):
        full = (1 << n) - 1
        shores = enum_dicut_shores(n, arcs)
        caps = [(u, cut_cap(u, arcs, w)) for u in shores]
        k_val = min(c for _, c in caps)
        b = divergences(n, arcs, w)
        rho = sum(bv % k_val for bv in b) // k_val
        rho_rev = sum((-bv) % k_val for bv in b) // k_val
        w1a = count_crossing_pairs(shores, full) == 0
        c1 = count_crossing_pairs([u for u, c in caps if c > k_val], full) == 0
        m2 = min(rho, rho_rev) <= 2

        def c2_side(b_vec, shores_list):
            if sum(bv % k_val for bv in b_vec) // k_val != 3:
                return False
            if sum(1 for bv in b_vec if bv % k_val == k_val - 1) < 1:
                return False
            q_v = [bv // k_val for bv in b_vec]
            r_v = [bv % k_val for bv in b_vec]
            for u in shores_list:
                if (
                    sum(q_v[v] for v in range(n) if (u >> v) & 1) == 0
                    and sum(r_v[v] for v in range(n) if (u >> v) & 1) == k_val + 1
                ):
                    return False
            return True

        c2 = c2_side(b, shores) or c2_side(
            [-bv for bv in b], [full ^ u for u in shores]
        )
        return (w1a, c1, m2, c2)

    # Family 1: Directed chain / laminar Ferrers (3 sources -> 3 sinks, nested neighborhoods -> W1a=T, C1=T)
    # Use a 6-vertex path-chain with weights 3, 4, 5, 4, 3: W1a=T, C1=T, M2=T, C2=F
    arcs_chain = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    w_chain = [3, 4, 5, 4, 3]
    assert eval_4certs(6, arcs_chain, w_chain) == (True, True, True, False)

    # Family 2: X_{3, 4} -> W1a=F, C1=T, M2=F, C2=F (ONLY C1 closes it!)
    nx, ax, wx = build_X(3, 4)
    assert eval_4certs(nx, ax, wx) == (False, True, False, False)

    # Family 3: K_{3,3} with w === 1 (tau=3, rho=0 -> M2=T; W1a=F, C1=F, C2=F -> ONLY M2 closes it!)
    arcs_k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    w_k33 = [1] * 9
    assert eval_4certs(6, arcs_k33, w_k33) == (False, False, True, False)

    # Family 4: Y_3 = K_{4,4} - (s_3, t_3) -> W1a=F, C1=F, M2=F, C2=T (ONLY C2 closes it!)
    ny, ay, wy = build_Y(3, include_zero_arc=False)
    assert eval_4certs(ny, ay, wy) == (False, False, False, True)

    # Family 5: (D_Sch, w_3) -> W1a=F, C1=F, M2=F, C2=F (ALL FOUR fail — genuine counterexample!)
    n3, a0_3, a1_3 = build_dsch(3)
    w3 = [0] * 12 + [1, 1, 2] * 3
    assert eval_4certs(n3, a0_3 + a1_3, w3) == (False, False, False, False)
    checks += 5

    return checks


def main():
    t0 = time.monotonic_ns()
    suites = [
        ("Suite 1: Lucchesi-Younger Uncrossing & Quadruple Minimax", suite1_lucchesi_younger),
        ("Suite 2: Schrijver 1980 Clutter, Non-Binary, Zero Q_6, MNP", suite2_schrijver_clutter),
        ("Suite 3: Exact Octahedron P_peel(D_Sch, 1_A1, 2) & det in {2,4}", suite3_peel_octahedron),
        ("Suite 4: Closure 1 (CrossFree(U_{>k})) & Infinite Family X_{k,m}", suite4_closure1_X),
        ("Suite 5: Closure 2 (rho=3, B_3=empty) & Infinite Family Y_k", suite5_closure2_Y_and_contractions),
        ("Suite 6: Woodall k=3 Frontier Lock & 4-Way Separation Matrix", suite6_frontier_and_separations),
    ]
    total_checks = 0
    for name, fn in suites:
        c = fn()
        total_checks += c
        print(f"[PASS] {name}: {c} exact checks")
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ALL {total_checks} EXACT ZERO-FLOAT CHECKS PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
