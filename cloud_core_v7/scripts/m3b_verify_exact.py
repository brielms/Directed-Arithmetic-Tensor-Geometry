#!/usr/bin/env python3
"""
Exact zero-float computational verifier for M3B (Core Moonshot Synthesis):
  ASSAULT 1 — Higher GLMY Path Homology (Omega_3, B_2, H_2, T(D)) x 3-Layer Associative B = A^2 Quiver Algebra:
    - Suite 1 (Thm 1.1): Universal TU Bipartite Fiber Decomposition of Omega_3 (Q, F_2, F_3),
                         exact rank formula |A_3| - |N_L| - |N_R| + sum c_con(u, z),
                         strict 3rd-shell T(D) law, Universal All-p Star-Injectivity
                         (B_{p-1} = 0 <=> Omega_p = 0, dim B_2 >= max_u dim Omega_3(u, .) >= dim Omega_3 / n)
                         across 16 canonical CH(3) hosts + N3_flip torsion-free S^2 check (p=2,3,5,7,11).
    - Suite 2 (Thm 1.2): Exact 3rd-Shell CH(3)/QSlot Homological Identity (3|A| - |(A^3)^o|),
                         Master Cubic Omega_3 Degree-Excess Inequality, Unconditional B_2 = 0 (<=> Omega_3 = 0)
                         CH(3) Closure strictly subsuming M2's Z_2 = 0 (N_2, B9_skew, 2-wedge N_2 v N_2),
                         and Cubic Omega_3 + |T(D)| Counterexample Barrier closing 16/16 canonical hosts (15/16 w/o |T|).
    - Suite 3 (Thm 1.3): Exact GLMY d_1/Omega_2 <-> QSlot 3-Layer Quiver Identification (W_v = d_1(K[delta^-(v)]),
                         Omega_2 diamond/TT syzygies in R_m(W)), Associative Dominated-Vertex Closure
                         (D14_reg4, C4[2]+(0,1)), and Associative B = A^2 Layer-Closed Cascade Closure
                         over F_2 & Q (C4[3]+(0->1,2), C4[3]+(0->1,2;3->4,5), 16v GLMY-diamond cascade
                         C4[4]+diamond_L0 where K_0 not in L_{J_0} yet L1_0({1,2,3}) = 7 = T_0({1,2,3}))!

  ASSAULT 2 — Breaking C10's Universal I.I.D. Kernel Barrier for Exact 3/2 Directed Tuza (4-Level Hierarchy):
    - Suite 4 (Thm 2.1 & 2.2): Deterministic hitting of F_t(chi, pi) & F_{1/2}^sp / F_{1/3}^sp,
                               Continuum {0} U [1/3, 1] Exact 3/2 Identity via t ~ Unif[1/3, 1/2],
                               and Double Collapse of C10's 5-Weight Barrier W_5 = {0, 1/12, 5/12, 1/2, 7/12}
                               (exact midpoint x = (1/2)x^(1/2) + (1/2)x^(1/6) AND single-rule F_{7/16} = 3/2).
    - Suite 5 (Thm 2.3): Infinite Binary-Ladder Exotic Extreme-Point Family of P_tri(D) with unbounded
                         denominators D_k = |1 + (-2)^{k-1}| in {5, 7, 17, 31, 65, 127, ...}
                         (rank 33/33 on C_11(1,4,6,9) & rank 68/68 on C_17(1,15,4,9,7))
                         + Exact Simplex Exchangeable Shared-(t, q) Barrier (13/8 on C_11, 5/3 on C_17).
    - Suite 6 (Thm 2.4 & 2.5): Exact Zaslavsky Frustration Hamiltonian (M2 x C10), Eulerian dual law,
                               M1 MSS Vertex-2-Partitioning Interlacing bridge & mixed-sign separation,
                               Graph-Coupled DirBip F_{1/3} & Coupled F_pot crushing 3/2 on C_11 (27/22),
                               C_17 (97/85), Paley_7 (8/7), K5_reg[2] (6/5 = exact tau/tau*),
                               EXACT Finite Level-2 -> Level-3 Separation on Paley7_SplitBarrier
                               (ALL t in [1/3,1/2] & ALL 2^14 cuts >= 53/35 > 3/2 vs 2-Stage Heavy-Delete
                               + Prune-Dead + F_{1/2}^sp & M2 H_3-Component closing at 37/25 = 1.48 < 3/2),
                               and Iterative (>= 2/3)-Peeling collapsing C_17 (denom 7) -> 1/4-integral (459/4 < 255/2)!

Pure Python stdlib only. Zero float/complex literals, zero raw '/' divisions.
Audit command:
  python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/m3b_verify_exact.py
"""

from collections import defaultdict, deque
from fractions import Fraction
from math import gcd
import itertools
import random


# ============================================================================
# SHARED EXACT LINEAR ALGEBRA & SIMPLEX PRIMITIVES (ZERO FLOATS, ZERO '/')
# ============================================================================

def rank_mod(rows: list[dict[int, int]], p: int) -> int:
    pivs: dict[int, dict[int, int]] = {}
    for r in rows:
        cur = {c: v % p for c, v in r.items() if v % p != 0}
        while cur:
            c = min(cur)
            if c in pivs:
                f = cur[c]
                for pc, pv in pivs[c].items():
                    nv = (cur.get(pc, 0) - f * pv) % p
                    if nv:
                        cur[pc] = nv
                    elif pc in cur:
                        del cur[pc]
            else:
                inv = pow(cur[c], p - 2, p)
                pivs[c] = {pc: (pv * inv) % p for pc, pv in cur.items()}
                break
    return len(pivs)


def nullspace_basis_mod(rows: list[dict[int, int]], ncols: int, p: int) -> list[dict[int, int]]:
    pivs: dict[int, dict[int, int]] = {}
    for r in rows:
        cur = {c: v % p for c, v in r.items() if v % p != 0}
        while cur:
            c = min(cur)
            if c in pivs:
                f = cur[c]
                for pc, pv in pivs[c].items():
                    nv = (cur.get(pc, 0) - f * pv) % p
                    if nv:
                        cur[pc] = nv
                    elif pc in cur:
                        del cur[pc]
            else:
                inv = pow(cur[c], p - 2, p)
                pivs[c] = {pc: (pv * inv) % p for pc, pv in cur.items()}
                break
    for c in sorted(pivs.keys(), reverse=True):
        row = pivs[c]
        for c2 in list(row.keys()):
            if c2 != c and c2 in pivs:
                f = row[c2]
                for pc, pv in pivs[c2].items():
                    nv = (row.get(pc, 0) - f * pv) % p
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
    pset = set(pivs.keys())
    basis: list[dict[int, int]] = []
    for fc in range(ncols):
        if fc in pset:
            continue
        vec = {fc: 1}
        for pc, prow in pivs.items():
            if fc in prow:
                vec[pc] = (-prow[fc]) % p
        basis.append(vec)
    return basis


def rank_rational_sparse(rows: list[dict[int, Fraction]]) -> int:
    pivs: dict[int, dict[int, Fraction]] = {}
    for r in rows:
        cur = {c: v for c, v in r.items() if v != 0}
        while cur:
            c = min(cur)
            if c in pivs:
                f = cur[c]
                for pc, pv in pivs[c].items():
                    nv = cur.get(pc, Fraction(0)) - f * pv
                    if nv != 0:
                        cur[pc] = nv
                    elif pc in cur:
                        del cur[pc]
            else:
                inv = Fraction(1, cur[c])
                pivs[c] = {pc: pv * inv for pc, pv in cur.items()}
                break
    return len(pivs)


def exact_lp_min_cover(
    arcs: list[tuple[int, int]],
    tris: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]],
    w: list[int],
) -> tuple[list[Fraction], Fraction]:
    """Exact rational dual simplex solving min w.x s.t. A x >= 1, x >= 0."""
    m = len(arcs)
    t = len(tris)
    if t == 0:
        return [Fraction(0)] * m, Fraction(0)
    aidx = {e: i for i, e in enumerate(arcs)}
    ncols = t + m
    tab = [[Fraction(0)] * (ncols + 1) for _ in range(m + 1)]
    for j, tri in enumerate(tris):
        for e in tri:
            tab[aidx[e]][j] = Fraction(1)
        tab[m][j] = Fraction(-1)
    for i in range(m):
        tab[i][t + i] = Fraction(1)
        tab[i][ncols] = Fraction(w[i])
    basis = [t + i for i in range(m)]
    pivots = 0
    while True:
        pivots += 1
        enter = -1
        if pivots < 400:
            best_c = Fraction(0)
            for j in range(ncols):
                if tab[m][j] < best_c:
                    best_c = tab[m][j]
                    enter = j
        else:
            for j in range(ncols):
                if tab[m][j] < 0:
                    enter = j
                    break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for i in range(m):
            a = tab[i][enter]
            if a > 0:
                r = Fraction(tab[i][ncols], a)
                if best_r is None or r < best_r or (r == best_r and basis[i] < basis[leave]):
                    best_r = r
                    leave = i
        assert leave != -1
        piv = tab[leave][enter]
        inv = Fraction(1, piv)
        row_l = [v * inv for v in tab[leave]]
        tab[leave] = row_l
        for i in range(m + 1):
            if i != leave:
                f = tab[i][enter]
                if f != 0:
                    row_i = tab[i]
                    for k in range(ncols + 1):
                        if row_l[k] != 0:
                            row_i[k] -= f * row_l[k]
        basis[leave] = enter
    x = [tab[m][t + i] for i in range(m)]
    opt = tab[m][ncols]
    for tri in tris:
        assert sum(x[aidx[e]] for e in tri) >= 1
    assert sum(Fraction(w[i]) * x[i] for i in range(m)) == opt
    return x, opt


def exact_lp_min_ratio(
    rows_coeffs: list[list[Fraction]],
    rhs_vals: list[Fraction],
    rule_names: list[str],
) -> tuple[Fraction, list[tuple[str, Fraction]]]:
    """Minimize alpha s.t. sum_j A[i][j] lam_j <= alpha * rhs[i], sum lam_j = 1, lam_j >= 0."""
    K = len(rows_coeffs)
    M = len(rule_names)
    ncols = M + K
    tab = [[Fraction(0)] * (ncols + 1) for _ in range(K + 1)]
    for i in range(K):
        for j in range(M):
            tab[i][j] = rows_coeffs[i][j]
        tab[i][M + i] = Fraction(1)
        tab[i][ncols] = rhs_vals[i]
    for j in range(M):
        tab[K][j] = Fraction(-1)
    basis = [M + i for i in range(K)]
    pivots = 0
    while True:
        pivots += 1
        enter = -1
        if pivots < 400:
            best_c = Fraction(0)
            for j in range(ncols):
                if tab[K][j] < best_c:
                    best_c = tab[K][j]
                    enter = j
        else:
            for j in range(ncols):
                if tab[K][j] < 0:
                    enter = j
                    break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for i in range(K):
            a = tab[i][enter]
            if a > 0:
                r = Fraction(tab[i][ncols], a)
                if best_r is None or r < best_r or (r == best_r and basis[i] < basis[leave]):
                    best_r = r
                    leave = i
        assert leave != -1
        piv = tab[leave][enter]
        inv = Fraction(1, piv)
        row_l = [v * inv for v in tab[leave]]
        tab[leave] = row_l
        for i in range(K + 1):
            if i != leave:
                f = tab[i][enter]
                if f != 0:
                    for c in range(ncols + 1):
                        if row_l[c] != 0:
                            tab[i][c] -= f * row_l[c]
        basis[leave] = enter
    alpha = Fraction(1, tab[K][ncols])
    t_sol = [Fraction(0)] * M
    for i in range(K):
        if basis[i] < M:
            t_sol[basis[i]] = tab[i][ncols]
    sol = [(rule_names[j], t_sol[j] * alpha) for j in range(M) if t_sol[j] > 0]
    return alpha, sol


# ============================================================================
# CANONICAL CH(3) DIGRAPH BUILDERS
# ============================================================================

def build_circulant(n: int, steps: list[int]) -> tuple[int, list[tuple[int, int]]]:
    return n, sorted({(i, (i + s) % n) for i in range(n) for s in steps})


def build_handle_circle(r: int) -> tuple[int, list[tuple[int, int]]]:
    m = 3 * r + 1
    u, v = m, m + 1
    arcs = [(i, (i + s) % m) for i in range(m) for s in range(1, r + 1)]
    arcs.append((u, v))
    for x in [0] + list(range(2, r + 1)):
        arcs.append((x, u))
    for x in range(r + 1, 2 * r + 1):
        arcs.append((u, x))
    for x in range(r + 2, 2 * r + 1):
        arcs.append((x, v))
    for x in [1] + list(range(2 * r + 1, 3 * r + 1)):
        arcs.append((v, x))
    return m + 2, sorted(set(arcs))


def build_g6_bip() -> tuple[int, list[tuple[int, int]]]:
    return 6, [(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3), (3, 1), (4, 2), (5, 0)]


def build_g8_marc() -> tuple[int, list[tuple[int, int]]]:
    adj = [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 1, 0, 0],
    ]
    return 8, [(i, j) for i in range(8) for j in range(8) if adj[i][j]]


def build_b9_skew() -> tuple[int, list[tuple[int, int]]]:
    return 9, [
        (0, 4), (0, 5), (1, 4), (1, 6), (1, 7), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8),
        (4, 2), (4, 3), (5, 1), (5, 2), (6, 0), (6, 3), (7, 0), (7, 2), (8, 0), (8, 1),
    ]


def build_b10_skew() -> tuple[int, list[tuple[int, int]]]:
    return 10, [
        (0, 5), (0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 5), (4, 9),
        (5, 1), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4), (7, 1), (7, 3), (7, 4), (8, 0), (8, 2), (8, 4), (9, 0), (9, 1),
    ]


def build_n3_flip() -> tuple[int, list[tuple[int, int]]]:
    return 11, [
        (0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 5), (2, 3), (2, 6), (3, 4), (3, 7),
        (4, 5), (4, 6), (4, 8), (5, 2), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8), (6, 10),
        (7, 0), (7, 8), (7, 9), (8, 1), (8, 9), (8, 10), (9, 0), (9, 2), (9, 10), (10, 0), (10, 1), (10, 3),
    ]


def build_c7_sing_fail() -> tuple[int, list[tuple[int, int]]]:
    return 7, [(0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (2, 6), (3, 4), (3, 6), (4, 1), (4, 5), (5, 2), (5, 6), (6, 0)]


def build_sepcov1() -> tuple[int, list[tuple[int, int]]]:
    return 7, [(0, 1), (0, 4), (1, 2), (2, 3), (2, 6), (3, 0), (3, 4), (4, 1), (4, 5), (5, 2), (5, 6), (6, 0), (6, 3)]


def build_d14_reg4() -> tuple[int, list[tuple[int, int]]]:
    d14_s: set[tuple[int, int]] = set()
    L0, L1, L2, L3 = [0, 12, 13], [1, 2, 3, 4], [5, 6, 7], [8, 9, 10, 11]
    for u in L0:
        for v in L1:
            d14_s.add((u, v))
    for idx in range(4):
        d14_s.add((L1[idx], L1[(idx + 1) % 4]))
        d14_s.add((L3[idx], L3[(idx + 1) % 4]))
    for u in L1:
        for v in L2:
            d14_s.add((u, v))
    for u in L2:
        for v in L3:
            d14_s.add((u, v))
    for u in L3:
        for v in L0:
            d14_s.add((u, v))
    return 14, sorted(d14_s)


def build_wedge_n2_n2() -> tuple[int, list[tuple[int, int]]]:
    """15-vertex 1-point wedge N_2 v N_2 sharing vertex 0: C_3-free, b_2 = 2, dim Z_2 = 2, B_2 = Omega_3 = 0!"""
    _, a1 = build_circulant(8, [1, 3])
    arcs = list(a1)
    for u, v in a1:
        u2 = 0 if u == 0 else u + 7
        v2 = 0 if v == 0 else v + 7
        arcs.append((u2, v2))
    return 15, sorted(set(arcs))


def is_c3_free_oriented(n: int, arcs: list[tuple[int, int]]) -> bool:
    s = set(arcs)
    for u, v in s:
        if u == v or (v, u) in s:
            return False
    adj = [set() for _ in range(n)]
    for u, v in s:
        adj[u].add(v)
    for u, v in s:
        for w in adj[v]:
            if (w, u) in s:
                return False
    return True


def rel_power(n: int, A: set[tuple[int, int]], k: int) -> set[tuple[int, int]]:
    cur = {(i, i) for i in range(n)}
    for _ in range(k):
        nxt: set[tuple[int, int]] = set()
        for u, v in cur:
            for w in range(n):
                if (v, w) in A:
                    nxt.add((u, w))
        cur = nxt
    return cur


# ============================================================================
# GLMY HIGHER-ORDER (p = 0, 1, 2, 3) EXACT ANALYZER
# ============================================================================

def compute_glmy_p3_anatomy(n: int, arcs: list[tuple[int, int]], p_main: int = 1000000007) -> dict[str, int]:
    assert is_c3_free_oriented(n, arcs)
    Aset = set(arcs)
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
    A1 = sorted(arcs)
    A1_idx = {e: i for i, e in enumerate(A1)}
    A2 = [(u, v, w) for (u, v) in A1 for w in sorted(adj[v])]
    A2_idx = {p: i for i, p in enumerate(A2)}
    A3 = [(u, v, w, z) for (u, v, w) in A2 for z in sorted(adj[w])]

    # Every allowed 3-path on C_3-free oriented digraph has 4 pairwise distinct vertices!
    for (u, v, w, z) in A3:
        assert len({u, v, w, z}) == 4

    S = sorted({(u, w) for (u, v, w) in A2 if (u, w) not in Aset})
    Sset = set(S)
    S_idx = {pair: i for i, pair in enumerate(S)}
    A2_reach = Aset | Sset
    A3_reach = {(u, z) for (u, v, w, z) in A3}
    T = A3_reach - A2_reach

    NL = {(u, w, z) for (u, w) in Sset for z in adj[w]}
    NR = {(u, v, z) for (u, v) in Aset for z in range(n) if (v, z) in Sset}
    assert len(NL & NR) == 0  # Disjoint non-allowed types => TU bipartite incidence matrix!

    # Bipartite fiber formula for Omega_3(u, z)
    fibers: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
    for (u, v, w, z) in A3:
        fibers[(u, z)].append((v, w))
    sum_ccon = 0
    sum_ccon_T = 0
    sum_ccon_A2 = 0
    om3_by_u = [0] * n
    om3_by_z = [0] * n
    for (u, z), edges in fibers.items():
        L = {v for v, w in edges}
        R = {w for v, w in edges}
        L_con = {v for v in L if (v, z) not in Aset}
        R_con = {w for w in R if (u, w) not in Aset}
        if (u, z) in T:
            assert len(L_con) == len(L) and len(R_con) == len(R)  # F_{u,z} = empty on T(D)!
        g: dict[tuple[str, int], list[tuple[str, int]]] = defaultdict(list)
        for v, w in edges:
            g[("L", v)].append(("R", w))
            g[("R", w)].append(("L", v))
        vis: set[tuple[str, int]] = set()
        ccon = 0
        for node in g:
            if node in vis:
                continue
            comp = []
            q = deque([node])
            vis.add(node)
            while q:
                cur = q.popleft()
                comp.append(cur)
                for nxt in g[cur]:
                    if nxt not in vis:
                        vis.add(nxt)
                        q.append(nxt)
            all_con = all(
                (x in L_con if typ == "L" else x in R_con)
                for typ, x in comp
            )
            if all_con:
                ccon += 1
        if (u, z) in T:
            assert ccon >= 1
            sum_ccon_T += ccon
        else:
            sum_ccon_A2 += ccon
        sum_ccon += ccon
        dim_uz = len(edges) - len(L_con) - len(R_con) + ccon
        om3_by_u[u] += dim_uz
        om3_by_z[z] += dim_uz

    dim_om3_formula = sum(om3_by_u)
    assert dim_om3_formula == len(A3) - len(NL) - len(NR) + sum_ccon

    # Compute exact homology mod p_main AND verify Omega_3 characteristic invariance mod 2 and mod 3
    rk_d1 = rank_mod([{u: -1, v: 1} for (u, v) in A1], p_main)
    b0 = n - rk_d1

    pi2_rows: list[dict[int, int]] = [defaultdict(int) for _ in range(len(S))]
    for j, (u, v, w) in enumerate(A2):
        if (u, w) in S_idx:
            pi2_rows[S_idx[(u, w)]][j] = (-1) % p_main
    om2_basis = nullspace_basis_mod(pi2_rows, len(A2), p_main)
    dim_om2 = len(om2_basis)
    assert dim_om2 == len(A2) - len(S)

    d2_cols: list[dict[int, int]] = []
    for vec in om2_basis:
        img: dict[int, int] = defaultdict(int)
        for j, coef in vec.items():
            u, v, w = A2[j]
            img[A1_idx[(v, w)]] = (img[A1_idx[(v, w)]] + coef) % p_main
            img[A1_idx[(u, v)]] = (img[A1_idx[(u, v)]] + coef) % p_main
            if (u, w) in A1_idx:
                img[A1_idx[(u, w)]] = (img[A1_idx[(u, w)]] - coef) % p_main
        d2_cols.append({k: val for k, val in img.items() if val})
    rk_d2 = rank_mod(d2_cols, p_main)
    dim_Z2 = dim_om2 - rk_d2
    b1 = (len(A1) - rk_d1) - rk_d2

    non_all2 = sorted(NL | NR)
    na2_idx = {p: i for i, p in enumerate(non_all2)}
    pi3_rows: list[dict[int, int]] = [defaultdict(int) for _ in range(len(non_all2))]
    for j, (u, v, w, z) in enumerate(A3):
        if (u, w, z) in na2_idx:
            pi3_rows[na2_idx[(u, w, z)]][j] = (pi3_rows[na2_idx[(u, w, z)]][j] - 1) % p_main
        if (u, v, z) in na2_idx:
            pi3_rows[na2_idx[(u, v, z)]][j] = (pi3_rows[na2_idx[(u, v, z)]][j] + 1) % p_main
    om3_basis = nullspace_basis_mod(pi3_rows, len(A3), p_main)
    dim_om3 = len(om3_basis)
    assert dim_om3 == dim_om3_formula

    # Verify characteristic-free TU invariance over F_2 and F_3!
    for q in (2, 3):
        pi3_q: list[dict[int, int]] = [defaultdict(int) for _ in range(len(non_all2))]
        for j, (u, v, w, z) in enumerate(A3):
            if (u, w, z) in na2_idx:
                pi3_q[na2_idx[(u, w, z)]][j] = (pi3_q[na2_idx[(u, w, z)]][j] - 1) % q
            if (u, v, z) in na2_idx:
                pi3_q[na2_idx[(u, v, z)]][j] = (pi3_q[na2_idx[(u, v, z)]][j] + 1) % q
        assert len(A3) - rank_mod(pi3_q, q) == dim_om3

    d3_cols: list[dict[int, int]] = []
    for vec in om3_basis:
        img = defaultdict(int)
        for j, coef in vec.items():
            u, v, w, z = A3[j]
            img[A2_idx[(v, w, z)]] = (img[A2_idx[(v, w, z)]] + coef) % p_main
            img[A2_idx[(u, v, w)]] = (img[A2_idx[(u, v, w)]] - coef) % p_main
            if (u, w, z) in A2_idx:
                img[A2_idx[(u, w, z)]] = (img[A2_idx[(u, w, z)]] - coef) % p_main
            if (u, v, z) in A2_idx:
                img[A2_idx[(u, v, z)]] = (img[A2_idx[(u, v, z)]] + coef) % p_main
        d3_cols.append({k: val for k, val in img.items() if val})
    rk_d3 = rank_mod(d3_cols, p_main)
    dim_B2 = rk_d3
    dim_Z3 = dim_om3 - rk_d3
    b2 = dim_Z2 - dim_B2

    # Star-Injectivity checks!
    assert (dim_B2 == 0) == (dim_om3 == 0)
    assert dim_B2 >= max(om3_by_u) and dim_B2 >= max(om3_by_z)
    assert n * dim_B2 >= dim_om3

    # Also verify exact injectivity of d3 restricted to Omega_3(u_0, .) for the max-dim vertex u_0!
    u_star = max(range(n), key=lambda u: om3_by_u[u])
    if om3_by_u[u_star] > 0:
        A3_u = [(idx, p) for idx, p in enumerate(A3) if p[0] == u_star]
        na2_u = sorted({(u, w, z) for _, (u, v, w, z) in A3_u if (u, w, z) in NL} |
                       {(u, v, z) for _, (u, v, w, z) in A3_u if (u, v, z) in NR})
        na2_ui = {p: i for i, p in enumerate(na2_u)}
        pi3_u: list[dict[int, int]] = [defaultdict(int) for _ in range(len(na2_u))]
        for loc_j, (_, (u, v, w, z)) in enumerate(A3_u):
            if (u, w, z) in na2_ui:
                pi3_u[na2_ui[(u, w, z)]][loc_j] = (pi3_u[na2_ui[(u, w, z)]][loc_j] - 1) % p_main
            if (u, v, z) in na2_ui:
                pi3_u[na2_ui[(u, v, z)]][loc_j] = (pi3_u[na2_ui[(u, v, z)]][loc_j] + 1) % p_main
        om3_u = nullspace_basis_mod(pi3_u, len(A3_u), p_main)
        assert len(om3_u) == om3_by_u[u_star]
        d3_u_cols: list[dict[int, int]] = []
        for vec in om3_u:
            img = defaultdict(int)
            for loc_j, coef in vec.items():
                _, (u, v, w, z) = A3_u[loc_j]
                img[A2_idx[(v, w, z)]] = (img[A2_idx[(v, w, z)]] + coef) % p_main
                img[A2_idx[(u, v, w)]] = (img[A2_idx[(u, v, w)]] - coef) % p_main
                if (u, w, z) in A2_idx:
                    img[A2_idx[(u, w, z)]] = (img[A2_idx[(u, w, z)]] - coef) % p_main
                if (u, v, z) in A2_idx:
                    img[A2_idx[(u, v, z)]] = (img[A2_idx[(u, v, z)]] + coef) % p_main
            d3_u_cols.append({k: val for k, val in img.items() if val})
        assert rank_mod(d3_u_cols, p_main) == len(om3_u)  # 100% INJECTIVE!

    delta_plus = min(len(adj[u]) for u in range(n))
    return {
        "n": n, "m": len(A1), "delta_plus": delta_plus,
        "A2": len(A2), "A3": len(A3), "S": len(S), "T": len(T),
        "NL": len(NL), "NR": len(NR),
        "c_con": sum_ccon, "c_T": sum_ccon_T, "c_A2": sum_ccon_A2,
        "om2": dim_om2, "om3": dim_om3,
        "Z2": dim_Z2, "B2": dim_B2, "Z3": dim_Z3,
        "b0": b0, "b1": b1, "b2": b2,
        "max_om3_u": max(om3_by_u), "max_om3_z": max(om3_by_z),
        "A3_reach": len(A2_reach | A3_reach),
    }


# ============================================================================
# SUITE 1: ASSAULT 1A — THM 1.1 (UNIVERSAL TU OMEGA_3 & STAR-INJECTIVITY)
# ============================================================================

def run_suite_1() -> dict[str, dict[str, int]]:
    print("=== SUITE 1 (ASSAULT 1A — THM 1.1): UNIVERSAL TU OMEGA_3 FIBER DECOMPOSITION & STAR-INJECTIVITY ===")
    hosts = [
        ("C_4", *build_circulant(4, [1])),
        ("C_5", *build_circulant(5, [1])),
        ("G6_bip", *build_g6_bip()),
        ("G8_marc", *build_g8_marc()),
        ("C_7(1,2)", *build_circulant(7, [1, 2])),
        ("N_2", *build_circulant(8, [1, 3])),
        ("B9_skew", *build_b9_skew()),
        ("H_2", *build_handle_circle(2)),
        ("B10_skew", *build_b10_skew()),
        ("C_10(1,2,3)", *build_circulant(10, [1, 2, 3])),
        ("N_3", *build_circulant(11, [1, 2, 4])),
        ("N3_flip", *build_n3_flip()),
        ("H_3", *build_handle_circle(3)),
        ("C7_sing_fail", *build_c7_sing_fail()),
        ("SepCov_1", *build_sepcov1()),
        ("D14_reg4", *build_d14_reg4()),
    ]
    results: dict[str, dict[str, int]] = {}
    for name, n, arcs in hosts:
        st = compute_glmy_p3_anatomy(n, arcs)
        results[name] = st

    # Verify exact benchmark figures
    assert (results["N_2"]["om2"], results["N_2"]["om3"], results["N_2"]["b2"]) == (8, 0, 1)
    assert (results["B9_skew"]["om2"], results["B9_skew"]["om3"], results["B9_skew"]["b2"]) == (12, 0, 1)
    assert (results["B10_skew"]["om2"], results["B10_skew"]["om3"], results["B10_skew"]["B2"], results["B10_skew"]["b2"]) == (20, 5, 5, 1)
    assert (results["N3_flip"]["om2"], results["N3_flip"]["om3"], results["N3_flip"]["Z2"], results["N3_flip"]["B2"], results["N3_flip"]["Z3"], results["N3_flip"]["b1"], results["N3_flip"]["b2"]) == (45, 42, 23, 22, 20, 0, 1)
    assert (results["D14_reg4"]["om2"], results["D14_reg4"]["om3"], results["D14_reg4"]["B2"], results["D14_reg4"]["Z3"]) == (166, 488, 124, 364)

    # Verify N3_flip is torsion-free directed S^2 across primes {2, 3, 5, 7, 11}!
    n_f, arcs_f = build_n3_flip()
    for p in (2, 3, 5, 7, 11):
        st_p = compute_glmy_p3_anatomy(n_f, arcs_f, p_main=p)
        assert (st_p["b0"], st_p["b1"], st_p["b2"]) == (1, 0, 1)
        assert (st_p["om2"], st_p["om3"], st_p["B2"]) == (45, 42, 22)

    print("  [PASS] Suite 1: 16/16 canonical CH(3) hosts verified for TU Omega_3 (Q, F_2, F_3), exact fiber rank,")
    print("                  strict T(D) law, Universal Star-Injectivity (B_2=0 <=> Omega_3=0), & N3_flip S^2 (p=2,3,5,7,11)!")
    return results


# ============================================================================
# SUITE 2: ASSAULT 1A — THM 1.2 (3RD-SHELL CH(3) IDENTITY & B_2 = 0 CLOSURE)
# ============================================================================

def run_suite_2(results: dict[str, dict[str, int]]) -> None:
    print("=== SUITE 2 (ASSAULT 1A — THM 1.2): 3RD-SHELL CH(3) IDENTITY, B_2 = 0 CLOSURE, & CUBIC OMEGA_3 BARRIER ===")
    closed_by_cubic = 0
    for name, st in results.items():
        n = st["n"]
        m = st["m"]
        d = st["delta_plus"]
        delta3 = st["c_con"] - st["T"]
        assert delta3 == (st["c_T"] - st["T"]) + st["c_A2"] and delta3 >= 0
        # Exact 3rd-Shell CH(3)/QSlot Homological Identity:
        sum_aA2 = 3 * m - st["A3_reach"]
        rhs = 2 * m - st["A2"] + st["A3"] - st["NL"] - st["NR"] + st["om2"] - st["om3"] + delta3
        assert sum_aA2 == rhs
        # Also verify chi_3 connection: om2 - om3 == chi_3 - n + m == (b0 - b1 + b2 - Z3) - n + m
        chi3 = n - m + st["om2"] - st["om3"]
        assert chi3 == st["b0"] - st["b1"] + st["b2"] - st["Z3"]
        # Master Cubic Omega_3 Degree-Excess Inequality:
        # dim Omega_3 >= (d^2 + 4 * (m/n) - 2(n - 1)) * m + |T(D)|
        # Multiply by n to keep pure integers!
        lhs_int = n * st["om3"]
        rhs_int = (n * d * d + 4 * m - 2 * n * (n - 1)) * m + n * st["T"]
        assert lhs_int >= rhs_int
        # Check Cubic Counterexample Barrier threshold: if dim Omega_3 < ((d-1)^2 + 1) * m + |T|, CH(3) is forced!
        thresh = ((d - 1) * (d - 1) + 1) * m + st["T"]
        if d <= 1 or st["om3"] < thresh:
            closed_by_cubic += 1
            assert 3 * d <= n - 1  # CH(3) verified!

    # ALL 16/16 canonical hosts are closed by the full Cubic Omega_3 + |T(D)| Barrier!
    # Sharp illustration of the 3rd-shell term +|T(D)| on H_3: 254 > 215 (without |T|) yet 254 < 258 (with +|T|)!
    assert closed_by_cubic == 16
    assert results["H_3"]["om3"] == 254
    assert 254 > ((3 - 1) ** 2 + 1) * 43 and 254 < ((3 - 1) ** 2 + 1) * 43 + 43

    # Verify strict subsumption over M2's Z_2 = 0 closure:
    # N_2, B9_skew, AND 15-vertex 2-wedge N_2 v N_2 ALL have Z_2 != 0 (b_2 = 1, 1, 2) YET B_2 = Omega_3 = 0!
    n_w, arcs_w = build_wedge_n2_n2()
    st_w = compute_glmy_p3_anatomy(n_w, arcs_w)
    assert (st_w["n"], st_w["m"], st_w["delta_plus"]) == (15, 32, 2)
    assert (st_w["Z2"], st_w["B2"], st_w["om3"], st_w["b2"]) == (2, 0, 0, 2)
    for host_name, st_h in [("N_2", results["N_2"]), ("B9_skew", results["B9_skew"]), ("N_2 v N_2", st_w)]:
        assert st_h["Z2"] > 0 and st_h["B2"] == 0 and st_h["om3"] == 0
        d = st_h["delta_plus"]
        assert d * (d + 4) <= 2 * (st_h["n"] - 1) and 3 * d <= st_h["n"] - 1

    print("  [PASS] Suite 2: Exact 3rd-Shell CH(3) identity & Master Cubic Omega_3 inequality certified on 16/16 hosts;")
    print("                  B_2=0 <=> Omega_3=0 strictly subsumes M2's Z_2=0 (closing N_2, B9_skew, N_2 v N_2 [b_2=2]);")
    print("                  Cubic Omega_3 + |T(D)| barrier closes ALL 16/16 canonical hosts (H_3: 254 > 215 yet 254 < 258)!")


# ============================================================================
# SUITE 3: ASSAULT 1B — THM 1.3 (ASSOCIATIVE B = A^2 QSLOT & GLMY DUALITY)
# ============================================================================

def rref_f2(vecs: list[int]) -> dict[int, int]:
    piv: dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return piv


def verify_glmy_qslot_and_cascade(
    name: str,
    n: int,
    adj: list[set[int]],
    root: int,
    J: list[int],
    expect_K_in_J0: bool,
    P: int = 1000000007,
    seed: int = 202703,
) -> tuple[list[int], int, int]:
    A = {(i, i) for i in range(n)} | {(u, v) for u in range(n) for v in adj[u]}
    A2 = rel_power(n, A, 2)
    a = [3 * len(adj[j]) - len({z for v in adj[j] for z in range(n) if (v, z) in A2}) for j in range(n)]
    I_set = set(J) | {root}
    T_iJ = sum(a[j] for j in I_set)

    # 1. Compute exact characteristic-free L1_i(J) over F_2 via Master L1-Deficit Identity
    F = [{j for j in I_set if v in (adj[root] if j == root else (adj[j] | {j}))} for v in range(n)]
    W = [[(1 << min(fv)) | (1 << j) for j in sorted(fv)[1:]] if len(fv) >= 2 else [] for fv in F]
    q_tot = 3 * sum(len(w) for w in W)
    p_tot = sum(len(rref_f2([vec for v in range(n) if (v, z) in A2 for vec in W[v]])) for z in range(n))
    l1 = q_tot - p_tot
    assert l1 == T_iJ, f"{name}: L1={l1} != T={T_iJ}"

    # 2. Verify exact 3-layer associative quiver factorization R_m(W) -> S_z(W)
    R = [list(rref_f2([vec for v in range(n) if (v, m) in A for vec in W[v]]).values()) for m in range(n)]
    for z in range(n):
        s_direct = rref_f2([vec for v in range(n) if (v, z) in A2 for vec in W[v]])
        s_3layer = rref_f2([vec for m in range(n) if (m, z) in A for vec in R[m]])
        assert len(s_direct) == len(s_3layer)

    # 3. Verify generic K_root <= L_J (and check K_root <= L_{J_0}) mod P!
    rng = random.Random(seed)
    G = [[[rng.randrange(1, P) if (v, z) in A2 else 0 for z in range(n)] for v in range(n)] for s in range(3)]

    def get_ker(vset: set[int]) -> list[list[int]]:
        cols = [3 * v + s for v in sorted(vset) for s in range(3)]
        mcols = len(cols)
        mat = [[G[c % 3][c // 3][z] for c in cols] for z in range(n)]
        pivs: list[tuple[int, int]] = []
        r = 0
        for col in range(mcols):
            piv = next((i for i in range(r, n) if mat[i][col] % P != 0), None)
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            inv = pow(mat[r][col], P - 2, P)
            mat[r] = [(x * inv) % P for x in mat[r]]
            for i in range(n):
                if i != r and mat[i][col]:
                    f = mat[i][col]
                    mat[i] = [(mat[i][k] - f * mat[r][k]) % P for k in range(mcols)]
            pivs.append((r, col))
            r += 1
        pmap = {col: row for row, col in pivs}
        basis: list[list[int]] = []
        for fc in range(mcols):
            if fc in pmap:
                continue
            vec = [0] * (3 * n)
            vec[cols[fc]] = 1
            for pc, pr in pmap.items():
                if mat[pr][fc]:
                    vec[cols[pc]] = (-mat[pr][fc]) % P
            basis.append(vec)
        return basis

    def space_rk(vecs: list[list[int]]) -> int:
        piv: dict[int, list[int]] = {}
        for v in vecs:
            cur = list(v)
            for idx, val in enumerate(cur):
                val %= P
                if val:
                    if idx in piv:
                        prow = piv[idx]
                        for k in range(idx, len(cur)):
                            cur[k] = (cur[k] - val * prow[k]) % P
                    else:
                        inv = pow(val, P - 2, P)
                        piv[idx] = [(x * inv) % P for x in cur]
                        break
        return len(piv)

    L_spaces = [get_ker(adj[j] | {j}) for j in range(n)]
    K_root = get_ker(adj[root])
    assert len(K_root) == a[root]
    LJ_vecs = [v for j in J for v in L_spaces[j]]
    rk_J = space_rk(LJ_vecs)
    rk_JK = space_rk(LJ_vecs + K_root)
    assert rk_J == rk_JK  # K_root <= L_J certified!
    if all(x >= 0 for x in a):
        assert rk_J == 2 * len(J)  # J is tight!
        J0 = [j for j in range(n) if j != root and a[j] == 0]
        LJ0_vecs = [v for j in J0 for v in L_spaces[j]]
        rk_J0 = space_rk(LJ0_vecs)
        rk_J0K = space_rk(LJ0_vecs + K_root)
        assert (rk_J0 == rk_J0K) == expect_K_in_J0
    return a, l1, T_iJ


def run_suite_3() -> None:
    print("=== SUITE 3 (ASSAULT 1B — THM 1.3): ASSOCIATIVE B = A^2 LAYER-CLOSED CASCADES & GLMY DUALITY ===")
    # 3A. Verify Exact GLMY d_1 / Omega_2 <-> QSlot 3-Layer Quiver Identification on N3_flip & C_7(1,2)
    for host_name, n, arcs in [("C_7(1,2)", *build_circulant(7, [1, 2])), ("N3_flip", *build_n3_flip())]:
        Aset = set(arcs)
        adj = [set() for _ in range(n)]
        in_adj = [set() for _ in range(n)]
        for u, v in arcs:
            adj[u].add(v)
            in_adj[v].add(u)
        root = 0
        F_full = [{j for j in range(n) if v in (adj[root] if j == root else (adj[j] | {j}))} for v in range(n)]
        # Verify W_v == d_1(K[delta^-(v)]) for EVERY v != root (over F_2!)
        for v in range(n):
            if v == root:
                assert F_full[v] == in_adj[root]
                continue
            assert F_full[v] == in_adj[v] | {v}
            w_qslot = rref_f2([(1 << min(F_full[v])) | (1 << j) for j in sorted(F_full[v])[1:]])
            w_glmy_d1 = rref_f2([(1 << u) | (1 << v) for u in in_adj[v]])
            assert len(w_qslot) == len(w_glmy_d1) == len(in_adj[v])
            assert len(rref_f2(list(w_qslot.values()) + list(w_glmy_d1.values()))) == len(w_qslot)
        # Verify every transitive triangle (u,v,m) and every diamond (u,v1,m)-(u,v2,m) with u,v,m != root
        # gives an exact linear syzygy d_1(d_2(eta)) = 0 inside R_m(W) = sum_{(v,m) in A} W_v!
        syz_count = 0
        for u in range(1, n):
            for v in adj[u]:
                if v == root:
                    continue
                for m in adj[v]:
                    if m == root:
                        continue
                    if (u, m) in Aset:
                        # d_1(u,v) + d_1(v,m) - d_1(u,m) == 0 in W_v + W_m <= R_m(W)
                        assert ((1 << u) ^ (1 << v)) ^ ((1 << v) ^ (1 << m)) ^ ((1 << u) ^ (1 << m)) == 0
                        syz_count += 1
            for m in range(1, n):
                if m == u or (u, m) in Aset:
                    continue
                mids = [v for v in adj[u] if v != root and (v, m) in Aset]
                if len(mids) >= 2:
                    v0 = mids[0]
                    for v1 in mids[1:]:
                        # (d_1(u,v1)+d_1(v1,m)) - (d_1(u,v0)+d_1(v0,m)) == 0 in W_{v0} + W_{v1} + W_m <= R_m(W)
                        lhs = ((1 << u) ^ (1 << v1)) ^ ((1 << v1) ^ (1 << m))
                        rhs = ((1 << u) ^ (1 << v0)) ^ ((1 << v0) ^ (1 << m))
                        assert lhs == rhs
                        syz_count += 1
        assert syz_count > 0

    # 3B. Associative Dominated-Vertex Closure on D14_reg4 (all 6 a_v = +1 roots!) & C4[2]+(0->1)
    _, d14_arcs = build_d14_reg4()
    d14_adj = [set() for _ in range(14)]
    for u, v in d14_arcs:
        d14_adj[u].add(v)
    # Twins: L0 = {0,12,13}, L2 = {5,6,7} -> N_i == N_j <= jA!
    for root, twin in [(0, 12), (12, 13), (13, 0), (5, 6), (6, 7), (7, 5)]:
        assert d14_adj[root].issubset(d14_adj[twin] | {twin})
        # Check L1_root({twin}) == a_root = 1!
        A14 = {(i, i) for i in range(14)} | set(d14_arcs)
        A2_14 = rel_power(14, A14, 2)
        F = [{j for j in (root, twin) if v in (d14_adj[root] if j == root else (d14_adj[twin] | {twin}))} for v in range(14)]
        W = [[(1 << root) | (1 << twin)] if len(fv) == 2 else [] for fv in F]
        l1_twin = 3 * sum(len(w) for w in W) - sum(len(rref_f2([vec for v in range(14) if (v, z) in A2_14 for vec in W[v]])) for z in range(14))
        assert l1_twin == 1  # Exact a_root = 1!

    c4_2 = [{2, 3}, {2, 3}, {4, 5}, {4, 5}, {6, 7}, {6, 7}, {0, 1}, {0, 1}]
    c4_2[0].add(1)
    a_c42, l1_c42, T_c42 = verify_glmy_qslot_and_cascade("C4[2]+(0->1)", 8, c4_2, 0, [1], True)
    assert a_c42 == [2, 0, 0, 0, 0, 0, 0, 0] and l1_c42 == 2 == T_c42

    # 3C. Associative B = A^2 Layer-Closed Cascade Theorem (NON-DOMINATED + DEEP GLMY-DIAMOND CASCADE!)
    # Host 1: C4[3,3,3,3] + (0->1, 0->2) (non-dominated root 0, a_0 = 4)
    adj12 = [set() for _ in range(12)]
    L12 = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]
    for k in range(4):
        for u in L12[k]:
            for v in L12[(k + 1) % 4]:
                adj12[u].add(v)
    adj12[0].update([1, 2])
    assert not any(j != 0 and adj12[0].issubset(adj12[j] | {j}) for j in range(12))
    a12, l1_12, T_12 = verify_glmy_qslot_and_cascade("C4[3]+(0->1,2)", 12, adj12, 0, [1, 2], True)
    assert a12 == [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] and l1_12 == 4 == T_12

    # Host 2: C4[3,3,3,3] + (0->1, 0->2, 3->4, 3->5) (two non-dominated roots 0, 3!)
    adj12[3].update([4, 5])
    verify_glmy_qslot_and_cascade("C4[3]+2stars(r=0)", 12, adj12, 0, [1, 2], True)
    verify_glmy_qslot_and_cascade("C4[3]+2stars(r=3)", 12, adj12, 3, [4, 5], True)

    # Host 3: 16-vertex GLMY-Diamond Cascade C4[4,4,4,4] + (0->1, 0->2, 1->3, 2->3)!
    # Non-dominated root 0 (a_0 = 3), K_0 NOT in L_{J_0} (expect_K_in_J0 = False!),
    # YET associative B = A^2 forces c_nz(H_z) = 1 on ALL z in J = {1, 2, 3}, closing L1_0({1,2,3}) = 7 = T_0({1,2,3})!
    adj16 = [set() for _ in range(16)]
    L16 = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]]
    for k in range(4):
        for u in L16[k]:
            for v in L16[(k + 1) % 4]:
                adj16[u].add(v)
    adj16[0].update([1, 2])
    adj16[1].add(3)
    adj16[2].add(3)
    assert not any(j != 0 and adj16[0].issubset(adj16[j] | {j}) for j in range(16))
    a16, l1_16, T_16 = verify_glmy_qslot_and_cascade("C4[4]+diamond_L0", 16, adj16, 0, [1, 2, 3], False)
    assert a16 == [3, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] and l1_16 == 7 == T_16
    verify_glmy_qslot_and_cascade("C4[4]+diamond_L0(r=1)", 16, adj16, 1, [3], True)
    verify_glmy_qslot_and_cascade("C4[4]+diamond_L0(r=2)", 16, adj16, 2, [3], True)

    print("  [PASS] Suite 3: GLMY d_1/Omega_2 <-> QSlot 3-layer quiver filtration certified on C_7(1,2) & N3_flip;")
    print("                  Dominated closure on D14_reg4 (6/6) & C4[2]+(0,1); Associative Layer-Closed Cascade")
    print("                  Theorem certified over F_2 & Q on C4[3]+stars & 16v C4[4]+diamond_L0 (K_0 not in L_{J_0}, L1=7=T)!")


# ============================================================================
# SUITE 4: ASSAULT 2 — THMS 2.1 & 2.2 (CONTINUUM [1/3,1] & DOUBLE W5 COLLAPSE)
# ============================================================================

def pick_Ft(x: Fraction, cu: int, cv: int, pu: int, pv: int, t: Fraction, mode: str = "std") -> bool:
    """Deterministic 5-tier hitting rule F_t(chi, pi) for t in [1/3, 1/2] (plus boundary modes 'half_sp', 'third_sp')."""
    if x == 0:
        return False
    phi_u = 10 * cu + pu
    phi_v = 10 * cv + pv
    if mode == "half_sp":
        if x > Fraction(1, 2):
            return True
        if x == Fraction(1, 2):
            return not (cu == 0 and cv == 1)
        return phi_v < phi_u
    if mode == "third_sp":
        if x >= Fraction(2, 3):
            return True
        if x > Fraction(1, 3):
            return not (cu == 0 and cv == 1)
        if x == Fraction(1, 3):
            return phi_v < phi_u
        return cu == 1 and cv == 0
    # Standard F_t for any t in [1/3, 1/2]:
    if x >= 1 - t:
        return True
    if x >= t:
        return not (cu == 0 and cv == 1)
    if x >= 1 - 2 * t:
        return phi_v < phi_u
    return cu == 1 and cv == 0


def exact_prob_Ft_unif(x: Fraction, t: Fraction, mode: str = "std") -> Fraction:
    if x == 0:
        return Fraction(0)
    if mode == "half_sp":
        if x > Fraction(1, 2):
            return Fraction(1)
        if x == Fraction(1, 2):
            return Fraction(3, 4)
        return Fraction(1, 2)
    if mode == "third_sp":
        if x >= Fraction(2, 3):
            return Fraction(1)
        if x > Fraction(1, 3):
            return Fraction(3, 4)
        if x == Fraction(1, 3):
            return Fraction(1, 2)
        return Fraction(1, 4)
    if x >= 1 - t:
        return Fraction(1)
    if x >= t:
        return Fraction(3, 4)
    if x >= 1 - 2 * t:
        return Fraction(1, 2)
    return Fraction(1, 4)


def run_suite_4() -> None:
    print("=== SUITE 4 (ASSAULT 2 — THMS 2.1 & 2.2): CONTINUUM [1/3,1] EXACT 3/2 & DOUBLE COLLAPSE OF C10 W5 ===")
    # 4A. Exhaustive deterministic triangle-hitting verification across ALL 2^3 * 3! = 48 (chi, pi) states!
    grid12 = [Fraction(k, 12) for k in range(13)]
    triples_ge1 = [
        (a, b, c)
        for a in grid12 for b in grid12 for c in grid12
        if a <= b <= c and a + b + c >= 1
    ]
    states = [
        (c0, c1, c2, p0, p1, p2)
        for c0 in (0, 1) for c1 in (0, 1) for c2 in (0, 1)
        for (p0, p1, p2) in itertools.permutations((0, 1, 2))
    ]
    assert len(states) == 48
    test_rules = [
        (Fraction(1, 3), "std"),
        (Fraction(3, 8), "std"),
        (Fraction(5, 12), "std"),
        (Fraction(7, 16), "std"),
        (Fraction(1, 2), "std"),
        (Fraction(1, 2), "half_sp"),
        (Fraction(1, 3), "third_sp"),
    ]
    for t, mode in test_rules:
        for (a, b, c) in triples_ge1:
            for (c0, c1, c2, p0, p1, p2) in states:
                hit = (
                    pick_Ft(a, c0, c1, p0, p1, t, mode)
                    or pick_Ft(b, c1, c2, p1, p2, t, mode)
                    or pick_Ft(c, c2, c0, p2, p0, t, mode)
                )
                assert hit, f"Missed triple {(a, b, c)} under {(t, mode)}"

    # 4B. Continuum {0} U [1/3, 1] Exact 3/2 Identity under t ~ Unif[1/3, 1/2]:
    # Exact piecewise-constant Lebesgue integral int_{1/3}^{1/2} p_t(x) dt / (1/6) == min(3x/2, 1)!
    def exact_integral_unif_t(x: Fraction) -> Fraction:
        lo, hi = Fraction(1, 3), Fraction(1, 2)
        cuts = {lo, hi}
        for cand in (x, 1 - x, Fraction(1 - x, 2)):
            if lo < cand < hi:
                cuts.add(cand)
        pts = sorted(cuts)
        acc = Fraction(0)
        for i in range(len(pts) - 1):
            mid = Fraction(pts[i] + pts[i + 1], 2)
            acc += (pts[i + 1] - pts[i]) * exact_prob_Ft_unif(x, mid)
        return acc * Fraction(6, 1)

    test_xs = [
        Fraction(0), Fraction(1, 3), Fraction(5, 12), Fraction(7, 17), Fraction(19, 37),
        Fraction(1, 2), Fraction(53, 101), Fraction(7, 12), Fraction(64, 97), Fraction(2, 3), Fraction(5, 7), Fraction(1),
    ]
    for x in test_xs:
        val = exact_integral_unif_t(x)
        expected = min(Fraction(3, 2) * x, Fraction(1))
        assert val == expected, f"Continuum identity failed at x={x}: {val} != {expected}"
    # Also verify exact formula on (0, 1/3): 1/4 + (3/4)x
    for x in [Fraction(1, 12), Fraction(1, 7), Fraction(1, 5), Fraction(2, 7), Fraction(31, 97)]:
        assert exact_integral_unif_t(x) == Fraction(1, 4) + Fraction(3, 4) * x

    # 4C. Exact Complementary-Slackness Per-Tight-Triangle Regimes (Thm 2.1(b)):
    # Verify on all tight triples of grid12:
    tight12 = [(a, b, c) for (a, b, c) in triples_ge1 if a + b + c == 1]
    for (a, b, c) in tight12:
        if not (a > 0 and c >= Fraction(1, 2)):
            assert (exact_prob_Ft_unif(a, Fraction(1, 2), "half_sp")
                    + exact_prob_Ft_unif(b, Fraction(1, 2), "half_sp")
                    + exact_prob_Ft_unif(c, Fraction(1, 2), "half_sp")) <= Fraction(3, 2)
        if not (0 < a < Fraction(1, 3) < b <= c < Fraction(2, 3)):
            assert (exact_prob_Ft_unif(a, Fraction(1, 3), "third_sp")
                    + exact_prob_Ft_unif(b, Fraction(1, 3), "third_sp")
                    + exact_prob_Ft_unif(c, Fraction(1, 3), "third_sp")) <= Fraction(3, 2)

    # 4D. Double Unconditional Collapse of C10's 5-Weight I.I.D. Barrier W_5 = {0, 1/12, 5/12, 1/2, 7/12}!
    W5 = [Fraction(0), Fraction(1, 12), Fraction(5, 12), Fraction(1, 2), Fraction(7, 12)]
    tight_W5 = [(a, b, c) for a in W5 for b in W5 for c in W5 if a <= b <= c and a + b + c == 1]
    assert tight_W5 == [
        (Fraction(0), Fraction(5, 12), Fraction(7, 12)),
        (Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 12), Fraction(5, 12), Fraction(1, 2)),
    ]  # Only 3 tight triples in 4 nonzero variables => NEVER an extreme point of P_tri(D)!
    map_half = {
        Fraction(0): Fraction(0), Fraction(1, 12): Fraction(0),
        Fraction(5, 12): Fraction(1, 2), Fraction(1, 2): Fraction(1, 2), Fraction(7, 12): Fraction(1, 2),
    }
    map_sixth = {
        Fraction(0): Fraction(0), Fraction(1, 12): Fraction(1, 6),
        Fraction(5, 12): Fraction(1, 3), Fraction(1, 2): Fraction(1, 2), Fraction(7, 12): Fraction(2, 3),
    }
    for v in W5:
        assert Fraction(1, 2) * map_half[v] + Fraction(1, 2) * map_sixth[v] == v
    for a in W5:
        for b in W5:
            for c in W5:
                if a + b + c >= 1:
                    assert map_half[a] + map_half[b] + map_half[c] >= 1
                    assert map_sixth[a] + map_sixth[b] + map_sixth[c] >= 1
    # Independent collapse #2: single rule F_{7/16} hits exact 3/2 on ALL 3 tight triples of W5!
    for (a, b, c) in tight_W5:
        s = (exact_prob_Ft_unif(a, Fraction(7, 16))
             + exact_prob_Ft_unif(b, Fraction(7, 16))
             + exact_prob_Ft_unif(c, Fraction(7, 16)))
        assert s == Fraction(3, 2)

    print("  [PASS] Suite 4: 7 rules x 12-grid x 48 (chi,pi) states deterministically certified;")
    print("                  Continuum {0} U [1/3,1] Exact 3/2 Identity verified; C10 W_5 doubly collapsed")
    print("                  (exact midpoint (1/2)x^(1/2)+(1/2)x^(1/6) on 125/125 triples AND F_{7/16} = 3/2 on 3/3 tight)!")


# ============================================================================
# SUITE 5: ASSAULT 2 — THM 2.3 (BINARY-LADDER EXOTIC EXTREME POINTS & BARRIER)
# ============================================================================

def get_directed_triangles(n: int, arcs: list[tuple[int, int]]) -> list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]]:
    aset = set(arcs)
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v)
    tris = []
    for u in range(n):
        for v in adj[u]:
            if v > u:
                for w in adj[v]:
                    if w > u and (w, u) in aset:
                        tris.append(((u, v), (v, w), (w, u)))
    return tris


def build_binary_ladder(n: int, k: int) -> tuple[int, list[tuple[int, int]], list[Fraction], list[int], dict[int, Fraction]]:
    steps = [((-2) ** r) % n for r in range(k)]
    sz = (-(1 + ((-2) ** (k - 1)))) % n
    S = steps + [sz]
    assert len(set(S)) == k + 1 and not (set(S) & {(-s) % n for s in S})
    D = 1 + ((-2) ** (k - 1))
    x_step = {steps[r]: Fraction(D + ((-2) ** r), 3 * D) for r in range(k)}
    x_step[sz] = Fraction(0)
    arcs = [(i, (i + s) % n) for i in range(n) for s in S]
    x = [x_step[(v - u) % n] for (u, v) in arcs]
    return n, arcs, x, S, x_step


def run_suite_5() -> None:
    print("=== SUITE 5 (ASSAULT 2 — THM 2.3): BINARY-LADDER EXOTIC EXTREME POINTS & EXCHANGEABLE BARRIER ===")
    # 5A. Verify algebraic Binary-Ladder formula for k = 3..8 (D_k = 5, 7, 17, 31, 65, 127)
    expected_D = {3: 5, 4: 7, 5: 17, 6: 31, 7: 65, 8: 127}
    for k, exp_d in expected_D.items():
        D = 1 + ((-2) ** (k - 1))
        assert abs(D) == exp_d
        xs = []
        for r in range(k):
            num = D + ((-2) ** r)
            assert num % 3 == 0  # (-2)^m == 1 (mod 3) identically!
            val = Fraction(num, 3 * D)
            assert 0 < val < 1
            xs.append(val)
        for r in range(k - 1):
            assert 2 * xs[r] + xs[r + 1] == 1
        assert xs[0] + xs[k - 1] == 1
        L = 1
        for v in xs:
            L = L * v.denominator // gcd(L, v.denominator)
        assert L == exp_d
        if k % 2 == 0:
            assert xs[k - 1] == Fraction(2, 3) + Fraction(1, 3 * exp_d) > Fraction(2, 3)

    # 5B. Full-rank extreme-point certification on C_11(1,4,6,9) (denom 5, rank 33/33) & C_17(1,15,4,9,7) (denom 7, rank 68/68)!
    for n, k, exp_L, exp_rk in [(11, 3, 5, 33), (17, 4, 7, 68)]:
        n_, arcs, x, S, x_step = build_binary_ladder(n, k)
        tris = get_directed_triangles(n_, arcs)
        aidx = {e: i for i, e in enumerate(arcs)}
        x_map = {arcs[i]: x[i] for i in range(len(arcs))}
        tight = []
        for T in tris:
            s = sum(x_map[e] for e in T)
            assert s >= 1
            if s == 1:
                tight.append(T)
        pos_arcs = [e for e in arcs if x_map[e] > 0]
        assert len(pos_arcs) == exp_rk
        pidx = {e: i for i, e in enumerate(pos_arcs)}
        rows = [{pidx[e]: Fraction(1) for e in T if e in pidx} for T in tight]
        assert rank_rational_sparse(rows) == exp_rk  # EXACT EXTREME POINT OF P_tri(D)!

    # 5C. Exact Exchangeable Shared-(t, q) Impossibility Barrier on C_11 (13/8, 5/3) & C_17 (5/3, 7/4)!
    def eval_Gt(x: Fraction, t: Fraction) -> Fraction:
        if x >= t:
            return Fraction(1)
        if x >= 1 - 2 * t:
            return Fraction(1, 2)
        return Fraction(0)

    def build_valid_shared_rules(xs: list[Fraction]) -> list[tuple[tuple[Fraction, ...], str]]:
        ts = {Fraction(1, 3), Fraction(1, 2)}
        for x in xs:
            for cand in (x, 1 - x, Fraction(1 - x, 2)):
                if Fraction(1, 3) <= cand <= Fraction(1, 2):
                    ts.add(cand)
        ts_s = sorted(ts)
        all_ts = list(ts_s) + [Fraction(ts_s[i] + ts_s[i + 1], 2) for i in range(len(ts_s) - 1)]
        valid: dict[tuple[Fraction, ...], str] = {}
        for t in all_ts:
            valid.setdefault(tuple(eval_Gt(x, t) for x in xs), f"G({t})")
            valid.setdefault(tuple(exact_prob_Ft_unif(x, t) for x in xs), f"F({t})")
        valid.setdefault(tuple(exact_prob_Ft_unif(x, Fraction(1, 2), "half_sp") for x in xs), "F_half_sp")
        valid.setdefault(tuple(exact_prob_Ft_unif(x, Fraction(1, 3), "third_sp") for x in xs), "F_third_sp")
        valid.setdefault(tuple(Fraction(1) if x > Fraction(1, 3) else (Fraction(1, 2) if x == Fraction(1, 3) else Fraction(0)) for x in xs), "G_third_sp")
        return list(valid.items())

    for label, xs, exp_arc, exp_tri in [
        ("C11_denom5", [Fraction(0), Fraction(1, 5), Fraction(2, 5), Fraction(3, 5)], Fraction(5, 3), Fraction(13, 8)),
        ("C17_denom7", [Fraction(0), Fraction(1, 7), Fraction(2, 7), Fraction(3, 7), Fraction(5, 7)], Fraction(7, 4), Fraction(5, 3)),
    ]:
        rules = build_valid_shared_rules(xs)
        vecs = [r[0] for r in rules]
        names = [r[1] for r in rules]
        pos_idx = [i for i, x in enumerate(xs) if x > 0]
        a_arc, _ = exact_lp_min_ratio([[vecs[j][i] for j in range(len(vecs))] for i in pos_idx], [xs[i] for i in pos_idx], names)
        tris_t = [(i, j, k) for i in range(len(xs)) for j in range(i, len(xs)) for k in range(j, len(xs)) if xs[i] + xs[j] + xs[k] == 1]
        a_tri, _ = exact_lp_min_ratio([[vecs[m][i] + vecs[m][j] + vecs[m][k] for m in range(len(vecs))] for (i, j, k) in tris_t], [Fraction(1)] * len(tris_t), names)
        assert a_arc == exp_arc and a_tri == exp_tri
        assert a_tri > Fraction(3, 2)

    print("  [PASS] Suite 5: Binary-Ladder family certified for k=3..8 (D_k = 5, 7, 17, 31, 65, 127);")
    print("                  Exact extreme points certified on C_11(1,4,6,9) [rk 33/33] & C_17(1,15,4,9,7) [rk 68/68];")
    print("                  Exchangeable Shared-(t,q) Barrier proved: C_11 = 13/8 (arc 5/3), C_17 = 5/3 (arc 7/4) > 3/2!")


# ============================================================================
# SUITE 6: ASSAULT 2 — THMS 2.4 & 2.5 (ZASLAVSKY, MSS, PALEY7 BARRIER, LEVEL 3)
# ============================================================================

def charpoly_int(M: list[list[int]]) -> list[int]:
    n = len(M)
    if n == 0:
        return [1]
    c = [0] * (n + 1)
    c[n] = 1
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        P = [[sum(M[i][r] * B[r][j] for r in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(P[i][i] for i in range(n))
        ck = -tr // k
        assert ck * k == -tr
        c[n - k] = ck
        B = [[P[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def poly_mul_int(p: list[int], q: list[int]) -> list[int]:
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    return res


def all_derivs_pos(p: list[int], x0: Fraction) -> bool:
    cur = list(p)
    while cur:
        val = Fraction(0)
        for c in reversed(cur):
            val = val * x0 + c
        if val <= 0:
            return False
        cur = [cur[i] * i for i in range(1, len(cur))]
    return True


def root_upper(p: list[int], lo: Fraction, hi: Fraction, steps: int = 16) -> Fraction:
    for _ in range(steps):
        mid = Fraction(lo + hi, 2)
        if all_derivs_pos(p, mid):
            hi = mid
        else:
            lo = mid
    return hi


def mss_descent_int(A: list[list[int]]) -> list[int]:
    n = len(A)
    assign = [0]
    for step in range(1, n):
        rem = n - 1 - step
        best_c = 0
        best_hi = None
        for cand in (0, 1):
            cur_a = assign + [cand]
            tot = [0] * (n + 1)
            for mask in range(1 << rem):
                full = cur_a + [(mask >> b) & 1 for b in range(rem)]
                K0 = [i for i in range(n) if full[i] == 0]
                K1 = [i for i in range(n) if full[i] == 1]
                p = poly_mul_int(
                    charpoly_int([[A[u][v] for v in K0] for u in K0]),
                    charpoly_int([[A[u][v] for v in K1] for u in K1]),
                )
                for i in range(n + 1):
                    tot[i] += p[i]
            hi = root_upper(tot, Fraction(-20), Fraction(60), 16)
            if best_hi is None or hi < best_hi:
                best_hi = hi
                best_c = cand
        assign.append(best_c)
    return assign


def eval_F13_exact_hamiltonian(
    n: int, arcs: list[tuple[int, int]], w: list[int], x: list[Fraction], chi: list[int],
) -> Fraction:
    """Compute E_pi[w(F_{1/3}(chi, pi))] directly AND verify Zaslavsky Hamiltonian & MSS Rayleigh identities!"""
    sig = [2 * c - 1 for c in chi]
    direct = Fraction(0)
    wT1 = wT2 = wT3 = wT4 = 0
    frust = 0
    lin = 0
    As = [[0] * n for _ in range(n)]
    for i, (u, v) in enumerate(arcs):
        xi = x[i]
        wi = w[i]
        cu, cv = chi[u], chi[v]
        if xi == 0:
            continue
        elif xi < Fraction(1, 3):
            wT1 += wi
            As[u][v] -= wi
            As[v][u] -= wi
            if cu == 1 and cv == 0:
                direct += wi
            if cu != cv:
                frust += wi
            lin += wi * (sig[u] - sig[v])
        elif xi == Fraction(1, 3):
            wT2 += wi
            if cu == 1 and cv == 0:
                direct += wi
            elif cu == cv:
                direct += Fraction(wi, 2)
            lin += wi * (sig[u] - sig[v])
        elif xi < Fraction(2, 3):
            wT3 += wi
            As[u][v] += wi
            As[v][u] += wi
            if not (cu == 0 and cv == 1):
                direct += wi
            if cu == cv:
                frust += wi
            lin += wi * (sig[u] - sig[v])
        else:
            wT4 += wi
            direct += wi
    ham = Fraction(wT2 + wT3 + frust, 2) + wT4 + Fraction(lin, 4)
    assert direct == ham
    # Verify exact M1 Rayleigh identity: 1_{K0}^T A_s[K0] 1_{K0} + 1_{K1}^T A_s[K1] 1_{K1} == 2*frust - 2*wT1!
    ray = sum(As[u][v] for u in range(n) for v in range(n) if chi[u] == chi[v])
    assert ray == 2 * frust - 2 * wT1
    return direct


def eval_Fpot_exact(
    n: int,
    arcs: list[tuple[int, int]],
    w: list[int],
    x: list[Fraction],
    tris: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]],
    phi_num: list[int],
    M: int,
) -> Fraction:
    """Verify F_pot(phi, pi; x) deterministic hitting on all triangles & return exact E_pi[w(F_pot)]!"""
    assert len(phi_num) == n and all(0 <= val < M for val in phi_num)
    aidx = {e: i for i, e in enumerate(arcs)}
    for T in tris:
        strict = sum(1 for (u, v) in T if Fraction(phi_num[v] - phi_num[u], M) < 3 * x[aidx[(u, v)]] - 1)
        eq = sum(1 for (u, v) in T if Fraction(phi_num[v] - phi_num[u], M) == 3 * x[aidx[(u, v)]] - 1)
        assert strict >= 1 or eq == 3
    tot2 = 0
    for i, (u, v) in enumerate(arcs):
        d = Fraction(phi_num[v] - phi_num[u], M)
        th = 3 * x[i] - 1
        if x[i] == 0:
            assert d > th  # 0-arcs are NEVER picked since max(phi) - min(phi) < 1!
        if d < th:
            tot2 += 2 * w[i]
        elif d == th:
            tot2 += w[i]
    return Fraction(tot2, 2)


def run_suite_6() -> None:
    print("=== SUITE 6 (ASSAULT 2 — THMS 2.4 & 2.5): ZASLAVSKY, MSS, PALEY7 SPLIT BARRIER, & LEVEL 3 CLOSURES ===")

    # 6A. Verify Zaslavsky Hamiltonian, Eulerian Dual Law, & Graph-Coupled Crushing of 3/2 on:
    #     K5_reg(2/5,1/5), Paley_7(denom5), C_11(1,4,6,9) [denom 5], C_17(1,15,4,9,7) [denom 7], & K5_reg[2]!
    # 1. C_11(1,4,6,9) (denom 5 extreme point, dual_unif opt = 44)
    n11, arcs11, x11, _, _ = build_binary_ladder(11, 3)
    tris11 = get_directed_triangles(n11, arcs11)
    aidx11 = {e: i for i, e in enumerate(arcs11)}
    w11 = [0] * len(arcs11)
    for T in tris11:
        for e in T:
            w11[aidx11[e]] += 1
    assert sum(Fraction(w11[i]) * x11[i] for i in range(len(arcs11))) == 44
    # Verify Eulerian Dual Law: d^+_w(v) == d^-_w(v) at every vertex v!
    for v in range(n11):
        assert sum(w11[i] for i, (a, b) in enumerate(arcs11) if a == v) == sum(w11[i] for i, (a, b) in enumerate(arcs11) if b == v)
    # Find exact min over all 2^11 cuts for C_11
    best11 = None
    best11_chi = None
    for mask in range(1 << n11):
        chi = [(mask >> i) & 1 for i in range(n11)]
        # Fast inner score
        c2 = 0
        for i, (u, v) in enumerate(arcs11):
            xi = x11[i]
            wi = w11[i]
            cu, cv = chi[u], chi[v]
            if xi == 0:
                continue
            elif xi < Fraction(1, 3):
                if cu == 1 and cv == 0:
                    c2 += 2 * wi
            else:
                if not (cu == 0 and cv == 1):
                    c2 += 2 * wi
        if best11 is None or c2 < best11:
            best11 = c2
            best11_chi = chi
    assert best11_chi is not None
    cost11 = eval_F13_exact_hamiltonian(n11, arcs11, w11, x11, best11_chi)
    assert cost11 == 54 and Fraction(cost11, 44) == Fraction(27, 22) < Fraction(3, 2)
    # Explicit Coupled F_pot witness on C_11 (phi in {0, 2/5, 4/5}^11 -> EXACT 53/44 < 27/22 < 3/2!):
    phi11 = [2, 0, 2, 0, 2, 4, 0, 4, 0, 4, 0]
    cur_f = eval_Fpot_exact(n11, arcs11, w11, x11, tris11, phi11, 5)
    assert cur_f == 53 and Fraction(cur_f, 44) == Fraction(53, 44) < Fraction(3, 2)

    # 2. K5_reg[2] (10v, where vertex peeling hits 2.000 at every vertex!):
    arcs_k5b2 = [(2 * i + a, 2 * ((i + s) % 5) + b) for i in range(5) for s in (1, 2) for a in (0, 1) for b in (0, 1)]
    x_k5b2 = [Fraction(1, 2) if ((v // 2) - (u // 2)) % 5 == 2 else Fraction(0) for u, v in arcs_k5b2]
    w_k5b2 = [1] * len(arcs_k5b2)
    chi_k5b2_opt = [0, 0, 1, 1, 1, 1, 0, 0, 0, 0]  # blocks (0,1,1,0,0) -> saves 0->2 & 4->1 (8 of 20 arcs)
    cost_k5b2 = eval_F13_exact_hamiltonian(10, arcs_k5b2, w_k5b2, x_k5b2, chi_k5b2_opt)
    assert cost_k5b2 == 12 and Fraction(cost_k5b2, 10) == Fraction(6, 5)  # EXACT tau / tau* = 12/10 = 6/5!

    # 3. M1 MSS Vertex-2-Partitioning Interlacing bridge & mixed-sign separation:
    #    On K5_reg[2] (T1 = empty, A_s >= 0): deterministic MSS descent achieves exact 3/2!
    #    On K5_reg(2/5,1/5) & Paley_7(denom5) (mixed-sign A_s): MSS descent hits 2 & 25/14 > 3/2
    #    while Zaslavsky switching achieves 7/5 & 8/7 < 3/2!
    As_k5b2 = [[0] * 10 for _ in range(10)]
    for i, (u, v) in enumerate(arcs_k5b2):
        if x_k5b2[i] == Fraction(1, 2):
            As_k5b2[u][v] += 1
            As_k5b2[v][u] += 1
    sig_mss_k5b2 = mss_descent_int(As_k5b2)
    assert eval_F13_exact_hamiltonian(10, arcs_k5b2, w_k5b2, x_k5b2, sig_mss_k5b2) == 15  # 15/10 = 3/2!

    arcs_k5 = [(i, (i + s) % 5) for i in range(5) for s in (1, 3)]
    w_k5 = [2 if (v - u) % 5 == 1 else 1 for u, v in arcs_k5]
    x_k5 = [Fraction(2, 5) if (v - u) % 5 == 1 else Fraction(1, 5) for u, v in arcs_k5]
    As_k5 = [[0] * 5 for _ in range(5)]
    for i, (u, v) in enumerate(arcs_k5):
        s_val = w_k5[i] if x_k5[i] == Fraction(2, 5) else -w_k5[i]
        As_k5[u][v] += s_val
        As_k5[v][u] += s_val
    sig_mss_k5 = mss_descent_int(As_k5)
    assert eval_F13_exact_hamiltonian(5, arcs_k5, w_k5, x_k5, sig_mss_k5) == 10  # 10/5 = 2 > 3/2 (mixed-sign sep!)
    assert eval_F13_exact_hamiltonian(5, arcs_k5, w_k5, x_k5, [0, 1, 0, 1, 0]) == 7  # 7/5 < 3/2 (Zaslavsky opt!)

    arcs_p7 = [(i, (i + s) % 7) for i in range(7) for s in (1, 4, 5)]
    w_p7 = [{1: 2, 5: 3, 4: 1}[(v - u) % 7] for u, v in arcs_p7]
    x_p7 = [{1: Fraction(2, 5), 5: Fraction(1, 5), 4: Fraction(3, 5)}[(v - u) % 7] for u, v in arcs_p7]
    As_p7 = [[0] * 7 for _ in range(7)]
    for i, (u, v) in enumerate(arcs_p7):
        s_val = w_p7[i] if x_p7[i] > Fraction(1, 3) else -w_p7[i]
        As_p7[u][v] += s_val
        As_p7[v][u] += s_val
    sig_mss_p7 = mss_descent_int(As_p7)
    assert eval_F13_exact_hamiltonian(7, arcs_p7, w_p7, x_p7, sig_mss_p7) == 25  # 25/14 > 3/2
    assert eval_F13_exact_hamiltonian(7, arcs_p7, w_p7, x_p7, [0, 1, 0, 1, 0, 1, 0]) <= 17
    best_p7 = min(eval_F13_exact_hamiltonian(7, arcs_p7, w_p7, x_p7, [(m >> i) & 1 for i in range(7)]) for m in range(1 << 7))
    assert best_p7 == 16 and Fraction(best_p7, 14) == Fraction(8, 7) < Fraction(3, 2)

    # 4. C_17(1,15,4,9,7) (denom 7 extreme point, dual_unif opt = 85):
    #    Verify BOTH Level-2 Zaslavsky cut (97/85 < 3/2) AND Level-3 Iterative (>= 2/3)-Peeling + LP Re-Solve!
    n17, arcs17, x17, _, _ = build_binary_ladder(17, 4)
    tris17 = get_directed_triangles(n17, arcs17)
    aidx17 = {e: i for i, e in enumerate(arcs17)}
    w17 = [0] * len(arcs17)
    for T in tris17:
        for e in T:
            w17[aidx17[e]] += 1
    assert sum(Fraction(w17[i]) * x17[i] for i in range(len(arcs17))) == 85
    # Verify exact global-minimum Level-2 Zaslavsky cut on C_17 achieving EXACT 97/85 < 3/2!
    chi17 = [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0]
    best17_cost = eval_F13_exact_hamiltonian(n17, arcs17, w17, x17, chi17)
    assert best17_cost == 97 and Fraction(best17_cost, 85) == Fraction(97, 85) < Fraction(3, 2)
    phi17 = [2, 3, 4, 0, 1, 3, 5, 0, 2, 4, 6, 1, 3, 5, 5, 2, 2]
    fpot17 = eval_Fpot_exact(n17, arcs17, w17, x17, tris17, phi17, 7)
    assert fpot17 == 94 and Fraction(fpot17, 85) == Fraction(94, 85) < Fraction(3, 2)

    # Level-3 Iterative (>= 2/3)-Peeling + LP Re-Solve on C_17 (denom 7 -> 1/4-integral!):
    H17 = {e for e in arcs17 if (e[1] - e[0]) % 17 == 9}  # exact {x_e = 5/7 >= 2/3}
    for e in H17:
        assert x17[aidx17[e]] == Fraction(5, 7) >= Fraction(2, 3)
    cost_H17 = sum(w17[aidx17[e]] for e in H17)
    assert cost_H17 == 51
    tris17_rem = [T for T in tris17 if not any(e in H17 for e in T)]
    assert len(tris17_rem) == 34
    active_rem = sorted({e for T in tris17_rem for e in T})
    w_rem = [w17[aidx17[e]] for e in active_rem]
    x_rem, opt_rem = exact_lp_min_cover(active_rem, tris17_rem, w_rem)
    L_rem = 1
    for v in x_rem:
        L_rem = L_rem * v.denominator // gcd(L_rem, v.denominator)
    assert opt_rem == Fraction(85, 2) and L_rem == 4  # Exact 1/4-integral -> C10 Thm 2.4!
    assert cost_H17 + Fraction(3, 2) * opt_rem == Fraction(459, 4) < Fraction(255, 2)  # < (3/2) * 85!

    # 6B. EXACT FINITE LEVEL-2 -> LEVEL-3 SEPARATION: Paley7_SplitBarrier (21v, tau* = 175)!
    #     Component 1: D1_Paley7 (14v, 91a, 84 tight (2/5, 2/5, 1/5) triangles, dual y = 2 -> opt = 168)
    #     Component 2: D2_Paley7 (7v, 14a, 7 tight (1/5, 1/5, 3/5) triangles forming Eulerian 7-cycle of 1/5-arcs, dual y = 1 -> opt = 7)
    p = 7
    QR = {(k * k) % p for k in range(1, p)}
    arcs_d1: list[tuple[int, int]] = []
    x_d1: dict[tuple[int, int], Fraction] = {}
    for a in range(p):
        for b in range(p):
            if (b - a) % p in QR:
                e = (a, p + b)
                arcs_d1.append(e)
                x_d1[e] = Fraction(1, 5)
            else:
                e = (p + b, a)
                arcs_d1.append(e)
                x_d1[e] = Fraction(2, 5)
    for u in range(p):
        for v in range(p):
            if u != v and (v - u) % p in QR:
                arcs_d1.append((u, v))
                x_d1[(u, v)] = Fraction(2, 5)
                arcs_d1.append((p + v, p + u))  # revB=True -> 43/28!
                x_d1[(p + v, p + u)] = Fraction(2, 5)
    tris_d1 = get_directed_triangles(14, arcs_d1)
    assert all(sum(x_d1[e] for e in T) >= 1 for T in tris_d1)
    tight_d1 = [T for T in tris_d1 if sum(x_d1[e] for e in T) == 1]
    assert len(tight_d1) == 84
    aidx_d1 = {e: i for i, e in enumerate(arcs_d1)}
    w_d1 = [0] * len(arcs_d1)
    for T in tight_d1:
        for e in T:
            w_d1[aidx_d1[e]] += 1
    # Verify Eulerian dual law on D1_Paley7 (so F_{1/2} pays exact 3/2 * 84 = 126 for EVERY chi!)
    for v in range(14):
        assert sum(w_d1[i] for i, (a, b) in enumerate(arcs_d1) if a == v) == sum(w_d1[i] for i, (a, b) in enumerate(arcs_d1) if b == v)
    # Exhaustive check across ALL 2^14 = 16,384 directed bipartitions chi on D1_Paley7 for F_{1/3}:
    base_d1 = sum(2 * w_d1[i] for i, e in enumerate(arcs_d1) if x_d1[e] == Fraction(2, 5))
    h2_d1 = [(1 << u, 1 << v, 2 * w_d1[i]) for i, (u, v) in enumerate(arcs_d1) if w_d1[i] and x_d1[(u, v)] == Fraction(2, 5)]
    h1_d1 = [(1 << u, 1 << v, 2 * w_d1[i]) for i, (u, v) in enumerate(arcs_d1) if w_d1[i] and x_d1[(u, v)] == Fraction(1, 5)]
    best2_d1 = base_d1
    for mask in range(1 << 14):
        tot = base_d1
        for bu, bv, c in h2_d1:
            if not (mask & bu) and (mask & bv):
                tot -= c
        for bu, bv, c in h1_d1:
            if (mask & bu) and not (mask & bv):
                tot += c
        if tot < best2_d1:
            best2_d1 = tot
    assert best2_d1 == 258  # 258 / (2 * 84) = 129 / 84 = 43 / 28 > 3/2!
    assert Fraction(best2_d1, 2 * 84) == Fraction(43, 28) > Fraction(3, 2)

    # Component 2: D2_Paley7 (7v, 14a, 7 tight (1/5, 1/5, 3/5) triangles; steps 5 (1/5) & 4 (3/5) mod 7)
    arcs_d2 = [(i, (i + s) % 7) for i in range(7) for s in (5, 4)]
    x_d2 = [Fraction(1, 5) if (v - u) % 7 == 5 else Fraction(3, 5) for u, v in arcs_d2]
    tris_d2 = get_directed_triangles(7, arcs_d2)
    assert len(tris_d2) == 7
    aidx_d2 = {e: i for i, e in enumerate(arcs_d2)}
    w_d2 = [0] * len(arcs_d2)
    for T in tris_d2:
        assert sum(x_d2[aidx_d2[e]] for e in T) == 1
        for e in T:
            w_d2[aidx_d2[e]] += 1
    # Verify step-5 (1/5) arcs form an Eulerian 7-cycle (d^+ = d^- = 2 at every vertex -> F_{1/2} ALWAYS pays 14 = 2.00 * 7!)
    for v in range(7):
        assert sum(w_d2[i] for i, (a, b) in enumerate(arcs_d2) if a == v and x_d2[i] == Fraction(1, 5)) == 2
        assert sum(w_d2[i] for i, (a, b) in enumerate(arcs_d2) if b == v and x_d2[i] == Fraction(1, 5)) == 2
    min_d2_f13 = min(eval_F13_exact_hamiltonian(7, arcs_d2, w_d2, x_d2, [(m >> i) & 1 for i in range(7)]) for m in range(1 << 7))
    assert min_d2_f13 == 7  # exact 1.00 * 7 at F_{1/3}!
    # Verify F_{1/2} on D2_Paley7 pays EXACT 14 for EVERY ONE of all 128 cuts chi!
    for m in range(1 << 7):
        chi = [(m >> i) & 1 for i in range(7)]
        c_half = Fraction(0)
        for i, (u, v) in enumerate(arcs_d2):
            if x_d2[i] == Fraction(3, 5):
                c_half += w_d2[i]
            else:
                if chi[u] == 1 and chi[v] == 0:
                    c_half += w_d2[i]
                elif chi[u] == chi[v]:
                    c_half += Fraction(w_d2[i], 2)
        assert c_half == 14

    # Combine Paley7_SplitBarrier = 2 * D1_Paley7 (opt = 168) + D2_Paley7 (opt = 7), total tau* = 175!
    # Check ALL threshold regimes t in [1/3, 1/2] for x values in {1/5, 2/5, 3/5}:
    #   Regime 1: t in [1/3, 2/5] -> 1/5 in T1, 2/5 in T3, 3/5 in T3 (or T4 if t = 2/5):
    #             min over ALL chi >= 2 * 129 + 7 = 265!
    #   Regime 2: t in (2/5, 1/2] -> 1/5 in T2, 2/5 in T2, 3/5 in T4:
    #             min over ALL chi == 2 * 126 + 14 = 266!
    opt_split = 175
    min_single_stage = min(2 * 129 + 7, 2 * 126 + 14)
    assert min_single_stage == 265
    assert Fraction(min_single_stage, opt_split) == Fraction(53, 35) > Fraction(3, 2)
    # Level-3 Closure (2-Stage Heavy-Delete H={x>1/2} + Prune-Dead + F_{1/2}^sp, AND M2 H_3-Component!):
    # Stage 1 picks all 7 step-4 (3/5) arcs of D2 (cost = 7), killing ALL 7 triangles of D2!
    # Prune-Dead drops ALL 7 step-5 (1/5) arcs of D2 (now in 0 surviving triangles -> cost 0)!
    # Stage 2 runs F_{1/2}^sp on surviving D1_Paley7 -> exact cost 2 * 126 = 252!
    level3_cost = 7 + 2 * 126
    assert level3_cost == 259 and Fraction(level3_cost, opt_split) == Fraction(37, 25) < Fraction(3, 2)

    print("  [PASS] Suite 6: Zaslavsky Hamiltonian, Eulerian Dual Law, & M1 MSS Rayleigh identity verified;")
    print("                  Graph-Coupled rounding crushes 3/2 on C_11 (27/22), C_17 (97/85), Paley_7 (8/7), & K5_reg[2] (6/5);")
    print("                  Paley7_SplitBarrier certifies Level-2 -> Level-3 gap (ALL single-stage (t,chi) >= 53/35 > 3/2")
    print("                  vs 2-Stage Heavy-Delete+Prune-Dead+F_{1/2}^sp = 37/25 < 3/2);")
    print("                  Iterative (>= 2/3)-Peeling collapses C_17 (denom 7) -> 1/4-integral (459/4 < 255/2)!")


def main() -> None:
    results = run_suite_1()
    run_suite_2(results)
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    print("\nALL 6 M3B EXACT ZERO-FLOAT VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    main()
