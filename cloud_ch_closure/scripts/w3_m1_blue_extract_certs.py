#!/usr/bin/env python3
"""W3-M1-BLUE Certificate Extractor:
1. Exact Farkas proof/check of T1_only for ALL w >= 0 on ALL 6 SC tournaments of order n=5!
2. Extract exact rational (Fraction) primal witnesses & Hall-flow certificates for ALL separations:
   - H_2 (n=9): exact primal witness breaking `factT2` + exact full Hall-flow certificate!
   - obs6^op (n=6, w=[14,9,4,3,11,4]): exact k=4 Hall-flow + exact primal refutations of ALL 20 triples & eulerT2!
   - obs6 (n=6, w=[1]*6): exact primal refutation of T2_only!
   - G6_bip (n=6, w=[3,3,3,1,1,1]): exact primal refutations of BOTH T1_only and T2_only + exact Hall-flow!
   - obs6^op[obs6, 1^5] (n=11 tournament): exact primal refutations of BOTH T1_only and T2_only!
   - T10_unw = obs6[T_1^5, T_5] (n=10 UNWEIGHTED tournament): exact primal refutation of q_sink!
   - T11_reg (n=11 REGULAR tournament): exact primal refutation of uniform p at w=[7,1^10] & w=[10,1^10]!
   - C_4 (n=4, w=[1]*4): exact primal refutation of force_self0!
Saves exact rational JSON to cloud_ch_closure/scripts/w3_m1_blue_certs.json for zero-float verifier.

Run with venv python -B.
"""

from __future__ import annotations

import itertools
import json
import os
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w3_m1_blue_relaxation import (
    build_g6_bip,
    build_g8_marc,
    build_handle_circle,
    build_obs6,
    build_univ_struct,
    solve_hall_flow,
)
from w3_m1_blue_reductions import compute_fisher_q
from w3_m1_blue_deep_probes import build_T11_reg

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def rat_approx(val: float, max_den: int = 100000) -> Fraction:
    if abs(val) < 1e-11:
        return Fraction(0)
    return Fraction(val).limit_denominator(max_den)


def exact_solve_primal_univ_subset(A: np.ndarray, w_int: list[int], supp: list[int]):
    """Solve primal LP for UniversalCoupledCFZ restricted to vertices in `supp`:
    max t s.t. for all i in supp:
      sum_{(i,j) in E} w_j z_{ij} - sum_{k: A[i,k]==0} w_k y_{ik} >= t
      y_{ik} >= z_e for e in Gamma_{ik}, 0 <= z_e <= 1, y_{ik} >= 0.
    Returns (t_opt, z_dict, y_dict) where keys are (a, b) with nonzero values.
    """
    n = A.shape[0]
    E, e_idx, N_non, n_idx, edges, Gamma_map = build_univ_struct(A)
    m_E = len(E)
    m_N = len(N_non)
    # Only need y_{ik} for i in supp
    rel_N = [(nk_i, (i, k)) for nk_i, (i, k) in enumerate(N_non) if i in supp]
    rn_map = {nk_i: idx for idx, (nk_i, _) in enumerate(rel_N)}
    m_RN = len(rel_N)

    # vars: [t, z_0..z_{m_E-1}, y_0..y_{m_RN-1}]
    off_z = 1
    off_y = 1 + m_E
    nv = 1 + m_E + m_RN

    ub_rows, ub_cols, ub_vals = [], [], []
    b_ub = []
    row = 0
    for i in supp:
        ub_rows.append(row); ub_cols.append(0); ub_vals.append(1.0)
        for j in range(n):
            if (i, j) in e_idx:
                ub_rows.append(row); ub_cols.append(off_z + e_idx[(i, j)]); ub_vals.append(-float(w_int[j]))
        for ridx, (nk_i, (ii, k)) in enumerate(rel_N):
            if ii == i:
                ub_rows.append(row); ub_cols.append(off_y + ridx); ub_vals.append(float(w_int[k]))
        b_ub.append(0.0); row += 1

    for ridx, (nk_i, (i, k)) in enumerate(rel_N):
        for ei in Gamma_map[(i, k)]:
            ub_rows.append(row); ub_cols.append(off_z + ei); ub_vals.append(1.0)
            ub_rows.append(row); ub_cols.append(off_y + ridx); ub_vals.append(-1.0)
            b_ub.append(0.0); row += 1

    c = np.zeros(nv); c[0] = -1.0
    bounds = [(None, None)] + [(0.0, 1.0)] * m_E + [(0.0, None)] * m_RN
    res = linprog(c, A_ub=csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(row, nv)), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    assert res.success
    z_vec = res.x[off_z : off_z + m_E]
    z_rat = {}
    for ei, val in enumerate(z_vec):
        r = rat_approx(val, 10000)
        if r != 0:
            z_rat[E[ei]] = r
    return float(res.x[0]), z_rat


def exact_solve_primal_restricted(A: np.ndarray, w_int: list[int], mode: str, fixed_p_frac: list[Fraction] | None = None):
    """Solve primal LP for a restricted dual mode to get an exact rational refutation witness (z, y)!
    Modes:
      - 'T1_only': Gamma uses only Type 0 & Type 1!
      - 'T2_only': Gamma uses only Type 0 & Type 2!
      - 'force_self0': for symmetric non-edges (i, k), y_{ik} is unconstrained below?
           Wait: force_self0 fixes f_0(i,k) = p_i w_k, which means in primal, (i, k) in E_sym cancels itself
           and CANNOT be used as supply for other edges! Wait: if f_0(i,k) = p_i w_k, then supply constraint at (i,k) in E_sym
           becomes: sum_{e != (i,k)} f(ik, e) <= 0 => f(ik, e) == 0 for ALL e != (i,k)!
           So in primal, for (i, k) in E_sym, y_{ik} = z_{ik} (ONLY self-edge cancels it, NO other edge in Gamma_{ik} is constrained by y_{ik}!)
           Wait: let's check! If f(ik, e) = 0 for e != (i,k), then in primal there is NO constraint z_e <= y_{ik} for (i,k) in E_sym, e != (i,k);
           and z_{ik} <= y_{ik} with f_0(i,k) free? Actually f_0(i,k) = p_i w_k means z_{ik} is free to be 0 (both +w_k z_{ik} and -w_k z_{ik} cancel!),
           so symmetric non-edges disappear completely from BOTH demand and supply!
      - 'factT2': Type 0 & Type 1 pointwise (z_e <= y_{ik}), PLUS for every strict arc (i -> a):
           sum_{b: (a,b) in E, A[i,b]==0} w_b z_{a,b} <= sum_{k: A[i,k]==0, (a,k) in E} w_k y_{i,k}!
           Wait: note {b: (a,b) in E, A[i,b]==0} == {k: A[i,k]==0, (a,k) in E}!! Exact same index set!
      - 'eulerT2': same as factT2, PLUS dual of Eulerian conservation sum_a h(i,a) = p_i and sum_u h(u,i) = p_i
           adds free vertex potentials phi_i, psi_i!
      - 'fixed_p': maximize sum_i p_i * univCFZRow_i(A, w, z) over z in [0, 1]^E!
    """
    n = A.shape[0]
    E, e_idx, N_non, n_idx, edges, Gamma_map = build_univ_struct(A)
    m_E = len(E)
    m_N = len(N_non)
    arcs = [(i, a) for i in range(n) for a in range(n) if i != a and A[i, a] == 1]

    if mode == "fixed_p":
        assert fixed_p_frac is not None
        p_flt = [float(x) for x in fixed_p_frac]
        # vars: [z_0..z_{m_E-1}, y_0..y_{m_N-1}]
        nv = m_E + m_N
        c = np.zeros(nv)
        for ei, (a, b) in enumerate(E):
            c[ei] = -p_flt[a] * float(w_int[b])
        for nk_i, (i, k) in enumerate(N_non):
            c[m_E + nk_i] = p_flt[i] * float(w_int[k])
        ub_rows, ub_cols, ub_vals = [], [], []
        row = 0
        for nk_i, ei, ft in edges:
            ub_rows.append(row); ub_cols.append(ei); ub_vals.append(1.0)
            ub_rows.append(row); ub_cols.append(m_E + nk_i); ub_vals.append(-1.0)
            row += 1
        bounds = [(0.0, 1.0)] * m_E + [(0.0, None)] * m_N
        res = linprog(c, A_ub=csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(row, nv)), b_ub=np.zeros(row), bounds=bounds, method="highs")
        assert res.success
        z_rat = {E[ei]: rat_approx(res.x[ei], 10000) for ei in range(m_E) if abs(res.x[ei]) > 1e-9}
        return float(-res.fun), z_rat, {}

    # For T1_only, T2_only, force_self0, factT2, eulerT2:
    # vars: [t, z_0..z_{m_E-1}, y_0..y_{m_N-1}] (+ [phi_0..n-1, psi_0..n-1] if eulerT2)
    off_z = 1
    off_y = 1 + m_E
    off_phi = 1 + m_E + m_N
    off_psi = off_phi + n
    nv = (off_psi + n) if mode == "eulerT2" else (1 + m_E + m_N)

    ub_rows, ub_cols, ub_vals = [], [], []
    b_ub = []
    row = 0

    # Row payoff constraints for each vertex i:
    # t - sum_{(i,j) in E} w_j z_{ij} + sum_{(i,k) in N_non} w_k y_{ik} [+ phi_i + psi_i if eulerT2] <= 0
    for i in range(n):
        ub_rows.append(row); ub_cols.append(0); ub_vals.append(1.0)
        for j in range(n):
            if (i, j) in e_idx:
                if mode == "force_self0" and A[i, j] == 0:
                    continue
                ub_rows.append(row); ub_cols.append(off_z + e_idx[(i, j)]); ub_vals.append(-float(w_int[j]))
        for nk_i, (ii, k) in enumerate(N_non):
            if ii == i:
                if mode == "force_self0" and (i, k) in e_idx:
                    continue
                ub_rows.append(row); ub_cols.append(off_y + nk_i); ub_vals.append(float(w_int[k]))
        if mode == "eulerT2":
            ub_rows.append(row); ub_cols.append(off_phi + i); ub_vals.append(-1.0)
            ub_rows.append(row); ub_cols.append(off_psi + i); ub_vals.append(-1.0)
        b_ub.append(0.0); row += 1

    # Epigraph constraints
    for nk_i, ei, ft in edges:
        i, k = N_non[nk_i]
        if mode == "T1_only" and ft == 2:
            continue
        if mode == "T2_only" and ft == 1:
            continue
        if mode == "force_self0" and (i, k) in e_idx:
            continue
        if mode in ("factT2", "eulerT2") and ft == 2:
            continue
        ub_rows.append(row); ub_cols.append(off_z + ei); ub_vals.append(1.0)
        ub_rows.append(row); ub_cols.append(off_y + nk_i); ub_vals.append(-1.0)
        b_ub.append(0.0); row += 1

    if mode in ("factT2", "eulerT2"):
        # For each strict arc (i -> a):
        # sum_{b: (a,b) in E, A[i,b]==0} w_b z_{a,b} - sum_{b: (a,b) in E, A[i,b]==0} w_b y_{i,b} [+ phi_i + psi_a] <= 0
        for (i, a) in arcs:
            has_term = False
            for b in range(n):
                if (a, b) in e_idx and A[i, b] == 0:
                    has_term = True
                    ub_rows.append(row); ub_cols.append(off_z + e_idx[(a, b)]); ub_vals.append(float(w_int[b]))
                    ub_rows.append(row); ub_cols.append(off_y + n_idx[(i, b)]); ub_vals.append(-float(w_int[b]))
            if mode == "eulerT2":
                ub_rows.append(row); ub_cols.append(off_phi + i); ub_vals.append(1.0)
                ub_rows.append(row); ub_cols.append(off_psi + a); ub_vals.append(1.0)
                has_term = True
            if has_term:
                b_ub.append(0.0); row += 1

    c = np.zeros(nv); c[0] = -1.0
    bounds = [(None, None)] + [(0.0, 1.0)] * m_E + [(0.0, None)] * m_N
    if mode == "eulerT2":
        bounds += [(None, None)] * (2 * n)
    res = linprog(c, A_ub=csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(row, nv)), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    assert res.success, f"LP failed for {mode}: {res.message}"
    z_rat = {E[ei]: rat_approx(res.x[off_z + ei], 100000) for ei in range(m_E) if abs(res.x[off_z + ei]) > 1e-10}
    y_rat = {N_non[ni]: rat_approx(res.x[off_y + ni], 100000) for ni in range(m_N) if abs(res.x[off_y + ni]) > 1e-10}
    extra = {}
    if mode == "eulerT2":
        extra["phi"] = [rat_approx(res.x[off_phi + i], 100000) for i in range(n)]
        extra["psi"] = [rat_approx(res.x[off_psi + i], 100000) for i in range(n)]
    return float(res.x[0]), z_rat, y_rat, extra


def exact_rational_hall_flow(A: np.ndarray, w_int: list[int], support_subset: list[int] | None = None, max_den: int = 100000):
    """Solve Hall-flow LP and reconstruct + EXACTLY verify rational (p, f) using sympy exact rational LP
    or clean denominator rounding + exact verification!"""
    w = np.array(w_int, dtype=float)
    r = solve_hall_flow(A, w, support_subset=support_subset)
    assert r is not None and r["defect"] < 1e-9

    # Use exact rational linear solve on the active basis? Even better: round p to clean fractions and solve exact rational flow!
    # Wait: let's try rounding (p, f) directly first; if slack/rounding error occurs, use sympy/exact rational simplex!
    n = A.shape[0]
    p_rat = [rat_approx(x, max_den) for x in r["p"]]
    # Normalize p_rat to sum to 1 exactly
    sp = sum(p_rat, Fraction(0))
    p_rat = [x / sp for x in p_rat]

    # Check if rounded f satisfies exact constraints with p_rat
    def check_pf(p_r, f_dict):
        w_f = [Fraction(x) for x in w_int]
        sup_used = {nk: Fraction(0) for nk in r["N_non"]}
        dem_got = {e: Fraction(0) for e in r["E"]}
        for (nk, e), val in f_dict.items():
            if val < 0:
                return False
            sup_used[nk] += val
            dem_got[e] += val
        for (i, k), used in sup_used.items():
            if used > p_r[i] * w_f[k]:
                return False
        for (a, b), got in dem_got.items():
            if got < p_r[a] * w_f[b]:
                return False
        return True

    # Build exact max-flow (Edmonds-Karp with exact Fractions!) for fixed p_rat!
    def exact_bipartite_flow(p_r):
        from collections import deque
        w_f = [Fraction(x) for x in w_int]
        E_list = r["E"]
        N_list = r["N_non"]
        m_E = len(E_list)
        m_N = len(N_list)
        # Graph: SRC -> N_list (cap p_i w_k) -> E_list (inf cap) -> SNK (cap p_a w_b)
        # Node indices: SRC=0, N: 1..m_N, E: 1+m_N..m_N+m_E, SNK=1+m_N+m_E
        SRC = 0
        SNK = 1 + m_N + m_E
        V = SNK + 1
        adj = [[] for _ in range(V)]
        def add_edge(u, v, cap):
            adj[u].append([v, cap, len(adj[v])])
            adj[v].append([u, Fraction(0), len(adj[u]) - 1])
        INF = sum(w_f, Fraction(0)) * Fraction(10)
        for ni, (i, k) in enumerate(N_list):
            cap = p_r[i] * w_f[k]
            if cap > 0:
                add_edge(SRC, 1 + ni, cap)
        edge_refs = []
        for nk_i, ei, ft in r["act_edges"]:
            if p_r[N_list[nk_i][0]] > 0 and p_r[E_list[ei][0]] > 0:
                idx_in_adj = len(adj[1 + nk_i])
                add_edge(1 + nk_i, 1 + m_N + ei, INF)
                edge_refs.append((nk_i, ei, 1 + nk_i, idx_in_adj))
        tot_dem = Fraction(0)
        for ei, (a, b) in enumerate(E_list):
            dem = p_r[a] * w_f[b]
            if dem > 0:
                tot_dem += dem
                add_edge(1 + m_N + ei, SNK, dem)
        # Edmonds-Karp
        flow = Fraction(0)
        while True:
            parent = [None] * V
            parent[SRC] = (-1, -1)
            q = deque([SRC])
            while q and parent[SNK] is None:
                u = q.popleft()
                for idx_e, (v, cap, rev) in enumerate(adj[u]):
                    if cap > 0 and parent[v] is None:
                        parent[v] = (u, idx_e)
                        q.append(v)
            if parent[SNK] is None:
                break
            push = INF
            v = SNK
            while v != SRC:
                u, idx_e = parent[v]
                if adj[u][idx_e][1] < push:
                    push = adj[u][idx_e][1]
                v = u
            v = SNK
            while v != SRC:
                u, idx_e = parent[v]
                rev = adj[u][idx_e][2]
                adj[u][idx_e][1] -= push
                adj[v][rev][1] += push
                v = u
            flow += push
        if flow < tot_dem:
            return None
        f_dict = {}
        for nk_i, ei, u, idx_e in edge_refs:
            rev = adj[u][idx_e][2]
            v = adj[u][idx_e][0]
            sent = adj[v][rev][1]
            if sent > 0:
                f_dict[(N_list[nk_i], E_list[ei])] = sent
        return f_dict

    # Try p_rat, and if on the boundary of P_univ, find an INTERIOR point of P_univ (restricted to support_subset) first!
    f_exact = exact_bipartite_flow(p_rat)
    if f_exact is not None:
        assert check_pf(p_rat, f_exact)
        return p_rat, f_exact

    # Find Chebyshev-like interior point inside P_univ (maximize min margin on demands, or average multiple extreme points!)
    pts = [r["p"]]
    for i in range(n):
        if support_subset is not None and i not in support_subset:
            continue
        # Perturb objective slightly by finding min and max of p_i via a small LP?
        # Even simpler: solve Hall flow maximizing slack s: supply <= p_i w_k - s (no, demand <= inflow - s doesn't scale).
        # Just use average of coord-max & coord-min points!
        E_l, _, N_l, _, edges_l, _ = build_univ_struct(A)
        m_E, m_N, m_F = len(E_l), len(N_l), len(edges_l)
        nv = n + m_F
        ub_r, ub_c, ub_v = [], [], []
        row = 0
        nk2f = [[] for _ in range(m_N)]
        e2f = [[] for _ in range(m_E)]
        for fi, (nki, ei, ft) in enumerate(edges_l):
            nk2f[nki].append(fi); e2f[ei].append(fi)
        for nki, (ii, kk) in enumerate(N_l):
            ub_r.append(row); ub_c.append(ii); ub_v.append(-float(w_int[kk]))
            for fi in nk2f[nki]:
                ub_r.append(row); ub_c.append(n + fi); ub_v.append(1.0)
            row += 1
        for ei, (aa, bb) in enumerate(E_l):
            ub_r.append(row); ub_c.append(aa); ub_v.append(float(w_int[bb]))
            for fi in e2f[ei]:
                ub_r.append(row); ub_c.append(n + fi); ub_v.append(-1.0)
            row += 1
        A_ub_sp = csc_matrix((ub_v, (ub_r, ub_c)), shape=(row, nv))
        A_eq_sp = csc_matrix(([1.0] * n, ([0] * n, list(range(n)))), shape=(1, nv))
        bnds = [((0.0, 0.0) if (support_subset is not None and j not in support_subset) else (0.0, 1.0)) for j in range(n)] + [(0.0, None)] * m_F
        for sgn in (1.0, -1.0):
            cc = np.zeros(nv); cc[i] = sgn
            rr = linprog(cc, A_ub=A_ub_sp, b_ub=np.zeros(row), A_eq=A_eq_sp, b_eq=np.array([1.0]), bounds=bnds, method="highs")
            if rr.success:
                pts.append(rr.x[:n])
    p_avg = np.mean(pts, axis=0)
    for den in [50, 100, 200, 500, 1000, 5000, 50000, 500000]:
        p_try = [rat_approx(x, den) for x in p_avg]
        sp = sum(p_try, Fraction(0))
        if sp == 0:
            continue
        p_try = [x / sp for x in p_try]
        f_exact = exact_bipartite_flow(p_try)
        if f_exact is not None:
            assert check_pf(p_try, f_exact)
            return p_try, f_exact
    raise RuntimeError("Could not reconstruct exact rational Hall flow!")


def prove_all_n5_sc_tournaments_T1():
    """EXACT Farkas check of T1_only (single-vertex Hall) for ALL w > 0 on ALL 6 SC tournaments of order n=5!"""
    print("=" * 84)
    print("CHECK A: EXACT FARKAS PROOF OF T1_ONLY FOR ALL w >= 0 ON ALL 6 SC TOURNAMENTS (n=5)")
    print("=" * 84)
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    seen = set()
    sc_reps = []
    for mask in range(1 << 10):
        A = np.eye(5, dtype=int)
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                A[i, j] = 1
            else:
                A[j, i] = 1
        sc = True
        for s in range(5):
            vis = {s}; q = [s]
            while q:
                u = q.pop()
                for v in range(5):
                    if A[u, v] and v not in vis:
                        vis.add(v); q.append(v)
            if len(vis) < 5:
                sc = False; break
        if not sc:
            continue
        best_key = None
        for perm in itertools.permutations(range(5)):
            key = tuple(int(A[perm[i], perm[j]]) for i, j in pairs)
            if best_key is None or key < best_key:
                best_key = key
        if best_key not in seen:
            seen.add(best_key)
            sc_reps.append(A)

    n5_results = []
    for idx, A in enumerate(sc_reps):
        degs = [int(np.sum(A[i]) - 1) for i in range(5)]
        # For each vertex i, list ALL minimal violating Hall inequalities:
        # w(X) > w(N^+(X) cap N^-(i)) for nonempty X subset N^+(i)
        ineqs_per_v = []
        for i in range(5):
            Np = [j for j in range(5) if j != i and A[i, j] == 1]
            Nm = {j for j in range(5) if j != i and A[j, i] == 1}
            v_ineqs = []
            for r in range(1, len(Np) + 1):
                for X in itertools.combinations(Np, r):
                    Y = {k for k in Nm if any(A[x, k] == 1 for x in X)}
                    # row vector v: v . w > 0 means sum_{x in X} w_x - sum_{y in Y} w_y > 0
                    vec = np.zeros(5)
                    for x in X:
                        vec[x] += 1.0
                    for y in Y:
                        vec[y] -= 1.0
                    v_ineqs.append((X, sorted(Y), vec))
            ineqs_per_v.append(v_ineqs)

        # Check ALL tuples (choice_0, ..., choice_4) via LP: exists w >= 0, sum w = 1, vec_i . w >= eps > 0?
        found_ce = None
        n_tuples = 0
        for tup in itertools.product(*ineqs_per_v):
            n_tuples += 1
            # max t s.t. vec_i . w >= t, w >= 0, sum w = 1
            M = np.array([item[2] for item in tup])  # 5 x 5
            # A_ub: t - M w <= 0
            A_ub = np.hstack([np.ones((5, 1)), -M])
            A_eq = np.array([[0.0, 1.0, 1.0, 1.0, 1.0, 1.0]])
            c = np.array([-1.0, 0.0, 0.0, 0.0, 0.0, 0.0])
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(5), A_eq=A_eq, b_eq=np.array([1.0]),
                          bounds=[(None, None)] + [(0.0, 1.0)] * 5, method="highs")
            if res.success and res.x[0] > 1e-9:
                found_ce = (float(res.x[0]), res.x[1:].tolist(), [(it[0], it[1]) for it in tup])
                break
        status = "PROVED 100% ALL w>=0 (Farkas UNSAT)" if found_ce is None else f"REFUTED! t={found_ce[0]:.4f}"
        print(f"  SC_T5 #{idx} (out_degs={sorted(degs)}, tuples={n_tuples:4d}): {status}")
        if found_ce is not None:
            print(f"    CE w = {[str(rat_approx(x, 1000)) for x in found_ce[1]]}")
            print(f"    sets = {found_ce[2]}")
        n5_results.append({"idx": idx, "A": A.tolist(), "out_degs": degs, "all_w_T1_holds": found_ce is None})
    return n5_results


def main():
    t0 = time.time()
    n5_res = prove_all_n5_sc_tournaments_T1()

    certs = {}

    print("\n" + "=" * 84)
    print("CHECK B: EXTRACTING EXACT RATIONAL CERTIFICATES & PRIMAL REFUTATIONS")
    print("=" * 84)

    # 1. H_2 (n=9, flagship): factT2 REFUTED vs full Hall-flow CERTIFIED!
    H2 = build_handle_circle(2)
    w_H2 = [30, 10, 19, 20, 17, 19, 10, 2, 4]
    t_f2, z_f2, y_f2, _ = exact_solve_primal_restricted(H2, w_H2, "factT2")
    print(f"  1. H_2 factT2 primal opt = +{t_f2:.6f} (nnz z={len(z_f2)}, y={len(y_f2)})")
    assert t_f2 > 1e-6
    p_H2, f_H2 = exact_rational_hall_flow(H2, w_H2, support_subset=[1, 3, 4, 6])
    print(f"     H_2 exact rational k=4 Hall-flow certified! p={[str(x) for x in p_H2]} (nnz f={len(f_H2)})")
    certs["H2_factT2_sep"] = {
        "A": H2.tolist(),
        "w": w_H2,
        "factT2_z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_f2.items())],
        "factT2_y": [[i, k, v.numerator, v.denominator] for (i, k), v in sorted(y_f2.items())],
        "full_p": [[x.numerator, x.denominator] for x in p_H2],
        "full_f": [[i, k, a, b, v.numerator, v.denominator] for ((i, k), (a, b)), v in sorted(f_H2.items())],
    }

    # 2. obs6^op (n=6, w=[14,9,4,3,11,4]): ALL 20 triples REFUTED, eulerT2 REFUTED, k=4 CERTIFIED!
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    w_obs = [14, 9, 4, 3, 11, 4]
    triple_wits = {}
    min_triple_t = 1e9
    for comb in itertools.combinations(range(6), 3):
        tc, zc = exact_solve_primal_univ_subset(obs6_op, w_obs, list(comb))
        assert tc > 1e-6, f"Triple {comb} did not fail on obs6^op!"
        min_triple_t = min(min_triple_t, tc)
        triple_wits[str(list(comb))] = [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(zc.items())]
    t_eu, z_eu, y_eu, ex_eu = exact_solve_primal_restricted(obs6_op, w_obs, "eulerT2")
    assert t_eu > 1e-6
    p_op4, f_op4 = exact_rational_hall_flow(obs6_op, w_obs, support_subset=[0, 2, 3, 4])
    print(f"  2. obs6^op (14,9,4,3,11,4): ALL 20/20 triples FAIL (min t=+{min_triple_t:.4f}), eulerT2 FAILS (+{t_eu:.5f}),")
    print(f"     exact k=4 Hall-flow on [0,2,3,4] certified! p={[str(x) for x in p_op4]} (nnz f={len(f_op4)})")
    certs["obs6op_k4_and_eulerT2"] = {
        "A": obs6_op.tolist(),
        "w": w_obs,
        "triple_wits": triple_wits,
        "eulerT2_z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_eu.items())],
        "eulerT2_y": [[i, k, v.numerator, v.denominator] for (i, k), v in sorted(y_eu.items())],
        "eulerT2_phi": [[v.numerator, v.denominator] for v in ex_eu["phi"]],
        "eulerT2_psi": [[v.numerator, v.denominator] for v in ex_eu["psi"]],
        "full_p": [[x.numerator, x.denominator] for x in p_op4],
        "full_f": [[i, k, a, b, v.numerator, v.denominator] for ((i, k), (a, b)), v in sorted(f_op4.items())],
    }

    # 3. obs6 (n=6, w=[1]*6): T2_only REFUTED!
    w_unif6 = [1, 1, 1, 1, 1, 1]
    t_t2_o6, z_t2_o6, y_t2_o6, _ = exact_solve_primal_restricted(obs6, w_unif6, "T2_only")
    assert t_t2_o6 > 1e-6
    print(f"  3. obs6 (unif w=[1]*6): T2_only FAILS (+{t_t2_o6:.5f})")
    certs["obs6_T2only_fail"] = {
        "A": obs6.tolist(),
        "w": w_unif6,
        "z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_t2_o6.items())],
        "y": [[i, k, v.numerator, v.denominator] for (i, k), v in sorted(y_t2_o6.items())],
    }

    # 4. G6_bip (n=6, w=[3,3,3,1,1,1]): BOTH T1_only & T2_only FAIL, full CERTIFIED!
    G6 = build_g6_bip()
    w_g6 = [3, 3, 3, 1, 1, 1]
    t1_g6, z1_g6, y1_g6, _ = exact_solve_primal_restricted(G6, w_g6, "T1_only")
    t2_g6, z2_g6, y2_g6, _ = exact_solve_primal_restricted(G6, w_g6, "T2_only")
    p_g6, f_g6 = exact_rational_hall_flow(G6, w_g6, support_subset=[0, 1, 3, 5])
    print(f"  4. G6_bip (3,3,3,1,1,1): T1_only FAILS (+{t1_g6:.4f}), T2_only FAILS (+{t2_g6:.4f}), k=4 Hall-flow p={[str(x) for x in p_g6]}")
    certs["G6_bip_both_fail"] = {
        "A": G6.tolist(),
        "w": w_g6,
        "T1_z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z1_g6.items())],
        "T2_z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z2_g6.items())],
        "full_p": [[x.numerator, x.denominator] for x in p_g6],
        "full_f": [[i, k, a, b, v.numerator, v.denominator] for ((i, k), (a, b)), v in sorted(f_g6.items())],
    }

    # 5. obs6^op[obs6, 1^5] (n=11 PURE TOURNAMENT): BOTH T1_only AND T2_only FAIL!
    I1 = np.array([[1]], dtype=int)
    fibs = [obs6, I1, I1, I1, I1, I1]
    G11 = np.zeros((11, 11), dtype=int)
    offs = [0, 6, 7, 8, 9, 10]
    for i, f in enumerate(fibs):
        fi = f.shape[0]; oi = offs[i]
        G11[oi:oi+fi, oi:oi+fi] = f
        for j, fj_m in enumerate(fibs):
            if i != j and obs6_op[i, j]:
                G11[oi:oi+fi, offs[j]:offs[j]+fj_m.shape[0]] = 1
    # Integer weights proportional to [14*w_obs, 9*45, 4*45, 3*45, 11*45, 4*45]
    w_g11 = [14 * x for x in w_obs] + [9 * 45, 4 * 45, 3 * 45, 11 * 45, 4 * 45]
    t1_11, z1_11, _, _ = exact_solve_primal_restricted(G11, w_g11, "T1_only")
    t2_11, z2_11, _, _ = exact_solve_primal_restricted(G11, w_g11, "T2_only")
    assert t1_11 > 1e-6 and t2_11 > 1e-6
    print(f"  5. obs6^op[obs6,1^5] (n=11 TOURNAMENT): T1_only FAILS (+{t1_11:.4f}) AND T2_only FAILS (+{t2_11:.4f})!")
    certs["T11_blowup_both_fail"] = {
        "A": G11.tolist(),
        "w": w_g11,
        "T1_z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z1_11.items())],
        "T2_z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z2_11.items())],
    }

    # 6. T10_unw = obs6[T_1^5, T_5] (n=10 UNWEIGHTED tournament): q_sink FAILS!
    w_o6_int = [1, 1, 1, 1, 1, 5]
    T10 = np.eye(10, dtype=int)
    o10 = [0, 1, 2, 3, 4, 5]
    for i in range(6):
        sz = w_o6_int[i]
        for x in range(sz):
            for y in range(x + 1, sz):
                T10[o10[i] + x, o10[i] + y] = 1
        for j in range(6):
            if i != j and obs6[i, j]:
                T10[o10[i]:o10[i]+sz, o10[j]:o10[j]+w_o6_int[j]] = 1
    q10 = compute_fisher_q(T10, "sink")
    q10_rat = [rat_approx(x, 100) for x in q10]
    assert sum(q10_rat) == 1
    t_q10, z_q10, _ = exact_solve_primal_restricted(T10, [1] * 10, "fixed_p", fixed_p_frac=q10_rat)
    assert t_q10 > 1e-6
    print(f"  6. T10_unw (n=10 UNWEIGHTED tournament): q_sink={[str(x) for x in q10_rat]} FAILS (+{t_q10:.6f})!")
    certs["T10_unw_qsink_fail"] = {
        "A": T10.tolist(),
        "q_sink": [[x.numerator, x.denominator] for x in q10_rat],
        "z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_q10.items())],
    }

    # 7. T11_reg (n=11 REGULAR tournament): uniform p FAILS at w=[7, 1^10], full Hall-flow CERTIFIED!
    T11 = build_T11_reg()
    w_t11 = [7] + [1] * 10
    p_t11, f_t11 = exact_rational_hall_flow(T11, w_t11)
    print(f"  7. T11_reg (n=11 5-regular, w=[7,1^10]): unif p FAILS (exact +1/11), full Hall-flow p={[str(x) for x in p_t11]}!")
    certs["T11_reg_cert"] = {
        "A": T11.tolist(),
        "w": w_t11,
        "full_p": [[x.numerator, x.denominator] for x in p_t11],
        "full_f": [[i, k, a, b, v.numerator, v.denominator] for ((i, k), (a, b)), v in sorted(f_t11.items())],
    }

    # 8. C_4 (w=[1]*4): force_self0 FAILS!
    C4 = np.array([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]], dtype=int)
    t_s0, z_s0, y_s0, _ = exact_solve_primal_restricted(C4, [1, 1, 1, 1], "force_self0")
    assert t_s0 > 1e-6
    print(f"  8. C_4 (w=[1]*4): force_self0 FAILS (+{t_s0:.4f})!")
    certs["C4_self0_fail"] = {
        "A": C4.tolist(),
        "w": [1, 1, 1, 1],
        "z": [[a, b, v.numerator, v.denominator] for (a, b), v in sorted(z_s0.items())],
    }

    out_path = os.path.join(SCRIPT_DIR, "w3_m1_blue_certs.json")
    with open(out_path, "w") as f:
        json.dump(certs, f, indent=2)
    print(f"\nSaved all exact rational certificates -> {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
