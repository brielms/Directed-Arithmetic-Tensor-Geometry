#!/usr/bin/env python3
"""M2-RED Phase 1 (CP-SAT Turbo): Exact (M_single) Demolition & Global K-Level Bilevel Attack on (M).

Uses OR-Tools CP-SAT with native reification (`only_enforce_if`) — ZERO big-M relaxation weakness,
100% exact integer arithmetic, multi-threaded!

1. Verifies hand-constructed 6-vertex bipartite (M_single) counterexample G6_bip in exact Fractions
   and dissects full (M) on G6_bip (K = 1, 2, 3, 4, 6).
2. Exhaustively checks ALL non-isomorphic C_3-free digraphs (min_outdeg >= 1) for n = 4 and n = 5
   using exact CP-SAT for (M_single), PLUS exact global K=2,3 CP-SAT for full (M)!
3. Attacks (M_single) AND exact global K=2,3 CP-SAT for full (M) across:
   - Oriented bipartite & near-bipartite families
   - Named CH families (C_4, C_5, Circ_7, N_d, C_{3d+4}, asymmetric blowups)
   - 14-vertex dihedral twists & 2-orbit Abelian graphs
   - 28-vertex rings of C_8(1,3) & blowups
"""

from __future__ import annotations

import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model

sys.path.insert(0, "cloud_ch_closure/scripts")
from mission2_adaptive_b import (
    build_shells,
    circulant,
    enumerate_c3_free_n,
    exact_verify_payoff,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    solve_w_given_z,
    solve_z_given_w,
    try_rationalize_counterexample,
)


def canonical_graph(adj: list[list[int]]) -> tuple[int, ...]:
    """Exact canonical form up to vertex relabeling (for n <= 6)."""
    n = len(adj)
    best = None
    for perm in itertools.permutations(range(n)):
        bits = tuple(adj[perm[i]][perm[j]] for i in range(n) for j in range(n))
        if best is None or bits < best:
            best = bits
    return best


def exact_verify_m_single(adj: list[list[int]], w_frac: list[Fraction], U_sets: list[set[int]]):
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    assert is_c3_free(adj), "Graph is NOT C_3-free!"
    assert all(w > 0 for w in w_frac), "Weights must be strictly positive!"
    margins = []
    for i in range(n):
        Ui = U_sets[i]
        assert Ui.issubset(S[i]), f"U_{i} not subset of S_{i}"
        rem_S = S[i] - Ui
        hit_T = {k for u in Ui for k in N[u]} & T[i]
        val = (
            sum((w_frac[j] for j in N[i]), Fraction(0))
            - sum((w_frac[j] for j in rem_S), Fraction(0))
            - sum((w_frac[k] for k in hit_T), Fraction(0))
        )
        margins.append(val)
    return min(margins), margins


def solve_m_single_cpsat(adj: list[list[int]], M_w: int = 1000, time_limit: float = 3.0, workers: int = 4):
    """Exact CP-SAT check: Does there exist integer w in [1, M_w]^n and U_i subseteq S_i
    such that for ALL i:
        w(N_i) - w(S_i \\ U_i) - w(U_i A^o cap T_i) >= 1 ?
    Returns (status_name, w_list, U_sets).
    """
    n = len(adj)
    if any(sum(row) == 0 for row in adj):
        return "SINK", None, None
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}

    model = cp_model.CpModel()
    w = [model.new_int_var(1, M_w, f"w_{j}") for j in range(n)]
    u = [model.new_bool_var(f"u_{e}") for e in range(m)]
    y = [model.new_bool_var(f"y_{t}") for t in range(nt)]
    p = [model.new_int_var(0, M_w, f"p_{e}") for e in range(m)]
    q = [model.new_int_var(0, M_w, f"q_{t}") for t in range(nt)]

    for e_i, (i, j) in enumerate(S_edges):
        model.add(p[e_i] == w[j]).only_enforce_if(u[e_i])
        model.add(p[e_i] == 0).only_enforce_if(u[e_i].negated())

    for ti, (i, k) in enumerate(T_pairs):
        local_u = [u[edge_idx[(i, j)]] for j in S[i] if k in N[j]]
        if local_u:
            model.add_max_equality(y[ti], local_u)
        else:
            model.add(y[ti] == 0)
        model.add(q[ti] == w[k]).only_enforce_if(y[ti])
        model.add(q[ti] == 0).only_enforce_if(y[ti].negated())

    for i in range(n):
        expr = (
            sum(w[j] for j in N[i])
            - sum(w[j] for j in S[i])
            + sum(p[edge_idx[(i, j)]] for j in S[i])
            - sum(q[t_idx[(i, k)]] for k in T[i])
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w_sol = [solver.value(w[j]) for j in range(n)]
        U_sets = [set() for _ in range(n)]
        for e_i, (i, j) in enumerate(S_edges):
            if solver.value(u[e_i]) == 1:
                U_sets[i].add(j)
        return "VIOL", w_sol, U_sets
    return st_name, None, None


def solve_full_m_k_level_cpsat(
    adj: list[list[int]], K: int = 2, M_w: int = 500, time_limit: float = 5.0, workers: int = 4
):
    """Exact global CP-SAT feasibility check for FULL Statement (M):
    Does there exist integer w in [1, M_w]^n and z in {0, 1/K, ..., 1}^S
    such that for ALL i:
        K * payoff_i(z; w) >= 1 ?
    Uses exact unary encoding u_{e, r} with native `add_max_equality` and `only_enforce_if`!
    Returns (status_name, w_list, z_fracs).
    """
    n = len(adj)
    if any(sum(row) == 0 for row in adj):
        return "SINK", None, None
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    if m == 0:
        return "NO_S", None, None
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}

    model = cp_model.CpModel()
    w = [model.new_int_var(1, M_w, f"w_{j}") for j in range(n)]

    # Unary levels r = 0..K-1
    u = [[model.new_bool_var(f"u_{e}_{r}") for r in range(K)] for e in range(m)]
    p = [[model.new_int_var(0, M_w, f"p_{e}_{r}") for r in range(K)] for e in range(m)]
    y = [[model.new_bool_var(f"y_{t}_{r}") for r in range(K)] for t in range(nt)]
    q = [[model.new_int_var(0, M_w, f"q_{t}_{r}") for r in range(K)] for t in range(nt)]

    for e_i, (i, j) in enumerate(S_edges):
        for r in range(K):
            if r + 1 < K:
                model.add(u[e_i][r] >= u[e_i][r + 1])
            model.add(p[e_i][r] == w[j]).only_enforce_if(u[e_i][r])
            model.add(p[e_i][r] == 0).only_enforce_if(u[e_i][r].negated())

    for ti, pair in enumerate(T_pairs):
        i, k = pair
        g_edges = Gamma[pair]
        for r in range(K):
            model.add_max_equality(y[ti][r], [u[e_i][r] for e_i in g_edges])
            model.add(q[ti][r] == w[k]).only_enforce_if(y[ti][r])
            model.add(q[ti][r] == 0).only_enforce_if(y[ti][r].negated())

    for i in range(n):
        expr = (
            K * sum(w[j] for j in N[i])
            - K * sum(w[j] for j in S[i])
            + sum(p[edge_idx[(i, j)]][r] for j in S[i] for r in range(K))
            - sum(q[t_idx[(i, k)]][r] for k in T[i] for r in range(K))
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w_sol = [solver.value(w[j]) for j in range(n)]
        z_fracs = [Fraction(sum(solver.value(u[e_i][r]) for r in range(K)), K) for e_i in range(m)]
        return "HIT", w_sol, z_fracs
    return st_name, None, None


def build_g6_bipartite():
    adj = [[0] * 6 for _ in range(6)]
    for h in range(3):
        adj[h][3 + h] = 1
        adj[h][3 + (h + 1) % 3] = 1
        adj[3 + (h + 2) % 3][h] = 1
    assert is_c3_free(adj)
    return adj


def build_oriented_bipartite_circ(a: int, b: int, steps_H: list[int]):
    n = a + b
    adj = [[0] * n for _ in range(n)]
    for i in range(a):
        out_l = {(i + s) % b for s in steps_H}
        for l in range(b):
            if l in out_l:
                adj[i][a + l] = 1
            else:
                adj[a + l][i] = 1
    assert is_c3_free(adj)
    return adj


def build_dihedral_2orbit(m: int, S00: list[int], S01: list[int], S10: list[int], S11: list[int]):
    n = 2 * m
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in S00:
            adj[i][(i + s) % m] = 1
        for s in S01:
            adj[i][m + (i + s) % m] = 1
        for s in S10:
            adj[m + i][(i + s) % m] = 1
        for s in S11:
            adj[m + i][m + (i + s) % m] = 1
    return adj


def build_dihedral_twist_14():
    out = []
    g1 = build_dihedral_2orbit(7, [5, 6], [1, 3], [3], [2, 4])
    if is_c3_free(g1):
        out.append(("G14_2orb_m7_neon46", g1))
    rng = random.Random(14001)
    for _ in range(40):
        s0 = rng.choice([[1, 2], [1, 3], [1, 4], [1]])
        s1 = [(-x) % 7 for x in s0]
        cands = list(range(7))
        rng.shuffle(cands)
        s01, s10 = [], []
        for t in cands:
            if is_c3_free(build_dihedral_2orbit(7, s0, s01 + [t], s10, s1)):
                s01.append(t)
                continue
            if is_c3_free(build_dihedral_2orbit(7, s0, s01, s10 + [t], s1)):
                s10.append(t)
        g = build_dihedral_2orbit(7, s0, s01, s10, s1)
        if is_c3_free(g) and is_strongly_connected(g) and len(s01) > 0 and len(s10) > 0:
            out.append((f"D7_twist_{s0}_{sorted(s01)}_{sorted(s10)}", g))
            if len(out) >= 10:
                break
    return out


def build_28v_rings_and_blowups():
    out = []
    c4 = circulant(4, [1])
    c7 = circulant(7, [1, 2])
    out.append(("C4[Circ7]", lex_blowup(c4, [c7, c7, c7, c7])))
    out.append(("Circ7[C4]", lex_blowup(c7, [c4] * 7)))
    n2 = circulant(8, [1, 3])
    for glue_pos in [1, 2, 3, 4, 5, 6, 7]:
        adj = [[0] * 28 for _ in range(28)]
        for r in range(4):
            priv = [7 * r + p for p in range(1, 7)]
            loc = [None] * 8
            loc[0] = 7 * r
            loc[glue_pos] = 7 * ((r + 1) % 4)
            p_iter = iter(priv)
            for idx in range(8):
                if loc[idx] is None:
                    loc[idx] = next(p_iter)
            for u in range(8):
                for v in range(8):
                    if n2[u][v]:
                        adj[loc[u]][loc[v]] = 1
        if is_c3_free(adj):
            out.append((f"Ring4_C8_13_glue{glue_pos}", adj))
    for steps in [[1, 3, 5, 7, 9], [1, 4, 7, 10], [1, 2, 3, 4, 5, 6, 7, 8, 9]]:
        g = circulant(28, steps)
        if is_c3_free(g):
            out.append((f"Circ28_{steps}", g))
    return out


def main():
    t0 = time.time()
    print("=" * 80, flush=True)
    print("M2-RED PHASE 1 (CP-SAT TURBO): (M_SINGLE) DEMOLITION + EXACT GLOBAL BILEVEL", flush=True)
    print("=" * 80, flush=True)

    # PART 1: Verify G6_bip
    print("\n[PART 1] Hand-constructed 6-vertex bipartite (M_single) counterexample G6_bip:", flush=True)
    g6 = build_g6_bipartite()
    w6 = [Fraction(3), Fraction(3), Fraction(3), Fraction(1), Fraction(1), Fraction(1)]
    U6 = [{1, 2}, {2, 0}, {0, 1}, set(), set(), set()]
    mn6, margins6 = exact_verify_m_single(g6, w6, U6)
    print(f"  G6_bip: C3-free={is_c3_free(g6)}, SC={is_strongly_connected(g6)}", flush=True)
    print(f"  w = {[int(x) for x in w6]}, U = {U6}", flush=True)
    print(f"  EXACT single_max margins = {[str(x) for x in margins6]}, min = {mn6} (> 0 => REFUTES M_single!)", flush=True)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(g6)
    w6_np = np.array([3, 3, 3, 1, 1, 1], dtype=float) / 12.0
    mu6, z6, p6 = solve_z_given_w(6, N, S, T, S_edges, edge_idx, Gamma, w6_np)
    print(f"  Full (M) at w=(3,3,3,1,1,1)/12: mu = {mu6:+.6f}, dual p* = {[round(float(x),4) for x in p6]}", flush=True)
    for K in [1, 2, 3, 4, 6]:
        st, wv, zf = solve_full_m_k_level_cpsat(g6, K=K, M_w=500, time_limit=6.0)
        print(f"  G6_bip EXACT GLOBAL CP-SAT K={K} (w in [1,500]): {st}", flush=True)

    # PART 2: Exhaustive n=4 and n=5 (deduplicated up to isomorphism!)
    print("\n[PART 2] Exhaustive (M_single) & Full (M) K=2,3 CP-SAT on ALL non-isomorphic n=4, n=5:", flush=True)
    for n in [4, 5]:
        t_n = time.time()
        raw = enumerate_c3_free_n(n, min_outdeg=1)
        seen = {}
        for adj in raw:
            key = canonical_graph(adj)
            if key not in seen:
                seen[key] = adj
        uniq = list(seen.values())
        ms_viols = []
        m_hits = []
        k2_prov = 0
        k3_prov = 0
        for idx, adj in enumerate(uniq):
            st, w_sol, Us = solve_m_single_cpsat(adj, M_w=1000, time_limit=3.0)
            if st == "VIOL":
                wf = [Fraction(x) for x in w_sol]
                mn_ex, mgs = exact_verify_m_single(adj, wf, Us)
                assert mn_ex > 0
                ms_viols.append((idx, adj, w_sol, Us, mn_ex))
            st2, w2, z2 = solve_full_m_k_level_cpsat(adj, K=2, M_w=500, time_limit=3.0)
            if st2 == "INFEASIBLE":
                k2_prov += 1
            elif st2 == "HIT":
                mn, pays = exact_verify_payoff(adj, [Fraction(x) for x in w2], z2)
                m_hits.append((n, idx, 2, adj, w2, z2, mn))
                print(f"  *** FULL (M) COUNTEREXAMPLE AT n={n}, K=2! mn={mn} ***", flush=True)
            st3, w3, z3 = solve_full_m_k_level_cpsat(adj, K=3, M_w=500, time_limit=3.0)
            if st3 == "INFEASIBLE":
                k3_prov += 1
            elif st3 == "HIT":
                mn, pays = exact_verify_payoff(adj, [Fraction(x) for x in w3], z3)
                m_hits.append((n, idx, 3, adj, w3, z3, mn))
                print(f"  *** FULL (M) COUNTEREXAMPLE AT n={n}, K=3! mn={mn} ***", flush=True)
        print(
            f"  n={n}: {len(raw)} labeled -> {len(uniq)} non-isomorphic ({time.time()-t_n:.2f}s) | "
            f"M_single VIOL={len(ms_viols)} | Full (M) K=2 INFEAS={k2_prov}/{len(uniq)}, K=3 INFEAS={k3_prov}/{len(uniq)}, HITS={len(m_hits)}",
            flush=True,
        )
        for idx, adj, w_sol, Us, mn_ex in ms_viols[:3]:
            print(f"    M_single VIOL n={n} #{idx}: SC={is_strongly_connected(adj)}, w={w_sol}, min_margin={mn_ex}, adj={adj}", flush=True)

    # PART 3: Structured + Bipartite + Near-Bipartite + 14v Dihedral + 28v Rings
    print("\n[PART 3] Attacking (M_single) & Full (M) across Structured, Bipartite, 14v Dihedral, 28v Rings:", flush=True)
    families = []
    families.append(("Bip_K33_sym", g6))
    families.append(("Bip_K44_d3", build_oriented_bipartite_circ(4, 4, [0, 1, 2])))
    families.append(("Bip_K55_d3", build_oriented_bipartite_circ(5, 5, [0, 1, 2])))
    families.append(("Bip_K55_d4", build_oriented_bipartite_circ(5, 5, [0, 1, 2, 3])))
    families.append(("Bip_K34_d3", build_oriented_bipartite_circ(3, 4, [0, 1, 2])))
    families.append(("Bip_K45_d3", build_oriented_bipartite_circ(4, 5, [0, 1, 2])))

    rng = random.Random(20270501)
    for k in range(10):
        a, b = rng.choice([(3, 4), (4, 4), (4, 5), (5, 5)])
        g_bip = [[0] * (a + b) for _ in range(a + b)]
        for i in range(a):
            for j in range(b):
                if rng.random() < 0.65:
                    g_bip[i][a + j] = 1
                else:
                    g_bip[a + j][i] = 1
        for l in range(b):
            if sum(g_bip[a + l]) == 0:
                h = rng.randrange(a)
                g_bip[h][a + l] = 0
                g_bip[a + l][h] = 1
        for h in range(a):
            if sum(g_bip[h]) == 0:
                l = rng.randrange(b)
                g_bip[a + l][h] = 0
                g_bip[h][a + l] = 1
        n_b = a + b
        pairs = [(u, v) for u in range(n_b) for v in range(n_b) if u != v and ((u < a) == (v < a))]
        rng.shuffle(pairs)
        for u, v in pairs:
            if not g_bip[v][u] and not any(g_bip[v][w] and g_bip[w][u] for w in range(n_b)):
                if rng.random() < 0.55:
                    g_bip[u][v] = 1
        if is_c3_free(g_bip):
            families.append((f"NearBip_{a}x{b}_{k}", g_bip))

    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    n4 = circulant(14, [1, 2, 3, 5])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1

    families.extend([
        ("Obs6_sec7", g6_obs),
        ("Circ7(1,2)", c7),
        ("N2=C8(1,3)", n2),
        ("N3=C11(1,2,4)", n3),
        ("N4=C14(1,2,3,5)", n4),
        ("C10_shift(2,3)", circulant(10, [2, 3])),
        ("C13_shift(2,3,4)", circulant(13, [2, 3, 4])),
        ("C4[T3,T2,T2,1]", lex_blowup(c4, [t3, t2, t2, [[0]]])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, [[0]], [[0]], [[0]]])),
        ("Circ7[T2,T2,1..]", lex_blowup(c7, [t2, t2] + [[[0]]] * 5)),
        ("N2[T2,1..]", lex_blowup(n2, [t2] + [[[0]]] * 7)),
        ("G6bip[T2,1..]", lex_blowup(g6, [t2] + [[[0]]] * 5)),
    ])
    families.extend(build_dihedral_twist_14()[:6])
    families.extend(build_28v_rings_and_blowups()[:6])

    ms_viols_list = []
    full_hits = []

    for name, adj in families:
        n = len(adj)
        st_ms, w_ms, U_ms = solve_m_single_cpsat(adj, M_w=1000, time_limit=3.0)
        if st_ms == "VIOL":
            mn_ex, _ = exact_verify_m_single(adj, [Fraction(x) for x in w_ms], U_ms)
            assert mn_ex > 0
            ms_viols_list.append((name, adj, w_ms, U_ms, mn_ex))
            ms_str = f"VIOL(ex=+{mn_ex})"
        else:
            ms_str = st_ms

        # Test Full (M)
        m_info = []
        if n <= 14:
            for K in ([2, 3] if n <= 10 else [2]):
                st_m, w_m, z_m = solve_full_m_k_level_cpsat(adj, K=K, M_w=500, time_limit=4.0)
                m_info.append(f"K{K}:{st_m}")
                if st_m == "HIT":
                    mn, pays = exact_verify_payoff(adj, [Fraction(x) for x in w_m], z_m)
                    full_hits.append((name, K, adj, w_m, z_m, mn))
                    print(f"  *** FULL (M) COUNTEREXAMPLE ON {name} (K={K})! min_payoff={mn} ***", flush=True)
        # Also test extreme weights + w_ms via LP!
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        test_ws = [np.ones(n) / n]
        if w_ms is not None:
            wm_arr = np.array(w_ms, dtype=float)
            test_ws.append(wm_arr / wm_arr.sum())
        for _ in range(10):
            w0 = np.array([math.exp(rng.uniform(-6.0, 6.0)) for _ in range(n)])
            w0 /= w0.sum()
            test_ws.append(w0)
        best_mu = -1e9
        for w0 in test_ws:
            tv, zv, _ = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w0)
            if tv is not None and tv > best_mu:
                best_mu = tv
            if tv is not None and tv > 1e-6:
                rat = try_rationalize_counterexample(adj, w0, zv)
                full_hits.append((name, "LP_extW", adj, w0, zv, rat))
                print(f"  *** FULL (M) COUNTEREXAMPLE ON {name} (LP_extW)! tv={tv:+.3e} ***", flush=True)
        m_info.append(f"LP_max_mu={best_mu:+.2e}")
        print(f"  {name:24s} (n={n:2d}): M_single={ms_str:14s} | {' | '.join(m_info)}", flush=True)

    print(f"\nPhase 1 DONE in {time.time()-t0:.1f}s: M_single violators = {len(ms_viols_list)}, FULL (M) HITS = {len(full_hits)}", flush=True)
    # Save verified M_single violators for Phase 2!
    out = {
        "m_single_violators": [
            {"name": nm, "n": len(a), "adj": a, "w": wm, "U": [sorted(list(s)) for s in Um], "exact_min_margin": str(mn)}
            for nm, a, wm, Um, mn in ms_viols_list
        ],
        "full_m_hits": len(full_hits),
    }
    with open("cloud_ch_closure/scripts/m2_red_phase1_results.json", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
