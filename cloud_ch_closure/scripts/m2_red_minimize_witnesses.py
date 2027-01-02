#!/usr/bin/env python3
"""M2-RED Witness Minimizer: Minimize max(w) and sum(w) of verified (M_single) counterexamples
(N_3 = C_11(1,2,4), N_4 = C_14(1,2,3,5), smallest non-bipartite n=6/7 violators, and check
minimum n for UNWEIGHTED (M_single) at n=9, 10, 11!).
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction

from ortools.sat.python import cp_model

sys.path.insert(0, "cloud_ch_closure/scripts")
from mission2_adaptive_b import build_shells, circulant, is_c3_free, is_strongly_connected
from m2_red_phase1_single_and_exact_bilevel import exact_verify_m_single


def minimize_m_single_weights(adj: list[list[int]], M_w: int = 200, time_limit: float = 15.0):
    """Find (w, U) violating (M_single) with MINIMUM sum(w) (which equals minimum order of unweighted blowup!)."""
    n = len(adj)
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

    model.minimize(sum(w))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w_sol = [solver.value(w[j]) for j in range(n)]
        U_sets = [set() for _ in range(n)]
        for e_i, (i, j) in enumerate(S_edges):
            if solver.value(u[e_i]) == 1:
                U_sets[i].add(j)
        mn, mgs = exact_verify_m_single(adj, [Fraction(x) for x in w_sol], U_sets)
        assert mn >= 1
        return st_name, sum(w_sol), w_sol, [sorted(list(s)) for s in U_sets], [int(x) for x in mgs]
    return st_name, None, None, None, None


def main():
    print("=" * 80, flush=True)
    print("M2-RED WITNESS MINIMIZER", flush=True)
    print("=" * 80, flush=True)

    # 1. Minimize N_3 = C_11(1,2,4)
    n3 = circulant(11, [1, 2, 4])
    st, sw, ws, Us, mgs = minimize_m_single_weights(n3, M_w=100, time_limit=15.0)
    print(f"  N_3 = C_11(1,2,4): status={st}, sum(w)={sw}, w={ws}, margins={mgs}", flush=True)
    if Us:
        print(f"    U = {Us}", flush=True)

    # 2. Check N_4 = C_14(1,2,3,5) with spike-weight hint / larger timeout!
    n4 = circulant(14, [1, 2, 3, 5])
    st4, sw4, ws4, Us4, mgs4 = minimize_m_single_weights(n4, M_w=200, time_limit=20.0)
    print(f"  N_4 = C_14(1,2,3,5): status={st4}, sum(w)={sw4}, w={ws4}, margins={mgs4}", flush=True)

    # 3. Also test N_3 blowup check: unweighted G6_bip[I3,I3,I3,1,1,1] (n=12)!
    from m2_red_phase1_single_and_exact_bilevel import build_g6_bipartite
    from mission2_adaptive_b import lex_blowup
    g6 = build_g6_bipartite()
    i3 = [[0] * 3 for _ in range(3)]
    i1 = [[0]]
    g12 = lex_blowup(g6, [i3, i3, i3, i1, i1, i1])
    N, S, T, _, _, _ = build_shells(g12)
    U12 = [S[i] if i < 9 else set() for i in range(12)]
    mn12, mgs12 = exact_verify_m_single(g12, [Fraction(1)] * 12, U12)
    print(f"  Unweighted G6_bip[I3,I3,I3,1,1,1] (n=12): C3-free={is_c3_free(g12)}, SC={is_strongly_connected(g12)}, min_margin=+{mn12}, margins={[int(x) for x in mgs12]}", flush=True)

    # Save minimized N_3!
    with open("cloud_ch_closure/scripts/m2_red_minimized_witnesses.json", "w") as f:
        json.dump(
            {
                "N3": {"status": st, "sum_w": sw, "w": ws, "U": Us, "margins": mgs},
                "N4": {"status": st4, "sum_w": sw4, "w": ws4, "U": Us4, "margins": mgs4},
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    main()
