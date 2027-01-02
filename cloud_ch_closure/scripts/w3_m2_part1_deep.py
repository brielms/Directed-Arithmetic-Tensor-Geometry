#!/usr/bin/env python3
"""W3-M2 Part 1 Deep Dissection:
  1. Exact CP-SAT check: Does ANY UNWEIGHTED SC C_3-free digraph on n = 7 or n = 8 break (M_Euler_bound)?
     (We know n <= 6 has 0 unweighted breaks, and n = 9 G6_bip[1^3, I_2^3] breaks BOTH
      (M_Euler_bound) and (M_Euler_support) at z == 1!)
  2. Exact rational dissection of:
     - G6_bip (n=6, w=[1,1,1,2,2,2], sum=9) & unweighted G6_bip[1^3, I_2^3] (n=9)
     - G_9 (n=9, NON-BIPARTITE!) breaking BOTH (M_Euler_bound) AND (M_Euler_support)!
     - Girth-5 host breaking (M_Euler_bound) (and check (M_Euler_support) on it!)
     - Strict separation: (M_Euler_bound) FAILS while (M_Euler_support) HOLDS!
  3. Universal (w-independent!) Eulerian circulations certifying Statement (M) for ALL w >= 0
     on H_2, G8_marc, H_3, C_11(1,3), C_13(1,3), C_14(1,4), C_17(1,4), and Heawood_Z7!
  4. Universal Coupled CFZ Eulerian circulation support test strictly on STRONGLY CONNECTED
     reflexive A (including G6_bip, obs6, obs6^op, T_5, Paley_7, digon-rich SC graphs, random SC)!
"""

from __future__ import annotations

import json
import math
import os
import random
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w3_m2_euler_crucible import (
    build_g6_bip,
    build_g8_marc,
    build_g9_canon,
    build_handle_circle,
    build_heawood_orientations,
    build_obs6,
    build_random_sc_girth,
    build_shells,
    circulant,
    directed_girth,
    is_c3_free,
    is_strongly_connected,
    solve_euler_support_given_w,
    solve_full_M_given_w,
    test_euler_bound_fixed_w,
    test_euler_bound_opt_w,
    test_univ_cfz_euler,
)


def cpsat_unweighted_euler_bound_break(n: int, time_limit: float = 15.0):
    """Exact CP-SAT search for ANY unweighted C_3-free digraph (min outdeg >= 1, min indeg >= 1,
    or strongly connected) on n vertices breaking (M_Euler_bound):
      exists integer potential phi in [0, 4n] and strict-arc graph A (C_3-free, min outdeg >= 1)
      such that for every strict arc u -> v:
        |N_u| - |S_v cap T_u| + phi[v] - phi[u] >= 1  (multiplied by scale K to allow fractional phi!).
    Wait: since c_1(u, v) is integer, any directed cycle sum is integer, so min-mean-cycle > 0
    <=> every directed cycle sum >= 1 <=> min-mean-cycle >= 1/n!
    Multiplying by n: exists integer potential phi in [0, n^3] such that for EVERY arc u -> v:
        n * (|N_u| - |S_v cap T_u|) + phi[v] - phi[u] >= 1 !!
    THAT IS 100% EXACT (NECESSARY AND SUFFICIENT)!
    """
    model = cp_model.CpModel()
    a = [[model.new_bool_var(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]

    # Antisymmetry + C_3-free
    for i in range(n):
        for j in range(i + 1, n):
            model.add(a[i][j] + a[j][i] <= 1)
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            for k in range(n):
                if k == i or k == j:
                    continue
                if i < j and i < k:
                    model.add(a[i][j] + a[j][k] + a[k][i] <= 2)
                    model.add(a[i][k] + a[k][j] + a[j][i] <= 2)

    # Min outdeg >= 1 and min indeg >= 1 (necessary for SC; we filter SC on solutions or add reachability)
    for i in range(n):
        model.add(sum(a[i][j] for j in range(n) if j != i) >= 1)
        model.add(sum(a[j][i] for j in range(n) if j != i) >= 1)

    # Symmetry breaking: vertex 0 has arc 0 -> 1, and outdeg[0] >= outdeg[i]
    model.add(a[0][1] == 1)

    # Define 2-step reachability r2[i][j] = exists k != i,j with a[i][k] and a[k][j]
    s = [[None] * n for _ in range(n)]  # j in S_i
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            p2s = []
            for k in range(n):
                if k == i or k == j:
                    continue
                p2 = model.new_bool_var(f"p2_{i}_{k}_{j}")
                model.add_bool_and([a[i][k], a[k][j]]).only_enforce_if(p2)
                model.add_bool_or([a[i][k].negated(), a[k][j].negated()]).only_enforce_if(p2.negated())
                p2s.append(p2)
            r2 = model.new_bool_var(f"r2_{i}_{j}")
            model.add_bool_or(p2s).only_enforce_if(r2)
            for p2 in p2s:
                model.add_implication(p2, r2)
            # s[i][j] = r2[i][j] and not a[i][j]
            sij = model.new_bool_var(f"s_{i}_{j}")
            model.add_bool_and([r2, a[i][j].negated()]).only_enforce_if(sij)
            model.add_bool_or([r2.negated(), a[i][j]]).only_enforce_if(sij.negated())
            s[i][j] = sij

    # Define t[i][k] = k in T_i: not a[i][k], not s[i][k], and exists j != i,k with s[i][j] and a[j][k]
    t = [[None] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            p3s = []
            for j in range(n):
                if j == i or j == k:
                    continue
                p3 = model.new_bool_var(f"p3_{i}_{j}_{k}")
                model.add_bool_and([s[i][j], a[j][k]]).only_enforce_if(p3)
                model.add_bool_or([s[i][j].negated(), a[j][k].negated()]).only_enforce_if(p3.negated())
                p3s.append(p3)
            r3 = model.new_bool_var(f"r3_{i}_{k}")
            model.add_bool_or(p3s).only_enforce_if(r3)
            for p3 in p3s:
                model.add_implication(p3, r3)
            tik = model.new_bool_var(f"t_{i}_{k}")
            model.add_bool_and([r3, a[i][k].negated(), s[i][k].negated()]).only_enforce_if(tik)
            model.add_bool_or([r3.negated(), a[i][k], s[i][k]]).only_enforce_if(tik.negated())
            t[i][k] = tik

    # Potential phi[0..n-1]
    M_phi = n * n * n
    phi = [model.new_int_var(-M_phi, M_phi, f"phi_{i}") for i in range(n)]
    model.add(phi[0] == 0)

    # For every ordered pair u != v:
    # if a[u][v]: n * (|N_u| - |S_v cap T_u|) + phi[v] - phi[u] >= 1
    for u in range(n):
        deg_u = sum(a[u][j] for j in range(n) if j != u)
        for v in range(n):
            if u == v:
                continue
            inter_uv = []
            for k in range(n):
                if k == u or k == v:
                    continue
                ik = model.new_bool_var(f"st_{u}_{v}_{k}")
                model.add_bool_and([s[v][k], t[u][k]]).only_enforce_if(ik)
                model.add_bool_or([s[v][k].negated(), t[u][k].negated()]).only_enforce_if(ik.negated())
                inter_uv.append(ik)
            model.add(n * (deg_u - sum(inter_uv)) + phi[v] - phi[u] >= 1).only_enforce_if(a[u][v])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.solve(model)
    st_name = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0 if i == j else int(solver.value(a[i][j])) for j in range(n)] for i in range(n)]
        phi_val = [int(solver.value(phi[i])) for i in range(n)]
        return st_name, adj, phi_val
    return st_name, None, None


def find_universal_circulation(adj: list[list[int]]):
    """Solve dual LP for w-independent Eulerian circulation f >= 0 on E(A) (sum f = 1) minimizing
      max_{x in V} sum_{(u,v) in E} f(u,v) * (1_{x in N_u} - 1_{x in S_v cap T_u}).
    Returns (max_coeff, f_dict). If max_coeff <= 0, f certifies Statement (M) for ALL w >= 0!
    """
    n = len(adj)
    N, S, T, _, _, _, _, arcs = build_shells(adj)
    m = len(arcs)
    # Variables: [M_var, f_0..f_{m-1}]
    nv = 1 + m
    c = np.zeros(nv)
    c[0] = 1.0  # minimize M_var
    # For each x in 0..n-1: sum_e f_e (1_{x in N_u} - 1_{x in S_v cap T_u}) - M_var <= 0
    A_ub = np.zeros((n, nv))
    for x in range(n):
        A_ub[x, 0] = -1.0
        for eidx, (u, v) in enumerate(arcs):
            coeff = (1.0 if x in N[u] else 0.0) - (1.0 if x in (S[v] & T[u]) else 0.0)
            A_ub[x, 1 + eidx] = coeff
    # Flow conservation: n equations (one redundant) + sum f = 1
    A_eq = np.zeros((n + 1, nv))
    b_eq = np.zeros(n + 1)
    for eidx, (u, v) in enumerate(arcs):
        A_eq[u, 1 + eidx] += 1.0
        A_eq[v, 1 + eidx] -= 1.0
        A_eq[n, 1 + eidx] = 1.0
    b_eq[n] = 1.0
    bounds = [(None, None)] + [(0.0, None)] * m
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None
    f_dict = {arcs[i]: float(res.x[1 + i]) for i in range(m) if res.x[1 + i] > 1e-8}
    return float(res.x[0]), f_dict


def main():
    t0 = time.time()
    rng = random.Random(2027010203)
    print("=" * 80)
    print("W3-M2 PART 1 DEEP DISSECTION")
    print("=" * 80, flush=True)

    # 1. Exact CP-SAT for unweighted (M_Euler_bound) at n = 6, 7, 8!
    print("\n[1] EXACT CP-SAT FOR UNWEIGHTED (M_Euler_bound) REFUTATION AT n = 6, 7, 8:")
    for n_test, tl in [(6, 5.0), (7, 15.0), (8, 30.0)]:
        ts = time.time()
        st, adj, phi = cpsat_unweighted_euler_bound_break(n_test, time_limit=tl)
        dt = time.time() - ts
        if adj is not None:
            sc = is_strongly_connected(adj)
            mu, _, _ = test_euler_bound_fixed_w(adj, np.ones(n_test) / n_test)
            v_es, _, _, _, _ = solve_euler_support_given_w(adj, np.ones(n_test) / n_test)
            print(
                f"  n={n_test}: {st} ({dt:.2f}s) | SC={sc} | unw_mu={mu:+.6f} | unw_V_euler_supp={v_es:+.6f} | adj={adj}",
                flush=True,
            )
        else:
            print(f"  n={n_test}: {st} ({dt:.2f}s)!", flush=True)

    # 2. Dissect G_9 (non-bipartite!) & find clean integer weights breaking BOTH (M_Euler_bound) and (M_Euler_support)
    print("\n[2] NON-BIPARTITE G_9 (n=9) & GIRTH-5 BREAKS OF (M_Euler_bound) / (M_Euler_support):")
    g9 = build_g9_canon()
    t_opt, w_opt, phi_opt = test_euler_bound_opt_w(g9, min_w=0.01)
    # Try nice small integer weights around w_opt
    w_int_g9 = [max(1, int(round(x * 20))) for x in w_opt]
    w_g9 = np.array(w_int_g9, dtype=float) / sum(w_int_g9)
    mu_g9, phi_g9, _ = test_euler_bound_fixed_w(g9, w_g9)
    ves_g9, zes_g9, phies_g9, _, _ = solve_euler_support_given_w(g9, w_g9)
    vm_g9, _, pm_g9 = solve_full_M_given_w(g9, w_g9)
    print(f"  G_9 w_opt={np.round(w_opt, 4).tolist()} -> int w={w_int_g9} (sum={sum(w_int_g9)}):")
    print(f"      Euler_bound mu={mu_g9:+.6f} | Euler_support V={ves_g9:+.6f} | full(M) V={vm_g9:+.6f}")
    print(f"      z_es={np.round(zes_g9, 3).tolist()[:20]}... (all binary? {all(abs(x-round(x))<1e-6 for x in zes_g9)})", flush=True)

    # Also test G_9 with even simpler integer weight!
    for mult in [5, 8, 10, 12]:
        wi = [max(1, int(round(x * mult))) for x in w_opt]
        wf = np.array(wi, dtype=float) / sum(wi)
        mu_, _, _ = test_euler_bound_fixed_w(g9, wf)
        ves_, _, _, _, _ = solve_euler_support_given_w(g9, wf)
        if mu_ > 1e-6 and ves_ > 1e-6:
            print(f"      Simpler G_9 w={wi} (sum={sum(wi)}): mu={mu_:+.6f}, V_es={ves_:+.6f}", flush=True)

    # Find a small girth-5 host breaking (M_Euler_bound) and check (M_Euler_support) on it!
    print("  --- Hunting smallest girth-5 host breaking (M_Euler_bound) & testing (M_Euler_support) ---")
    g5_found = None
    for nr in [10, 11, 12, 13, 14]:
        for k in range(60):
            g = build_random_sc_girth(nr, 5, rng)
            if g is None:
                continue
            t_o, w_o, phi_o = test_euler_bound_opt_w(g, min_w=0.0)
            if t_o > 1e-6:
                t_p, w_p, phi_p = test_euler_bound_opt_w(g, min_w=1e-3)
                ves, _, _, _, _ = solve_euler_support_given_w(g, w_p)
                print(
                    f"      FOUND girth-5 n={nr} (g={directed_girth(g)}, m={sum(sum(r) for r in g)}): "
                    f"opt_t={t_o:+.6f}, t_pos={t_p:+.6f}, V_euler_supp(at ebW)={ves:+.6f}",
                    flush=True,
                )
                g5_found = (g, w_p, t_p, ves)
                break
        if g5_found is not None:
            break

    # 3. Universal (w-independent!) Eulerian Circulations on Named Hosts!
    print("\n[3] UNIVERSAL (w-INDEPENDENT!) EULERIAN CIRCULATIONS CERTIFYING (M) FOR ALL w >= 0:")
    univ_circ_hosts = [
        ("C_4", circulant(4, [1])),
        ("C_5", circulant(5, [1])),
        ("Circ_7(1,2)", circulant(7, [1, 2])),
        ("N_2=C_8(1,3)", circulant(8, [1, 3])),
        ("G8_marc", build_g8_marc()),
        ("H_2", build_handle_circle(2)),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4])),
        ("H_3", build_handle_circle(3)),
        ("C_11(1,3)", circulant(11, [1, 3])),
        ("C_13(1,3)", circulant(13, [1, 3])),
        ("C_14(1,4)", circulant(14, [1, 4])),
        ("C_17(1,4)", circulant(17, [1, 4])),
        ("Heawood_Z7_2f1b", build_heawood_orientations(random.Random(1))[0][1]),
    ]
    for name, adj in univ_circ_hosts:
        mc, fdict = find_universal_circulation(adj)
        # Check vertex marginals
        n = len(adj)
        lam = [0.0] * n
        for (u, v), fv in fdict.items():
            lam[u] += fv
        supp_arcs = len(fdict)
        supp_v = sum(1 for x in lam if x > 1e-6)
        print(
            f"  {name:18s} (n={n:2d}): max_x coeff = {mc:+.6f} | |supp(f)|={supp_arcs:2d} arcs, {supp_v:2d} verts",
            flush=True,
        )
        if name in ("G8_marc", "H_2"):
            print(f"      f = {[(e, round(v, 5)) for e, v in sorted(fdict.items())]}", flush=True)

    # 4. Universal Coupled CFZ Eulerian Circulation Support STRICTLY on STRONGLY CONNECTED reflexive A!
    print("\n[4] UNIVERSAL COUPLED CFZ EULERIAN CIRCULATION SUPPORT ON STRONGLY CONNECTED REFLEXIVE A:")
    # Build SC reflexive hosts: G6_bip (with diag 1), G_9 (with diag 1), obs6, obs6^op, T_5, Paley_7,
    # plus random SC reflexive (with digons & C_3s), plus G6_bip + digon!
    def to_refl(adj):
        n = len(adj)
        A = np.array(adj, dtype=int)
        for i in range(n):
            A[i, i] = 1
        return A

    sc_univ_hosts = [
        ("G6_bip_refl", to_refl(build_g6_bip())),
        ("G_9_refl", to_refl(build_g9_canon())),
        ("G8_marc_refl", to_refl(build_g8_marc())),
        ("H_2_refl", to_refl(build_handle_circle(2))),
        ("obs6", build_obs6()),
        ("obs6^op", build_obs6().T.copy()),
    ]
    # Add random SC reflexive with digons and C_3s (explicitly checking SC on BOTH strict and asym arcs!)
    for nr in [5, 6, 7]:
        cnt = 0
        for _ in range(500):
            if cnt >= 4:
                break
            A = np.eye(nr, dtype=int)
            for i in range(nr):
                for j in range(nr):
                    if i != j and rng.random() < 0.45:
                        A[i, j] = 1
            strict_adj = [[1 if i != j and A[i, j] == 1 else 0 for j in range(nr)] for i in range(nr)]
            asym_adj = [[1 if i != j and A[i, j] == 1 and A[j, i] == 0 else 0 for j in range(nr)] for i in range(nr)]
            if is_strongly_connected(strict_adj) and is_strongly_connected(asym_adj):
                dig = sum(1 for i in range(nr) for j in range(i + 1, nr) if A[i, j] and A[j, i])
                if dig >= 1:
                    sc_univ_hosts.append((f"SC_dig_n{nr}_{cnt}(d={dig})", A))
                    cnt += 1

    # Also test SC tournaments with extra digons
    obs6_op = build_obs6().T.copy()
    for dlist, dname in [([(0, 4)], "obs6op+1d"), ([(0, 4), (1, 3)], "obs6op+2d")]:
        A = obs6_op.copy()
        for u, v in dlist:
            A[u, v] = 1
            A[v, u] = 1
        sc_univ_hosts.append((dname, A))

    for name, A in sc_univ_hosts:
        r = test_univ_cfz_euler(name, A, rng)
        print(
            f"  {name:22s} (n={r['n']}): zg={r['n_zero_gap_arcs']:2d}(cyc={str(r['has_zero_gap_cycle']):5s}) | "
            f"asym_es={r['max_val_asym_euler_support']:+.6f} | strict_es={r['max_val_strict_euler_support']:+.6f}",
            flush=True,
        )

    print(f"\nDone in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
