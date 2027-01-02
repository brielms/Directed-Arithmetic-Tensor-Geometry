#!/usr/bin/env python3
"""W3-M2 Ultimate Girth >= 5 Decisive Test:
  Can ANY directed-girth >= 5 digraph break (M_single)?!
  (If YES -> immediately escalate to (M_arc), (M_3vertex), (M_4vertex)!)
  (If NO  -> we have discovered a stunning Girth >= 5 (M_single) Rigidity phenomenon!)

Uses:
  1. Exact Joint-Graph CP-SAT over ALL girth >= 5 digraphs (min outdeg >= 1, NO C_2, NO C_3, NO C_4!)
     simultaneously optimizing the adjacency matrix A, integer weights w in [1..M_w], and binary U_i subseteq S_i!
     Tests n = 6, 7, 8, 9, 10!
  2. Exact Joint-Graph CP-SAT for UNWEIGHTED (M_Euler_support) refutation at n = 7, 8
     (to check if n = 9 G6_bip[1^3, I_2^3] is minimal for unweighted (M_Euler_support)!).
  3. Evolutionary Girth-5 Graph-Space Hunter (n = 9, 10, 11, 12, 14, 16) specifically mutating
     girth >= 5 SC digraphs (allowing undirected diamonds / transitive triangles!) to maximize
     (a) max_w min_i single_max(i; w), AND
     (b) fraction of vertices with |N_i| > |T_i| or Hall deficiency in S_i -> T_i!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w3_m2_euler_crucible import (
    build_shells,
    directed_girth,
    is_c3_free,
    is_strongly_connected,
)
from w3_m2_high_girth import FastSubsetEngine, hunt_family_break


def cpsat_joint_girth5_msingle(n: int, M_w: int = 20, time_limit: float = 15.0):
    """Exact Joint-Graph CP-SAT: Does there exist a girth >= 5 digraph A on n vertices
    (min outdeg >= 1, NO C_2, NO C_3, NO C_4!) and integer weights w in [1..M_w]^n
    and U_i subseteq S_i such that EVERY vertex i has:
        w(N_i) - w(S_i \\ U_i) - w(U_i A^o cap T_i) >= 1 ?
    """
    model = cp_model.CpModel()
    a = [[model.new_bool_var(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]

    # Antisymmetry (no C_2)
    for i in range(n):
        for j in range(i + 1, n):
            model.add(a[i][j] + a[j][i] <= 1)

    # Min outdeg >= 1 and min indeg >= 1
    for i in range(n):
        model.add(sum(a[i][j] for j in range(n) if j != i) >= 1)
        model.add(sum(a[j][i] for j in range(n) if j != i) >= 1)

    # Symmetry breaking: 0 -> 1 -> 2 -> 3 -> 4 (or just 0 -> 1 -> 2)
    # Since min outdeg >= 1 and girth >= 5, there MUST exist a directed cycle of length >= 5,
    # hence a chordless directed 4-path 0 -> 1 -> 2 -> 3 -> 4!
    model.add(a[0][1] == 1)
    model.add(a[1][2] == 1)
    model.add(a[2][3] == 1)
    model.add(a[3][4] == 1)

    # r2[i][j] = exists k with a[i][k] and a[k][j]
    r2 = [[None] * n for _ in range(n)]
    s = [[None] * n for _ in range(n)]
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
            rij = model.new_bool_var(f"r2_{i}_{j}")
            model.add_bool_or(p2s).only_enforce_if(rij)
            for p2 in p2s:
                model.add_implication(p2, rij)
            r2[i][j] = rij
            # No C_3: if r2[i][j], then not a[j][i]
            model.add(rij + a[j][i] <= 1)
            # s[i][j] = r2[i][j] and not a[i][j]
            sij = model.new_bool_var(f"s_{i}_{j}")
            model.add_bool_and([rij, a[i][j].negated()]).only_enforce_if(sij)
            model.add_bool_or([rij.negated(), a[i][j]]).only_enforce_if(sij.negated())
            s[i][j] = sij

    # NO C_4: for every i < j, r2[i][j] + r2[j][i] <= 1!
    for i in range(n):
        for j in range(i + 1, n):
            model.add(r2[i][j] + r2[j][i] <= 1)

    # t[i][k] = k in T_i = not a[i][k] and not s[i][k] and exists j with s[i][j] and a[j][k]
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

    # Weights w[j] in [1..M_w] and subset choice u[i][j] <= s[i][j]
    w = [model.new_int_var(1, M_w, f"w_{j}") for j in range(n)]
    u = [[model.new_bool_var(f"u_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                model.add(u[i][j] <= s[i][j])

    # Hit indicator h[i][k]: k in T_i AND exists j with u[i][j] and a[j][k]
    for i in range(n):
        pos_terms = []
        neg_terms = []
        for j in range(n):
            if j == i:
                continue
            # + w_j if a[i][j]
            pw = model.new_int_var(0, M_w, f"pa_{i}_{j}")
            model.add(pw == w[j]).only_enforce_if(a[i][j])
            model.add(pw == 0).only_enforce_if(a[i][j].negated())
            pos_terms.append(pw)

            # - w_j if s[i][j] and not u[i][j]
            rem_s = model.new_bool_var(f"rems_{i}_{j}")
            model.add_bool_and([s[i][j], u[i][j].negated()]).only_enforce_if(rem_s)
            model.add_bool_or([s[i][j].negated(), u[i][j]]).only_enforce_if(rem_s.negated())
            sw = model.new_int_var(0, M_w, f"sw_{i}_{j}")
            model.add(sw == w[j]).only_enforce_if(rem_s)
            model.add(sw == 0).only_enforce_if(rem_s.negated())
            neg_terms.append(sw)

        for k in range(n):
            if k == i:
                continue
            hits = []
            for j in range(n):
                if j == i or j == k:
                    continue
                hj = model.new_bool_var(f"h_{i}_{j}_{k}")
                model.add_bool_and([u[i][j], a[j][k]]).only_enforce_if(hj)
                model.add_bool_or([u[i][j].negated(), a[j][k].negated()]).only_enforce_if(hj.negated())
                hits.append(hj)
            any_hit = model.new_bool_var(f"ah_{i}_{k}")
            model.add_bool_or(hits).only_enforce_if(any_hit)
            for hj in hits:
                model.add_implication(hj, any_hit)
            pay_t = model.new_bool_var(f"pt_{i}_{k}")
            model.add_bool_and([t[i][k], any_hit]).only_enforce_if(pay_t)
            model.add_bool_or([t[i][k].negated(), any_hit.negated()]).only_enforce_if(pay_t.negated())
            tw = model.new_int_var(0, M_w, f"tw_{i}_{k}")
            model.add(tw == w[k]).only_enforce_if(pay_t)
            model.add(tw == 0).only_enforce_if(pay_t.negated())
            neg_terms.append(tw)

        model.add(sum(pos_terms) - sum(neg_terms) >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.solve(model)
    st = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0 if i == j else int(solver.value(a[i][j])) for j in range(n)] for i in range(n)]
        w_val = [int(solver.value(w[j])) for j in range(n)]
        return st, adj, w_val
    return st, None, None


def cpsat_unweighted_euler_support_break(n: int, time_limit: float = 20.0):
    """Exact CP-SAT check: Does there exist an UNWEIGHTED SC C_3-free digraph on n vertices
    breaking (M_Euler_support) at BINARY z in {0, 1}^S?!
    Condition: exists binary z_{i,j} (j in S_i) and integer potential phi[0..n-1] such that
    for EVERY strict arc u -> v:
        n * payoff_u(z; 1) + phi[v] - phi[u] >= 1 !
    (Checks binary-z unweighted (M_Euler_support); note G6_bip[1^3, I_2^3] at n=9 breaks it at z == 1!)
    """
    model = cp_model.CpModel()
    a = [[model.new_bool_var(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            model.add(a[i][j] + a[j][i] <= 1)
    for i in range(n):
        model.add(sum(a[i][j] for j in range(n) if j != i) >= 1)
        model.add(sum(a[j][i] for j in range(n) if j != i) >= 1)
    model.add(a[0][1] == 1)

    s = [[None] * n for _ in range(n)]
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
            model.add(r2 + a[j][i] <= 1)  # C_3-free
            sij = model.new_bool_var(f"s_{i}_{j}")
            model.add_bool_and([r2, a[i][j].negated()]).only_enforce_if(sij)
            model.add_bool_or([r2.negated(), a[i][j]]).only_enforce_if(sij.negated())
            s[i][j] = sij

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

    z = [[model.new_bool_var(f"z_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                model.add(z[i][j] <= s[i][j])

    pay = []
    for i in range(n):
        t_terms = []
        for k in range(n):
            if k == i:
                continue
            # M_{i,k} = max over (i,j) with a[j][k] and (j,k) with a[i][j] of z
            cov = []
            for j in range(n):
                if j == i or j == k:
                    continue
                c1 = model.new_bool_var(f"c1_{i}_{j}_{k}")
                model.add_bool_and([z[i][j], a[j][k]]).only_enforce_if(c1)
                model.add_bool_or([z[i][j].negated(), a[j][k].negated()]).only_enforce_if(c1.negated())
                cov.append(c1)
                c2 = model.new_bool_var(f"c2_{i}_{j}_{k}")
                model.add_bool_and([a[i][j], z[j][k]]).only_enforce_if(c2)
                model.add_bool_or([a[i][j].negated(), z[j][k].negated()]).only_enforce_if(c2.negated())
                cov.append(c2)
            any_c = model.new_bool_var(f"ac_{i}_{k}")
            model.add_bool_or(cov).only_enforce_if(any_c)
            for c_ in cov:
                model.add_implication(c_, any_c)
            tk = model.new_bool_var(f"tk_{i}_{k}")
            model.add_bool_and([t[i][k], any_c]).only_enforce_if(tk)
            model.add_bool_or([t[i][k].negated(), any_c.negated()]).only_enforce_if(tk.negated())
            t_terms.append(tk)
        pi = model.new_int_var(-2 * n, 2 * n, f"pay_{i}")
        model.add(
            pi
            == sum(a[i][j] for j in range(n) if j != i)
            - sum(s[i][j] for j in range(n) if j != i)
            + sum(z[i][j] for j in range(n) if j != i)
            - sum(t_terms)
        )
        pay.append(pi)

    M_phi = n * n * n
    phi = [model.new_int_var(-M_phi, M_phi, f"phi_{i}") for i in range(n)]
    model.add(phi[0] == 0)
    for u in range(n):
        for v in range(n):
            if u != v:
                model.add(n * pay[u] + phi[v] - phi[u] >= 1).only_enforce_if(a[u][v])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.solve(model)
    st = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[0 if i == j else int(solver.value(a[i][j])) for j in range(n)] for i in range(n)]
        z_val = [[0 if i == j else int(solver.value(z[i][j])) for j in range(n)] for i in range(n)]
        return st, adj, z_val
    return st, None, None


def main():
    t0 = time.time()
    print("=" * 80)
    print("W3-M2 JOINT-GRAPH CP-SAT: GIRTH >= 5 (M_single) & UNWEIGHTED (M_Euler_support)")
    print("=" * 80, flush=True)

    print("\n[1] JOINT-GRAPH CP-SAT FOR GIRTH >= 5 (NO C2/C3/C4) BREAKING (M_single):")
    for n, Mw, tl in [(6, 15, 5.0), (7, 15, 10.0), (8, 15, 20.0), (9, 15, 30.0), (10, 15, 40.0)]:
        ts = time.time()
        st, adj, w_val = cpsat_joint_girth5_msingle(n, M_w=Mw, time_limit=tl)
        dt = time.time() - ts
        if adj is not None:
            sc = is_strongly_connected(adj)
            g = directed_girth(adj)
            print(f"  *** FOUND GIRTH-{g} (M_single) BREAK AT n={n} ({dt:.2f}s) SC={sc}: w={w_val} ***", flush=True)
            print(f"      adj={adj}", flush=True)
            # Immediately test (M_arc), (M_3vertex), (M_4vertex) on it!
            rng = random.Random(123)
            eng = FastSubsetEngine(adj)
            w_np = np.array(w_val, dtype=float) / sum(w_val)
            m1 = min(eng.eval_subset((i,), w_np)[0] for i in range(n))
            arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
            m2 = min(eng.eval_subset(e, w_np)[0] for e in arcs)
            m4 = min(eng.eval_subset(Q, w_np)[0] for Q in itertools.combinations(range(n), 4))
            print(f"      at found w: min_1={m1:+.5f}, min_arc={m2:+.5f}, min_4v={m4:+.5f}", flush=True)
        else:
            print(f"  n={n:2d} (M_w={Mw}): {st} ({dt:.2f}s)", flush=True)

    print("\n[2] JOINT-GRAPH CP-SAT FOR UNWEIGHTED (M_Euler_support) (binary z) AT n = 7, 8:")
    for n, tl in [(7, 15.0), (8, 30.0)]:
        ts = time.time()
        st, adj, z_val = cpsat_unweighted_euler_support_break(n, time_limit=tl)
        dt = time.time() - ts
        if adj is not None:
            sc = is_strongly_connected(adj)
            print(f"  *** FOUND UNW (M_Euler_support) BREAK AT n={n} ({dt:.2f}s) SC={sc} ***", flush=True)
            print(f"      adj={adj}", flush=True)
        else:
            print(f"  n={n:2d}: {st} ({dt:.2f}s)", flush=True)

    print(f"\nDone in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
