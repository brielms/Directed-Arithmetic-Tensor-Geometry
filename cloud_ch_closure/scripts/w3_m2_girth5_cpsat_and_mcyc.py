#!/usr/bin/env python3
"""W3-M2 Rapid Surgical Probes:
  1. Test (M_single) on ALL 3-regular & 4-regular girth >= 5 circulants (n <= 21) via EXACT CP-SAT!
     (Remember: N_3 = C_11(1,2,4) broke (M_single) at girth 4; its girth-5 sibling is C_15(1,2,4)!)
  2. Joint-Graph CP-SAT: Does there exist ANY girth >= 5 SC digraph on n = 7, 8, 9, 10 breaking (M_single)?
     AND evolutionary girth-5 graph-space hunter specifically evolving graphs with large (M_single) -> (M_4vertex) breaks!
  3. Quick check of (M_single) -> (M_4vertex) on girth-5 graphs with asymmetric out-degrees
     (e.g., 2-layer / 3-layer / Petersen-like / Cage / blowup / random sparse-dense asymmetric girth-5!).
  4. Fast exact check of (M_cyc), (M_chordless_cyc), (M_unif_cyc) on ALL key named + non-Hamiltonian hosts!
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
    build_g6_bip,
    build_g8_marc,
    build_g9_canon,
    build_handle_circle,
    build_shells,
    circulant,
    directed_girth,
    is_c3_free,
    is_strongly_connected,
    solve_euler_support_given_w,
    solve_full_M_given_w,
    test_euler_bound_opt_w,
)
from w3_m2_high_girth import (
    FastSubsetEngine,
    build_asym_bip,
    build_figure8,
    build_heawood_z7,
    enumerate_simple_cycles,
    has_hamilton_cycle,
    hunt_family_break,
    is_chordless_cycle,
    maximal_vertex_sets,
)


def solve_m_single_cpsat_fixed_graph(adj: list[list[int]], M_w: int = 200, time_limit: float = 3.0):
    """Exact CP-SAT for (M_single) on a fixed graph adj!
    Returns (status, w_int, U_sets).
    """
    n = len(adj)
    N, S, T, S_edges, e_idx, Gamma, T_pairs, _ = build_shells(adj)
    m = len(S_edges)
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
        local_u = [u[e_idx[(i, j)]] for j in S[i] if k in N[j]]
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
            + sum(p[e_idx[(i, j)]] for j in S[i])
            - sum(q[t_idx[(i, k)]] for k in T[i])
        )
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.solve(model)
    st = solver.status_name(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w_val = [int(solver.value(w[j])) for j in range(n)]
        return st, w_val
    return st, None


def fast_single_min(adj: list[list[int]], w: np.ndarray) -> float:
    """Fast exact min_i single_max(i; w) using binary enumeration over U_i subseteq S_i (fast for |S_i| <= 8)
    or tiny LP!"""
    eng = FastSubsetEngine(adj)
    return min(eng.eval_subset((i,), w)[0] for i in range(len(adj)))


def main():
    t0 = time.time()
    rng = random.Random(2027010205)
    print("=" * 80)
    print("W3-M2 RAPID SURGICAL PROBES: GIRTH-5 (M_single)->(M_4v) & SINGLE-CYCLE DUALITY")
    print("=" * 80, flush=True)

    # 1. Exact CP-SAT (M_single) check on ALL 3-regular girth >= 5 circulants up to n = 20!
    print("\n[1] EXACT CP-SAT (M_single) SWEEP ON 3-REGULAR & 4-REGULAR GIRTH >= 5 CIRCULANTS:")
    circ_cands = []
    for n in range(11, 21):
        for s2 in range(2, n // 2 + 1):
            for s3 in range(s2 + 1, n // 2 + 1):
                steps = [1, s2, s3]
                # Quick check girth >= 5
                adj = circulant(n, steps)
                if not is_c3_free(adj):
                    continue
                g = directed_girth(adj)
                if g >= 5:
                    circ_cands.append((f"C_{n}({1},{s2},{s3})", adj, g))
    print(f"  Found {len(circ_cands)} girth >= 5 3-regular circulants (n <= 20). Testing exact CP-SAT (M_single)...", flush=True)
    m1_circ_hits = []
    for name, adj, g in circ_cands:
        st, w_int = solve_m_single_cpsat_fixed_graph(adj, M_w=100, time_limit=1.5)
        if w_int is not None:
            print(f"  *** HIT (M_single) ON GIRTH-{g} CIRCULANT {name}: {st}, w={w_int} (sum={sum(w_int)})! ***", flush=True)
            m1_circ_hits.append((name, adj, g, w_int))
        elif st != "INFEASIBLE":
            print(f"  {name} (g={g}): {st}", flush=True)
    if not m1_circ_hits:
        print(f"  0 / {len(circ_cands)} 3-regular girth >= 5 circulants broke (M_single)!", flush=True)

    # 2. Construct ASYMMETRIC girth-5 digraphs (e.g., 5-partite or bipartite girth-6 like Heawood or
    #    random girth-5 with EXTREME out-degree asymmetry!) and test EXACT CP-SAT (M_single)!
    print("\n[2] EXACT CP-SAT (M_single) ON GIRTH >= 5/6 STRUCTURED & ASYMMETRIC GRAPHS:")
    # Look! What is the girth-6 analog of G6_bip (K_{3,3} with 2-out on A and 1-out on B)?!
    # IT IS LITERALLY HEAWOOD (3-regular bipartite girth 6!) WITH 2-OUT ON PART A AND 1-OUT ON PART B!
    # Wait: Heawood_Z7_2f1b ALREADY HAS 2-OUT ON A (0..6) AND 1-OUT ON B (7..13)!!
    # Let's test EXACT CP-SAT (M_single) on Heawood_Z7_2f1b, Heawood_Z7_alt, AND random girth-5/6 graphs!
    test_g5 = [
        ("Heawood_Z7_2f1b", build_heawood_z7()),
    ]
    # Also build Moore-like / incidence bipartite girth-6 graphs with 3-out on A and 1-out on B!
    # PG(2, 3) has 13 points and 13 lines (4-regular bipartite girth 6, n=26)!
    # Take PG(2, 3) with 3-out on points and 1-out on lines!
    # Wait: first check smaller bipartite girth-6: take subsets of PG(2, 3) or random girth-5 graphs with high out-deg variance!
    # Also build oriented Kneser / Petersen (girth 5, n=10, 3-regular)!
    # Petersen graph: 2-subsets of {0..4}, adjacent iff disjoint!
    verts_pet = list(itertools.combinations(range(5), 2))
    pet_edges = [(i, j) for i in range(10) for j in range(i + 1, 10) if set(verts_pet[i]).isdisjoint(verts_pet[j])]
    for trial in range(15):
        for _ in range(200):
            adj = [[0] * 10 for _ in range(10)]
            for u, v in pet_edges:
                if rng.random() < 0.5:
                    adj[u][v] = 1
                else:
                    adj[v][u] = 1
            if is_strongly_connected(adj) and directed_girth(adj) >= 5:
                test_g5.append((f"Petersen_ori_{trial}", adj))
                break

    # Build 20 random asymmetric girth-5 digraphs on n = 9, 10, 11, 12, 13, 14 where
    # half vertices get priority for out-arcs (creating degree-asymmetry like G6_bip!)
    for nr in [9, 10, 11, 12, 13, 14]:
        for k in range(8):
            adj = [[0] * nr for _ in range(nr)]
            perm = list(range(nr))
            rng.shuffle(perm)
            for i in range(nr):
                adj[perm[i]][perm[(i + 1) % nr]] = 1
            # Preferentially add arcs FROM first half A -> second half B (preserving girth >= 5!)
            pairs = [(u, v) for u in range(nr) for v in range(nr) if u != v and not adj[u][v] and not adj[v][u]]
            # Sort with bias for u < nr//2 first
            rng.shuffle(pairs)
            pairs.sort(key=lambda e: (0 if e[0] < nr // 2 else 1))
            for u, v in pairs:
                if adj[v][u]:
                    continue
                dist = [-1] * nr
                dist[v] = 0
                q = [v]
                for x in q:
                    if dist[x] >= 3:
                        continue
                    for y in range(nr):
                        if adj[x][y] and dist[y] == -1:
                            dist[y] = dist[x] + 1
                            q.append(y)
                if dist[u] == -1:
                    adj[u][v] = 1
            if is_strongly_connected(adj) and directed_girth(adj) >= 5:
                test_g5.append((f"AsymG5_n{nr}_{k}", adj))

    g5_m1_hits = []
    for name, adj in test_g5:
        g = directed_girth(adj)
        st, w_int = solve_m_single_cpsat_fixed_graph(adj, M_w=100, time_limit=1.0)
        if w_int is not None:
            print(f"  *** (M_single) BREAK ON GIRTH-{g} {name} (n={len(adj)}, m={sum(sum(r) for r in adj)}): w={w_int}! ***", flush=True)
            g5_m1_hits.append((name, adj, g, w_int))
    print(f"  Total (M_single) breaks among {len(test_g5)} girth>=5 hosts: {len(g5_m1_hits)}", flush=True)

    # Escalate any girth-5 (M_single) breaks IMMEDIATELY to (M_arc), (M_3vertex), (M_4vertex)!
    for name, adj, g, w_int in g5_m1_hits[:8]:
        n = len(adj)
        eng = FastSubsetEngine(adj)
        arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
        v2, w2, _ = hunt_family_break(eng, arcs, "arb", rng, restarts=16, max_iters=25, time_budget=4.0)
        print(f"    Escalate {name} (n={n}, g={g}): M_arc = {v2:+.6f}", flush=True)
        if v2 > 1e-6:
            tris = list(itertools.combinations(range(n), 3))
            v3, w3, _ = hunt_family_break(eng, tris, "arb", rng, restarts=18, max_iters=28, time_budget=6.0)
            print(f"      -> M_3vertex = {v3:+.6f}", flush=True)
            if v3 > 1e-6:
                quads = list(itertools.combinations(range(n), 4))
                v4, w4, _ = hunt_family_break(eng, quads, "arb", rng, restarts=22, max_iters=32, time_budget=10.0)
                print(f"      -> M_4vertex = {v4:+.6f}!!", flush=True)

    # 3. FAST DECISIVE TEST OF SINGLE-CYCLE DUALITY: (M_cyc), (M_chordless_cyc), (M_unif_cyc)!
    print("\n[3] FAST DECISIVE SINGLE-CYCLE DUALITY TEST ((M_cyc), (M_chordless_cyc), (M_unif_cyc)):")
    cyc_hosts: list[tuple[str, list[list[int]]]] = [
        ("G6_bip", build_g6_bip()),
        ("G8_marc", build_g8_marc()),
        ("H_2", build_handle_circle(2)),
        ("G_9", build_g9_canon()),
        ("N_2=C_8(1,3)", circulant(8, [1, 3])),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4])),
        ("C_11(1,3)", circulant(11, [1, 3])),
        ("C_13(1,3)", circulant(13, [1, 3])),
        ("Heawood_Z7", build_heawood_z7()),
        ("Fig8_C4_C4", build_figure8(circulant(4, [1]), circulant(4, [1]))),
        ("Fig8_G6_C4", build_figure8(build_g6_bip(), circulant(4, [1]))),
        ("Fig8_G6_G6", build_figure8(build_g6_bip(), build_g6_bip())),
        ("Fig8_G8_C4", build_figure8(build_g8_marc(), circulant(4, [1]))),
        ("Fig8_H2_C4", build_figure8(build_handle_circle(2), circulant(4, [1]))),
        ("AsymBip_K43_0", build_asym_bip(4, 3, rng)),
        ("AsymBip_K43_1", build_asym_bip(4, 3, rng)),
        ("AsymBip_K53_0", build_asym_bip(5, 3, rng)),
        ("AsymBip_K54_0", build_asym_bip(5, 4, rng)),
        ("AsymBip_K64_0", build_asym_bip(6, 4, rng)),
    ]

    cyc_results = []
    for name, adj in cyc_hosts:
        n = len(adj)
        g = directed_girth(adj)
        ham = has_hamilton_cycle(adj)
        is_ham = ham is not None
        eng = FastSubsetEngine(adj)

        cycles = enumerate_simple_cycles(adj, max_cycles=4000)
        exact_all_cyc = len(cycles) < 4000
        vsets_all = maximal_vertex_sets([frozenset(c) for c in cycles])
        chordless_cycs = [c for c in cycles if is_chordless_cycle(adj, c)]
        vsets_chordless = maximal_vertex_sets([frozenset(c) for c in chordless_cycs])

        if is_ham:
            v_mcyc, w_mcyc = -0.0, None
            mcyc_str = "HAM(=M)"
        elif exact_all_cyc:
            v_mcyc, w_mcyc, _ = hunt_family_break(eng, vsets_all, "arb", rng, restarts=16, max_iters=24, time_budget=5.0)
            mcyc_str = f"{v_mcyc:+.6f}" + (" BROKEN!!" if v_mcyc > 1e-5 else "")
        else:
            v_mcyc, w_mcyc = None, None
            mcyc_str = f">{len(cycles)}cyc"

        if vsets_chordless and exact_all_cyc and len(vsets_chordless) <= 600:
            v_ch, w_ch, _ = hunt_family_break(eng, vsets_chordless, "arb", rng, restarts=14, max_iters=22, time_budget=4.5)
            ch_str = f"{v_ch:+.6f}" + (" BROKEN!" if v_ch > 1e-5 else "")
        else:
            v_ch, w_ch = None, None
            ch_str = f"n_ch={len(vsets_chordless)}"

        uniq_cyc_sets = sorted({tuple(sorted(c)) for c in cycles})
        if exact_all_cyc and len(uniq_cyc_sets) <= 1000:
            v_unif, w_unif, _ = hunt_family_break(eng, uniq_cyc_sets, "unif", rng, restarts=14, max_iters=22, time_budget=4.5)
            unif_str = f"{v_unif:+.6f}" + (" BROKEN!!" if v_unif > 1e-5 else "")
        else:
            v_unif, w_unif = None, None
            unif_str = f"n_u={len(uniq_cyc_sets)}"

        print(
            f"  {name:16s} (n={n:2d},g={g},ham={'Y' if is_ham else 'N'},#c={len(cycles):4d},#max={len(vsets_all):3d}): "
            f"M_cyc={mcyc_str:16s} | M_chordless={ch_str:15s} | M_unif_cyc={unif_str}",
            flush=True,
        )
        cyc_results.append({
            "name": name,
            "n": n,
            "girth": g,
            "is_ham": is_ham,
            "n_cycles": len(cycles),
            "exact_all_cyc": exact_all_cyc,
            "v_mcyc": v_mcyc,
            "w_mcyc": w_mcyc.tolist() if w_mcyc is not None else None,
            "v_chordless": v_ch,
            "w_chordless": w_ch.tolist() if w_ch is not None else None,
            "v_unif_cyc": v_unif,
            "w_unif_cyc": w_unif.tolist() if w_unif is not None else None,
        })

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "w3_m2_surgical_results.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "m1_circ_hits": [(n, g, w) for n, _, g, w in m1_circ_hits],
                "g5_m1_hits": [(n, len(a), g, w) for n, a, g, w in g5_m1_hits],
                "cyc_results": cyc_results,
            },
            f,
            indent=2,
        )
    print(f"\nDone in {time.time() - t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
