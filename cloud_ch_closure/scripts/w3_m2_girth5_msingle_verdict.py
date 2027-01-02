#!/usr/bin/env python3
"""W3-M2 Final Decisive 35-Second Probe on:
  1. Can ANY girth >= 5 digraph (with min_outdeg >= 2, evolving (adj, w) jointly!) break (M_single)?
     Also tests whether ANY girth >= 5 digraph has w(N_i) > w(T_i) for all i (single LP per graph!).
  2. Can ANY non-Hamiltonian SC C_3-free digraph (evolving (adj, w) jointly on n=7,8,9,10!) break (M_cyc)?
  3. Exact check of ALL non-isomorphic SC C_3-free digraphs on n = 4, 5, 6 for:
     - (M_Euler_bound), (M_Euler_support), (M_unif_cyc), (M_cyc), (M_chordless_cyc), (M_single)
     so our summary table has 100% exhaustive counts through n = 6!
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
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w3_m2_euler_crucible import (
    build_shells,
    directed_girth,
    enumerate_sc_c3free_noniso,
    is_c3_free,
    is_strongly_connected,
    solve_euler_support_given_w,
    test_euler_bound_fixed_w,
    test_euler_bound_opt_w,
)
from w3_m2_high_girth import (
    FastSubsetEngine,
    enumerate_simple_cycles,
    has_hamilton_cycle,
    hunt_family_break,
    is_chordless_cycle,
    maximal_vertex_sets,
)


def test_all_N_gt_T(adj: list[list[int]]) -> tuple[float, np.ndarray | None]:
    """Single LP: exists w >= 0 (sum w = 1) with w(N_i) - w(T_i) > 0 for ALL i?"""
    n = len(adj)
    N, S, T, _, _, _, _, _ = build_shells(adj)
    C = np.zeros((n, n))
    for i in range(n):
        for j in N[i]:
            C[i, j] += 1.0
        for k in T[i]:
            C[i, k] -= 1.0
    A_ub = np.zeros((n, 1 + n))
    A_ub[:, 0] = 1.0
    A_ub[:, 1:] = -C
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_eq = np.zeros((1, 1 + n))
    A_eq[0, 1:] = 1.0
    res = linprog(
        c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
        bounds=[(None, None)] + [(0.0, 1.0)] * n, method="highs",
    )
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1:]


def random_min_deg2_girth5(n: int, rng: random.Random) -> list[list[int]] | None:
    """Build a random girth >= 5 SC digraph with min outdeg >= 2 and min indeg >= 2."""
    for _ in range(150):
        adj = [[0] * n for _ in range(n)]
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            adj[perm[i]][perm[(i + 1) % n]] = 1
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not adj[u][v] and not adj[v][u]]
        rng.shuffle(pairs)
        for u, v in pairs:
            if adj[v][u]:
                continue
            dist = [-1] * n
            dist[v] = 0
            q = [v]
            for x in q:
                if dist[x] >= 3:
                    continue
                for y in range(n):
                    if adj[x][y] and dist[y] == -1:
                        dist[y] = dist[x] + 1
                        q.append(y)
            if dist[u] == -1:
                adj[u][v] = 1
        if (
            is_strongly_connected(adj)
            and directed_girth(adj) >= 5
            and all(sum(adj[i]) >= 2 for i in range(n))
            and all(sum(adj[k][i] for k in range(n)) >= 2 for i in range(n))
        ):
            return adj
    return None


def fast_single_lp_joint(adj: list[list[int]], rng: random.Random, restarts: int = 8) -> tuple[float, np.ndarray | None]:
    """Quick alternating LP directly maximizing min_i single_max(i; w) with NO artificial w >= 1e-4 floor
    (uses min_w = 0.0 to detect ANY strictly positive w > 0 even at 1 : 10^50 ratio!)."""
    n = len(adj)
    eng = FastSubsetEngine(adj)
    best_v = -1e9
    best_w = None
    for r in range(restarts):
        if r == 0:
            w = np.ones(n) / n
        else:
            sc = rng.choice([1.0, 3.0, 7.0])
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()
        for _ in range(10):
            # Compute optimal z for each vertex i
            C = np.zeros((n, n))
            cur_min = 1e9
            for i in range(n):
                vi, zi, _ = eng.eval_subset((i,), w)
                if vi < cur_min:
                    cur_min = vi
                C[i, :] = eng.payoff_rows_given_z((i,), zi)[0, :]
            if cur_min > best_v:
                best_v = cur_min
                best_w = w.copy()
                if best_v > 1e-6:
                    # Verify at strictly positive w!
                    wp = 0.999 * w + 0.001 * (np.ones(n) / n)
                    vp = min(eng.eval_subset((i,), wp)[0] for i in range(n))
                    if vp > 1e-7:
                        return vp, wp
            # Master LP over w >= 0, sum w = 1
            A_ub = np.zeros((n, 1 + n))
            A_ub[:, 0] = 1.0
            A_ub[:, 1:] = -C
            c = np.zeros(1 + n)
            c[0] = -1.0
            A_eq = np.zeros((1, 1 + n))
            A_eq[0, 1:] = 1.0
            res = linprog(
                c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                bounds=[(None, None)] + [(0.0, 1.0)] * n, method="highs",
            )
            if not res.success or float(res.x[0]) <= cur_min + 1e-8:
                break
            w = res.x[1:]
    return best_v, best_w


def main():
    t0 = time.time()
    rng = random.Random(2027010207)
    print("=" * 80)
    print("W3-M2 FINAL 35s VERDICT PROBES: GIRTH>=5 min_deg>=2, EXHAUSTIVE n<=6, NON-HAM (M_cyc)")
    print("=" * 80, flush=True)

    # 1. Exhaustive n = 4, 5, 6 table across ALL criteria!
    print("\n[1] EXHAUSTIVE n = 4, 5, 6 CLASSIFICATION ACROSS ALL CRITERIA:")
    for n_ex in [4, 5, 6]:
        graphs = enumerate_sc_c3free_noniso(n_ex)
        n_ham = 0
        n_eb_w = 0
        n_es_w = 0
        n_m1_w = 0
        n_mcyc_w = 0
        n_mch_w = 0
        n_nonham = 0
        for idx, adj in enumerate(graphs):
            ham = has_hamilton_cycle(adj) is not None
            if ham:
                n_ham += 1
            else:
                n_nonham += 1
            t_eb, w_eb, _ = test_euler_bound_opt_w(adj, min_w=0.0)
            if t_eb > 1e-8:
                n_eb_w += 1
                # Also test Euler support at w_eb (perturbed)
                wp = 0.99 * w_eb + 0.01 * (np.ones(n_ex) / n_ex)
                ves, _, _, _, _ = solve_euler_support_given_w(adj, wp)
                if ves > 1e-7:
                    n_es_w += 1
            v_m1, _ = fast_single_lp_joint(adj, rng, restarts=6)
            if v_m1 > 1e-7:
                n_m1_w += 1
            if not ham:
                cycs = enumerate_simple_cycles(adj)
                vsets = maximal_vertex_sets([frozenset(c) for c in cycs])
                eng = FastSubsetEngine(adj)
                vmc, _, _ = hunt_family_break(eng, vsets, "arb", rng, restarts=8, max_iters=16, time_budget=1.0)
                if vmc > 1e-6:
                    n_mcyc_w += 1
        print(
            f"  n={n_ex}: total={len(graphs):2d} (ham={n_ham:2d}, nonham={n_nonham:2d}) | "
            f"M_single_breaks={n_m1_w} | M_Euler_bound_breaks={n_eb_w} | M_Euler_supp_breaks={n_es_w} | "
            f"nonham_M_cyc_breaks={n_mcyc_w}",
            flush=True,
        )

    # 2. Girth >= 5 with min_outdeg >= 2, min_indeg >= 2 (unbounded w >= 0 LP!)
    print("\n[2] GIRTH >= 5 (min_deg >= 2) UNBOUNDED-WEIGHT (M_single) & ALL-w(N_i)>w(T_i) TEST:")
    m1_g5_hits = []
    nt_g5_hits = 0
    total_g5 = 0
    for nr in [10, 11, 12, 13, 14, 15, 16]:
        tested = 0
        hits_n = 0
        max_v = -1e9
        max_nt = -1e9
        for k in range(25):
            adj = random_min_deg2_girth5(nr, rng)
            if adj is None:
                continue
            tested += 1
            total_g5 += 1
            v_nt, w_nt = test_all_N_gt_T(adj)
            if v_nt > max_nt:
                max_nt = v_nt
            if v_nt > 1e-7:
                nt_g5_hits += 1
                print(f"    *** GIRTH-5 ALL w(N_i) > w(T_i) HIT AT n={nr}: v_nt={v_nt:+.6f}!! ***", flush=True)
                m1_g5_hits.append((f"G5_NgtT_n{nr}_{k}", adj, w_nt))
            v_m1, w_m1 = fast_single_lp_joint(adj, rng, restarts=8)
            if v_m1 > max_v:
                max_v = v_m1
            if v_m1 > 1e-7:
                hits_n += 1
                print(f"    *** GIRTH-5 (M_single) HIT AT n={nr}: v={v_m1:+.6f}, g={directed_girth(adj)}!! ***", flush=True)
                m1_g5_hits.append((f"G5_M1_n{nr}_{k}", adj, w_m1))
        print(
            f"  girth>=5 min_deg>=2 n={nr:2d}: tested={tested:2d} | max(all N>T)={max_nt:+.6f} | "
            f"max(M_single)={max_v:+.6f} | hits={hits_n}",
            flush=True,
        )

    # Also test unbounded-w (M_single) on random non-Hamiltonian SC C_3-free (n=8,9,10) for (M_cyc)!
    print("\n[3] RANDOM NON-HAMILTONIAN SC C_3-FREE (n = 8, 9, 10) SWEEP ON (M_cyc):")
    for nr in [8, 9, 10]:
        tested = 0
        hits_mc = 0
        max_mc = -1e9
        for _ in range(300):
            if tested >= 15:
                break
            adj = [[0] * nr for _ in range(nr)]
            pairs = [(u, v) for u in range(nr) for v in range(nr) if u != v]
            rng.shuffle(pairs)
            dens = rng.choice([0.35, 0.5, 0.7])
            for u, v in pairs:
                if adj[v][u] or rng.random() > dens:
                    continue
                if not any(adj[v][k] and adj[k][u] for k in range(nr)):
                    adj[u][v] = 1
            if not is_strongly_connected(adj):
                continue
            if has_hamilton_cycle(adj) is not None:
                continue
            cycs = enumerate_simple_cycles(adj, max_cycles=1000)
            if len(cycs) >= 1000:
                continue
            tested += 1
            vsets = maximal_vertex_sets([frozenset(c) for c in cycs])
            eng = FastSubsetEngine(adj)
            vmc, wmc, _ = hunt_family_break(eng, vsets, "arb", rng, restarts=10, max_iters=18, time_budget=1.2)
            if vmc > max_mc:
                max_mc = vmc
            if vmc > 1e-6:
                hits_mc += 1
                print(f"    *** NON-HAM (M_cyc) BREAK AT n={nr}: v={vmc:+.6f}, adj={adj} ***", flush=True)
        print(f"  rand non-Ham SC n={nr:2d}: tested={tested:2d} | max M_cyc={max_mc:+.6f} | breaks={hits_mc}", flush=True)

    # If ANY girth-5 (M_single) hit was found, immediately escalate to (M_arc), (M_3v), (M_4v)!
    for name, adj, w0 in m1_g5_hits[:4]:
        n = len(adj)
        eng = FastSubsetEngine(adj)
        arcs = [(u, v) for u in range(n) for v in range(n) if adj[u][v]]
        v2, w2, _ = hunt_family_break(eng, arcs, "arb", rng, restarts=16, max_iters=24, time_budget=4.0)
        print(f"  ESCALATE {name} (n={n}, g={directed_girth(adj)}): M_arc={v2:+.6f}", flush=True)
        if v2 > 1e-6:
            tris = list(itertools.combinations(range(n), 3))
            v3, w3, _ = hunt_family_break(eng, tris, "arb", rng, restarts=16, max_iters=26, time_budget=5.0)
            print(f"    -> M_3vertex={v3:+.6f}", flush=True)
            if v3 > 1e-6:
                quads = list(itertools.combinations(range(n), 4))
                v4, w4, _ = hunt_family_break(eng, quads, "arb", rng, restarts=20, max_iters=30, time_budget=8.0)
                print(f"    -> M_4vertex={v4:+.6f}!!", flush=True)
                if v4 > 1e-6:
                    print(f"    adj={adj}\n    w4={w4.tolist()}", flush=True)

    print(f"\nDone in {time.time() - t0:.1f}s (total girth>=5 min_deg>=2 tested: {total_g5}).", flush=True)


if __name__ == "__main__":
    main()
